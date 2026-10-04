#!/usr/bin/env python3
"""Choose `theorem` or `lemma` per declaration through column 4 (`keyword`) of
scripts/renames.tsv.

    python3 scripts/keywords.py fill [--all]   # (re)write the keyword column
    #   ... edit the column by hand ...
    python3 scripts/keywords.py apply          # rewrite the declarations to match
    lake build

`fill` writes the *desired* keyword: `lemma` for declarations whose old name started with
`lem_` (they were only declared `theorem` because `lemma` did not work at the time), and the
current keyword otherwise.  A row whose desired keyword differs from the current one is
marked `*` in column 5, so `grep '\\*$'` shows the pending changes.  `--all` also adds a row
(old = new, rule `unchanged`) for every other `theorem`/`lemma` in the development, so any
declaration's keyword can be set from the table.  Existing hand edits of column 4 are kept.

`apply` only switches between `theorem` and `lemma`; other keywords are left alone.
Both commands locate a declaration by its *new* name via the `.ilean` files of a fresh
`lake build`.
"""
import glob, json, os, re, sys

TABLE = 'scripts/renames.tsv'
KW = re.compile(r'\b(theorem|lemma)(\s+)$')

def user(n):
    m = re.match(r'^_private\.(?:[\w.]+?)\.0\.(.*)$', n)
    return m.group(1) if m else n

def definitions():
    """full name -> (file, 0-based line, utf16 col) of the declared identifier"""
    out = {}
    for path in glob.glob('.lake/build/lib/lean/Choreff/**/*.ilean', recursive=True):
        d = json.load(open(path))
        for key, info in d['references'].items():
            k = json.loads(key)
            if 'c' not in k or not info.get('definition'):
                continue
            f = k['c']['m'].replace('.', '/') + '.lean'
            if not os.path.exists(f):
                continue                      # stale build output of a deleted module
            l0, c0 = info['definition'][:2]
            out[user(k['c']['n'])] = (f, l0, c0)
    return out

def utf16_to_idx(line, col):
    i = u = 0
    while i < len(line) and u < col:
        u += 2 if ord(line[i]) > 0xFFFF else 1
        i += 1
    return i

_cache = {}
def lines_of(f):
    if f not in _cache:
        _cache[f] = open(f).read().split('\n')
    return _cache[f]

def current_keyword(site):
    """(keyword, line index, span) of the keyword before the declared name, or None"""
    f, l0, c0 = site
    lines = lines_of(f)
    before = lines[l0][:utf16_to_idx(lines[l0], c0)]
    m = KW.search(before)
    if m:
        return m.group(1), l0, m.span(1)
    if before.strip() == '' and l0 > 0:            # keyword at the end of the previous line
        m = KW.search(lines[l0 - 1] + ' ')
        if m:
            return m.group(1), l0 - 1, m.span(1)
    return None

def read_table():
    header, rows = [], []
    for l in open(TABLE):
        if l.startswith('#'):
            header.append(l.rstrip('\n')); continue
        rows.append(l.rstrip('\n').split('\t'))
    return header, rows

def fill(all_decls):
    defs = definitions()
    header, rows = read_table()
    seen = {r[1] for r in rows}
    if all_decls:
        for n, site in sorted(defs.items()):
            if n not in seen and n.startswith('Choreff.') and current_keyword(site):
                rows.append([n, n, 'unchanged'])
    out, pending = [], 0
    for r in rows:
        o, n, rule = r[:3]
        cur = current_keyword(defs[n]) if n in defs else None
        if cur is None:
            out.append([o, n, rule]); continue      # not a theorem/lemma (def, inductive, ...)
        if len(r) > 3 and r[3] in ('theorem', 'lemma'):
            want = r[3]                              # keep a hand edit
        else:
            want = 'lemma' if o.split('.')[-1].startswith('lem_') else cur[0]
        mark = '*' if want != cur[0] else ''
        pending += bool(mark)
        out.append([o, n, rule, want, mark])
    with open(TABLE, 'w') as f:
        f.write('# old\tnew\trule\tkeyword\tpending   (rule = manual | convention | namespace | unchanged;'
                ' keyword = theorem | lemma, edit freely; * = differs from the source,'
                ' applied by scripts/keywords.py apply)\n')
        for r in out:
            f.write('\t'.join(r).rstrip('\t') + '\n')
    print(f'{len(out)} rows; {pending} keyword changes pending')

def apply():
    defs = definitions()
    header, rows = read_table()
    edits = {}
    for r in rows:
        if len(r) < 4 or r[3] not in ('theorem', 'lemma'):
            continue
        n, want = r[1], r[3]
        if n not in defs:
            print('not found:', n); continue
        cur = current_keyword(defs[n])
        if cur is None or cur[0] == want:
            continue
        f = defs[n][0]
        edits.setdefault(f, []).append((cur[1], cur[2], want))
    total = 0
    for f, es in edits.items():
        lines = lines_of(f)
        for l, (a, b), want in sorted(es, key=lambda e: (e[0], -e[1][0])):
            lines[l] = lines[l][:a] + want + lines[l][b:]
            total += 1
        open(f, 'w').write('\n'.join(lines))
    print(f'{total} keywords changed in {len(edits)} files')
    # the .ilean positions are stale until the next build, so clear the marks directly
    with open(TABLE, 'w') as f:
        f.write('\n'.join(header) + '\n')
        for r in rows:
            if len(r) >= 5:
                r = r[:4]
            f.write('\t'.join(r) + '\n')

if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'fill':
        fill('--all' in sys.argv)
    elif cmd == 'apply':
        apply()
    else:
        print(__doc__)
