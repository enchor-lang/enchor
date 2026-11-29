#!/usr/bin/env python3
"""Rename declarations at every definition and use site, using the `.ilean` reference
index of a fresh build, then update leftover mentions in comments.

    lake build && python3 scripts/apply_renames.py renames_pass1.tsv

A use written `W` (a suffix of the old name `P.W`) becomes the new name with the same
prefix `P` stripped, so the written form stays as short as before; if the new name does
not extend `P`, it is written relative to `Choreff`.  A dot-notation use (`h.foo`,
`.ctor`) only changes its last component.  A renamed name also renames everything under
it (`redexAt` takes `redexAt.ite` along).
"""
import glob, json, os, re, sys
from collections import defaultdict

table = {}
for l in open(sys.argv[1]):
    o, n, *_ = l.rstrip('\n').split('\t')
    table[o] = n

def user(n):
    m = re.match(r'^_private\.(?:[\w.]+?)\.0\.(.*)$', n)
    return m.group(1) if m else n

def new_name(c):
    best = None
    for o in (c, *[c.rsplit('.', i)[0] for i in range(1, c.count('.') + 1)]):
        if o in table:
            best = o; break
    if best is None:
        return None
    return table[best] + c[len(best):]

def comps(n):
    return n.split('.')

def utf16_to_idx(line, col):
    i = u = 0
    while i < len(line) and u < col:
        u += 2 if ord(line[i]) > 0xFFFF else 1
        i += 1
    return i

edits = defaultdict(set)   # file -> {(line, c0, c1, old_text, new_text)}
skipped = []
for path in glob.glob('.lake/build/lib/lean/Choreff/**/*.ilean', recursive=True):
    d = json.load(open(path))
    mod = d['module']
    if not os.path.exists(mod.replace('.', '/') + '.lean'):
        continue                      # stale build output of a deleted module
    for key, info in d['references'].items():
        k = json.loads(key)
        if 'c' not in k:
            continue
        c = user(k['c']['n'])
        nn = new_name(c)
        if nn is None:
            continue
        sites = [(mod, u, False) for u in info.get('usages', [])]
        if info.get('definition') and os.path.exists(k['c']['m'].replace('.', '/') + '.lean'):
            sites.append((k['c']['m'], info['definition'], True))
        for m, (l0, c0, l1, c1, *_), isdef in sites:
            if l0 != l1:
                skipped.append((m, l0, c, 'multiline')); continue
            f = m.replace('.', '/') + '.lean'
            edits[f].add((l0, c0, c1, c, nn, isdef))

total = 0
for f, es in edits.items():
    lines = open(f).read().split('\n')
    # apply right-to-left per line
    by_line = defaultdict(list)
    for e in es:
        by_line[e[0]].append(e)
    for l0, lst in by_line.items():
        line = lines[l0]
        for (_, c0, c1, c, nn, isdef) in sorted(set(lst), key=lambda e: -e[1]):
            i0, i1 = utf16_to_idx(line, c0), utf16_to_idx(line, c1)
            w = line[i0:i1].lstrip('@')
            off = len(line[i0:i1]) - len(w)
            wc, cc, nc = comps(w), comps(c), comps(nn)
            if w.startswith('_root_.'):
                rep = '_root_.' + nn
            elif w.startswith('.') and len(comps(w)) == 2:
                rep = '.' + nc[-1]                            # `.ctor` (range includes the dot)
            elif isdef and len(wc) == 1:
                rep = nc[-1]                                  # definition site of a ctor/field
            elif cc[-len(wc):] != wc:
                skipped.append((f, l0 + 1, c, f'written {w!r}')); continue
            elif len(wc) == 1 and i0 > 0 and line[i0 - 1] == '.':
                rep = nc[-1]                                  # dot notation / `.ctor`
            elif len(wc) == 1 and cc[-1] == nc[-1]:
                rep = w               # renamed only through its parent (ctor/field sites)
            else:
                p = cc[:len(cc) - len(wc)]
                if nc[:len(p)] == p and len(nc) > len(p):
                    rep = '.'.join(nc[len(p):])
                else:
                    rep = '.'.join(nc[1:] if nc[0] == 'Choreff' else nc)
            if rep != w:
                line = line[:i0 + off] + rep + line[i1:]
                total += 1
        lines[l0] = line
    open(f, 'w').write('\n'.join(lines))
print(f'{total} code edits in {len(edits)} files; skipped {len(skipped)}')
for s in skipped[:20]:
    print('  skip', s)

# ---- comments / docstrings: leftover old names ----------------------------------------
by_last = defaultdict(list)
for o, n in table.items():
    last = o.split('.')[-1]
    if '_' in last or re.search(r'[a-z][A-Z]', last):   # skip plain words like `sub`
        by_last[last].append((o, n))

def comment_spans(src):
    """(start, end) offsets of `--` comments and (nested) `/- -/` blocks"""
    spans, i, n = [], 0, len(src)
    while i < n:
        if src.startswith('/-', i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith('/-', j): depth += 1; j += 2
                elif src.startswith('-/', j): depth -= 1; j += 2
                else: j += 1
            spans.append((i, j)); i = j
        elif src.startswith('--', i):
            j = src.find('\n', i); j = n if j < 0 else j
            spans.append((i, j)); i = j
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            i = j + 1
        else:
            i += 1
    return spans
files = glob.glob('Choreff/**/*.lean', recursive=True) + ['Choreff.lean']
cmt = 0
for f in files:
    src = open(f).read()
    nsm = re.search(r'^namespace (\S+)', src, re.M)
    fns = nsm.group(1) if nsm else 'Choreff'
    def sub(m):
        global cmt
        w = m.group(0)
        last = w.split('.')[-1]
        cands = by_last.get(last, [])
        cands = [(o, n) for o, n in cands if o.endswith(w if w.startswith('Choreff.') else '.' + w)]
        if len(cands) > 1:
            cands = [(o, n) for o, n in cands if (fns + '.').startswith(o.rsplit('.', 1)[0] + '.')] or cands
        if len(cands) != 1:
            return w
        o, n = cands[0]
        oc, nc = o.split('.'), n.split('.')
        p = oc[:len(oc) - len(w.split('.'))]
        cmt += 1
        if nc[:len(p)] == p:
            return '.'.join(nc[len(p):])
        return '.'.join(nc[1:])
    pat = re.compile(r"(?<![\w.'])(?:[A-Z]\w*\.)*(?:" + '|'.join(sorted(map(re.escape, by_last), key=len, reverse=True)) + r")(?![\w'])")
    parts, last_end = [], 0
    for a, b in comment_spans(src):
        parts.append(src[last_end:a]); parts.append(pat.sub(sub, src[a:b])); last_end = b
    parts.append(src[last_end:])
    new = ''.join(parts)
    if new != src:
        open(f, 'w').write(new)
print(f'{cmt} comment/doc mentions updated')
