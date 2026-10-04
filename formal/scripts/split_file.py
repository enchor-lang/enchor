#!/usr/bin/env python3
"""Split a Lean file into contiguous chunks (a pure move: no declaration is edited).

    python3 scripts/split_file.py SPEC.json

SPEC: {"file": "Choreff/X.lean",
       "chunks": [{"start": 1,   "path": "Choreff/X/A.lean", "doc": "# Title\\n\\nprose"},
                  {"start": 420, "path": "Choreff/X/B.lean", "doc": "..."}, ...]}

`start` is the line of a top-level declaration head (`theorem`/`def`/... or `mutual`);
the cut moves up over the doc comment / attributes / `--` comments directly above it, to
the nearest blank line.  Each chunk gets: the original imports (first chunk) or an import
of the previous chunk, a module docstring, the scoping context active at the cut
(`namespace`/`section` stack with the `open`/`variable`/`set_option`/`attribute`
commands made inside each), the moved lines, and the matching `end`s.

`private` is dropped from declarations used (by name) in a later chunk.
The original file is deleted unless one chunk has the same path.
"""
import json, os, re, sys

SCOPE_OPEN = re.compile(r'^(noncomputable\s+)?(namespace|section)\b\s*(\S*)')
CTX = re.compile(r'^(open|variable|set_option|attribute|local\s+notation|universe|local\s+infix|notation)\b')

def balanced(text):
    return text.count('(') - text.count(')') + text.count('[') - text.count(']') \
        + text.count('{') - text.count('}') + text.count('⦃') - text.count('⦄') <= 0

def scan(lines):
    """For each line index i (0-based), the scope stack *before* line i.
    Stack entries: [kind, name, [ctx command texts]]; kind in namespace/section/mutual."""
    states, stack, i, n = [], [], 0, len(lines)
    in_block_comment = 0
    while i < n:
        states.append([[k, nm, list(c)] for k, nm, c in stack])
        l = lines[i]
        s = l.strip()
        # crude block-comment tracking for /- ... -/ (doc comments included)
        if in_block_comment or (s.startswith('/-') and not l.startswith(' ')):
            in_block_comment += l.count('/-') - l.count('-/')
            i += 1
            continue
        if l.startswith(' ') or l.startswith('\t'):
            i += 1; continue
        m = SCOPE_OPEN.match(l)
        if m and not l.rstrip().endswith(' in'):
            stack.append([m.group(2), m.group(3), []])
        elif re.match(r'^mutual\s*$', l):
            stack.append(['mutual', '', []])
        elif re.match(r'^end\b', l):
            stack.pop()
        elif CTX.match(l) and not re.search(r'\bin\s*$', l):
            # multi-line command: accumulate until brackets balance
            text = l
            j = i
            while not balanced(text) and j + 1 < n:
                j += 1; text += '\n' + lines[j]
            for k in range(i + 1, j + 1):
                states.append([[kk, nm, list(c)] for kk, nm, c in stack])
            if stack:
                stack[-1][2].append(text)
            else:
                stack.append(['<top>', '', [text]])  # should not happen in this project
            i = j + 1
            continue
        i += 1
    states.append([[k, nm, list(c)] for k, nm, c in stack])
    return states

def main(spec_path):
    spec = json.load(open(spec_path))
    path = spec['file']
    lines = open(path).read().split('\n')
    states = scan(lines)
    imports = [l for l in lines if l.startswith('import ')]
    first_body = max(i for i, l in enumerate(lines) if l.startswith('import ')) + 1

    # resolve cuts (0-based)
    cuts = []
    for c in spec['chunks']:
        i = c['start'] - 1
        while i > 0 and lines[i - 1].strip() != '':
            i -= 1
        if c is not spec['chunks'][0]:
            if any(k == 'mutual' for k, _, _ in states[i]):
                sys.exit(f'cut at line {c["start"]} is inside a mutual block')
        cuts.append(i if c is not spec['chunks'][0] else first_body)
    cuts.append(len(lines))

    # scoping state at the end of the file (to know the closing `end`s)
    chunks = []
    for k, c in enumerate(spec['chunks']):
        a, b = cuts[k], cuts[k + 1]
        body = lines[a:b]
        st_a = states[a]
        st_b = states[b] if b < len(states) else []
        chunks.append((c, a, b, body, st_a, st_b))

    # private decls used in a later chunk
    priv = {}
    for k, (_, a, b, body, _, _) in enumerate(chunks):
        for l in body:
            m = re.match(r'^\s*(@\[[^\]]*\]\s*)?private\s+(theorem|lemma|def|abbrev|inductive|structure)\s+([^\s({:]+)', l)
            if m:
                priv[m.group(3)] = k
    unpriv = set()
    for name, k in priv.items():
        short = name.split('.')[-1]
        for (_, _, _, body, _, _) in chunks[k + 1:]:
            if re.search(r'(?<![\w])' + re.escape(short) + r'(?![\w])', '\n'.join(body)):
                unpriv.add(name)

    out_paths = []
    for k, (c, a, b, body, st_a, st_b) in enumerate(chunks):
        if k == 0:
            head = imports[:]
            body = lines[first_body:b]
            st_a = []
        else:
            prev = chunks[k - 1][0]['path']
            head = ['import ' + prev[:-5].replace('/', '.')]
        if unpriv:
            body = [re.sub(r'^(\s*(@\[[^\]]*\]\s*)?)private\s+((theorem|lemma|def|abbrev|inductive|structure)\s+(\S+))',
                           lambda m: m.group(1) + m.group(3) if m.group(5).rstrip(':') in unpriv else m.group(0), l)
                    for l in body]
        pre = []
        for kind, name, ctx in st_a:
            pre.append(f'{kind} {name}'.rstrip() if kind != 'section' else f'section {name}'.rstrip())
            pre += ctx
            pre.append('')
        post = []
        for kind, name, _ in reversed(st_b):
            post.append(f'end {name}'.rstrip())
        # strip leading/trailing blank lines of body
        while body and body[0].strip() == '':
            body = body[1:]
        while body and body[-1].strip() == '':
            body = body[:-1]
        doc = c.get('doc')
        text = '\n'.join(head) + '\n\n'
        if doc:
            text += '/-!\n' + doc.rstrip() + '\n-/\n\n'
        text += '\n'.join(pre) + ('\n' if pre else '')
        text += '\n'.join(body) + '\n'
        if post:
            text += '\n' + '\n'.join(post) + '\n'
        os.makedirs(os.path.dirname(c['path']), exist_ok=True)
        out_paths.append(c['path'])
        open(c['path'] + '.new', 'w').write(text)
    for p in out_paths:
        os.replace(p + '.new', p)
    if path not in out_paths:
        os.remove(path)
    print('wrote', ', '.join(out_paths), '| un-privated:', ', '.join(sorted(unpriv)) or '-')

if __name__ == '__main__':
    main(sys.argv[1])
