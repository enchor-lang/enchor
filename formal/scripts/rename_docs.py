#!/usr/bin/env python3
"""Apply scripts/renames.tsv to Markdown files: every `code` span naming an old declaration
(by any suffix of its full name) is rewritten to the new name, written relative to the same
prefix.  Ambiguous short names (e.g. `lem_inv_app`, in both Choreo and Network) are reported.

    python3 scripts/rename_docs.py FILE...
"""
import re, sys
from collections import defaultdict
table = {}
for l in open('scripts/renames.tsv'):
    if l.startswith('#'): continue
    o, n, *_ = l.rstrip('\n').split('\t')
    if o != n: table[o] = n
by_suffix = defaultdict(set)
for o in table:
    cs = o.split('.')
    for k in range(1, len(cs)):
        by_suffix['.'.join(cs[k:])].add(o)
NS = [('DF.', None)]
def rewrite(w):
    olds = by_suffix.get(w)
    if not olds: return w, None
    # a namespace-only move (same last component) applies only to a qualified mention:
    # a bare `p` or `F` in prose is a variable, not `SlackSoundness.p`
    if '.' not in w:
        olds = {o for o in olds if o.split('.')[-1] != table[o].split('.')[-1]}
        if not olds: return w, None
    if len(olds) > 1: return w, f'ambiguous {w}: ' + ', '.join(sorted(table[o] for o in olds))
    o = next(iter(olds)); n = table[o]
    oc, nc = o.split('.'), n.split('.')
    p = oc[:len(oc) - len(w.split('.'))]
    return ('.'.join(nc[len(p):]) if nc[:len(p)] == p else '.'.join(nc[1:])), None
for f in sys.argv[1:]:
    s = open(f).read(); notes = []
    def sub(m):
        inner = m.group(1)
        def tok(t):
            w = t.group(0)
            r, note = rewrite(w)
            if note: notes.append(note)
            return r
        return '`' + re.sub(r"[A-Za-z_][\w.']*", tok, inner) + '`'
    s2 = re.sub(r'`([^`\n]+)`', sub, s)
    if s2 != s: open(f, 'w').write(s2)
    for n in sorted(set(notes)): print(f'{f}: {n}')
    print(f'{f}: done')
