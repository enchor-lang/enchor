#!/usr/bin/env python3
"""Rewrite every module's `import Choreff.*` lines to the minimal set that covers the
modules its declarations actually use (from deps.txt, written by scripts/Deps.lean).
Non-Choreff imports (Mathlib) are left alone.  Choreff.lean and modules listed in
KEEP are not touched.

    lake env lean scripts/Deps.lean && python3 scripts/min_imports.py
"""
import re
from functools import lru_cache

KEEP = {'Choreff', 'Choreff.Results'}

deps = {}
for line in open('deps.txt'):
    m, _, rest = line.partition(':')
    deps[m.strip()] = set(rest.split())

def path(m):
    return m.replace('.', '/') + '.lean'

new = {}

@lru_cache(maxsize=None)
def closure(m):
    out = set()
    for i in new_imports(m):
        out.add(i)
        out |= closure(i)
    return frozenset(out)

@lru_cache(maxsize=None)
def depth(m):
    return 1 + max((depth(d) for d in deps.get(m, ())), default=0)

@lru_cache(maxsize=None)
def new_imports(m):
    need = deps.get(m, set())
    chosen, covered = [], set()
    for d in sorted(need, key=depth, reverse=True):
        if d in covered:
            continue
        chosen.append(d)
        covered.add(d)
        covered |= closure(d)
    return tuple(sorted(chosen))

for m in deps:
    if m in KEEP:
        continue
    p = path(m)
    src = open(p).read().split('\n')
    imps = [i for i, l in enumerate(src) if l.startswith('import ')]
    old = [src[i][7:].strip() for i in imps]
    other = [x for x in old if not x.startswith('Choreff')]
    want = other + ['Choreff.' + x[len('Choreff.'):] for x in new_imports(m)]
    if sorted(want) == sorted(old):
        continue
    body = [l for i, l in enumerate(src) if i not in imps]
    # put imports back at the top (before anything else)
    while body and body[0].strip() == '':
        body.pop(0)
    out = ['import ' + x for x in want] + [''] + body
    open(p, 'w').write('\n'.join(out))
    print(f'{m}: -{len(set(old) - set(want))} +{len(set(want) - set(old))}')
