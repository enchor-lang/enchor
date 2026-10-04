#!/usr/bin/env python3
"""Delete the declarations listed in dead.tsv (output of scripts/Reach.lean).

- Instances are kept (mostly `deriving` clauses).
- A declaration inside a `mutual ... end` block is deleted only if every
  declaration of the block is dead; then the whole block goes.
- A `set_option ... in` line directly above a deleted declaration goes with it.

Usage (from formal/): python3 scripts/delete_dead.py dead.tsv [--dry-run]
"""
import re, sys
from collections import defaultdict

HEAD = re.compile(r'^(@\[[^\]]*\]\s*)?((private|protected|noncomputable|partial|unsafe)\s+)*'
                  r'(theorem|lemma|def|inductive|abbrev|structure|instance|opaque)\b')

def main(tsv, dry):
    by_file = defaultdict(list)
    for line in open(tsv):
        mod, start, kind, name, scol, end, ecol = line.rstrip('\n').split('\t')
        if re.search(r'(^|\.)inst[A-Z]', name):
            continue
        by_file[mod.replace('.', '/') + '.lean'].append((int(start), int(end), name))

    for path, decls in sorted(by_file.items()):
        lines = open(path).read().split('\n')
        # mutual blocks: (start, end) 1-indexed, inclusive
        blocks, open_at = [], None
        for i, l in enumerate(lines, 1):
            if re.match(r'^mutual\s*$', l):
                open_at = i
            elif open_at and re.match(r'^end\s*$', l):
                blocks.append((open_at, i)); open_at = None
        kill = set()          # 1-indexed lines to delete
        skipped = []
        handled_blocks = set()
        for s, e, name in decls:
            blk = next((b for b in blocks if b[0] < s <= b[1]), None)
            if blk is None:
                kill.update(range(s, e + 1))
                if s > 1 and re.match(r'^set_option .* in\s*$', lines[s - 2]):
                    kill.add(s - 1)
                continue
            if blk in handled_blocks:
                continue
            handled_blocks.add(blk)
            heads = [i for i in range(blk[0] + 1, blk[1])
                     if HEAD.match(lines[i - 1]) and not lines[i - 1].startswith(' ')]
            # a head may be preceded by a docstring; count decls by head lines
            dead_in = [d for d in decls if blk[0] < d[0] <= blk[1]]
            if len(dead_in) == len(heads):
                kill.update(range(blk[0], blk[1] + 1))
            else:
                skipped += [d[2] for d in dead_in]
        # also drop a blank line that would become a double blank
        out, prev_blank = [], False
        for i, l in enumerate(lines, 1):
            if i in kill:
                continue
            blank = l.strip() == ''
            if blank and prev_blank:
                continue
            out.append(l); prev_blank = blank
        print(f'{path}: -{len(kill)} lines'
              + (f'; kept (live mutual sibling): {", ".join(skipped)}' if skipped else ''))
        if not dry:
            open(path, 'w').write('\n'.join(out))

if __name__ == '__main__':
    main(sys.argv[1], '--dry-run' in sys.argv)
