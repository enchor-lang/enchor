#!/usr/bin/env python3
"""After import minimization: repeatedly build, and drop from `open` commands the names
(`Unknown constant`) and namespaces (`unknown namespace`) that the build reports there.
Stops when the build passes or an error is not at an `open` command (printed).
"""
import re, subprocess

def build():
    r = subprocess.run(['lake', 'build'], capture_output=True, text=True)
    return [l for l in (r.stdout + r.stderr).split('\n') if l.startswith('error: Choreff/')]

def open_span(lines, i):
    """the (start, end) line indices of the `open` command containing line i"""
    s = i
    while not re.match(r'^\s*open\b', lines[s]):
        s -= 1
    e = s
    while lines[s:e + 1] and '\n'.join(lines[s:e + 1]).count('(') > '\n'.join(lines[s:e + 1]).count(')'):
        e += 1
    return s, e

from collections import defaultdict

for rnd in range(60):
    errs = build()
    if not errs:
        print('build OK'); break
    per_span = defaultdict(lambda: defaultdict(list))  # file -> (s,t) -> [(kind, name)]
    other = []
    for e in errs:
        m = re.match(r'error: (\S+?):(\d+):(\d+): (.*)', e)
        if not m:
            continue
        f, ln, msg = m.group(1), int(m.group(2)), m.group(4)
        lines = open(f).read().split('\n')
        mc = re.search(r'Unknown constant `([^`]+)`', msg)
        mn = re.search(r'unknown namespace `([^`]+)`', msg)
        sp = None
        if mc or mn:
            try:
                sp = open_span(lines, ln - 1)
            except IndexError:
                sp = None
        if sp is None or not (sp[0] <= ln - 1 <= sp[1]) or ln - 1 - sp[0] > 5:
            other.append(e); continue
        per_span[f][sp].append(('c', mc.group(1).split('.')[-1]) if mc else ('n', None))
    if not per_span:
        print('UNHANDLED:'); print('\n'.join(other[:15])); break
    for f, spans in per_span.items():
        lines = open(f).read().split('\n')
        for (s0, t0) in sorted(spans, reverse=True):
            items = spans[(s0, t0)]
            text = '\n'.join(lines[s0:t0 + 1])
            if any(k == 'n' for k, _ in items):
                new = ''
            else:
                new = text
                for _, short in items:
                    new = re.sub(r'(?<=[\s(])' + re.escape(short) + r'(?=[\s)])', '', new, count=1)
                new = re.sub(r'[ ]{2,}', ' ', new).replace('( ', '(').replace(' )', ')')
                new = re.sub(r'\(\s*\)', '', new)
                if re.match(r'^\s*open\s+\S+\s*$', new):
                    new = ''
            lines[s0:t0 + 1] = [new] if new else []
        open(f, 'w').write('\n'.join(lines))
    print(f'round {rnd}: fixed {sum(len(v) for v in per_span.values())} open lines in {len(per_span)} files')
