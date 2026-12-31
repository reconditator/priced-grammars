#!/usr/bin/env python3
"""text.py -- the text of the import blocks, and what `lake shake` still proposes.  Called by check.sh.
usage: text.py PKG NEEDS.tsv SHAKE_REPORT.txt OUTDIR [MODULE…]      (default: every module)"""
import collections, os, re, sys
PKG, NEEDS, REP, OUT = sys.argv[1:5]; ONLY = {m.replace('.', '/') + '.lean' for m in sys.argv[5:]}
REASONS = {'open', 'variable', 'example', 'command', 'proof', 'instance', 'name', 'tactic'}
rev = set(); bad = []; n = collections.Counter()
for l in open(NEEDS, encoding='utf-8'):
    if l[0] != 'M': break
    p = l.split('\t')
    if p[3] == '1': rev.add(p[1])
IMP = re.compile(r'^(public )?(meta )?import (\S+)( -- shake: keep(?: \((.*)\))?)?$')
for root in ('PricedGrammars', 'Book'):
    for d, _, fs in os.walk(os.path.join(PKG, root)):
        for f in fs:
            if not f.endswith('.lean') or f == 'Audit.lean': continue
            q = os.path.join(d, f); r = os.path.relpath(q, PKG)
            if ONLY and r not in ONLY: continue
            S = open(q, encoding='utf-8').read().split('\n')
            a = next((i for i, s in enumerate(S) if s == 'module' or s.startswith('module ')), None)
            if a is None: bad.append((r, 'no `module` line')); continue
            if 'keep-all' in S[a]: n['hubs'] += 1; continue
            j = a + 1; L = []
            while j < len(S) and not S[j].startswith(('/-', '@[', 'public section')): L.append(S[j]); j += 1
            while L and not L[0]: L.pop(0)
            while L and not L[-1]: L.pop()
            X = [IMP.match(s) for s in L]; n['modules'] += 1; n['lines'] += len(L)
            if any(x is None for x in X): bad.append((r, 'a line that is not an import in the import block: ' + next(s for s, x in zip(L, X) if not x))); continue
            key = [(0 if x.group(1) else 1, 0 if not x.group(2) else 1, x.group(3)) for x in X]
            if key != sorted(key): bad.append((r, 'order: public first, then plain, each alphabetical'))
            if len({k[2] for k in key}) != len(key): bad.append((r, 'a module imported twice'))
            for s, x in zip(L, X):
                n['public' if x.group(1) else 'plain'] += 1
                if len(s) > 100: bad.append((r, 'over 100 characters: ' + s))
                if x.group(3) == 'Mathlib' or re.match(r'(Lean|Lake)(\.|$)', x.group(3)): bad.append((r, 'forbidden import ' + x.group(3)))
                if x.group(4):
                    n['kept: ' + (x.group(5) or 'no room for the reason')] += 1
                    if x.group(5) not in REASONS and not (x.group(5) is None and len(s) > 88): bad.append((r, 'unknown reason ' + s))
res = collections.Counter(); left = []; cur = None
for l in open(REP, encoding='utf-8'):
    l = l.rstrip('\n')
    if l.endswith('.lean:'): cur = os.path.relpath(l[:-1], PKG)
    x = re.match(r'\s+(remove|add) #\[(.*)\]$', l)
    if not x or ONLY and cur not in ONLY: continue
    for it in x.group(2).split(', '):
        m = it.split()[-1]
        if x.group(1) == 'add' and m in rev: why = 'extension module kept everywhere by shake (norm_num, positivity, aesop, simp set): its use, where there is one, is recorded'
        elif x.group(1) == 'add' and re.match(r'(Lean|Init|Std)\.', m): why = 'toolchain module, reached through any Mathlib import'
        else: why = 'UNEXPLAINED'; bad.append((cur, 'lake shake proposes: %s %s' % (x.group(1), it)))
        res[why.split(':')[0][:60]] += 1; left.append((cur, x.group(1), it, why))
open(OUT + '/SHAKE_LEFT.tsv', 'w', encoding='utf-8').write(''.join('\t'.join(z) + '\n' for z in left))
open(OUT + '/CHECK_FAULTS.tsv', 'w', encoding='utf-8').write(''.join('\t'.join(z) + '\n' for z in bad))
print(dict(n)); print('shake proposals left:', dict(res))
print('STATUS: %s %d faults%s' % ('FAIL' if bad else 'OK', len(bad), ' ' + OUT + '/CHECK_FAULTS.tsv' if bad else ''))
sys.exit(1 if bad else 0)
