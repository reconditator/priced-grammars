#!/usr/bin/env python3
"""selftest.py PKG NEEDS.tsv OUTDIR -- can the import check fail?  The sources are copied to OUTDIR/tree (text only, no build), one fault of each kind
is planted in a library module of its own, and plan.py and text.py read the copy with the uses of the real package: every fault must be reported,
in its module.  Run it on a package that passes the check.  One STATUS line."""
import collections, os, re, shutil, subprocess, sys
PKG, NEEDS, OUT = sys.argv[1:4]; HERE = os.path.dirname(os.path.abspath(__file__)); W = OUT + '/tree'; os.makedirs(OUT, exist_ok=True)
for r in ('PricedGrammars', 'Book'):
    shutil.copytree(f'{PKG}/{r}', f'{W}/{r}', dirs_exist_ok=True); shutil.copy(f'{PKG}/{r}.lean', W)
M = []
for l in open(NEEDS, encoding='utf-8'):
    if l[0] != 'M': break
    if l.startswith('M\tPricedGrammars.'): M.append(l.split('\t')[1])
def path(m): return f"{W}/{m.replace('.', '/')}.lean"
def read(m): return open(path(m), encoding='utf-8').read()
planted = {}
def plant(kind, f):
    for m in M:
        if m in planted.values(): continue
        s = read(m)
        if 'keep-all' in s: continue
        h, d, rest = s.partition('/-!'); L = h.split('\n'); I = [k for k, x in enumerate(L) if re.match(r'(public )?import ', x)]
        if I and 'shake: keep' not in h and f(m, L, I):
            open(path(m), 'w', encoding='utf-8').write('\n'.join(L) + d + rest); planted[kind] = m; return
def public(m, L, I):
    k = next((k for k in I if L[k].startswith('import PricedGrammars.')), None)
    if k is None: return False
    x = 'public ' + L.pop(k); P = [j for j in I if j != k and L[j if j < k else j - 1].startswith('public ')]
    B = sorted([L[j] for j in range(I[0], I[-1])] + [x], key=lambda s: (not s.startswith('public '), s.split()[-1])); L[I[0]:I[-1]] = B; return True
def unused(m, L, I):
    B = [L[k] for k in I]; x = 'import PricedGrammars.Classical.Probability.SincRate'
    if x in B or 'Classical' in m or 'Sinc' in ''.join(B): return False
    L[I[0]:I[-1] + 1] = sorted(B + [x], key=lambda s: (not s.startswith('public '), s.split()[-1])); return True
def dropped(m, L, I):
    if len(I) != 2: return False
    del L[I[1]]; return True
def order(m, L, I):
    if len(I) < 3: return False
    L[I[0]], L[I[1]] = L[I[1]], L[I[0]]; return True
def blank(m, L, I):
    if len(I) < 3: return False
    L.insert(I[1], ''); return True
for k, f in dict(public=public, unused=unused, dropped=dropped, order=order, blank=blank).items(): plant(k, f)
open(OUT + '/shake.txt', 'w').close()
for t in (['plan.py', W, NEEDS, '--out', OUT], ['text.py', W, NEEDS, OUT + '/shake.txt', OUT]):
    subprocess.run([sys.executable, f'{HERE}/{t[0]}', *t[1:]], stdout=open(f'{OUT}/{t[0]}.log', 'w'), stderr=subprocess.STDOUT)
hit = {l.split('\t')[0] for l in open(OUT + '/DIFF.tsv', encoding='utf-8')} | {l.split('\t')[0][:-5].replace('/', '.') for l in open(OUT + '/CHECK_FAULTS.tsv', encoding='utf-8')}
miss = [f'{k} ({m})' for k, m in planted.items() if m not in hit]; more = sorted(hit - set(planted.values()))
ok = len(planted) == 5 and not miss
# a module below a planted one may be reported with it: the import it leaned on has changed
print(f"STATUS: {'OK' if ok else 'FAIL'} import check self-test: {len(planted) - len(miss)} of {len(planted)} planted faults seen (5 kinds)" + (f"; not seen: {', '.join(miss)}" if miss else '') + (f'; {len(more)} further modules reported with them' if more else ''))
sys.exit(0 if ok else 1)
