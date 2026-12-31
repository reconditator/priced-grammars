#!/usr/bin/env python3
"""deep.py PKG WORKDIR [JOBS] -- take out, one at a time, each import line kept for `instance`, `tactic`, `name` or without a reason, and
compile the file: a line without which it still compiles is not needed.  Results in WORKDIR/DEEP.tsv; one STATUS line."""
import concurrent.futures as cf, os, re, subprocess, sys
PKG, WD = sys.argv[1:3]; J = int(sys.argv[3]) if len(sys.argv) > 3 else 8; os.makedirs(WD, exist_ok=True)
run = lambda *a: subprocess.run(['lake', '-d', '..', 'env', *a], cwd=PKG, capture_output=True, text=True).stdout.strip()
env = dict(os.environ, LEAN_PATH=run('printenv', 'LEAN_PATH')); lean = run('which', 'lean')
OPT = ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-Dpp.unicode.fun=true', '-DmaxSynthPendingDepth=3']
W = []
for d, _, fs in os.walk(PKG + '/PricedGrammars'):
    for f in fs:
        if f.endswith('.lean'):
            p = os.path.join(d, f)
            for l in open(p, encoding='utf-8').read().split('@[expose]')[0].split('\n'):
                if re.search(r'shake: keep( \((instance|tactic|name)\))?$', l): W.append((p, l))
def go(k):
    p, l = W[k]; q = '%s/D%d.lean' % (WD, k); open(q, 'w', encoding='utf-8').write(open(p, encoding='utf-8').read().replace(l + '\n', '', 1))
    return p, l, subprocess.run([lean, *OPT, q], cwd=PKG, env=env, capture_output=True, text=True).returncode != 0
with cf.ThreadPoolExecutor(J) as ex: R = list(ex.map(go, range(len(W))))
open(WD + '/DEEP.tsv', 'w', encoding='utf-8').write(''.join('%s\t%s\t%s\n' % (os.path.relpath(p, PKG), l, 'needed' if x else 'NOT NEEDED') for p, l, x in R))
b = sum(not x for *_, x in R); print('STATUS: %s %d kept lines, %d not needed; %s/DEEP.tsv' % ('FAIL' if b else 'OK', len(R), b, WD)); sys.exit(1 if b else 0)
