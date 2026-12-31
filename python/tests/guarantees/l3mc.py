"""Seeded Monte Carlo replicates of the share estimators, shared by the G40 and G41 files.

`replicates(name)` draws R independent corpora of n derivations from a fixed thin pricing of a battery grammar (my own
sampler) and returns the plug-in estimates, the pooled estimates and the plug-in estimates on the first half of each
corpus, as gauge-fixed logits (`l3oracle.u_of_m`), together with the truth.
"""

import functools

import l3oracle as L
import numpy as np

import grammars as GR
import scfg

N_TREES = 800
REPS = 300
SIZE = {"acyclic": 4000}  # a finite grammar with a rare production needs a larger corpus to see every production


@functools.cache
def replicates(name, n=None, reps=REPS, seed=11):
    n = n or SIZE.get(name, N_TREES)
    g = getattr(GR, name)()
    inst = L.thin(g, seed=2, spread=0.4, rho_max=0.7, lo=0.4, hi=2.5)
    u_pl, u_loc, u_half = [], [], []
    for r in range(reps):
        trees, _, _ = L.draw_corpus(g, inst.P, n, seed * 100003 + r, inst.gamma)
        f1 = scfg.estimate(g, trees, charge=inst.gamma)
        f2 = scfg.estimate(g, trees, scfg.Pooled(), charge=inst.gamma)
        f3 = scfg.estimate(g, trees[: n // 2], charge=inst.gamma)
        for f in (f1, f2, f3):
            assert not f.masked, f"a production went unseen in replicate {r}: raise n"
        u_pl.append(L.u_of_m(g, f1.shares.array))
        u_loc.append(L.u_of_m(g, f2.shares.array))
        u_half.append(L.u_of_m(g, f3.shares.array))
    return dict(g=g, inst=inst, n=n, u_star=L.u_of_m(g, inst.m), pl=np.array(u_pl), loc=np.array(u_loc),
                half=np.array(u_half))
