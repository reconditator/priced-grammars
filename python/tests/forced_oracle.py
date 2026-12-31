"""An independent oracle for the forced law (V.D20): every decorated outcome of the generator, enumerated.

`outcomes(law, rule, label, max_size)` lists, by brute force over the generator's own choices — the entry draw, the
production at each label (an exit rule with a positive count takes a forced stay: its stays, the continuation gets the
count less one; an exit-free rule passes the count on), the continuation, every fresh count, the reach-a-component bit's
branch — every outcome of size at most `max_size` from `(rule, label)`, then forgets the labels:
`{preorder productions: probability}`, the probabilities of the decorations of one derivation SUMMED. It reads only the
skeleton's tables (rows, stays, children), never the forced law's own recursions, so a quantity summed over its table
checks them.
"""

from __future__ import annotations

import itertools
from functools import cache

import numpy as np

from scfg.derivation import assemble
from scfg.sweep.laps.forced import ENTRY


def outcomes(law, rule=None, label=None, max_size=12, decorated=False):
    """`{preorder: probability}` for every derivation of size ≤ `max_size` from `(rule, label)` (default: the start,
    at its starting label). With `decorated=True` the decorations are kept apart: the keys are the preorder
    `(production, label, transition)` triples — the transition the index of the continuation / fresh-draw / bit
    assignment, an entry's draw its label — and the values the decorated masses, never summed."""
    sk = law.sk
    L, w = law.ranges.L, law.ranges.w
    P, Pf, Plr = np.exp(sk.logP), np.exp(sk.logPf), np.exp(sk.logPlr)

    @cache
    def gen(R, lab, budget):
        if budget <= 0:
            return {}
        k = sk.cyc[R]
        out: dict = {}
        if k >= 0 and lab == ENTRY:
            for r in range(L[k], L[k] + w[k]):
                for s, pr in gen(R, r, budget).items():  # decorated: the draw is the entry node's label
                    out[s] = out.get(s, 0.0) + pr / w[k]
            return out
        for p in sk.rule_prods[R]:
            forced_stay = k >= 0 and lab > 0 and sk.is_exit_rule[R]  # a forced stay at an exit rule; an exit-free rule passes the count
            q = (Pf[p] if forced_stay else P[p]) if k >= 0 else (Plr[p] if lab == 1 else P[p])
            if q == 0:
                continue
            kids = sk.children[p]
            plain = [ENTRY if sk.cyc[S] >= 0 else 0 for S in kids]
            assigns = []
            if k >= 0 and lab > 0:
                ins = sk.inside[p]
                for cont in ins:
                    others = [x for x in ins if x != cont]
                    for fresh in itertools.product(range(lab), repeat=len(others)):
                        labs = list(plain)
                        labs[cont] = lab - 1 if forced_stay else lab
                        for x, f in zip(others, fresh):
                            labs[x] = f
                        assigns.append((labs, 1.0 / len(ins) / lab ** len(others)))
            elif k >= 0:
                labs = list(plain)
                for x in sk.inside[p]:
                    labs[x] = 0
                assigns.append((labs, 1.0))
            elif lab == 1:
                J = sk.reaching_kids[p]
                for j in J:
                    labs = list(plain)
                    if sk.cyc[kids[j]] < 0:
                        labs[j] = 1
                    assigns.append((labs, 1.0 / len(J)))
            else:
                assigns.append((plain, 1.0))
            for t, (labs, pa) in enumerate(assigns):
                partial = {((p, lab, t),) if decorated else (p,): q * pa}
                for S, lb in zip(kids, labs):
                    new: dict = {}
                    for s1, p1 in partial.items():
                        rem = budget - len(s1)  # one key element per node
                        for s2, p2 in gen(S, lb, rem).items():
                            new[s1 + s2] = new.get(s1 + s2, 0.0) + p1 * p2
                    partial = new
                for s, pr in partial.items():
                    out[s] = out.get(s, 0.0) + pr
        return out

    if rule is None:
        rule = sk.start
        label = ENTRY if sk.cyc[rule] >= 0 else (1 if law.labelled_start else 0)
    return gen(int(rule), label, max_size)


def derivations(law, table):
    """`[(derivation, probability)]` from an `outcomes` table."""
    prods = law.sk.grammar.productions
    return [(assemble(prods, seq), pr) for seq, pr in table.items()]


def decorated_powered_sum(law, beta, sweeps=20000, tol=1e-14):
    """`Ỹ_β` (V.43(d)) by Kleene iteration from zero of the decorated powered system read off the skeleton's tables
    alone — every decorated production and label transition at its probability raised to `β`: an entry
    `W^{-β} Σ_r Y(S, r)`, a forced stay at an exit rule the caller's stays renormalised, the continuation `k^{-β}`, a
    fresh count `ℓ^{-β}` per value below `ℓ`, the bit's branch `|J|^{-β}` — the least solution, monotone from below
    (`inf` when the iterates pass `1e12`)."""
    sk = law.sk
    L, w = law.ranges.L, law.ranges.w
    P, Pf, Plr = np.exp(sk.logP), np.exp(sk.logPf), np.exp(sk.logPlr)
    b = float(beta)
    top = {k: L[k] + w[k] - 1 for k in range(len(L))}
    Y = {}
    for R in range(sk.n_rules):
        k = sk.cyc[R]
        for lab in (range(top[k] + 1) if k >= 0 else (0, 1)):
            Y[R, lab] = 0.0

    def entry(S, Y):
        k = sk.cyc[S]
        return sum(Y[S, r] for r in range(L[k], L[k] + w[k])) * w[k] ** -b

    def plain(S, Y):
        return entry(S, Y) if sk.cyc[S] >= 0 else Y[S, 0]

    for _ in range(sweeps):
        new = {}
        for (R, lab) in Y:
            k = sk.cyc[R]
            tot = 0.0
            if k >= 0:
                forced_stay = lab > 0 and sk.is_exit_rule[R]
                for p in sk.rule_prods[R]:
                    q = Pf[p] if forced_stay else P[p]
                    if q == 0:
                        continue
                    ins = sk.inside[p]
                    out = 1.0
                    for c, S in enumerate(sk.children[p]):
                        if c not in ins:
                            out *= plain(S, Y)
                    if lab == 0:
                        inner = 1.0
                        for c in ins:
                            inner *= Y[sk.children[p][c], 0]
                    else:
                        carry = lab - 1 if forced_stay else lab
                        inner = 0.0
                        for cont in ins:
                            term = Y[sk.children[p][cont], carry]
                            for c in ins:
                                if c != cont:
                                    term *= sum(Y[sk.children[p][c], u] for u in range(lab)) * lab ** -b
                            inner += term * len(ins) ** -b
                    tot += q ** b * out * inner
            elif lab == 0:
                for p in sk.rule_prods[R]:
                    term = P[p] ** b
                    for S in sk.children[p]:
                        term *= plain(S, Y)
                    tot += term
            else:
                for p in sk.rule_prods[R]:
                    if Plr[p] == 0:
                        continue
                    J = sk.reaching_kids[p]
                    for j in J:
                        term = (Plr[p] * 1.0) ** b * len(J) ** -b
                        for c, S in enumerate(sk.children[p]):
                            if c == j:
                                term *= entry(S, Y) if sk.cyc[S] >= 0 else Y[S, 1]
                            else:
                                term *= plain(S, Y)
                        tot += term
            new[R, lab] = tot
        done = all(abs(new[x] - Y[x]) <= tol * (1.0 + new[x]) for x in Y)
        Y = new
        if max(Y.values()) > 1e12:
            return float("inf")
        if done:
            break
    s = sk.start
    if sk.cyc[s] >= 0:
        return entry(s, Y)
    return Y[s, 1] if law.labelled_start else Y[s, 0]
