"""G6 — the charge ceiling, read through the library's selection bound and explicit ceiling.

Guarantee G6 (quoted):

    "Charge ceiling: at every fixed share vector, over all positive charges, the spectral radius of the pricing of a
    productive skeleton is bounded by a constant of the skeleton and the shares strictly below one. Charges alone
    cannot approach criticality."

`test_g06_charge_ceiling.py` searches the charges for the supremum; here the constants the book names are
computed and checked against that search: ρ(M_{γ,𝟙}) ≤ ρ_sel(G) < 1 (I.19(a)) at extreme and hill-climbed charges, the
explicit `(1 − n_max^{−|V|})^{1/|V|}` of III.15(b) above ρ_sel(G), and at fixed random shares the same (I.19(b),
III.15(a)). `ρ_sel` is checked against MY OWN brute force over all selections on the shapes where they are few.
"""

import itertools

import numpy as np
import oracle as O
import pytest

from scfg.moves.mixing import ceiling_bound, selection_bound


def my_rho_sel(g, m):
    options = [np.flatnonzero(g.C[p] > 0) for p in range(len(g.productions))]
    best = 0.0
    for sel in itertools.product(*[o if len(o) else [-1] for o in options]):
        E = np.zeros((len(g.rules),) * 2)
        for p, s in enumerate(sel):
            if s >= 0:
                E[g.prod_rule[p], s] += m[p] / g.n[g.prod_rule[p]]
        best = max(best, O.rho(E))
    return best


def test_ceiling_constants_bound_every_charge(grammar):
    """I.19(a), (b), III.15(a), (b): at equal shares and at a random share vector, ρ(M) along a 40-step hill-climb in
    log-charge space within 1e±9 never exceeds ρ_sel, which is below the explicit ceiling, below one."""
    rng = np.random.default_rng(0)
    for m in (np.ones(len(grammar.productions)), O.random_shares(grammar, rng)):
        sb, cb = selection_bound(grammar, m), ceiling_bound(grammar, m)
        count = np.prod([max(1, int(np.sum(grammar.C[p] > 0))) for p in range(len(grammar.productions))])
        if count <= 20000:
            assert sb.value == pytest.approx(my_rho_sel(grammar, m), rel=1e-9, abs=1e-12)
        assert sb.upper <= cb.bound + 1e-12 and cb.bound < 1
        logg = rng.uniform(-9, 9, len(grammar.productions))
        best = -1.0
        for step in range(40):
            trial = np.clip(logg + (rng.normal(0, 1.0, len(logg)) if step else 0.0), -9, 9)
            rho = grammar.price(charge=np.exp(trial), shares=m).spectral_radius()
            assert rho <= sb.upper * (1 + 1e-9) + 1e-12
            if rho > best:
                best, logg = rho, trial
