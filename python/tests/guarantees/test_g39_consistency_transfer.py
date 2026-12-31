"""G39 - consistency transfers through the chart.

Guarantee G39 (quoted):

    "G39. Consistency transfers through the chart: any consistent estimator of a strictly positive subcritical law
    gives consistent shares."

(Chapter 10: VI.4(c) and VI.5; the chart is I.21, `Grammar.import_probabilities` reads off by the chart.)

The claim is a continuity statement: Q_hat_n -> Q^env entrywise, Q^env strictly positive and subcritical, implies
chi_gamma^{-1}(Q_hat_n) -> chi_gamma^{-1}(Q^env). Checked as numerical evidence:
  * the library's chart read-off (`import_probabilities`) equals my own (`oracle.read_off`) at the perturbed laws;
  * for deterministic perturbations Q_delta = Q^env exp(delta eps) (renormalised) at delta = 1e-1 .. 1e-4, the shares
    converge to chi^{-1}(Q^env) at a rate linear in delta (error / delta stays bounded, error shrinks monotonically);
  * two different consistent estimators of the law, the corpus frequencies and the additively smoothed frequencies
    (not a share estimator at all), give shares that both converge, and converge to each other, at n = 1000..16000;
  * the plug-in at two different charges converges to the two DIFFERENT chart images chi_gamma^{-1}(Q^env) (the same
    law has different shares at non-proportional charges, I.21(b)).
Every law is a THIN-TAILED pricing (NARROWER than the Lean, VI.4(c)/VI.5 at every strictly positive subcritical law):
random charges (ratio <= 25) and shares with spectral radius <= 0.7-0.8 (`l3oracle.thin`; skipped where none is found).
"""

import l3oracle as L
import numpy as np
import oracle as O
import pytest

import scfg


def _rows(g, P):
    return O.law_dict(g, P)


# ------------------------------------------------------------------------------------------------ G39
@pytest.mark.parametrize("seed", range(3))
def test_read_off_is_continuous_at_a_strictly_positive_subcritical_law(grammar, seed):
    g = grammar
    inst = L.thin(g, seed=seed + 1, rho_max=0.7)
    rng = np.random.default_rng(seed)
    eps = rng.normal(0, 1, len(inst.P))
    star = O.read_off(g, inst.gamma, inst.P)
    assert O.rel(star, inst.m) < 1e-8
    errs = []
    for d in (1e-1, 1e-2, 1e-3, 1e-4):
        Q = inst.P * np.exp(d * eps)
        Q = Q / np.bincount(g.prod_rule, Q)[g.prod_rule]
        mine = O.read_off(g, inst.gamma, Q)
        lib = g.import_probabilities(_rows(g, Q), charge=inst.gamma).shares.array
        assert O.rel(lib, mine) < 1e-7
        errs.append(np.max(np.abs(lib - star) / star))
    assert all(errs[i + 1] < errs[i] for i in range(3)), errs
    # Lipschitz: error / delta settles on the norm of the chart's derivative
    ratios = [e / d for e, d in zip(errs, (1e-1, 1e-2, 1e-3, 1e-4))]
    assert abs(ratios[-1] - ratios[-2]) <= 0.1 * ratios[-2] + 1e-9 and ratios[-1] < 1e4, ratios


def _smoothed_rows(g, cnt):
    """Additively smoothed corpus frequencies (cnt + 1) / (cnt(R) + k): a consistent estimator of the law that is no
    share estimator."""
    k = np.bincount(g.prod_rule, minlength=len(g.n))[g.prod_rule]
    cR = np.bincount(g.prod_rule, cnt, minlength=len(g.n))[g.prod_rule]
    return (cnt + 1.0) / (cR + k)



def test_any_consistent_law_estimator_gives_consistent_shares(grammar):
    g = grammar
    if not len(L.free_productions(g)):
        pytest.skip("every rule has one production")
    inst = L.thin(g, seed=5)
    S, _ = L.sigma_plugin_u(g, inst.gamma, inst.m)
    tr = float(np.trace(S))
    trees, cnt_rows, _ = L.draw_corpus(g, inst.P, 16000, 1, inst.gamma)
    d_pl_sm = []
    for n in (1000, 4000, 16000):
        cnt = cnt_rows[:n].sum(0)
        Qs = _smoothed_rows(g, cnt)
        sm = g.import_probabilities(_rows(g, Qs), charge=inst.gamma).shares.array
        pl = scfg.estimate(g, trees[:n], charge=inst.gamma).shares.array
        assert not np.any(pl == 0)
        e_sm = np.linalg.norm(L.u_of_m(g, sm) - L.u_of_m(g, inst.m))
        assert e_sm <= 4.5 * np.sqrt(tr / n), (n, e_sm)
        d_pl_sm.append(np.linalg.norm(L.u_of_m(g, sm) - L.u_of_m(g, pl)))
    assert d_pl_sm[-1] < d_pl_sm[0], d_pl_sm  # the two estimators converge to each other



def test_plugin_converges_to_the_chart_image_at_each_charge():
    g = scfg.Grammar.from_text('E -> E "+" T [cost=0.5] | T\nT -> "(" E ")" | "x" [cost=2] | "y"')
    inst = L.thin(g, seed=2, rho_max=0.7)
    rng = np.random.default_rng(1)
    g1, g2 = O.random_charge(g, rng, 0.2, 5), O.random_charge(g, rng, 0.2, 5)
    trees, _, _ = L.draw_corpus(g, inst.P, 30000, 9, None)
    images = []
    for gam in (g1, g2):
        star = O.read_off(g, gam, inst.P)
        S, _ = L.sigma_plugin_u(g, gam, star)
        fit = scfg.estimate(g, trees, charge=gam)
        err = np.linalg.norm(L.u_of_m(g, fit.shares.array) - L.u_of_m(g, star))
        assert err < 4.5 * np.sqrt(np.trace(S) / 30000), err
        images.append(star)
    assert np.max(np.abs(images[0] - images[1])) > 0.05  # genuinely different shares for the same law
