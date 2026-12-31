"""G41 - the plug-in estimator attains the least limit covariance; the local estimator exceeds it by an identified amount.

Guarantee G41 (quoted):

    "Efficiency: the plug-in estimator through the share map attains the least limit covariance among regular
    asymptotically linear estimators (the program's definition of efficiency), under the data model, and the local
    estimator's covariance exceeds it by a positive-semidefinite amount that is exactly identified. …"

(VI.7: I(m_true) = D chi^T F_out D chi; Sigma_pl = I^{-1}; Sigma_loc - Sigma_pl = D_x m Cov(xi) D_x m^T >= 0; (f) the
classical efficiency by Hajek's convolution theorem, a statement about limit laws: not tested here and so not quoted.)

Efficiency is asymptotic; the statements are checked as follows, in gauge-fixed logit coordinates u of the shares:
  * EXACT (every shape, several charges and shares, finite differences only): the delta-method covariance of the
    plug-in estimator, built from the multinomial Fisher information of the output rows and the Jacobian of my own
    chart read-off, equals the inverse of the Fisher information computed independently as MINUS THE HESSIAN of the
    expected log-likelihood sum_p U(p) ln P_u(p|R) in the logits u (second differences through my own solver);
    the information is positive definite. This is the Cramer-Rao bound Sigma_pl = I^{-1}, attained by construction.
    These checks verify the ORACLE's algebra (`l3oracle`): they call no library estimator. The library is tied to them
    in the default run by `test_library_estimate_is_the_plugin_whose_covariance_is_checked` (its `scfg.estimate` is
    the plug-in of the count system, to 1e-9, on every shape); its own Monte Carlo covariance is in the slow tests.
  * MONTE CARLO (R = 300 corpora of n = 800, shared with G40): the plug-in's sample covariance matches I^{-1}; no
    competitor beats it: the pooled estimator's covariance exceeds it in every random direction (within Monte Carlo
    noise), the plug-in on half of each corpus has about twice the covariance; summed over directions the trace of
    the excess is positive.
  * IDENTIFIED EXCESS (population moments from 100000 derivations, two shapes): the local estimator's limit covariance
    computed by the delta method from the per-derivation sums (cnt, T) minus the plug-in's equals
    D_x m Cov(xi) D_x m^T, with xi the influence function of the pooled subtree charge minus its projection on the
    score span; it is positive semidefinite.
"""

import l3mc
import l3oracle as L
import numpy as np
import oracle as O
import pytest
from test_g40_normality import NAMES, _cov

import scfg


@pytest.mark.parametrize("seed", range(3))
def test_plugin_covariance_is_the_inverse_fisher_information(grammar, seed):
    g = grammar
    if not len(L.free_productions(g)):
        pytest.skip("every rule has one production")
    inst = L.thin(g, seed=seed + 20, spread=0.8, rho_max=0.85)
    S, _ = L.sigma_plugin_u(g, inst.gamma, inst.m)
    I = L.fisher_u(g, inst.gamma, inst.m)
    assert np.all(np.linalg.eigvalsh((I + I.T) / 2) > 0), "the information must be positive definite"
    scale = np.max(np.abs(np.linalg.inv(I)))
    assert np.max(np.abs(S - np.linalg.inv(I))) < 2e-4 * max(scale, 1.0)


def test_library_estimate_is_the_plugin_whose_covariance_is_checked(grammar):
    """The library's default estimator (`scfg.estimate`, `PlugIn()`) on a corpus of 400 draws equals the oracle's
    plug-in at the counts (`l3oracle.plugin_shares`), the map whose delta-method covariance is checked above."""
    g = grammar
    inst = L.thin(g, seed=21, spread=0.6, rho_max=0.8)
    trees, cnt, _ = L.draw_corpus(g, inst.P, 400, 9, inst.gamma)
    fit = scfg.estimate(g, trees, charge=inst.gamma)
    base = g.price(charge=inst.gamma).shares.array
    want = L.plugin_shares(g, inst.gamma, cnt.sum(0), base)
    assert np.allclose(fit.shares.array, want, rtol=1e-9, atol=1e-12)


@pytest.mark.slow
@pytest.mark.parametrize("name", NAMES)
def test_monte_carlo_plugin_attains_the_bound_and_competitors_do_not_beat_it(name):
    r = l3mc.replicates(name)
    g, inst, n = r["g"], r["inst"], r["n"]
    I = L.fisher_u(g, inst.gamma, inst.m)
    bound = np.linalg.inv(I)
    Cpl, Cloc, Chalf = _cov(r["pl"] * np.sqrt(n)), _cov(r["loc"] * np.sqrt(n)), _cov(r["half"] * np.sqrt(n))
    assert np.linalg.norm(Cpl - bound) / np.linalg.norm(bound) < 0.3
    rng = np.random.default_rng(1)
    d = len(bound)
    for _ in range(30):
        a = rng.normal(size=d)
        a /= np.linalg.norm(a)
        vp = a @ Cpl @ a
        # paired replicates: the pooled estimator never beats the plug-in by more than the Monte Carlo noise
        assert a @ Cloc @ a >= 0.88 * vp
        assert a @ Chalf @ a >= 1.3 * vp
        assert vp >= 0.75 * (a @ bound @ a)  # nobody (the plug-in included) below the Cramer-Rao bound
    assert np.trace(Cloc) >= np.trace(Cpl) * 0.97


def _population(name, N=100000):
    g = getattr(__import__("grammars"), name)()
    inst = L.thin(g, seed=2, spread=0.4, rho_max=0.7, lo=0.4, hi=2.5)
    trees, cnt, T = L.draw_corpus(g, inst.P, N, 5, inst.gamma)
    return g, inst, cnt, T


@pytest.mark.slow
@pytest.mark.parametrize("name", ["mutual", "costs"])
def test_local_estimator_excess_is_identified(name):
    g, inst, cnt, T = _population(name)
    nP, nR = len(g.productions), len(g.n)
    N = len(cnt)
    gamma, m0 = inst.gamma, np.ones(nP)
    U = L.uses(g, inst.P)
    v = L.visits(g, inst.P)
    Wst = inst.solved_charge
    X = np.hstack([cnt, T])
    CovX = np.cov(X.T)
    # delta-method Jacobians at the population means
    x0 = np.concatenate([U, v * Wst])

    def f_loc(x):
        c, t = x[:nP], x[nP:]
        cR = np.bincount(g.prod_rule, c, minlength=nR)
        return L.u_of_m(g, L.share_map(g, gamma, c, t / cR, m0))

    def f_pl(c):
        return L.u_of_m(g, L.plugin_shares(g, gamma, c, m0))

    D_loc = L.jac(f_loc, x0, 1e-6)
    D_pl = L.jac(f_pl, U, 1e-6)
    S_loc = D_loc @ CovX @ D_loc.T
    S_pl = D_pl @ CovX[:nP, :nP] @ D_pl.T
    S_theory, _ = L.sigma_plugin_u(g, gamma, inst.m)
    assert np.linalg.norm(S_pl - S_theory) / np.linalg.norm(S_theory) < 0.05  # sample vs exact multinomial form
    excess = S_loc - S_pl
    assert np.min(np.linalg.eigvalsh((excess + excess.T) / 2)) > -0.02 * np.max(np.linalg.eigvalsh(S_loc))
    # the identified form: D_x m Cov(xi) D_x m^T
    cntR = np.stack([cnt[:, g.prod_rule == r].sum(axis=1) for r in range(nR)], axis=1)
    psi = (T - Wst[None, :] * cntR) / v[None, :]
    # the score in u: l_dot = G^T cnt_tau, G = d ln P_u(p|R) / du

    def lnP(u):
        mm = L.m_of_u(g, u)
        gbar = O.solve_fixed_point(g, gamma, mm)
        P, _ = O.output(g, gamma, mm, gbar)
        return np.log(P)

    G = L.jac(lnP, L.u_of_m(g, inst.m), 1e-6)  # (nP, d)
    ldot = cnt @ G
    ldot_c, psi_c = ldot - ldot.mean(0), psi - psi.mean(0)
    Cll = ldot_c.T @ ldot_c / (N - 1)
    Cpl = psi_c.T @ ldot_c / (N - 1)
    xi = psi_c - ldot_c @ np.linalg.solve(Cll, Cpl.T)
    Cxi = np.cov(xi.T)

    def h_x(x):
        return L.u_of_m(g, L.share_map(g, gamma, U, x, m0))

    Dx = L.jac(h_x, Wst, 1e-6)
    pred = Dx @ Cxi @ Dx.T
    assert np.linalg.norm(pred - excess) / np.linalg.norm(S_loc) < 0.1, (np.linalg.norm(pred - excess), np.linalg.norm(S_loc))
    assert np.min(np.linalg.eigvalsh((pred + pred.T) / 2)) > -1e-9 * np.linalg.norm(pred)
    # the excess is not zero on these shapes: the counts do not carry all of the subtree-charge fluctuation
    assert np.linalg.norm(pred) > 1e-3 * np.linalg.norm(S_loc)
