"""G40 - the share estimators are asymptotically normal.

Guarantee G40 (quoted):

    "Under the data model (independent unweighted draws from a pricing), the share estimators are asymptotically
    normal."

(VI.6: sqrt(n)(m_loc - m_true) => N(0, Sigma_loc), sqrt(n)(m_pl - m_true) => N(0, Sigma_pl); Sigma_pl = D f Cov(cnt) D f^T.)

This is an ASYMPTOTIC statement; the tests are numerical evidence from seeded Monte Carlo, never a proof. For each
shape of the battery: a thin pricing (random charge and shares, spectral radius <= 0.7), R = 300 independent
corpora of n = 800 derivations (my own sampler, `l3mc.py`), both estimators (the plug-in and the pooled one) on each.
Coordinates are the gauge-fixed logits u (one fewer than the shares per rule, so the covariances are non-singular;
the rank of the share covariance per rule is n_R - 1 by construction of the simplex).
  * the plug-in's sample mean over the R corpora is within 4 predicted standard errors OF THE MEAN (the delta-method
    standard deviation of one estimate over sqrt(R)) of the truth, per coordinate (no bias visible at this n);
  * its sample covariance matches the delta-method covariance computed independently from the multinomial structure
    of the counts and the finite-difference Jacobian of my own chart read-off (relative Frobenius error <= 0.3: the
    Monte Carlo error of a covariance from 300 draws is 10-20 %);
  * the whitened estimates are standard normal: per coordinate a Kolmogorov-Smirnov test (p > 0.001), the squared
    Mahalanobis distance has mean d within 15 % and 95 % of the mass below the chi-square 95 % quantile (91-98.5 %);
  * the pooled estimator, whitened by its own sample covariance, passes the same normality checks: SHAPE ONLY. Its
    limit covariance Sigma_pooled (VI.6, `PricedGrammars.Book.ChapterVI.tendstoInDistribution_pooled_and_plugIn`) has no oracle here and is not compared (the plug-in's is);
  * finite-n skewness (nonlinear map) is bounded by 1.0 at n = 800 and vanishes at n = 3200 (`test_skewness_vanishes_with_n`);
  * the root-n rate: the plug-in on the first half of each corpus has about twice the variance (ratio 1.6-2.5).
"""

import l3mc
import l3oracle as L
import numpy as np
import pytest
from scipy import stats

NAMES = ["acyclic", "right_linear", "left_linear", "middle_linear", "branching", "ternary", "mutual",
         "mutual_linear", "chain", "costs", "expression", "unit_chain", "wide", "epsilon", "parallel", "tangled"]


def _cov(x):
    return np.atleast_2d(np.cov(x.T))


def _whiten(x, mean, cov):
    Lc = np.linalg.cholesky(cov)
    return np.linalg.solve(Lc, (x - mean).T).T


def _normal_checks(z):
    R, d = z.shape
    for j in range(d):
        ks = stats.kstest(z[:, j], "norm")
        assert ks.pvalue > 1e-3, (j, ks)
        assert abs(stats.skew(z[:, j])) < 1.0  # finite-n skew of a nonlinear map: see test_skewness_vanishes_with_n
    mah = np.sum(z**2, axis=1)
    assert 0.85 * d < mah.mean() < 1.15 * d, (mah.mean(), d)
    frac = np.mean(mah < stats.chi2.ppf(0.95, d))
    assert 0.91 < frac < 0.985, frac


@pytest.mark.slow
@pytest.mark.parametrize("name", NAMES)
def test_plugin_is_asymptotically_normal_with_the_delta_method_covariance(name):
    r = l3mc.replicates(name)
    g, inst, n = r["g"], r["inst"], r["n"]
    S, _ = L.sigma_plugin_u(g, inst.gamma, inst.m)
    x = r["pl"]
    se = np.sqrt(np.diag(S) / n)
    assert np.max(np.abs(x.mean(0) - r["u_star"]) / (se / np.sqrt(len(x)))) < 4.0  # standard errors of the mean
    C = _cov(x * np.sqrt(n))
    assert np.linalg.norm(C - S) / np.linalg.norm(S) < 0.3
    z = _whiten(x * np.sqrt(n), r["u_star"] * np.sqrt(n), S)
    _normal_checks(z)


@pytest.mark.slow
@pytest.mark.parametrize("name", NAMES)
def test_pooled_is_asymptotically_normal(name):
    r = l3mc.replicates(name)
    n = r["n"]
    x = r["loc"] * np.sqrt(n)
    mean = r["u_star"] * np.sqrt(n)
    C = _cov(x)
    # unbiased at this n, in units of its own standard error
    se = np.sqrt(np.diag(C) / len(x))
    assert np.max(np.abs(x.mean(0) - mean) / se) < 4.0
    _normal_checks(_whiten(x, x.mean(0), C))


@pytest.mark.slow
@pytest.mark.parametrize("name", NAMES)
def test_root_n_rate(name):
    r = l3mc.replicates(name)
    full = np.trace(_cov(r["pl"]))
    half = np.trace(_cov(r["half"]))
    assert 1.6 < half / full < 2.5, half / full


@pytest.mark.slow
def test_skewness_vanishes_with_n():
    """The skewness seen at n = 800 on `ternary` (about -0.6 on one coordinate) is the finite-sample asymmetry of a
    nonlinear map, not a failure of normality: at n = 3200 it is within sampling error of zero (se 0.14)."""
    r = l3mc.replicates("ternary", n=3200)
    for key in ("pl", "loc"):
        x = r[key]
        for j in range(x.shape[1]):
            assert abs(stats.skew(x[:, j])) < 0.45, (key, j, stats.skew(x[:, j]))
