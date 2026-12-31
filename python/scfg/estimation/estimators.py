"""The share estimators: plug-in, pooled, and plug-in with a prior read as counts (VI.3, VI.4, VI.30).

A `ShareEstimator` turns a corpus into a CLOSED share vector over the productions of a base
pricing: every row sums to `n_R`, and a production the data rules out has share exactly zero (a
mask; `front.install` prices it on its support). A rule the corpus never visits keeps the base
shares. The base pricing supplies the skeleton, the charge and those fallback shares.

- `PlugIn` (the default): the counts read off by the chart. One linear solve gives the
  expected charges `Γ̂^pl` of the count-ratio law; `m̂_p = n_R cnt(p) Γ̂(p) / Σ_q cnt(q) Γ̂(q)` with
  `Γ̂ = γ + C Γ̂^pl`. The maximum-likelihood shares (VI.4(b)); the priced output on a visited rule is
  `cnt(p)/cnt(R)` at every charge (VI.4(a)). Consistent through the one statement at counts (VI.4′(e)),
  `PricedGrammars.Skeleton.tendsto_countSystemShares_of_tendsto_uses`: counts over
  positive normalisers converging to the expected uses `U_{m_true}` give count-system shares converging to
  `m_true` at every production, for every base, on either arm. Instances:
  `PricedGrammars.Skeleton.ae_tendsto_plugIn_of_any_base` (unweighted, VI.4′(e)) and
  `PricedGrammars.Skeleton.plugIn_weighted_consistency` (weighted, VI.4′(e)(ii)).
- `Pooled`: the linear-algebra-free estimator. `Γ̂(S) = Γ^Σ(S)/cnt(S)`, the total accumulated charge of
  the subtrees rooted at S-nodes over the number of S-nodes, POOLED over the corpus (the per-derivation
  average of ratios is inconsistent, VI.3(c)); `Γ̂(p) = γ(p) + Σ_S c_p(S) Γ̂(S)`; the same share map.
  It reads the pooled subtree charge as well as the counts, so it is not an instance of VI.4′(e):
  `PricedGrammars.Skeleton.pooled_strong_consistency` (VI.3(b)) and
  `PricedGrammars.Skeleton.pooled_weighted_consistency` (VI.3(d)).
- `WithPrior(strength, base)`: `N^pr` derivations' worth of the base pricing's expected production uses
  `t^0_s(p) = v⁰_s(R) P⁰(p|R)` added to the counts, `cnt^pr = cnt + N^pr t^0_s`, read as the plug-in reads
  counts (G87). The pseudo-counts conserve flow, so the result is a strictly positive share vector
  at every strength and every corpus; the empty corpus gives the base; `N^pr → ∞` gives the base.
  Consistent at every fixed strength (VI.4′(e)): the pseudo-counts stay fixed while the counts grow, an
  instance of `PricedGrammars.Skeleton.tendsto_countSystemShares_of_tendsto_uses`
  (VI.4′(e)), `PricedGrammars.Skeleton.ae_tendsto_mapEstimate`.

**The cut arm** (a component-supplied charge such as `DiversityCharge`, solved on the cut skeleton
and frozen; the cut arm, IV.20(d)). The corpus counts are read on `G`; the count system and the
share map on `G_cut` (VI.4(d): the plug-in's output on `G` is again the count ratios). The pooled
estimator pools charge over PIECES — the nodes of a subtree reached without crossing a component
boundary — `Γ^{Σ,cut}(S)`, `Γ̂^cut = Γ^{Σ,cut}/cnt`, `Γ̂^cut(p) = γ(p) + Σ_{S∈C(R)} c_p(S) Γ̂^cut(S)`
(IV.20(d), VI.3(e)); pooling whole subtrees would estimate the re-chart instead (II.27(b), with
its witness). The prior's pseudo-counts are the expected uses of the base's CUT law on `G` (VI.D16,
VI.30). A closed share vector with zeros is priced on its support with the frozen charge kept
(`cut.price_face`, IV.20(d)).

- `PseudoShares(masses, base, inner)`: the share mixture of either estimator and a base share row at the
  weights `cnt(R)` and `N^ps_R` (VI.D6, VI.8): strictly positive at every size, `m⁰` on unvisited rules.
- `fisher_information(priced)`, `limit_covariance(priced, estimator)`: `I(m) = Dχᵀ F_out Dχ` and the
  delta-method limit covariances `Σ_pl`, `Σ_loc` in closed form, from the exact moments of the per-derivation sums
  (VI.D10, VI.6, VI.7(a), (c)–(e)).

The Fisher information and the limit covariances live in `estimation.asymptotics`; this module holds the
estimators and re-exports them.

## Implements
G38 (VI.3 with its cut arm (e), VI.4(a),(b),(d),(e), VI.8(a), (b)), G40 (VI.6:
the two limit covariances), G41 (VI.7(a), (c), (d), (e): the information, the plug-in's covariance as its
inverse, the identified excess), G42, G87 (VI.30 with its consistency (e); its cut arm by IV.20(d)).

## Scope
The weights of a weighted corpus are read as counts. Consistency is claimed for independent draws
from a pricing, at every admissible grammar and charge, on either arm, for every base
pricing, at every production. Unweighted, all three estimators converge to the true shares `m_true`
almost surely (`WithPrior` at every fixed strength). On a weighted corpus with a fixed positive
weight sequence independent of the trees, `PlugIn` and `Pooled` converge in probability when
`Σ_i ω_i² / (Σ_i ω_i)² → 0` (the effective sample size diverges) and almost surely when
`max_i ω_i / Σ_i ω_i = O(1/n)`; almost surely also: `PlugIn` when `max_{i≤n} ω_i / Σ_{i≤n} ω_i =
o(1/ln n)` (VI.4′(e)(ii)); `Pooled` when it is `o(1/(ln n)²)`, in particular when the effective
sample size grows faster than `(ln n)⁴` (VI.3(d)); both, on a grammar whose reach from the start has
no cyclic component, as soon as the effective sample size grows faster than `ln n`. Not claimed:
`WithPrior` on a weighted corpus; a pooled reading of the prior; almost-sure consistency under a
diverging effective sample size alone — false for `Pooled` on a cyclic grammar (VI.3(d)'s witness:
block weights with effective sample size of order `(ln n)²`, no almost-sure convergence); any limit
of the count map away from the expected uses of a share vector. The limits are the Lean's; a run
reads a finite corpus in floating point. VI.7(b) and (f) (every RAL estimator, every classically regular
estimator) are statements about all estimators and limit laws: nothing computes them; the limit covariances
are the law's own, read at a share vector (strictly positive shares), and are not estimated from data.
"""

from __future__ import annotations

import abc
import copy
from collections.abc import Mapping
from typing import Any

import numpy as np

from .. import chart
from ..cut import count_charge
from ..errors import InvalidArgument
from ..measure.visitation import production_visits
from ..moves.frame import read_positive, read_pricing, require_one_charge
from ..moves.inputs import number_array, real_number
from ..priced import PricedGrammar, priced_of
from .asymptotics import FisherInformation, LimitCovariance, fisher_information, limit_covariance
from .corpus import Corpus, counts, tally
from .sharemap import count_system, share_map

__all__ = ["FisherInformation", "LimitCovariance", "PlugIn", "Pooled", "PseudoShares", "ShareEstimator", "WithPrior",
           "fisher_information", "limit_covariance", "prior_counts"]


def _require_one_frame(pricing: PricedGrammar, prior: PricedGrammar) -> None:
    """Raise unless `prior`'s shares are shares for `pricing`: one skeleton, one charge, one arm."""
    require_one_charge(pricing, prior)
    if prior.cut != pricing.cut:
        raise InvalidArgument("the prior's base and the pricing estimated must both be cut pricings or "
                              "both priced on the whole skeleton: share vectors are charge-specific")


def _base_row(base: Any) -> Any:
    """The base shares `m⁰` to keep: a pricing (a record's is read), or a copy of the array or mapping given."""
    if isinstance(priced_of(base), PricedGrammar):
        return read_positive(base, "the base m⁰")
    return copy.deepcopy(base) if isinstance(base, Mapping) else number_array(base, "the base m⁰")


class ShareEstimator(abc.ABC):
    """The contract of a share estimator: counts in, a closed share vector out.

    `shares(base, corpus)` returns a nonnegative array over `base.grammar`'s productions whose row at
    each rule sums to `n_R`; zero entries are masks, and rules without data carry `base`'s shares.
    """

    @abc.abstractmethod
    def shares(self, base: PricedGrammar, corpus: Corpus) -> np.ndarray:
        """The closed share vector fitted to `corpus` on `base`'s skeleton at `base`'s charge."""


class PlugIn(ShareEstimator):
    """The corpus counts read off by the chart: one linear solve (the default estimator)."""

    def shares(self, base: PricedGrammar, corpus: Corpus) -> np.ndarray:
        base = read_pricing(base)
        g = base.grammar
        gamma, cut = count_charge(base.resolved_charge)  # on G_cut at a cut pricing (VI.4(d))
        N = counts(g, corpus).array
        if not N.any():  # an empty corpus says nothing: the base
            return base.shares.array.copy()
        return share_map(g, gamma, N, count_system(g, gamma, N, cut=cut), base.shares.array, cut=cut)


class Pooled(ShareEstimator):
    """The pooled subtree charge estimator: no linear algebra, pooled across the whole corpus."""

    def shares(self, base: PricedGrammar, corpus: Corpus) -> np.ndarray:
        base = read_pricing(base)
        g = base.grammar
        gamma, cut = count_charge(base.resolved_charge)  # at a cut: charge pooled over pieces (IV.20(d))
        c = tally(g, corpus, gamma, pieces=cut)
        seen = c.visited()
        pooled = np.zeros(len(g.rules))
        pooled[seen] = c.subtree_charge[seen] / c.rule.array[seen]
        return share_map(g, gamma, c.array, pooled, base.shares.array, cut=cut)


def prior_counts(prior: PricedGrammar, strength: float) -> np.ndarray:
    """`N^pr · t^0_s`: `strength` derivations' worth of the expected production uses of the base pricing
    `prior` (VI.D16; at a cut pricing, of its cut law on `G`, IV.20(d)). Flow-conserving with root mass
    `strength`; strictly positive at every production. The one reading of a prior as counts, shared by
    `WithPrior` (G87) and the MAP round of EM in shares (`em_extended.map_round`, G97)."""
    return prior_strength(strength) * production_visits(read_pricing(prior)).array


def prior_strength(strength: Any) -> float:
    """`N^pr`, the number of derivations a prior is worth: positive and finite."""
    strength = real_number(strength, "the prior strength")
    if not strength > 0:
        raise InvalidArgument(f"the prior strength must be positive and finite, got {strength}")
    return strength


class WithPrior(ShareEstimator):
    """The plug-in estimate of the corpus counts plus `strength` derivations of `base`'s expected uses.

    `base` is a pricing at the same skeleton and charge (default: the pricing the estimator is run
    on, i.e. equal shares from `estimate(grammar, ...)`). `strength = N^pr > 0` is fixed before any data.
    """

    def __init__(self, strength: float, base: PricedGrammar | None = None):
        self.strength = prior_strength(strength)
        self.base = None if base is None else read_positive(base, "a prior's base")

    def shares(self, base: PricedGrammar, corpus: Corpus) -> np.ndarray:
        """The share vector of the plug-in read at the counts plus the prior: the prior enters as its
        expected production USES added in COUNT space (`cnt + N^pr t^0_s`), and the output is a share
        vector read through the count system (G87), never a probability row smoothed or edited."""
        base = read_pricing(base)
        prior = base if self.base is None else self.base
        _require_one_frame(base, prior)
        g = base.grammar
        gamma, cut = count_charge(base.resolved_charge)
        N = counts(g, corpus).array + prior_counts(prior, self.strength)
        return share_map(g, gamma, N, count_system(g, gamma, N, cut=cut), prior.shares.array, cut=cut)

    def __repr__(self) -> str:
        return f"WithPrior(strength={self.strength:g})"


class PseudoShares(ShareEstimator):
    """PSEUDO-SHARES (VI.D6, VI.8): per rule, the share mixture of the estimate and a base share row,
    weighted by the rule's count and a positive mass,

        m̂^ps|_R = (cnt(R)·m̂|_R + N^ps_R·m⁰|_R) / (cnt(R) + N^ps_R),

    `N^ps_R` pseudo-observations of the base's share ROW — never counts smoothed into a probability row. A
    per-rule convex combination of two share rows, so a share mixture (VI.15(a)): a strictly positive
    share vector at every corpus size, no mask, no gate, priced safely; an unvisited rule carries `m⁰` exactly
    (VI.8(a)). Rows with little data sit near `m⁰`; the shrink coefficient `N^ps_R/(cnt(R) + N^ps_R)` is
    `O(1/n)` under independent draws, so the pseudo-shares have the estimate's limit and limit law (VI.8(b)).

    `masses` is one positive number (every rule), `{rule: N}` or an array over rules; `base` the base share
    vector `m⁰` — a pricing on the same skeleton at the same charge (its shares), an array over productions or `{rule: [m…]}`,
    strictly positive with rows summing to `n_R` (default: the shares of the pricing estimated on, i.e. equal
    shares from `estimate(grammar, ...)`); `inner` the estimate `m̂`, either estimator (default `PlugIn()`;
    `Pooled()`). The counts are the corpus's (weighted counts as counts)."""

    def __init__(self, masses: Any, base: Any = None, inner: ShareEstimator | None = None):
        if isinstance(masses, Mapping):
            self.masses: Any = dict(masses)
        else:
            self.masses = real_number(masses, "masses") if np.ndim(masses) == 0 else number_array(masses, "masses")
        self.base = base if base is None else _base_row(base)
        self.inner = PlugIn() if inner is None else inner
        if not isinstance(self.inner, ShareEstimator):
            raise InvalidArgument(f"inner is a ShareEstimator (PlugIn(), Pooled()), not {type(inner).__name__}")
        if isinstance(self.inner, PseudoShares):
            raise InvalidArgument("inner is the estimate the pseudo-shares mix (PlugIn() or Pooled())")

    def _masses(self, g) -> np.ndarray:
        a = self.masses
        if isinstance(a, Mapping):
            out = np.full(len(g.rules), np.nan)
            for rule, value in a.items():
                out[g.rule_index(rule)] = real_number(value, f"masses: the mass of rule {rule!r}")
            if np.isnan(out).any():
                missing = [R for R, v in zip(g.rules, out) if np.isnan(v)]
                raise InvalidArgument(f"masses: no mass given for rule(s) {', '.join(missing)}")
        elif np.ndim(a) == 0:
            out = np.full(len(g.rules), float(a))
        else:
            out = np.asarray(a, dtype=float)
            if out.shape != (len(g.rules),):
                raise InvalidArgument(f"masses: expected {len(g.rules)} values, one per rule, got shape {out.shape}")
        if not (np.all(np.isfinite(out)) and np.all(out > 0)):
            raise InvalidArgument("masses: every pseudo-observation mass N^ps_R is a positive finite number (VI.D6)")
        return out

    def _base(self, pricing: PricedGrammar) -> np.ndarray:
        g = pricing.grammar
        if self.base is None:
            m0 = pricing.shares.array
        elif isinstance(self.base, PricedGrammar):
            _require_one_frame(pricing, self.base)
            m0 = self.base.shares.array
        else:
            m0 = np.asarray(chart.per_production(g, self.base, "base shares"), dtype=float)
        m0 = np.asarray(m0, dtype=float)
        rows = np.bincount(g.prod_rule, m0, minlength=len(g.rules))
        if not (np.all(np.isfinite(m0)) and np.all(m0 > 0)) or np.max(np.abs(rows - g.n)) > 1e-9 * g.n.max():
            raise InvalidArgument("the base m⁰ is a share vector: strictly positive, each rule's row summing to n_R "
                                  "(VI.D6)")
        return m0

    def shares(self, base: PricedGrammar, corpus: Corpus) -> np.ndarray:
        """`m̂^ps` (see the class): the share mixture of `inner`'s estimate and `m⁰`, rule by rule, at the
        weights `cnt(R)` and `N^ps_R`."""
        base = read_pricing(base)
        g = base.grammar
        m0 = self._base(base)
        N_ps = self._masses(g)
        mhat = np.asarray(self.inner.shares(base, corpus), dtype=float)
        cnt_R = np.bincount(g.prod_rule, counts(g, corpus).array, minlength=len(g.rules))
        r = g.prod_rule
        mixed = (cnt_R[r] * mhat + N_ps[r] * m0) / (cnt_R[r] + N_ps[r])
        return np.where(cnt_R[r] > 0, mixed, m0)  # an unvisited rule carries m⁰ exactly (VI.8(a))

    def __repr__(self) -> str:
        return f"PseudoShares(masses={self.masses!r}, inner={self.inner!r})"
