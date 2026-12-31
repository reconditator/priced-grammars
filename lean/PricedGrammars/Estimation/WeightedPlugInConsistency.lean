/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Estimation.ShareScore
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import PricedGrammars.Classical.Probability.McDiarmid
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.DerivationLaw.Moments.ProgenyMoments
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.LawVisitsBridges
import PricedGrammars.Estimation.CorpusStrongLaw
import PricedGrammars.Estimation.EstimatorConsistencyInstances
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.WeightedPooledConsistency
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Skeleton.DownClosureSize

/-!
# Consistency of the plug-in estimate on weighted corpora: in probability, and almost surely under
  an effective-sample-size rate or a maximal weight share o(1/ln n)

At an admissible grammar `G` with start `s` and charge `γ`, on either arm (`cut : Bool`, the priced
skeleton `G.cutIf cut`), let the derivations `τ 0, τ 1, …` be drawn i.i.d. from `s` under
the law at a share vector `m_true` (`G.IsDataSample P τ (G.shareLaw cut γ mstar s)`), and let the
corpus of the first `n` draws carry provenance weights `ω_0, …, ω_{n-1} > 0` taken from a fixed
deterministic sequence. The plug-in estimate of that weighted corpus (the count-system shares of
its weighted counts) converges to `m_true` at every production:

* in probability when the squared-weight ratio `Σ_{i<n} ω_i²/(Σ_{i<n} ω_i)²` tends to zero;
* almost surely when `ω_i/Σ_{j<n} ω_j ≤ C/n` for all `i < n` (a negligible rate);
* almost surely when the largest weight share is `o(1/ln n)`:
  `(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2) → 0`;
* almost surely, when the reach of the start has no cyclic component, as soon as the effective
  sample size `(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²` grows faster than `ln n`; on such a reach the pooled
  estimate converges almost surely as well.

The weighted counts divided by the total weight obey the weak law (Chebyshev, through the variance
of a weighted sum of independent terms) and, under the negligible rate, the weighted strong law;
their limit is the expected uses of the pricing at `(γ, m_true)`. The deterministic statement
`Skeleton.tendsto_countSystemShares_of_tendsto_uses` and its two readings then carry the convergence
to the shares. The two logarithmic rates come from two weighted strong laws proved here.
**Hoeffding:** for independent bounded variables with a common mean, Hoeffding's inequality for the
weighted sum gives a tail `2·exp(-ε²·n_eff/(2c))`, with `n_eff` the effective sample size and `c` a
constant of the bound, which an effective sample size growing faster than `ln n` makes summable; on
an acyclic reach there are finitely many derivations, so every per-derivation statistic is bounded.
**Chernoff:** for independent variables with a common mean whose centred moment generating functions
are bounded by `e^{K t²}` near zero, a Chernoff bound taken at the multiplier `c/max ω`, with
`c = min(t₀, ε/(2K))` and `t₀` the end of the range of that bound, gives a tail
`2·exp(-(cε/2)·Σω/max ω)`, which a maximal weight share `o(1/ln n)` makes summable; the production
counts have such a bound under the drawn rows of an admissible grammar, because a count is at most
the size of the derivation and the size has an exponential moment. In both, the first Borel–Cantelli
lemma concludes.

## Main results

### The plug-in estimate under a squared-weight ratio or a negligible rate

* `Skeleton.expect_derivProductionCount_drawnChart` — under the derivation law of the drawn
  rows at a share vector, the expected number of uses of a production in a derivation from `s` is
  `LawVisitation.uses` of those rows; admissible grammar, either arm.
* `Skeleton.tendstoInMeasure_weightedCount_div_uses` — for independent draws from the law at
  `m_true`, the weighted counts of the first `n` draws divided by the total weight converge in
  probability to the expected uses at every production, when the squared-weight ratio tends to zero.
* `Skeleton.ae_tendsto_weightedCount_div_uses` — the same convergence almost surely, at every
  production simultaneously, when `ω_i/Σ_{j<n} ω_j ≤ C/n` for all `i < n`.
* `Skeleton.plugIn_weighted_consistency` — both consistency statements for the plug-in
  estimate of the weighted corpus, on either arm, at every base `m⁰`.

### The weighted Hoeffding law and acyclic reaches

* `WeightedSLLN.ae_eventually_abs_weightedDev_lt` — for every `ε > 0`, almost surely
  `|Σ_{i<n} ω_i (X_i - m)| < ε Σ_{i<n} ω_i` eventually (independent variables bounded by `B`
  with common mean `m`, effective sample size over `ln(n + 2)` tending to infinity).
* `WeightedSLLN.ae_tendsto_weightedAverage_of_bounded` — the weighted averages converge to `m`
  almost surely, under the same hypotheses.
* `Skeleton.ae_tendsto_derivStat_of_bounded` — the same law for a derivation statistic with
  finite expectation and bounded real reading, under independent draws from a derivation law.
* `Skeleton.exists_toReal_le_of_isAcyclicBelow` — on an acyclic reach the real reading of every
  statistic of a derivation from the start is bounded.
* `Skeleton.ae_tendsto_weightedCount_div_uses_of_isAcyclicBelow` — on an acyclic reach, when the
  effective sample size grows faster than `ln n`, at an admissible grammar and a share vector
  `m_true`, on either arm, the weighted counts divided by the total weight converge almost surely to
  the expected uses.
* `Skeleton.pooled_ae_tendsto_of_isAcyclicBelow` — on an acyclic reach, when the effective sample
  size grows faster than `ln n`, at an admissible grammar and a share vector `m_true`, on either arm
  and for every base, the pooled estimate of the weighted corpus of the first `n` draws converges
  almost surely to `m_true`.

### The weighted Chernoff law and a maximal weight share o(1/ln n)

* `WeightedSLLN.measureReal_weightedSum_ge_le` — the one-sided weighted Chernoff tail, for
  independent variables with `𝔼[e^{tY_i}] ≤ e^{Kt²}` on `0 ≤ t ≤ t₀` (`K, t₀ > 0`).
* `WeightedSLLN.ae_eventually_abs_weightedDev_lt_of_mgf`,
  `WeightedSLLN.ae_tendsto_weightedAverage_of_mgf` — the weighted strong law at a maximal weight
  share `o(1/ln n)`, for independent variables with a common local bound `e^{Kt²}` on `|t| ≤ t₀`.
* `Skeleton.ae_tendsto_derivStat_of_integrable_exp` — the same law for a derivation statistic
  with finite expectation and a finite exponential moment, under independent draws from a derivation
  law.
* `Skeleton.ae_tendsto_weightedCount_div_uses_of_maxShare` — at an admissible grammar and a
  share vector `m_true`, on either arm, the weighted counts divided by the total weight converge
  almost surely to the expected uses, at a maximal weight share `o(1/ln n)`.
* `Skeleton.plugIn_weighted_consistency_log` — at an admissible grammar and a share vector
  `m_true`, on either arm and for every base `m⁰`, the plug-in estimate of the weighted corpus of
  the first `n` draws converges almost surely to `m_true` at every production, when either the
  maximal weight share is `o(1/ln n)`, or the reach of the start has no cyclic component and the
  effective sample size grows faster than `ln n`.

## Modeling decisions

* **Weights are data, not rows.** The provenance weights are a deterministic positive sequence
  fixed before any draw; they multiply the counts of the corpus (`Corpus.ofSeq`), and the estimate
  is the count-system shares of those counts (the pooled estimate: the share map at counts with
  the from-zero solve of the shares). No row is formed and no probability is edited: the law at
  `(γ, m_true)` enters only as the source of the draws and of the expected uses.
* **The plug-in on both arms** is written `cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ
  m0)`; by `Corpus.plugIn_eq_shareAtCounts` it is the count-system shares of the corpus counts on
  the priced skeleton.
* **The normaliser** is the total weight `Σ_{i<n} ω_i`, deterministic and positive for `n > 0`;
  the count-system shares do not see it.
* **Convergence in probability** is coordinatewise `TendstoInMeasure`; the expected uses are the
  real part of `LawVisitation.uses` at the drawn rows `G.drawnChart cut γ mstar`.
* **The rates.** "Grows faster than `ln n`" is read as
  `(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²/ln(n + 2) → ∞`; "`max_{i≤n} ω_i/Σ_{i≤n} ω_i = o(1/ln n)`" is read
  over the first `n + 1` weights, `(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2) → 0`. The shifts keep the
  maximum over a nonempty range and the logarithm positive; the conclusions are stated over the
  first `n` draws, as for the other weighted laws of the library.
* **Boundedness and the local bound.** The Hoeffding law asks `|X_i| ≤ B` almost surely; its
  derivation form asks a bound on the real reading of the statistic and finiteness of its
  expectation. The Chernoff law asks the centred moment generating functions to be at most `e^{Kt²}`
  on `|t| ≤ t₀`, with the exponential moments integrable there; independence is `iIndepFun` with
  almost-everywhere measurable variables. Three probability lemmas come from
  `PricedGrammars.Classical.Probability.McDiarmid`: the bound
  `e^x ≤ 1 + x + x² e^{|x|}` (`Real.exp_le_one_add_add_sq_mul_exp_abs`), the integrable
  exponential moment of a finite independent sum
  (`ProbabilityTheory.iIndepFun.integrable_exp_mul_sum₀`), and the local bound `e^{Kt²}` on the
  centred moment generating function of a nonnegative variable with a finite exponential moment
  (`ProbabilityTheory.mgf_sub_integral_le_exp_sq`).
* **The exponential moment of a count** comes from the size of the derivation: a production count
  is at most the visits of its rule, which are at most the size, and the size has a finite
  exponential moment under proper subcritical rows.
* **Acyclic reach.** "No cyclic component below the start" is `Condensation.IsAcyclicBelow`, read on
  the grammar itself on both arms; the acyclic case of `Skeleton.plugIn_weighted_consistency_log`
  rests on `Skeleton.ae_tendsto_weightedCount_div_uses_of_isAcyclicBelow`.

## Scope

* The weights are a deterministic positive sequence; weights computed from the data, or reassigned
  as `n` grows, are not covered.
* The rate conditions (squared-weight ratio tending to zero, negligible rate `O(1/n)`, maximal
  weight share `o(1/ln n)`, effective sample size beyond `ln n` on an acyclic reach) are
  sufficient; none is shown necessary.
* The probability measure is required (the weak and strong laws use it). No rate of convergence
  and no uniformity over `m_true`, the base or the weights are claimed; the null set depends on
  all of them.
* The Hoeffding law uses boundedness of the statistics: on a reach with a cyclic component the
  per-derivation statistics need not be bounded, and the effective-sample-size case covers acyclic
  reaches only. The Chernoff law uses a common local bound on the moment generating functions,
  supplied in the derivation form from identically distributed draws; heavy-tailed statistics
  without an exponential moment are not covered.
* For the pooled estimate on weighted corpora this module gives the acyclic-reach law
  `Skeleton.pooled_ae_tendsto_of_isAcyclicBelow`; its consistency under the squared-weight
  ratio or the negligible rate is `Skeleton.pooled_weighted_consistency`, and the pooled
  estimate under a maximal weight share `o(1/ln n)` is not covered.

## Tags

consistency, plug-in estimate, pooled estimate, weighted corpus, provenance weight, strong law of
large numbers, Hoeffding inequality, Chernoff bound, effective sample size
-/

@[expose] public section
section PlugInConsistency

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **The expected uses of a production under the priced law.** At an admissible grammar
and a share vector `m`, on either arm, the expected number of uses of production `p` in a derivation
from `s` under the derivation law of the drawn rows is `LawVisitation.uses` of those rows. -/
theorem expect_derivProductionCount_drawnChart (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : G.ProdFun} (hm : G.IsShareVector m)
    (hL : IsSubcritical (ResidualLedger.lawOf G (G.drawnChart cut γ m))) {R : V} (p : G.Production
        R) :
    PMF.expect (derivPMF (ResidualLedger.lawOf G (G.drawnChart cut γ m)) hL s)
        (fun w => derivProductionCount G p w) =
      LawVisitation.uses (G.drawnChart cut γ m) s p := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hm
  have hv : PMF.expect (derivPMF (ResidualLedger.lawOf G (G.drawnChart cut γ m)) hL s)
      (fun w => derivVisits G w R) = LawVisitation.visits (G.drawnChart cut γ m) s R := by
    rw [LawVisitation.visits_eq_expVisits_lawOf hQ]
    rfl
  rw [expect_derivProductionCount_eq hQ hL s p, hv,
    LawVisitation.uses_eq_visits_mul hQ (Skeleton.tsum_ofReal_prob_eq_one hQ hsub s) p]

/-- **The weak law for weighted counts.** For independent draws from the law at a share vector
`m_true` of an admissible grammar, on either arm, with positive deterministic weights whose
squared-weight ratio tends to zero, the counts of the weighted corpus of the first `n` draws divided
by the total weight converge in probability to the expected uses at every production. -/
theorem tendstoInMeasure_weightedCount_div_uses (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    (hrat : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i ^ 2) /
      (∑ i ∈ Finset.range n, wt i) ^ 2) atTop (𝓝 0)) (R : V) (p : G.Production R) :
    TendstoInMeasure P (fun n ω => (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count R p /
        ∑ i ∈ Finset.range n, wt i) atTop
      (fun _ => (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal) := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hmstar
  have hL := isSubcritical_lawOf_drawnChart hadm cut hmstar
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm cut hmstar hdata
  have h := tendstoInMeasure_derivStat _ τ hlaw hind (fun w => derivProductionCount G p w)
    (expect_derivProductionCount_ne_top hQ hL s p)
    ((memLp_two_corpusStats hQ hL s γ).1 R p) hwt hrat
  rw [expect_derivProductionCount_drawnChart hadm cut hmstar hL p] at h
  have heq : (fun n ω => (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count R p /
      ∑ i ∈ Finset.range n, wt i) = fun n ω =>
      (∑ i ∈ Finset.range n, wt i * (derivProductionCount G p (τ i ω)).toReal) /
        ∑ i ∈ Finset.range n, wt i :=
    funext fun n => funext fun ω => by rw [Corpus.ofSeq_count]
  rw [heq]
  exact h

/-- **The strong law for weighted counts.** For independent draws from the law at a share vector
`m_true` of an admissible grammar, on either arm, with positive deterministic weights satisfying
`ω_i/Σ_{j<n} ω_j ≤ C/n` for all `i < n`, almost surely the counts of the weighted corpus of the
first `n` draws divided by the total weight converge to the expected uses at every production. -/
theorem ae_tendsto_weightedCount_div_uses (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    {C : ℝ} (hC : ∀ n : ℕ, 0 < n → ∀ i < n, wt i / ∑ j ∈ Finset.range n, wt j ≤ C / n) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count R p / ∑ i ∈ Finset.range n, wt i)
      atTop (𝓝 (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal) := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hmstar
  have hL := isSubcritical_lawOf_drawnChart hadm cut hmstar
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm cut hmstar hdata
  have hrate := negligibleRate_of_le hwt hC
  refine ae_all_iff.mpr fun R => ae_all_iff.mpr fun p => ?_
  filter_upwards [WeightedPooledConsistency.Weighted.strong_law_derivStat _ τ hlaw hind
    (fun w => derivProductionCount G p w) (expect_derivProductionCount_ne_top hQ hL s p)
    ((memLp_two_corpusStats hQ hL s γ).1 R p) hwt hrate] with ω hω
  rw [expect_derivProductionCount_drawnChart hadm cut hmstar hL p] at hω
  simpa only [Corpus.ofSeq_count, Budget.spend] using hω

/-- **Consistency of the plug-in estimate on weighted corpora, on either arm.** For independent
draws from the law at a share vector `m_true` of an admissible grammar, and positive provenance
weights independent of the draws (a deterministic sequence), the plug-in estimates of the weighted
corpora of the first `n` draws converge to `m_true` at every production, for every base `m⁰`: in
probability when `Σ_{i<n} ω_i²/(Σ_{i<n} ω_i)² → 0`, and almost surely when `ω_i/Σ_{j<n} ω_j ≤ C/n`
for all `i < n`. -/
theorem plugIn_weighted_consistency (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (wt : ℕ → ℝ) (hwt : ∀ i, 0 < wt i)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    (Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i ^ 2) / (∑ i ∈ Finset.range n, wt i) ^ 2)
        atTop (𝓝 0) →
      ∀ R (p : G.Production R), TendstoInMeasure P
        (fun n ω => cond cut ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).cutPlugInEstimate γ m0)
          ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).plugInEstimate γ m0) R p)
        atTop (fun _ => mstar R p)) ∧
    ((∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ i < n, wt i / ∑ j ∈ Finset.range n, wt j ≤ C / n) →
      ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
        Tendsto (fun n =>
            cond cut ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).cutPlugInEstimate γ m0)
              ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).plugInEstimate γ m0) R p)
          atTop (𝓝 (mstar R p))) := by
  have hWpos : ∀ n : ℕ, 0 < n → 0 < ∑ i ∈ Finset.range n, wt i := fun n hn =>
    Finset.sum_pos (fun i _ => hwt i) (Finset.nonempty_range_iff.mpr hn.ne')
  have hplug : ∀ ω n, cond cut ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).cutPlugInEstimate γ m0)
      ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).plugInEstimate γ m0) =
      (G.cutIf cut).countSystemShares γ m0
        (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count := fun ω n => by
    rw [Corpus.plugIn_eq_shareAtCounts]
    rfl
  constructor
  · intro hrat R p
    have h := tendstoInMeasure_countSystemShares hadm cut hmstar m0
      (N := fun n ω => (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count)
      ((eventually_gt_atTop 0).mono hWpos)
      (tendstoInMeasure_weightedCount_div_uses hadm cut hmstar hwt hdata hrat) R p
    simpa only [hplug] using h
  · rintro ⟨C, hC⟩
    filter_upwards [ae_tendsto_countSystemShares hadm cut hmstar m0
      (N := fun n ω => (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count)
      (ae_of_all P fun _ => (eventually_gt_atTop 0).mono hWpos)
      (ae_tendsto_weightedCount_div_uses hadm cut hmstar hwt hdata hC)] with ω hω R p
    simpa only [hplug] using hω R p

end Skeleton

end PricedGrammars

end PlugInConsistency

section WeightedHoeffding

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PricedGrammars

namespace WeightedSLLN

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Weighted Hoeffding bound, eventually summable.** For independent variables bounded by `B` with
common mean `m` and positive weights whose effective sample size grows faster than `ln n`, for every
`ε > 0`, almost surely the weighted deviation `|Σ_{i<n} ω_i (X_i - m)|` is eventually below
`ε Σ_{i<n} ω_i`. -/
theorem ae_eventually_abs_weightedDev_lt {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, AEMeasurable (X i) P) {B : ℝ} (hB : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B) {m : ℝ}
    (hmean : ∀ i, ∫ ω, X i ω ∂P = m) {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i)
    (hess : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i) ^ 2 /
      (∑ i ∈ Finset.range n, wt i ^ 2) / Real.log (n + 2)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |∑ i ∈ Finset.range n, wt i * (X i ω - m)| <
      ε * ∑ i ∈ Finset.range n, wt i := by
  set b : ℝ := |B| + 1 with hb
  have hb0 : 0 < b := by positivity
  set c : ℝ≥0 := (‖b - -b‖₊ / 2) ^ 2 with hc
  have hc0 : (0 : ℝ) < c := by
    have : (‖b - -b‖₊ : ℝ) = 2 * b := by
      rw [coe_nnnorm, Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hc, NNReal.coe_pow, NNReal.coe_div, this]
    positivity
  have hIcc : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-b) b := fun i => by
    filter_upwards [hB i] with ω hω
    rw [Set.mem_Icc, ← abs_le]
    exact hω.trans ((le_abs_self B).trans (by linarith))
  set Y : ℕ → Ω → ℝ := fun i ω => wt i * (X i ω - m) with hY
  have hsub : ∀ i, HasSubgaussianMGF (Y i) (⟨wt i ^ 2, sq_nonneg _⟩ * c) P := fun i => by
    have h := hasSubgaussianMGF_of_mem_Icc (hmeas i) (hIcc i)
    rw [hmean i] at h
    exact h.const_mul (wt i)
  have hYind : iIndepFun Y P :=
    hind.comp (fun i x => wt i * (x - m)) (fun i => by fun_prop)
  have hYind' : iIndepFun (fun i => -Y i) P :=
    hind.comp (fun i x => -(wt i * (x - m))) (fun i => by fun_prop)
  -- the tail bound at each `n`
  have htail : ∀ n : ℕ, P.real {ω | ε * ∑ i ∈ Finset.range n, wt i ≤
      |∑ i ∈ Finset.range n, Y i ω|} ≤
      2 * Real.exp (-(ε * ∑ i ∈ Finset.range n, wt i) ^ 2 /
        (2 * ((∑ i ∈ Finset.range n, wt i ^ 2) * c))) := by
    intro n
    have hS : 0 ≤ ε * ∑ i ∈ Finset.range n, wt i :=
      mul_nonneg hε.le (Finset.sum_nonneg fun i _ => (hwt i).le)
    have hcs : ((∑ i ∈ Finset.range n, (⟨wt i ^ 2, sq_nonneg _⟩ * c : ℝ≥0) : ℝ≥0) : ℝ) =
        (∑ i ∈ Finset.range n, wt i ^ 2) * c := by
      push_cast
      rw [Finset.sum_mul]
      rfl
    have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hYind
      (s := Finset.range n) (fun i _ => hsub i) hS
    have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hYind'
      (s := Finset.range n) (fun i _ => (hsub i).neg) hS
    rw [hcs] at h1 h2
    have hsplit : {ω | ε * ∑ i ∈ Finset.range n, wt i ≤ |∑ i ∈ Finset.range n, Y i ω|} ⊆
        {ω | ε * ∑ i ∈ Finset.range n, wt i ≤ ∑ i ∈ Finset.range n, Y i ω} ∪
        {ω | ε * ∑ i ∈ Finset.range n, wt i ≤ ∑ i ∈ Finset.range n, (-Y i) ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply, Finset.sum_neg_distrib] at hω ⊢
      rcases le_abs'.mp hω with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl h
    calc P.real _ ≤ P.real (_ ∪ _) := measureReal_mono hsplit
      _ ≤ P.real _ + P.real _ := measureReal_union_le _ _
      _ ≤ _ := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hess.eventually_ge_atTop (4 * c / ε ^ 2)).and (eventually_ge_atTop 1))
  have hbound : ∀ n, N ≤ n → P {ω | ε * ∑ i ∈ Finset.range n, wt i ≤
      |∑ i ∈ Finset.range n, Y i ω|} ≤ ENNReal.ofReal (2 / ((n : ℝ) + 2) ^ 2) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := hN n hn
    have hQ : 0 < ∑ i ∈ Finset.range n, wt i ^ 2 :=
      Finset.sum_pos (fun i _ => pow_pos (hwt i) 2) (Finset.nonempty_range_iff.mpr (by omega))
    have hlog : 0 < Real.log ((n : ℝ) + 2) :=
      Real.log_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((htail n).trans ?_)
    have hexp : Real.exp (-(2 * Real.log ((n : ℝ) + 2))) = 1 / ((n : ℝ) + 2) ^ 2 := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < n + 2),
        one_div, sq]
    rw [div_eq_mul_one_div 2, ← hexp]
    gcongr
    rw [le_div_iff₀ hlog, le_div_iff₀ hQ] at hn1
    have h4 : 4 * c * Real.log (n + 2) * (∑ i ∈ Finset.range n, wt i ^ 2) ≤
        ε ^ 2 * (∑ i ∈ Finset.range n, wt i) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hn1 (sq_nonneg ε)
      rw [show ε ^ 2 * (4 * c / ε ^ 2 * Real.log (n + 2) * ∑ i ∈ Finset.range n, wt i ^ 2) =
        4 * c * Real.log (n + 2) * ∑ i ∈ Finset.range n, wt i ^ 2 by field_simp] at this
      exact this
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity), mul_pow]
    nlinarith
  have hsum : ∑' k, P {ω | ε * ∑ i ∈ Finset.range (k + N), wt i ≤
      |∑ i ∈ Finset.range (k + N), Y i ω|} ≠ ⊤ := by
    have hg : Summable fun k : ℕ => 2 / (((k + N : ℕ) : ℝ) + 2) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
        (((summable_nat_add_iff 1).mpr
          (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 2)
      rw [div_eq_mul_one_div 2]
      gcongr
      push_cast
      linarith
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => hbound (k + N) (by omega))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hg]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨K + N, fun n hn => ?_⟩
  have := hK (n - N) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  simpa [Y] using this

/-- **The weighted strong law at an effective-sample-size rate.** For independent variables
bounded by `B` with common mean `m`, and positive deterministic weights whose effective sample
size `(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²` grows faster than `ln n`, the weighted averages converge to `m`
almost surely. -/
theorem ae_tendsto_weightedAverage_of_bounded {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, AEMeasurable (X i) P) {B : ℝ} (hB : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ B) {m : ℝ}
    (hmean : ∀ i, ∫ ω, X i ω ∂P = m) {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i)
    (hess : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i) ^ 2 /
      (∑ i ∈ Finset.range n, wt i ^ 2) / Real.log (n + 2)) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i * X i ω) /
      ∑ i ∈ Finset.range n, wt i) atTop (𝓝 m) := by
  have h := ae_all_iff.mpr fun k : ℕ => ae_eventually_abs_weightedDev_lt hind hmeas hB hmean
    hwt hess (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  filter_upwards [h] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hω k).and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have hS : 0 < ∑ i ∈ Finset.range n, wt i :=
    Finset.sum_pos (fun i _ => hwt i) (Finset.nonempty_range_iff.mpr (by omega))
  have heq : (∑ i ∈ Finset.range n, wt i * X i ω) / ∑ i ∈ Finset.range n, wt i - m =
      (∑ i ∈ Finset.range n, wt i * (X i ω - m)) / ∑ i ∈ Finset.range n, wt i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hS, div_lt_iff₀ hS]
  exact h1.trans_le (mul_le_mul_of_nonneg_right hk.le hS.le)

end WeightedSLLN

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The weighted strong law for a bounded derivation statistic.** For independent draws from a
derivation law, a statistic with finite expectation whose real reading is bounded, and positive
deterministic weights whose effective sample size grows faster than `ln n`, the weighted averages
of the statistic converge almost surely to its expectation. -/
theorem ae_tendsto_derivStat_of_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : V} (p : PMF (G.Derivation R))
    (W : ℕ → Ω → G.Derivation R) (hlaw : ∀ i, HasLaw (W i) p.toMeasure P)
    (hindep : iIndepFun W P) (χ : G.Derivation R → ℝ≥0∞) (hχ : PMF.expect p χ ≠ ⊤) {B : ℝ}
    (hB : ∀ w, (χ w).toReal ≤ B) {wt : ℕ → ℝ} (hw : ∀ i, 0 < wt i)
    (hess : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i) ^ 2 /
      (∑ i ∈ Finset.range n, wt i ^ 2) / Real.log (n + 2)) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i * (χ (W i ω)).toReal) /
      ∑ i ∈ Finset.range n, wt i) atTop (𝓝 (PMF.expect p χ).toReal) := by
  set g : G.Derivation R → ℝ := fun w => (χ w).toReal with hg
  have hgm : Measurable g := Measurable.of_discrete
  have hgs : AEStronglyMeasurable g p.toMeasure :=
    hgm.stronglyMeasurable.aestronglyMeasurable
  refine WeightedSLLN.ae_tendsto_weightedAverage_of_bounded (X := fun i => g ∘ W i)
    (hindep.comp (fun _ => g) (fun _ => hgm))
    (fun i => hgm.comp_aemeasurable (hlaw i).aemeasurable)
    (B := B) (fun i => ae_of_all _ fun ω => ?_) (fun i => ?_) hw hess
  · change |(χ (W i ω)).toReal| ≤ B
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact hB _
  · rw [(hlaw i).integral_comp hgs]
    exact PMF.integral_toReal p χ hχ

/-- **A derivation statistic on an acyclic reach is bounded**: when the reach of `s` has no cyclic
component there are finitely many derivations from `s`, so the real reading of any statistic is
bounded. -/
theorem exists_toReal_le_of_isAcyclicBelow [DecidableEq V] {s : V}
    (hacyc : Condensation.IsAcyclicBelow G s) (χ : G.Derivation s → ℝ≥0∞) :
    ∃ B : ℝ, ∀ w, (χ w).toReal ≤ B := by
  have hfin := DerivationCount.finite_derivation_of_acyclicBelow
    ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G s).mp hacyc)
  have := Fintype.ofFinite (G.Derivation s)
  exact ⟨∑ w, (χ w).toReal, fun w => Finset.single_le_sum (f := fun w => (χ w).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ w)⟩

section Acyclic

variable [DecidableEq V] {s : V} {γ : G.ProdFun}

/-- **The strong law for weighted counts on an acyclic reach.** For independent draws from the law
at a share vector `m_true` of an admissible grammar, on either arm, when the reach of `s` has no
cyclic component and the effective sample size of the positive deterministic weights grows faster
than `ln n`, almost surely the counts of the weighted corpus of the first `n` draws divided by the
total weight converge to the expected uses at every production. -/
theorem ae_tendsto_weightedCount_div_uses_of_isAcyclicBelow (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar)
    (hacyc : Condensation.IsAcyclicBelow G s) {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i)
    (hess : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i) ^ 2 /
      (∑ i ∈ Finset.range n, wt i ^ 2) / Real.log (n + 2)) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count R p / ∑ i ∈ Finset.range n, wt i)
      atTop (𝓝 (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal) := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hmstar
  have hL := isSubcritical_lawOf_drawnChart hadm cut hmstar
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm cut hmstar hdata
  refine ae_all_iff.mpr fun R => ae_all_iff.mpr fun p => ?_
  obtain ⟨B, hB⟩ := exists_toReal_le_of_isAcyclicBelow hacyc
    (fun w => derivProductionCount G p w)
  filter_upwards [ae_tendsto_derivStat_of_bounded _ τ hlaw hind
    (fun w => derivProductionCount G p w) (expect_derivProductionCount_ne_top hQ hL s p)
    hB hwt hess] with ω hω
  rw [expect_derivProductionCount_drawnChart hadm cut hmstar hL p] at hω
  simpa only [Corpus.ofSeq_count] using hω

/-- **Strong consistency of the pooled estimate on an acyclic reach, on either arm.** For
independent draws from the law at a share vector `m_true` of an admissible grammar whose reach from
`s` has no cyclic component, and positive deterministic weights whose effective sample size
`(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²` grows faster than `ln n`, the pooled estimates of the weighted corpora
of the first `n` draws converge almost surely to `m_true` at every production, for every base
`m⁰`. -/
theorem pooled_ae_tendsto_of_isAcyclicBelow (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (hacyc : Condensation.IsAcyclicBelow G s)
    (wt : ℕ → ℝ) (hwt : ∀ i, 0 < wt i)
    (hess : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i) ^ 2 /
      (∑ i ∈ Finset.range n, wt i ^ 2) / Real.log (n + 2)) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n =>
          cond cut ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).cutPooledEstimate γ m0)
            ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).pooledEstimate γ m0) R p)
        atTop (𝓝 (mstar R p)) := by
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm cut hmstar
  have hL := isSubcritical_lawOf_drawnChart hadm cut hmstar
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm cut hmstar hdata
  set Q := G.drawnChart cut γ mstar with hQdef
  set μ := derivPMF (ResidualLedger.lawOf G Q) hL s with hμ
  set v : V → ℝ := fun R => (PMF.expect μ (fun w => derivVisits G w R)).toReal with hv_def
  have hv : ∀ R, 0 < v R := fun R => ENNReal.toReal_pos
    (expect_derivVisits_ne_zero hQ hpos hL (hadm.preconditioned R))
    (expect_derivVisits_ne_top hQ hL s R)
  have hγ0 : ∀ R (p : G.Production R), 0 ≤ γ R p := fun R p => (hadm.charge_pos R p).le
  have e1 : ∀ R (p : G.Production R),
      (PMF.expect μ (fun w => derivProductionCount G p w)).toReal = v R * Q R p := fun R p => by
    rw [expect_derivProductionCount_eq hQ hL s p, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hQ.1 R p)]
  have e2 : ∀ S, (PMF.expect μ (fun w => derivFringeTotal (G.accumulatedCharge γ) S w)).toReal =
      v S * G.expectedCharge γ Q S := fun S => by
    rw [expect_derivFringeTotal_accumulatedCharge hQ hL hγ0 s S, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (ChargedChartBijection.expectedCharge_nonneg
          hadm.charge_pos hQ.1 S)]
  have e3 : ∀ S, (PMF.expect μ
      (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w)).toReal =
      v S * (Condensation.cutGraph G).expectedCharge γ Q S := fun S => by
    rw [expect_derivFringeTotal_pieceAccumulatedCharge hQ hL hγ0 s S, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (ChargedChartBijection.expectedCharge_nonneg (G :=
          Condensation.cutGraph G)
        hadm.charge_pos hQ.1 S)]
  have f2 : ∀ S, PMF.expect μ (fun w => derivFringeTotal (G.accumulatedCharge γ) S w) ≠ ⊤ :=
    fun S => by
      rw [expect_derivFringeTotal_accumulatedCharge hQ hL hγ0 s S]
      exact ENNReal.mul_ne_top (expect_derivVisits_ne_top hQ hL s S)
        ENNReal.ofReal_ne_top
  have f3 : ∀ S, PMF.expect μ (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w) ≠ ⊤ :=
    fun S => by
      rw [expect_derivFringeTotal_pieceAccumulatedCharge hQ hL hγ0 s S]
      exact ENNReal.mul_ne_top (expect_derivVisits_ne_top hQ hL s S)
        ENNReal.ofReal_ne_top
  have hWpos : ∀ n : ℕ, 0 < n → 0 < ∑ i ∈ Finset.range n, wt i := fun n hn =>
    Finset.sum_pos (fun i _ => hwt i) (Finset.nonempty_range_iff.mpr hn.ne')
  have a1 : ∀ R (p : G.Production R), ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count R p / ∑ i ∈ Finset.range n, wt i)
      atTop (𝓝 (v R * Q R p)) := fun R p => by
    obtain ⟨B, hB⟩ := exists_toReal_le_of_isAcyclicBelow hacyc
      (fun w => derivProductionCount G p w)
    filter_upwards [ae_tendsto_derivStat_of_bounded μ τ hlaw hind
      (fun w => derivProductionCount G p w) (expect_derivProductionCount_ne_top hQ hL s p)
      hB hwt hess] with ω hω
    rw [e1] at hω
    simpa only [Corpus.ofSeq_count] using hω
  have a2 : ∀ S, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) wt hwt n).subtreeCharge γ S / ∑ i ∈ Finset.range n, wt i)
      atTop (𝓝 (v S * G.expectedCharge γ Q S)) := fun S => by
    obtain ⟨B, hB⟩ := exists_toReal_le_of_isAcyclicBelow hacyc
      (fun w => derivFringeTotal (G.accumulatedCharge γ) S w)
    filter_upwards [ae_tendsto_derivStat_of_bounded μ τ hlaw hind
      (fun w => derivFringeTotal (G.accumulatedCharge γ) S w) (f2 S) hB hwt hess] with ω hω
    rw [e2] at hω
    simpa only [Corpus.ofSeq_subtreeCharge] using hω
  have a3 : ∀ S, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) wt hwt n).pieceSubtreeCharge γ S /
        ∑ i ∈ Finset.range n, wt i)
      atTop (𝓝 (v S * (Condensation.cutGraph G).expectedCharge γ Q S)) := fun S => by
    obtain ⟨B, hB⟩ := exists_toReal_le_of_isAcyclicBelow hacyc
      (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w)
    filter_upwards [ae_tendsto_derivStat_of_bounded μ τ hlaw hind
      (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w) (f3 S) hB hwt hess]
      with ω hω
    rw [e3] at hω
    simpa only [Corpus.ofSeq_pieceSubtreeCharge] using hω
  have a1' : ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count R p / ∑ i ∈ Finset.range n, wt i)
      atTop (𝓝 (v R * Q R p)) := ae_all_iff.mpr fun R => ae_all_iff.mpr (a1 R)
  filter_upwards [a1', ae_all_iff.mpr a2, ae_all_iff.mpr a3] with ω h1 h2 h3
  exact pooled_tendsto_of_stats hadm cut hmstar m0
    ((eventually_gt_atTop 0).mono hWpos) hv h1 h2 h3

end Acyclic

end Skeleton

end PricedGrammars

end WeightedHoeffding

section WeightedChernoff

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PricedGrammars

namespace WeightedSLLN

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The weighted Chernoff tail.** For independent variables whose moment generating functions
satisfy `𝔼[e^{tY_i}] ≤ e^{K t²}` on `0 ≤ t ≤ t₀` (`K, t₀ > 0`), and positive weights on a nonempty
finite set, the probability that the weighted sum reaches `ε > 0` times the total weight is at most
`exp(-(c ε/2)·Σω/max ω)`, with `c = min(t₀, ε/(2K))`. -/
theorem measureReal_weightedSum_ge_le {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P)
    (hmeas : ∀ i, AEMeasurable (Y i) P) {t0 K : ℝ} (ht0 : 0 < t0) (hK : 0 < K)
    (hint : ∀ i t, 0 ≤ t → t ≤ t0 → Integrable (fun ω => Real.exp (t * Y i ω)) P)
    (hmgf : ∀ i t, 0 ≤ t → t ≤ t0 → mgf (Y i) P t ≤ Real.exp (K * t ^ 2))
    {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i) {s : Finset ℕ} (hs : s.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε * ∑ i ∈ s, wt i ≤ ∑ i ∈ s, wt i * Y i ω} ≤
      Real.exp (-(min t0 (ε / (2 * K)) * ε / 2) * ((∑ i ∈ s, wt i) / s.sup' hs wt)) := by
  set M := s.sup' hs wt with hM
  set S := ∑ i ∈ s, wt i with hS
  set c := min t0 (ε / (2 * K)) with hc
  have hM0 : 0 < M := by
    obtain ⟨j, hj⟩ := hs
    exact (hwt j).trans_le (Finset.le_sup' wt hj)
  have hc0 : 0 < c := lt_min ht0 (by positivity)
  have hcK : K * c ≤ ε / 2 := by
    have : c ≤ ε / (2 * K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set l := c / M with hl
  have hl0 : 0 ≤ l := by positivity
  have hwM : ∀ i ∈ s, wt i ≤ M := fun i hi => Finset.le_sup' wt hi
  have hlw : ∀ i ∈ s, 0 ≤ l * wt i ∧ l * wt i ≤ t0 := fun i hi => by
    refine ⟨mul_nonneg hl0 (hwt i).le, ?_⟩
    calc l * wt i ≤ l * M := mul_le_mul_of_nonneg_left (hwM i hi) hl0
      _ = c := by rw [hl]; field_simp
      _ ≤ t0 := min_le_left _ _
  set Z : ℕ → Ω → ℝ := fun i ω => wt i * Y i ω with hZ
  have hZind : iIndepFun Z P := hind.comp (fun i x => wt i * x) (fun i => by fun_prop)
  have hZmeas : ∀ i, AEMeasurable (Z i) P := fun i => (hmeas i).const_mul _
  have hZexp : ∀ i, (fun ω => Real.exp (l * Z i ω)) = fun ω => Real.exp ((l * wt i) * Y i ω) :=
    fun i => funext fun ω => by rw [hZ, mul_assoc]
  have hintZ : ∀ i ∈ s, Integrable (fun ω => Real.exp (l * Z i ω)) P := fun i hi => by
    rw [hZexp]; exact hint i _ (hlw i hi).1 (hlw i hi).2
  have hmgfZ : ∀ i ∈ s, mgf (Z i) P l ≤ Real.exp (K * l ^ 2 * wt i ^ 2) := fun i hi => by
    have : mgf (Z i) P l = mgf (Y i) P (l * wt i) := by
      simp only [mgf, hZexp]
    rw [this]
    refine (hmgf i _ (hlw i hi).1 (hlw i hi).2).trans (le_of_eq ?_)
    ring_nf
  have hYint : Integrable (fun ω => Real.exp (l * (∑ i ∈ s, Z i) ω)) P :=
    hZind.integrable_exp_mul_sum₀ hZmeas hintZ
  have hch := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i ∈ s, Z i) (ε * S) hl0 hYint
  rw [hZind.mgf_sum₀ hZmeas] at hch
  have hprod : ∏ i ∈ s, mgf (Z i) P l ≤ ∏ i ∈ s, Real.exp (K * l ^ 2 * wt i ^ 2) :=
    Finset.prod_le_prod (fun i _ => mgf_nonneg) hmgfZ
  rw [← Real.exp_sum] at hprod
  have hset : {ω | ε * S ≤ ∑ i ∈ s, wt i * Y i ω} = {ω | ε * S ≤ (∑ i ∈ s, Z i) ω} := by
    ext ω; simp [hZ, Finset.sum_apply]
  rw [hset]
  refine hch.trans ((mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : ∑ i ∈ s, wt i ^ 2 ≤ M * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hwM i hi) (hwt i).le
  have hsum : ∑ i ∈ s, K * l ^ 2 * wt i ^ 2 = K * l ^ 2 * ∑ i ∈ s, wt i ^ 2 := by
    rw [Finset.mul_sum]
  rw [hsum]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (hwt i).le
  have h1 : K * l ^ 2 * ∑ i ∈ s, wt i ^ 2 ≤ K * l ^ 2 * (M * S) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have h2 : K * l ^ 2 * (M * S) = (K * c) * c * (S / M) := by
    rw [hl]; field_simp
  have h3 : -l * (ε * S) = -(c * ε) * (S / M) := by
    rw [hl]; field_simp
  have hSM : 0 ≤ S / M := div_nonneg hS0 hM0.le
  have h4 : (K * c) * c * (S / M) ≤ (ε / 2) * c * (S / M) := by
    gcongr
  nlinarith

/-- **The weighted deviation is eventually small, almost surely, at a maximal weight share
`o(1/ln n)`.** For independent variables whose centred moment generating functions satisfy
`𝔼[e^{t(X_i - m)}] ≤ e^{K t²}` for `|t| ≤ t₀` (`K, t₀ > 0`), and positive deterministic weights with
`(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2) → 0`, for every `ε > 0`, almost surely
`|Σ_{i≤n} ω_i (X_i - m)| < ε Σ_{i≤n} ω_i` for all large `n`. -/
theorem ae_eventually_abs_weightedDev_lt_of_mgf {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, AEMeasurable (X i) P) {m t0 K : ℝ} (ht0 : 0 < t0) (hK : 0 < K)
    (hint : ∀ i t, |t| ≤ t0 → Integrable (fun ω => Real.exp (t * (X i ω - m))) P)
    (hmgf : ∀ i t, |t| ≤ t0 → mgf (fun ω => X i ω - m) P t ≤ Real.exp (K * t ^ 2))
    {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i)
    (hmax : Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |∑ i ∈ Finset.range (n + 1), wt i * (X i ω - m)| <
      ε * ∑ i ∈ Finset.range (n + 1), wt i := by
  set Y : ℕ → Ω → ℝ := fun i ω => X i ω - m with hY
  set Y' : ℕ → Ω → ℝ := fun i ω => -(X i ω - m) with hY'
  have hYind : iIndepFun Y P := hind.comp (fun _ x => x - m) (fun _ => by fun_prop)
  have hY'ind : iIndepFun Y' P := hind.comp (fun _ x => -(x - m)) (fun _ => by fun_prop)
  have hYmeas : ∀ i, AEMeasurable (Y i) P := fun i => (hmeas i).sub_const m
  have hY'meas : ∀ i, AEMeasurable (Y' i) P := fun i => ((hmeas i).sub_const m).neg
  have hnegexp : ∀ i (t : ℝ), (fun ω => Real.exp (t * Y' i ω)) =
      fun ω => Real.exp ((-t) * (X i ω - m)) := fun i t => funext fun ω => by
    rw [hY']; ring_nf
  have hintY : ∀ i t, 0 ≤ t → t ≤ t0 → Integrable (fun ω => Real.exp (t * Y i ω)) P :=
    fun i t h0 h1 => hint i t (by rwa [abs_of_nonneg h0])
  have hintY' : ∀ i t, 0 ≤ t → t ≤ t0 → Integrable (fun ω => Real.exp (t * Y' i ω)) P :=
    fun i t h0 h1 => by rw [hnegexp]; exact hint i (-t) (by rwa [abs_neg, abs_of_nonneg h0])
  have hmgfY : ∀ i t, 0 ≤ t → t ≤ t0 → mgf (Y i) P t ≤ Real.exp (K * t ^ 2) :=
    fun i t h0 h1 => hmgf i t (by rwa [abs_of_nonneg h0])
  have hmgfY' : ∀ i t, 0 ≤ t → t ≤ t0 → mgf (Y' i) P t ≤ Real.exp (K * t ^ 2) :=
    fun i t h0 h1 => by
      have : mgf (Y' i) P t = mgf (fun ω => X i ω - m) P (-t) := by
        simp only [mgf, hnegexp]
      rw [this, ← neg_sq]
      exact hmgf i (-t) (by rwa [abs_neg, abs_of_nonneg h0])
  set a : ℝ := min t0 (ε / (2 * K)) * ε / 2 with ha
  have ha0 : 0 < a := by
    have : 0 < min t0 (ε / (2 * K)) := lt_min ht0 (by positivity)
    positivity
  set S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1), wt i with hS
  set M : ℕ → ℝ := fun n => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt
    with hM
  have hS0 : ∀ n, 0 < S n := fun n =>
    Finset.sum_pos (fun i _ => hwt i) Finset.nonempty_range_add_one
  have hM0 : ∀ n, 0 < M n := fun n =>
    (hwt 0).trans_le (Finset.le_sup' wt (Finset.mem_range.mpr (Nat.succ_pos n)))
  -- the two-sided tail at each `n`
  have htail : ∀ n : ℕ, P.real {ω | ε * S n ≤
      |∑ i ∈ Finset.range (n + 1), wt i * (X i ω - m)|} ≤
      2 * Real.exp (-a * (S n / M n)) := by
    intro n
    have h1 := measureReal_weightedSum_ge_le hYind hYmeas ht0 hK hintY hmgfY hwt
      Finset.nonempty_range_add_one hε (s := Finset.range (n + 1))
    have h2 := measureReal_weightedSum_ge_le hY'ind hY'meas ht0 hK hintY' hmgfY' hwt
      Finset.nonempty_range_add_one hε (s := Finset.range (n + 1))
    have hsplit : {ω | ε * S n ≤ |∑ i ∈ Finset.range (n + 1), wt i * (X i ω - m)|} ⊆
        {ω | ε * S n ≤ ∑ i ∈ Finset.range (n + 1), wt i * Y i ω} ∪
        {ω | ε * S n ≤ ∑ i ∈ Finset.range (n + 1), wt i * Y' i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, hY, hY', mul_neg,
        Finset.sum_neg_distrib] at hω ⊢
      rcases le_abs'.mp hω with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl h
    have ea : -(min t0 (ε / (2 * K)) * ε / 2) * (S n / M n) = -a * (S n / M n) := by
      rw [ha]
    rw [ea] at h1 h2
    calc P.real _ ≤ P.real (_ ∪ _) := measureReal_mono hsplit
      _ ≤ P.real _ + P.real _ := measureReal_union_le _ _
      _ ≤ _ := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmax.eventually (gt_mem_nhds (half_pos ha0)))
  have hbound : ∀ n, N ≤ n → P {ω | ε * S n ≤
      |∑ i ∈ Finset.range (n + 1), wt i * (X i ω - m)|} ≤
      ENNReal.ofReal (2 / ((n : ℝ) + 2) ^ 2) := by
    intro n hn
    have hr := hN n hn
    have hlog : 0 < Real.log ((n : ℝ) + 2) :=
      Real.log_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((htail n).trans ?_)
    have hexp : Real.exp (-(2 * Real.log ((n : ℝ) + 2))) = 1 / ((n : ℝ) + 2) ^ 2 := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < n + 2),
        one_div, sq]
    rw [div_eq_mul_one_div 2, ← hexp]
    gcongr
    -- `M/S · ln(n+2) < a/2` gives `2 ln(n+2) ≤ a · S/M`
    have hq : 0 < S n / M n := div_pos (hS0 n) (hM0 n)
    have hr' : M n / S n * Real.log (n + 2) < a / 2 := hr
    have hinv : M n / S n = (S n / M n)⁻¹ := (inv_div _ _).symm
    rw [hinv, inv_mul_eq_div, div_lt_iff₀ hq] at hr'
    linarith
  have hsum : ∑' k, P {ω | ε * S (k + N) ≤
      |∑ i ∈ Finset.range (k + N + 1), wt i * (X i ω - m)|} ≠ ⊤ := by
    have hg : Summable fun k : ℕ => 2 / (((k + N : ℕ) : ℝ) + 2) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
        (((summable_nat_add_iff 1).mpr
          (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left 2)
      rw [div_eq_mul_one_div 2]
      gcongr
      push_cast
      linarith
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => hbound (k + N) (by omega))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hg]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨L, hL⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨L + N, fun n hn => ?_⟩
  have := hL (n - N) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  simpa [S] using this

/-- **The weighted strong law at a maximal weight share `o(1/ln n)`.** For independent variables
whose centred moment generating functions satisfy `𝔼[e^{t(X_i - m)}] ≤ e^{K t²}` for `|t| ≤ t₀`
(`K, t₀ > 0`), and positive deterministic weights with `(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2) → 0`,
the weighted averages `Σ_{i<n} ω_i X_i/Σ_{i<n} ω_i` converge to `m` almost surely. -/
theorem ae_tendsto_weightedAverage_of_mgf {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, AEMeasurable (X i) P) {m t0 K : ℝ} (ht0 : 0 < t0) (hK : 0 < K)
    (hint : ∀ i t, |t| ≤ t0 → Integrable (fun ω => Real.exp (t * (X i ω - m))) P)
    (hmgf : ∀ i t, |t| ≤ t0 → mgf (fun ω => X i ω - m) P t ≤ Real.exp (K * t ^ 2))
    {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i)
    (hmax : Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i * X i ω) /
      ∑ i ∈ Finset.range n, wt i) atTop (𝓝 m) := by
  have h := ae_all_iff.mpr fun k : ℕ => ae_eventually_abs_weightedDev_lt_of_mgf hind hmeas
    ht0 hK hint hmgf hwt hmax (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  filter_upwards [h] with ω hω
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have hS : 0 < ∑ i ∈ Finset.range (n + 1), wt i :=
    Finset.sum_pos (fun i _ => hwt i) Finset.nonempty_range_add_one
  have heq : (∑ i ∈ Finset.range (n + 1), wt i * X i ω) / ∑ i ∈ Finset.range (n + 1), wt i - m =
      (∑ i ∈ Finset.range (n + 1), wt i * (X i ω - m)) / ∑ i ∈ Finset.range (n + 1), wt i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hS, div_lt_iff₀ hS]
  exact h1.trans_le (mul_le_mul_of_nonneg_right hk.le hS.le)

end WeightedSLLN

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The weighted strong law for a derivation statistic with an exponential moment.** For
independent draws from a derivation law, a statistic with finite expectation whose real reading has
a finite exponential moment `𝔼[e^{θ χ}]` at some `θ > 0`, and positive deterministic weights with
`(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2) → 0`, the weighted averages of the statistic converge
almost surely to its expectation. -/
theorem ae_tendsto_derivStat_of_integrable_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : V} (p : PMF (G.Derivation R))
    (W : ℕ → Ω → G.Derivation R) (hlaw : ∀ i, HasLaw (W i) p.toMeasure P)
    (hindep : iIndepFun W P) (χ : G.Derivation R → ℝ≥0∞) (hχ : PMF.expect p χ ≠ ⊤)
    {θ : ℝ} (hθ : 0 < θ)
    (hexp : Integrable (fun w => Real.exp (θ * (χ w).toReal)) p.toMeasure)
    {wt : ℕ → ℝ} (hw : ∀ i, 0 < wt i)
    (hmax : Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i * (χ (W i ω)).toReal) /
      ∑ i ∈ Finset.range n, wt i) atTop (𝓝 (PMF.expect p χ).toReal) := by
  set g : G.Derivation R → ℝ := fun w => (χ w).toReal with hg
  have hgm : Measurable g := Measurable.of_discrete
  set m := (PMF.expect p χ).toReal with hm
  set C := mgf g p.toMeasure θ with hC
  have hC0 : 0 < C := mgf_pos hexp
  set X : ℕ → Ω → ℝ := fun i => g ∘ W i with hX
  have hXmeas : ∀ i, AEMeasurable (X i) P := fun i => hgm.comp_aemeasurable (hlaw i).aemeasurable
  have hXint : ∀ i, Integrable (fun ω => Real.exp (θ * X i ω)) P := fun i => by
    have h : Integrable (fun w => Real.exp (θ * g w)) (Measure.map (W i) P) := by
      rw [(hlaw i).map_eq]; exact hexp
    exact h.comp_aemeasurable (hlaw i).aemeasurable
  have hmean : ∀ i, ∫ ω, X i ω ∂P = m := fun i => by
    change ∫ ω, (g ∘ W i) ω ∂P = m
    rw [(hlaw i).integral_comp hgm.aestronglyMeasurable]
    exact PMF.integral_toReal p χ hχ
  have hmgfθ : ∀ i, mgf (X i) P θ = C := fun i => by
    change ∫ ω, ((fun w => Real.exp (θ * g w)) ∘ W i) ω ∂P = C
    rw [(hlaw i).integral_comp (by fun_prop)]
    rfl
  set K := 8 / θ ^ 2 * Real.exp (θ * m) * C with hK
  have hK0 : 0 < K := by positivity
  have hloc : ∀ i t, |t| ≤ θ / 2 →
      Integrable (fun ω => Real.exp (t * (X i ω - m))) P ∧
        mgf (fun ω => X i ω - m) P t ≤ Real.exp (K * t ^ 2) := fun i t ht => by
    have h := mgf_sub_integral_le_exp_sq (hXmeas i)
      (ae_of_all _ fun ω => ENNReal.toReal_nonneg) hθ (hXint i) ht
    rw [hmean i, hmgfθ i] at h
    exact h
  exact WeightedSLLN.ae_tendsto_weightedAverage_of_mgf (hindep.comp (fun _ => g) (fun _ => hgm))
    hXmeas (half_pos hθ) hK0 (fun i t ht => (hloc i t ht).1) (fun i t ht => (hloc i t ht).2)
    hw hmax

section Counts

variable [DecidableEq V] {s : V} {γ : G.ProdFun}

/-- **The strong law for weighted counts at a maximal weight share `o(1/ln n)`.** For independent
draws from the law at a share vector `m_true` of an admissible grammar, on either arm, with positive
deterministic weights satisfying `(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2) → 0`, almost surely the
counts of the weighted corpus of the first `n` draws divided by the total weight converge to the
expected uses at every production. -/
theorem ae_tendsto_weightedCount_div_uses_of_maxShare (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) {wt : ℕ → ℝ}
    (hwt : ∀ i, 0 < wt i)
    (hmax : Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2)) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count R p / ∑ i ∈ Finset.range n, wt i)
      atTop (𝓝 (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal) := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hmstar
  have hL := isSubcritical_lawOf_drawnChart hadm cut hmstar
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm cut hmstar hdata
  obtain ⟨θ, hθ, hfin⟩ := G.exists_pos_mgf_rowsLaw_ne_top (G.drawnChart cut γ mstar) hQ hsub
  have hfin' : DerivationLaw.mgf (ResidualLedger.lawOf G (G.drawnChart cut γ mstar))
      (ENNReal.ofReal (Real.exp θ)) s ≠ ⊤ := by
    rw [← SizeMoment.rowsLaw_eq_lawOf _ hQ]; exact hfin s
  have hnode := ProgenyAnalytic.integrable_exp_progeny _ hL hfin'
  refine ae_all_iff.mpr fun R => ae_all_iff.mpr fun p => ?_
  have hexp : Integrable (fun w => Real.exp (θ * (derivProductionCount G p w).toReal))
      (derivPMF (ResidualLedger.lawOf G (G.drawnChart cut γ mstar)) hL s).toMeasure := by
    refine hnode.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ.le)
    have h := (JointEstimator.derivProductionCount_le_derivVisits p w).trans
      (ProgenyMoments.derivVisits_le_nodeCount w)
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
    simpa [ProgenyAnalytic.progeny] using this
  filter_upwards [ae_tendsto_derivStat_of_integrable_exp _ τ hlaw hind
    (fun w => derivProductionCount G p w) (expect_derivProductionCount_ne_top hQ hL s p)
    hθ hexp hwt hmax] with ω hω
  rw [expect_derivProductionCount_drawnChart hadm cut hmstar hL p] at hω
  simpa only [Corpus.ofSeq_count] using hω

end Counts

/-- **Strong consistency of the plug-in estimate on weighted corpora at a maximal weight share
`o(1/ln n)` or on an acyclic reach, on either arm.** For independent draws from the law at a
share vector `m_true` of an admissible grammar, and positive deterministic weights, the plug-in
estimates of the weighted corpora of the first `n` draws converge almost surely to `m_true` at every
production, for every base `m⁰`, as soon as either
`(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2) → 0`, or the reach of `s` has no cyclic component and the
effective sample size `(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²` grows faster than `ln(n + 2)`. -/
theorem plugIn_weighted_consistency_log [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (wt : ℕ → ℝ) (hwt : ∀ i, 0 < wt i)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    (Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
          (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2)) atTop (𝓝 0) ∨
      (Condensation.IsAcyclicBelow G s ∧
        Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i) ^ 2 /
          (∑ i ∈ Finset.range n, wt i ^ 2) / Real.log (n + 2)) atTop atTop)) →
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n =>
          cond cut ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).cutPlugInEstimate γ m0)
            ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).plugInEstimate γ m0) R p)
        atTop (𝓝 (mstar R p)) := by
  intro h
  have hWpos : ∀ n : ℕ, 0 < n → 0 < ∑ i ∈ Finset.range n, wt i := fun n hn =>
    Finset.sum_pos (fun i _ => hwt i) (Finset.nonempty_range_iff.mpr hn.ne')
  have hplug : ∀ ω n, cond cut ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).cutPlugInEstimate γ m0)
      ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).plugInEstimate γ m0) =
      (G.cutIf cut).countSystemShares γ m0
        (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count := fun ω n => by
    rw [Corpus.plugIn_eq_shareAtCounts]
    rfl
  have hcnt : ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count R p / ∑ i ∈ Finset.range n, wt i)
      atTop (𝓝 (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal) := by
    rcases h with hmax | ⟨hacyc, hess⟩
    · exact ae_tendsto_weightedCount_div_uses_of_maxShare hadm cut hmstar hwt hmax hdata
    · exact ae_tendsto_weightedCount_div_uses_of_isAcyclicBelow hadm cut hmstar hacyc hwt hess
        hdata
  filter_upwards [ae_tendsto_countSystemShares hadm cut hmstar m0
    (N := fun n ω => (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count)
    (ae_of_all P fun _ => (eventually_gt_atTop 0).mono hWpos) hcnt] with ω hω R p
  simpa only [hplug] using hω R p

end Skeleton

end PricedGrammars

end WeightedChernoff
