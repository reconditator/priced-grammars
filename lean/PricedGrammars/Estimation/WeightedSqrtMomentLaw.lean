/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Moments.Variance
public import PricedGrammars.Estimation.CountShareDifferentiability
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.Classical.Probability.SqrtExponentialMoment
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.DerivationLaw.Moments.ProgenyMoments
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.CorpusStrongLaw
import PricedGrammars.Estimation.WeightedPlugInConsistency
import PricedGrammars.Estimation.WeightedPooledConsistency
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# A weighted strong law for statistics with a stretched-exponential moment

For independent nonnegative variables with a common mean `m` and a common bound
`𝔼[e^{θ√X_i}] ≤ M` (`θ > 0`), and positive deterministic weights `ω_i`, the weighted averages
`Σ_{i<n} ω_i X_i / Σ_{i<n} ω_i` converge almost surely to `m` as soon as the largest weight share
is `o(1/(ln n)²)`: `(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2)² → 0`. At step `n` the variables are
truncated at `T = (3 ln(n + 2)/θ)²`; the chance that one of the first `n + 1` passes the level is
at most `M/(n + 2)²`, the truncation moves every mean by `O(e^{-(θ/2)√T})`, and the truncated
centred variables have moment generating functions at most `e^{Kt²}` for `|t| ≤ θ/(2√T)`, with
`K` independent of `T`. A Chernoff bound at that multiplier and the first Borel–Cantelli lemma
conclude.

The pooled subtree charge and the pooled piece charge of a derivation are at most a constant times
the square of its size (`Skeleton.derivFringeTotal_le_sq_size`), and the size has an exponential
moment under the drawn rows of an admissible grammar; so these statistics have such a moment, and
the pooled estimate of a weighted corpus converges almost surely to the share vector that drew it on
every admissible grammar, cyclic reaches included, at a maximal weight share `o(1/(ln n)²)`.

## Main results

* `WeightedSLLN.measureReal_abs_weightedDev_ge_le_of_sqrtMoment` — the deviation tail at one
  truncation level.
* `WeightedSLLN.ae_eventually_abs_weightedDev_lt_of_sqrtMoment`,
  `WeightedSLLN.ae_tendsto_weightedAverage_of_sqrtMoment` — the weighted strong law at a maximal
  weight share `o(1/(ln n)²)` for independent nonnegative variables with a common mean and a
  common bound on `𝔼[e^{θ√X_i}]`.
* `WeightedSLLN.tendsto_maxShare_mul_log_sq_of_ess` — an effective sample size
  `(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²` growing faster than `ln(n + 2)⁴` gives the maximal weight share
  `o(1/(ln n)²)`.
* `WeightedSLLN.tendsto_maxShare_mul_log_of_log_sq`, `WeightedSLLN.exists_maxShare_log_not_log_sq`
  — a maximal weight share `o(1/(ln n)²)` is `o(1/ln n)`, and not conversely.
* `Skeleton.ae_tendsto_derivStat_of_integrable_exp_sqrt` — the law for a derivation statistic
  with finite expectation and `𝔼[e^{θ√χ}] < ∞`, under independent draws from a derivation law.
* `Skeleton.exists_integrable_exp_sqrt_of_le_sq_size` — under the derivation law of proper
  subcritical rows, a statistic at most `c·size²` has `𝔼[e^{θ√χ}] < ∞` for some `θ > 0`.
* `Skeleton.exists_integrable_exp_perTreeStats` — at an admissible grammar and a share vector, on
  either arm, the production counts of a derivation have an exponential moment and its pooled
  subtree charges `X` a finite `𝔼[e^{θ√X}]`.
* `Skeleton.pooled_ae_tendsto_of_maxShare_log_sq` — at an admissible grammar and a share
  vector `m_true`, on either arm and for every base `m⁰`, the pooled estimate of the weighted corpus
  of the first `n` draws converges almost surely to `m_true` at every production when the maximal
  weight share is `o(1/(ln n)²)` or the effective sample size grows faster than `ln(n + 2)⁴`.

## Modeling decisions

* **Weights are data, not rows.** The weights are a deterministic positive sequence fixed before
  any draw; they multiply the statistics of the corpus (`Corpus.ofSeq`). The law at `(γ, m_true)`
  enters only as the source of the draws and of the expected statistics; no row is formed and no
  probability is edited.
* **The rate.** "`max_{i≤n} ω_i/Σ_{i≤n} ω_i = o(1/(ln n)²)`" is read over the first `n + 1`
  weights, `(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2)² → 0`, as the `o(1/ln n)` law of
  `WeightedPlugInConsistency` reads its rate; the conclusions are stated over the first `n` draws.
  The effective-sample-size case is `(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²/ln(n + 2)⁴ → ∞`.
* **The moment.** The abstract law asks for nonnegative variables, a common mean, integrable
  `e^{θ√X_i}` and a common bound on its integral; the variables need not be identically
  distributed. The derivation form supplies these from identically distributed draws.
* **The truncation level** grows with `n`, so the truncated variables are a triangular array; the
  moment generating function bound is uniform in the level, which is what the rate
  `o(1/(ln n)²)` needs.
* **The base `m⁰`** of the pooled estimate is any production function; that it is a share vector
  is not used.

## Scope

* The weights are deterministic; weights computed from the data, or reassigned as `n` grows, are not
  covered. Both rate conditions are sufficient; neither is shown necessary, though on a cyclic
  grammar an effective sample size growing faster than `ln n` and at most of order `(ln n)²` is not
  enough (`PooledWitness.spikeBlock_not_consistent`).
* Only nonnegative statistics are treated, and only those with a stretched-exponential moment
  `𝔼[e^{θ√X}] < ∞`; heavier tails are not covered.
* No rate of convergence and no uniformity over `m_true`, the base or the weights is claimed; the
  null set depends on all of them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PricedGrammars

namespace WeightedSLLN

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The weighted deviation tail under a stretched-exponential moment, at one truncation level.**
For independent nonnegative variables with a common mean `m` and `𝔼[e^{θ√X_i}] ≤ M` (`θ > 0`),
positive weights on a nonempty finite set and a level `r ≥ 1` large enough for the truncation at
`r²` to move every mean by at most `ε/2` and for `θ/(2r)` to be at most the Chernoff cut-off, the
probability that the weighted deviation reaches `ε > 0` times the total weight is at most
`|s|·M·e^{-θr} + 2·exp(-(θ/(2r))(ε/4)·Σω/max ω)`. -/
theorem measureReal_abs_weightedDev_ge_le_of_sqrtMoment {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, AEMeasurable (X i) P) (hnn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) {m θ M : ℝ}
    (hθ : 0 < θ) (hmean : ∀ i, ∫ ω, X i ω ∂P = m)
    (hint : ∀ i, Integrable (fun ω => Real.exp (θ * √(X i ω))) P)
    (hM : ∀ i, ∫ ω, Real.exp (θ * √(X i ω)) ∂P ≤ M) {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i)
    {s : Finset ℕ} (hs : s.Nonempty) {ε r : ℝ} (hε : 0 < ε) (hr1 : 1 ≤ r)
    (hrK : 2 * (Real.exp (θ * m / 2) * (384 / θ ^ 4 + m ^ 2) * M) * θ / ε ≤ r)
    (hb : 8 / θ ^ 2 * M * Real.exp (-(θ / 2 * r)) ≤ ε / 2) :
    P.real {ω | ε * ∑ i ∈ s, wt i ≤ |∑ i ∈ s, wt i * (X i ω - m)|} ≤
      s.card * M * Real.exp (-(θ * r)) +
        2 * Real.exp (-(θ / (2 * r) * (ε / 2) / 2) * ((∑ i ∈ s, wt i) / s.sup' hs wt)) := by
  have hXint : ∀ i, Integrable (X i) P := fun i => by
    refine Integrable.mono' ((hint i).const_mul (2 / θ ^ 2)) (hmeas i).aestronglyMeasurable ?_
    filter_upwards [hnn i] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg h]
    exact Real.le_two_div_sq_mul_exp_sqrt h hθ
  have hm0 : 0 ≤ m := hmean 0 ▸ integral_nonneg_of_ae (hnn 0)
  have hM0 : 0 < M := (integral_exp_pos (hint 0)).trans_le (hM 0)
  set K := Real.exp (θ * m / 2) * (384 / θ ^ 4 + m ^ 2) * M with hK
  have hK0 : 0 < K := by positivity
  have hr0 : 0 < r := by linarith
  set T := r ^ 2 with hT
  have hT1 : 1 ≤ T := by nlinarith
  have hT0 : 0 ≤ T := by positivity
  have hsT : √T = r := Real.sqrt_sq hr0.le
  -- truncated and centred variables
  set c : ℕ → ℝ := fun i => ∫ ω, min (X i ω) T ∂P with hc
  set Z : ℕ → Ω → ℝ := fun i ω => min (X i ω) T - c i with hZ
  set Z' : ℕ → Ω → ℝ := fun i ω => -Z i ω with hZ'
  have hYmeas : ∀ i, AEMeasurable (fun ω => min (X i ω) T) P := fun i =>
    (hmeas i).min aemeasurable_const
  have hY0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ min (X i ω) T := fun i => by
    filter_upwards [hnn i] with ω h using le_min h hT0
  have hYT : ∀ i, ∀ᵐ ω ∂P, min (X i ω) T ≤ T := fun i => ae_of_all _ fun ω => min_le_right _ _
  have hYint : ∀ i, Integrable (fun ω => min (X i ω) T) P := fun i => by
    refine Integrable.of_bound (hYmeas i).aestronglyMeasurable T ?_
    filter_upwards [hY0 i] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg h]; exact min_le_right _ _
  have hcm : ∀ i, c i ≤ m := fun i => by
    rw [← hmean i]
    exact integral_mono (hYint i) (hXint i) fun ω => min_le_left _ _
  have hexpY : ∀ i, ∫ ω, Real.exp (θ * √(min (X i ω) T)) ∂P ≤ M := fun i => by
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun ω => (Real.exp_pos _).le)
      (hint i) (ae_of_all _ fun ω => ?_)) (hM i)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (min_le_left _ _)) hθ.le)
  have hloc : ∀ i t, |t| ≤ θ / (2 * r) →
      Integrable (fun ω => Real.exp (t * Z i ω)) P ∧ mgf (Z i) P t ≤ Real.exp (K * t ^ 2) :=
    fun i t ht => by
      rw [← hsT] at ht
      exact mgf_sub_integral_le_exp_sq_of_sqrt (hYmeas i) hT1 hθ (hY0 i) (hYT i) (hcm i)
        (hexpY i) ht
  -- the bias of the truncation
  have hbias : ∀ i, |c i - m| ≤ ε / 2 := fun i => by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hcm i))]
    have hd : m - c i = ∫ ω, (X i ω - min (X i ω) T) ∂P := by
      rw [integral_sub (hXint i) (hYint i), hmean i]
    rw [hd]
    refine le_trans (integral_mono_ae ((hXint i).sub (hYint i))
      (((hint i).const_mul (8 / θ ^ 2)).mul_const (Real.exp (-(θ / 2 * √T)))) ?_) ?_
    · filter_upwards [hnn i] with ω h
      exact Real.sub_min_le_exp_sqrt h hT0 hθ
    · rw [integral_mul_const, integral_const_mul, hsT]
      refine le_trans ?_ hb
      have := hM i
      gcongr
  -- the inclusion of the deviation event
  have hsub : {ω | ε * ∑ i ∈ s, wt i ≤ |∑ i ∈ s, wt i * (X i ω - m)|} ⊆
      (⋃ i ∈ s, {ω | T < X i ω}) ∪
        ({ω | ε / 2 * ∑ i ∈ s, wt i ≤ ∑ i ∈ s, wt i * Z i ω} ∪
          {ω | ε / 2 * ∑ i ∈ s, wt i ≤ ∑ i ∈ s, wt i * Z' i ω}) := by
    intro ω hω
    by_cases hall : ∀ i ∈ s, X i ω ≤ T
    · right
      have hsplit : ∑ i ∈ s, wt i * (X i ω - m) =
          ∑ i ∈ s, wt i * Z i ω + ∑ i ∈ s, wt i * (c i - m) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hZ]; simp only [min_eq_left (hall i hi)]; ring
      have hB : |∑ i ∈ s, wt i * (c i - m)| ≤ ε / 2 * ∑ i ∈ s, wt i := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_pos (hwt i), mul_comm (ε / 2)]
        exact mul_le_mul_of_nonneg_left (hbias i) (hwt i).le
      simp only [Set.mem_ofPred_eq] at hω
      rw [hsplit] at hω
      have habs := abs_add_le (∑ i ∈ s, wt i * Z i ω) (∑ i ∈ s, wt i * (c i - m))
      rcases le_abs'.mp (show ε / 2 * ∑ i ∈ s, wt i ≤ |∑ i ∈ s, wt i * Z i ω| by linarith)
        with h | h
      · right
        simp only [Set.mem_ofPred_eq, hZ', mul_neg, Finset.sum_neg_distrib]
        linarith
      · left; exact h
    · left
      simp only [not_forall, not_le] at hall
      obtain ⟨i, hi, hX⟩ := hall
      exact Set.mem_biUnion hi hX
  -- the probability that some variable passes the level
  have hU : P.real (⋃ i ∈ s, {ω | T < X i ω}) ≤ s.card * M * Real.exp (-(θ * r)) := by
    refine (measureReal_biUnion_finset_le s _).trans ?_
    have hone : ∀ i, P.real {ω | T < X i ω} ≤ M * Real.exp (-(θ * r)) := fun i => by
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun ω => (Real.exp_pos (θ * √(X i ω))).le) (hint i) (Real.exp (θ * r))
      have hsub1 : {ω | T < X i ω} ⊆ {ω | Real.exp (θ * r) ≤ Real.exp (θ * √(X i ω))} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [Real.exp_le_exp, ← hsT]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hω.le) hθ.le
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact ((mul_le_mul_of_nonneg_left (measureReal_mono hsub1 (measure_ne_top _ _))
        (Real.exp_pos _).le).trans hmk).trans (hM i)
    refine (Finset.sum_le_sum fun i _ => hone i).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- the two Chernoff tails
  have ht0pos : 0 < θ / (2 * r) := by positivity
  have hZind : iIndepFun Z P := hind.comp (fun i x => min x T - c i) (fun i => by fun_prop)
  have hZmeas : ∀ i, AEMeasurable (Z i) P := fun i => (hYmeas i).sub_const _
  have hZ'ind : iIndepFun Z' P := hZind.comp (fun _ x => -x) (fun _ => by fun_prop)
  have hZ'meas : ∀ i, AEMeasurable (Z' i) P := fun i => (hZmeas i).neg
  have hZ'exp : ∀ i (t : ℝ), (fun ω => Real.exp (t * Z' i ω)) =
      fun ω => Real.exp ((-t) * Z i ω) := fun i t => funext fun ω => by
    simp only [hZ', mul_neg, neg_mul]
  have hmin : min (θ / (2 * r)) (ε / 2 / (2 * K)) = θ / (2 * r) := by
    refine min_eq_left ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ hε] at hrK
    nlinarith
  have hA := measureReal_weightedSum_ge_le hZind hZmeas ht0pos hK0
    (fun i t h0 h1 => (hloc i t (by rwa [abs_of_nonneg h0])).1)
    (fun i t h0 h1 => (hloc i t (by rwa [abs_of_nonneg h0])).2) hwt hs (half_pos hε)
  have hB := measureReal_weightedSum_ge_le hZ'ind hZ'meas ht0pos hK0
    (fun i t h0 h1 => by
      rw [hZ'exp]; exact (hloc i (-t) (by rwa [abs_neg, abs_of_nonneg h0])).1)
    (fun i t h0 h1 => by
      have : mgf (Z' i) P t = mgf (Z i) P (-t) := by simp only [mgf, hZ'exp]
      rw [this, ← neg_sq]
      exact (hloc i (-t) (by rwa [abs_neg, abs_of_nonneg h0])).2) hwt hs (half_pos hε)
  rw [hmin] at hA hB
  have h1 := measureReal_mono hsub (μ := P) (measure_ne_top _ _)
  have h2 := measureReal_union_le (μ := P) (⋃ i ∈ s, {ω | T < X i ω})
    ({ω | ε / 2 * ∑ i ∈ s, wt i ≤ ∑ i ∈ s, wt i * Z i ω} ∪
      {ω | ε / 2 * ∑ i ∈ s, wt i ≤ ∑ i ∈ s, wt i * Z' i ω})
  have h3 := measureReal_union_le (μ := P) {ω | ε / 2 * ∑ i ∈ s, wt i ≤ ∑ i ∈ s, wt i * Z i ω}
    {ω | ε / 2 * ∑ i ∈ s, wt i ≤ ∑ i ∈ s, wt i * Z' i ω}
  linarith

/-- **The weighted deviation is eventually small, almost surely, at a maximal weight share
`o(1/(ln n)²)`, for variables with a stretched-exponential moment.** For independent nonnegative
variables with a common mean `m` and `𝔼[e^{θ√X_i}] ≤ M` (`θ > 0`), and positive deterministic
weights with `(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2)² → 0`, for every `ε > 0`, almost surely
`|Σ_{i≤n} ω_i (X_i - m)| < ε Σ_{i≤n} ω_i` for all large `n`. -/
theorem ae_eventually_abs_weightedDev_lt_of_sqrtMoment {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, AEMeasurable (X i) P) (hnn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) {m θ M : ℝ}
    (hθ : 0 < θ) (hmean : ∀ i, ∫ ω, X i ω ∂P = m)
    (hint : ∀ i, Integrable (fun ω => Real.exp (θ * √(X i ω))) P)
    (hM : ∀ i, ∫ ω, Real.exp (θ * √(X i ω)) ∂P ≤ M) {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i)
    (hmax : Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2) ^ 2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |∑ i ∈ Finset.range (n + 1), wt i * (X i ω - m)| <
      ε * ∑ i ∈ Finset.range (n + 1), wt i := by
  have hM0 : 0 < M := (integral_exp_pos (hint 0)).trans_le (hM 0)
  set K := Real.exp (θ * m / 2) * (384 / θ ^ 4 + m ^ 2) * M with hK
  set S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1), wt i with hS
  set Mx : ℕ → ℝ := fun n => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt
    with hMx
  have hS0 : ∀ n, 0 < S n := fun n =>
    Finset.sum_pos (fun i _ => hwt i) Finset.nonempty_range_add_one
  have hMx0 : ∀ n, 0 < Mx n := fun n =>
    (hwt 0).trans_le (Finset.le_sup' wt (Finset.mem_range.mpr (Nat.succ_pos n)))
  have hlog : ∀ n : ℕ, 0 < Real.log ((n : ℝ) + 2) := fun n =>
    Real.log_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set r : ℕ → ℝ := fun n => 3 / θ * Real.log ((n : ℝ) + 2) with hr
  have hrt : Tendsto r atTop atTop := by
    refine Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp ?_)
    exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  -- the conditions met by all large `n`
  have e1 : ∀ᶠ n in atTop, max 1 (2 * K * θ / ε) ≤ r n := hrt.eventually_ge_atTop _
  have e2 : ∀ᶠ n in atTop, 8 / θ ^ 2 * M * Real.exp (-(θ / 2 * r n)) < ε / 2 := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hrt.const_mul_atTop (half_pos hθ))).const_mul (8 / θ ^ 2 * M)
    rw [mul_zero] at h
    exact (tendsto_order.1 h).2 _ (half_pos hε)
  have e3 : ∀ᶠ n in atTop, Mx n / S n * Real.log ((n : ℝ) + 2) ^ 2 < θ ^ 2 * ε / 48 :=
    (tendsto_order.1 hmax).2 _ (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (e1.and (e2.and e3))
  -- the tail at each large `n`
  have htail : ∀ n, N ≤ n → P.real {ω | ε * S n ≤
      |∑ i ∈ Finset.range (n + 1), wt i * (X i ω - m)|} ≤ (M + 2) / ((n : ℝ) + 2) ^ 2 := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hN n hn
    have hr1 : 1 ≤ r n := (le_max_left _ _).trans h1
    have hrK : 2 * K * θ / ε ≤ r n := (le_max_right _ _).trans h1
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    set L := Real.log ((n : ℝ) + 2) with hLdef
    have hL0 : 0 < L := hlog n
    have hrL : r n = 3 / θ * L := rfl
    have hT := measureReal_abs_weightedDev_ge_le_of_sqrtMoment hind hmeas hnn hθ hmean hint hM
      hwt (Finset.nonempty_range_add_one (n := n)) hε hr1 hrK h2.le
    -- the first term
    have hexp3 : Real.exp (-(θ * r n)) = 1 / ((n : ℝ) + 2) ^ 3 := by
      have hθrn : θ * r n = Real.log (((n : ℝ) + 2) ^ 3) := by
        rw [hrL, hLdef, Real.log_pow]; field_simp; push_cast; ring
      rw [hθrn, Real.exp_neg, Real.exp_log (by positivity), one_div]
    have ht1 : ((Finset.range (n + 1)).card : ℝ) * M * Real.exp (-(θ * r n)) ≤
        M / ((n : ℝ) + 2) ^ 2 := by
      rw [hexp3, Finset.card_range, Nat.cast_add, Nat.cast_one]
      have he : ((n : ℝ) + 1) * M * (1 / ((n : ℝ) + 2) ^ 3) =
          M / ((n : ℝ) + 2) ^ 2 * (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
        field_simp
      rw [he]
      exact mul_le_of_le_one_right (div_nonneg hM0.le (by positivity))
        (by rw [div_le_one hn2]; linarith)
    -- the second term
    have hq : 0 < S n / Mx n := div_pos (hS0 n) (hMx0 n)
    have ht2 : Real.exp (-(θ / (2 * r n) * (ε / 2) / 2) * (S n / Mx n)) ≤
        1 / ((n : ℝ) + 2) ^ 2 := by
      have hexp2 : Real.exp (-(2 * L)) = 1 / ((n : ℝ) + 2) ^ 2 := by
        rw [Real.exp_neg, two_mul, Real.exp_add, hLdef, Real.exp_log hn2, one_div, sq]
      rw [← hexp2, Real.exp_le_exp]
      have h3' : Mx n / S n * L ^ 2 < θ ^ 2 * ε / 48 := h3
      have hinv : Mx n / S n = (S n / Mx n)⁻¹ := (inv_div _ _).symm
      rw [hinv, inv_mul_eq_div, div_lt_iff₀ hq] at h3'
      have ht0L : θ / (2 * r n) = θ ^ 2 / (6 * L) := by
        rw [hrL]; field_simp; ring
      rw [ht0L]
      have key : 2 * L ≤ θ ^ 2 / (6 * L) * (ε / 2) / 2 * (S n / Mx n) := by
        rw [show θ ^ 2 / (6 * L) * (ε / 2) / 2 * (S n / Mx n) =
          θ ^ 2 * ε * (S n / Mx n) / (24 * L) by field_simp; ring]
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    change _ ≤ _ + 2 * Real.exp (-(θ / (2 * r n) * (ε / 2) / 2) * (S n / Mx n)) at hT
    calc _ ≤ _ := hT
      _ ≤ M / ((n : ℝ) + 2) ^ 2 + 2 * (1 / ((n : ℝ) + 2) ^ 2) := by gcongr
      _ = (M + 2) / ((n : ℝ) + 2) ^ 2 := by ring
  have hbound : ∀ n, N ≤ n → P {ω | ε * S n ≤
      |∑ i ∈ Finset.range (n + 1), wt i * (X i ω - m)|} ≤
      ENNReal.ofReal ((M + 2) / ((n : ℝ) + 2) ^ 2) := fun n hn => by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htail n hn)
  have hM2 : 0 ≤ M + 2 := by linarith
  have hsum : ∑' k, P {ω | ε * S (k + N) ≤
      |∑ i ∈ Finset.range (k + N + 1), wt i * (X i ω - m)|} ≠ ⊤ := by
    have hg : Summable fun k : ℕ => (M + 2) / (((k + N : ℕ) : ℝ) + 2) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun k => div_nonneg hM2 (by positivity)) (fun k => ?_)
        (((summable_nat_add_iff 1).mpr
          (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left (M + 2))
      rw [div_eq_mul_one_div (M + 2)]
      refine mul_le_mul_of_nonneg_left ?_ hM2
      gcongr
      push_cast
      linarith
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => hbound (k + N) (by omega))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg hM2 (by positivity)) hg]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨L, hL⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨L + N, fun n hn => ?_⟩
  have := hL (n - N) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  simpa [S] using this

/-- **The weighted strong law at a maximal weight share `o(1/(ln n)²)`, for variables with a
stretched-exponential moment.** For independent nonnegative variables with a common mean `m` and
`𝔼[e^{θ√X_i}] ≤ M` (`θ > 0`), and positive deterministic weights with
`(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2)² → 0`, the weighted averages
`Σ_{i<n} ω_i X_i/Σ_{i<n} ω_i` converge to `m` almost surely. -/
theorem ae_tendsto_weightedAverage_of_sqrtMoment {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hmeas : ∀ i, AEMeasurable (X i) P) (hnn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) {m θ M : ℝ}
    (hθ : 0 < θ) (hmean : ∀ i, ∫ ω, X i ω ∂P = m)
    (hint : ∀ i, Integrable (fun ω => Real.exp (θ * √(X i ω))) P)
    (hM : ∀ i, ∫ ω, Real.exp (θ * √(X i ω)) ∂P ≤ M) {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i)
    (hmax : Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2) ^ 2) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i * X i ω) /
      ∑ i ∈ Finset.range n, wt i) atTop (𝓝 m) := by
  have h := ae_all_iff.mpr fun k : ℕ => ae_eventually_abs_weightedDev_lt_of_sqrtMoment hind
    hmeas hnn hθ hmean hint hM hwt hmax (ε := 1 / ((k : ℝ) + 1)) (by positivity)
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

/-- **An effective sample size beyond `(ln n)⁴` gives a maximal weight share `o(1/(ln n)²)`.**
For positive weights, the largest weight is at most the root of the sum of squares, so when
`(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²/ln(n + 2)⁴ → ∞` the maximal share
`max_{i≤n} ω_i/Σ_{i≤n} ω_i` times `ln(n + 2)²` tends to `0`. -/
theorem tendsto_maxShare_mul_log_sq_of_ess {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i)
    (hess : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i) ^ 2 /
      (∑ i ∈ Finset.range n, wt i ^ 2) / Real.log (n + 2) ^ 4) atTop atTop) :
    Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2) ^ 2) atTop (𝓝 0) := by
  set E : ℕ → ℝ := fun n => (∑ i ∈ Finset.range n, wt i) ^ 2 /
    (∑ i ∈ Finset.range n, wt i ^ 2) / Real.log (n + 2) ^ 4 with hE
  have hE1 : Tendsto (fun n => E (n + 1)) atTop atTop := hess.comp (tendsto_add_atTop_nat 1)
  have hg : Tendsto (fun n => √((E (n + 1))⁻¹)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp hE1)
    rw [Real.sqrt_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun n => ?_)
    (fun n => ?_)
  · have hS : 0 < ∑ i ∈ Finset.range (n + 1), wt i :=
      Finset.sum_pos (fun i _ => hwt i) Finset.nonempty_range_add_one
    have hM : 0 < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt :=
      (hwt 0).trans_le (Finset.le_sup' wt (Finset.mem_range.mpr (Nat.succ_pos n)))
    positivity
  · set S := ∑ i ∈ Finset.range (n + 1), wt i with hSdef
    set Q := ∑ i ∈ Finset.range (n + 1), wt i ^ 2 with hQdef
    have hS : 0 < S := Finset.sum_pos (fun i _ => hwt i) Finset.nonempty_range_add_one
    have hQ : 0 < Q := Finset.sum_pos (fun i _ => pow_pos (hwt i) 2) Finset.nonempty_range_add_one
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    set L := Real.log ((n : ℝ) + 2) with hLdef
    set L' := Real.log (((n + 1 : ℕ) : ℝ) + 2) with hL'def
    have hL0 : 0 < L := Real.log_pos (by linarith)
    have hLL : L ≤ L' := Real.log_le_log (by linarith) (by push_cast; linarith)
    have hMx : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt ≤ √Q := by
      refine Finset.sup'_le _ _ fun i hi => Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (f := fun i => wt i ^ 2) (fun j _ => sq_nonneg _) hi
    have hEn : E (n + 1) = S ^ 2 / Q / L' ^ 4 := rfl
    have hsq : √((E (n + 1))⁻¹) = √Q / S * L' ^ 2 := by
      have hL'0 : 0 < L' := hL0.trans_le hLL
      rw [hEn, show (S ^ 2 / Q / L' ^ 4)⁻¹ = (√Q / S * L' ^ 2) ^ 2 by
        rw [mul_pow, div_pow, Real.sq_sqrt hQ.le]; field_simp]
      exact Real.sqrt_sq (by positivity)
    rw [hsq]
    calc (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt / S * L ^ 2
        ≤ √Q / S * L ^ 2 := by gcongr
      _ ≤ √Q / S * L' ^ 2 := by gcongr

end WeightedSLLN

end PricedGrammars

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The weighted strong law for a derivation statistic with a stretched-exponential moment.** For
independent draws from a derivation law, a statistic with finite expectation whose real reading has
a finite moment `𝔼[e^{θ√χ}]` at some `θ > 0`, and positive deterministic weights with
`(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2)² → 0`, the weighted averages of the statistic converge
almost surely to its expectation. -/
theorem ae_tendsto_derivStat_of_integrable_exp_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : V} (p : PMF (G.Derivation R))
    (W : ℕ → Ω → G.Derivation R) (hlaw : ∀ i, HasLaw (W i) p.toMeasure P)
    (hindep : iIndepFun W P) (χ : G.Derivation R → ℝ≥0∞) (hχ : PMF.expect p χ ≠ ⊤)
    {θ : ℝ} (hθ : 0 < θ)
    (hexp : Integrable (fun w => Real.exp (θ * √(χ w).toReal)) p.toMeasure)
    {wt : ℕ → ℝ} (hw : ∀ i, 0 < wt i)
    (hmax : Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2) ^ 2) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i * (χ (W i ω)).toReal) /
      ∑ i ∈ Finset.range n, wt i) atTop (𝓝 (PMF.expect p χ).toReal) := by
  set g : G.Derivation R → ℝ := fun w => (χ w).toReal with hg
  have hgm : Measurable g := Measurable.of_discrete
  set X : ℕ → Ω → ℝ := fun i => g ∘ W i with hX
  have hXmeas : ∀ i, AEMeasurable (X i) P := fun i => hgm.comp_aemeasurable (hlaw i).aemeasurable
  have hXint : ∀ i, Integrable (fun ω => Real.exp (θ * √(X i ω))) P := fun i => by
    have h : Integrable (fun w => Real.exp (θ * √(g w))) (Measure.map (W i) P) := by
      rw [(hlaw i).map_eq]; exact hexp
    exact h.comp_aemeasurable (hlaw i).aemeasurable
  have hmean : ∀ i, ∫ ω, X i ω ∂P = (PMF.expect p χ).toReal := fun i => by
    change ∫ ω, (g ∘ W i) ω ∂P = _
    rw [(hlaw i).integral_comp hgm.aestronglyMeasurable]
    exact PMF.integral_toReal p χ hχ
  have hM : ∀ i, ∫ ω, Real.exp (θ * √(X i ω)) ∂P =
      ∫ w, Real.exp (θ * √(g w)) ∂p.toMeasure := fun i => by
    change ∫ ω, ((fun w => Real.exp (θ * √(g w))) ∘ W i) ω ∂P = _
    rw [(hlaw i).integral_comp (by fun_prop)]
  exact WeightedSLLN.ae_tendsto_weightedAverage_of_sqrtMoment
    (hindep.comp (fun _ => g) (fun _ => hgm)) hXmeas
    (fun i => ae_of_all _ fun ω => ENNReal.toReal_nonneg) hθ hmean hXint (fun i => (hM i).le)
    hw hmax

/-- **A statistic at most a constant times the squared size has a stretched-exponential
moment.** Under the derivation law of proper subcritical rows, a statistic with
`χ ≤ c·size²` satisfies `𝔼[e^{θ√χ}] < ∞` for some `θ > 0`. -/
theorem exists_integrable_exp_sqrt_of_le_sq_size [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {R : V}
    {χ : G.Derivation R → ℝ≥0∞} {c : ℝ}
    (hχ : ∀ w, χ w ≤ ENNReal.ofReal c * derivAccum (chargeStat (fun _ _ => (1 : ℝ))) w ^ 2) :
    ∃ θ : ℝ, 0 < θ ∧ Integrable (fun w => Real.exp (θ * √(χ w).toReal))
      (G.derivationMeasure Q hQ R) := by
  obtain ⟨t0, ht0, hfin⟩ := G.exists_pos_lintegral_exp_nodeCount_ne_top Q hQ hsub
  have hn : Integrable (fun t : G.Derivation R => Real.exp (t0 * (nodeCount t : ℝ)))
      (G.derivationMeasure Q hQ R) :=
    (lintegral_ofReal_ne_top_iff_integrable Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp (hfin R)
  set c' := max c 1 with hc'
  have hc'0 : 0 < c' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨t0 / √c', by positivity, hn.mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun w => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hA : derivAccum (chargeStat (fun _ _ => (1 : ℝ))) w = (nodeCount w : ℝ≥0∞) := by
    rw [← ProgenyMoments.derivAccum_const_one_eq_nodeCount]
    congr 1
    funext T q
    simp [chargeStat]
  have hN : (0 : ℝ) ≤ nodeCount w := Nat.cast_nonneg _
  have h1 : (χ w).toReal ≤ c' * (nodeCount w : ℝ) ^ 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hχ w).trans ?_)
    rw [hA, ENNReal.ofReal_mul hc'0.le, ENNReal.ofReal_pow hN, ENNReal.ofReal_natCast]
    gcongr
    exact le_max_left _ _
  have h2 : √(χ w).toReal ≤ √c' * nodeCount w := by
    calc √(χ w).toReal ≤ √(c' * (nodeCount w : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = √c' * nodeCount w := by rw [Real.sqrt_mul hc'0.le, Real.sqrt_sq hN]
  calc t0 / √c' * √(χ w).toReal ≤ t0 / √c' * (√c' * nodeCount w) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = t0 * nodeCount w := by field_simp

/-- **Strong consistency of the pooled estimate on weighted corpora at a maximal weight share
`o(1/(ln n)²)`, on every admissible grammar and either arm.** For independent draws from the law at
a share vector `m_true` of an admissible grammar, and positive deterministic weights, the pooled
estimates of the weighted corpora of the first `n` draws converge almost surely to `m_true` at every
production, for every base `m⁰`, as soon as `(max_{i≤n} ω_i/Σ_{i≤n} ω_i)·ln(n + 2)² → 0`, in
particular when the effective sample size `(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²` grows faster than
`ln(n + 2)⁴`. -/
theorem pooled_ae_tendsto_of_maxShare_log_sq [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (wt : ℕ → ℝ) (hwt : ∀ i, 0 < wt i)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    (Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
          (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2) ^ 2) atTop (𝓝 0) ∨
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i) ^ 2 /
          (∑ i ∈ Finset.range n, wt i ^ 2) / Real.log (n + 2) ^ 4) atTop atTop) →
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n =>
          cond cut ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).cutPooledEstimate γ m0)
            ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).pooledEstimate γ m0) R p)
        atTop (𝓝 (mstar R p)) := by
  intro h
  have hmax := h.elim id (WeightedSLLN.tendsto_maxShare_mul_log_sq_of_ess hwt)
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm cut hmstar
  have hL := isSubcritical_lawOf_drawnChart hadm cut hmstar
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm cut hmstar hdata
  set Q := G.drawnChart cut γ mstar with hQdef
  set μ := derivPMF (ResidualLedger.lawOf G Q) hL s with hμ
  have hμm : G.derivationMeasure Q hQ s = μ.toMeasure :=
    G.derivationMeasure_eq_toMeasure_derivPMF hQ hsub s
  set v : V → ℝ := fun R => (PMF.expect μ (fun w => derivVisits G w R)).toReal with hv_def
  have hv : ∀ R, 0 < v R := fun R => ENNReal.toReal_pos
    (expect_derivVisits_ne_zero hQ hpos hL (hadm.preconditioned R))
    (expect_derivVisits_ne_top hQ hL s R)
  have hγ0 : ∀ R (p : G.Production R), 0 ≤ γ R p := fun R p => (hadm.charge_pos R p).le
  have hc := le_sum_abs_charge γ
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
    obtain ⟨θ, hθ, hexp⟩ := exists_integrable_exp_sqrt_of_le_sq_size hQ hsub (R := s)
      (χ := fun w => derivProductionCount G p w) (c := 1) fun w => by
        rw [ENNReal.ofReal_one, one_mul]
        refine (derivProductionCount_le_size p w).trans ?_
        have hA : derivAccum (chargeStat (fun _ _ => (1 : ℝ))) w = (nodeCount w : ℝ≥0∞) := by
          rw [← ProgenyMoments.derivAccum_const_one_eq_nodeCount]
          congr 1
          funext T q
          simp [chargeStat]
        rw [hA]
        exact_mod_cast Nat.le_self_pow two_ne_zero _
    rw [hμm] at hexp
    filter_upwards [ae_tendsto_derivStat_of_integrable_exp_sqrt μ τ hlaw hind
      (fun w => derivProductionCount G p w) (expect_derivProductionCount_ne_top hQ hL s p)
      hθ hexp hwt hmax] with ω hω
    rw [e1] at hω
    simpa only [Corpus.ofSeq_count] using hω
  have a2 : ∀ S, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) wt hwt n).subtreeCharge γ S / ∑ i ∈ Finset.range n, wt i)
      atTop (𝓝 (v S * G.expectedCharge γ Q S)) := fun S => by
    obtain ⟨θ, hθ, hexp⟩ := exists_integrable_exp_sqrt_of_le_sq_size hQ hsub (R := s)
      (χ := fun w => derivFringeTotal (G.accumulatedCharge γ) S w)
      (c := ∑ T', ∑ q' : G.Production T', |γ T' q'|) fun w => by
        refine derivFringeTotal_le_sq_size hc (fun T u => ?_) S w
        rw [accumulatedCharge_eq_derivAccum]
    rw [hμm] at hexp
    filter_upwards [ae_tendsto_derivStat_of_integrable_exp_sqrt μ τ hlaw hind
      (fun w => derivFringeTotal (G.accumulatedCharge γ) S w) (f2 S) hθ hexp hwt hmax]
      with ω hω
    rw [e2] at hω
    simpa only [Corpus.ofSeq_subtreeCharge] using hω
  have a3 : ∀ S, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) wt hwt n).pieceSubtreeCharge γ S /
        ∑ i ∈ Finset.range n, wt i)
      atTop (𝓝 (v S * (Condensation.cutGraph G).expectedCharge γ Q S)) := fun S => by
    obtain ⟨θ, hθ, hexp⟩ := exists_integrable_exp_sqrt_of_le_sq_size hQ hsub (R := s)
      (χ := fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w)
      (c := ∑ T', ∑ q' : G.Production T', |γ T' q'|)
      fun w => derivFringeTotal_le_sq_size hc (pieceAccumulatedCharge_le γ) S w
    rw [hμm] at hexp
    filter_upwards [ae_tendsto_derivStat_of_integrable_exp_sqrt μ τ hlaw hind
      (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w) (f3 S) hθ hexp hwt hmax]
      with ω hω
    rw [e3] at hω
    simpa only [Corpus.ofSeq_pieceSubtreeCharge] using hω
  have a1' : ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count R p / ∑ i ∈ Finset.range n, wt i)
      atTop (𝓝 (v R * Q R p)) := ae_all_iff.mpr fun R => ae_all_iff.mpr (a1 R)
  filter_upwards [a1', ae_all_iff.mpr a2, ae_all_iff.mpr a3] with ω h1 h2 h3
  exact pooled_tendsto_of_stats hadm cut hmstar m0
    ((eventually_gt_atTop 0).mono hWpos) hv h1 h2 h3

/-- **The moments of the per-tree statistics.** At an admissible grammar and a share vector, on
either arm: the count of every production in a derivation has an exponential moment, and the subtree
charge `X` pooled at every rule (the piece charge on the cut arm) has a finite moment `𝔼 e^{θ√X}`
for some `θ > 0`. -/
theorem exists_integrable_exp_perTreeStats [DecidableEq V] {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {mstar : G.ProdFun}
    (hmstar : G.IsShareVector mstar) :
    (∀ a : Σ R : V, G.Production R, ∃ θ : ℝ, 0 < θ ∧
      Integrable (fun τ => Real.exp (θ * perTreeStats cut γ τ (Sum.inl a)))
        (G.shareLaw cut γ mstar s)) ∧
    ∀ S : V, ∃ θ : ℝ, 0 < θ ∧
      Integrable (fun τ => Real.exp (θ * √(perTreeStats cut γ τ (Sum.inr S))))
        (G.shareLaw cut γ mstar s) := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hmstar
  rw [G.shareLaw_of_isProperLaw cut γ mstar s hQ]
  constructor
  · intro a
    obtain ⟨t, ht, hfin⟩ := G.exists_pos_lintegral_exp_nodeCount_ne_top _ hQ hsub
    have hn : Integrable (fun τ : G.Derivation s => Real.exp (t * (nodeCount τ : ℝ)))
        (G.derivationMeasure _ hQ s) :=
      (lintegral_ofReal_ne_top_iff_integrable Measurable.of_discrete.aestronglyMeasurable
        (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp (hfin s)
    refine ⟨t, ht, hn.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun w => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, perTreeStats_inl]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    have h := derivProductionCount_le_size a.2 w
    have hA : derivAccum (chargeStat (fun _ _ => (1 : ℝ))) w = (nodeCount w : ℝ≥0∞) := by
      rw [← ProgenyMoments.derivAccum_const_one_eq_nodeCount]
      congr 1
      funext T q
      simp [chargeStat]
    rw [hA] at h
    exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h).trans_eq (ENNReal.toReal_natCast _)
  · intro S
    set c : ℝ := ∑ R, ∑ p : G.Production R, |γ R p| with hcdef
    have hc : ∀ T (q : G.Production T), γ T q ≤ c := fun T q =>
      (le_abs_self _).trans ((Finset.single_le_sum (f := fun q : G.Production T => |γ T q|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ q)).trans
        (Finset.single_le_sum (f := fun R => ∑ p : G.Production R, |γ R p|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ T)))
    simp only [perTreeStats_inr]
    cases cut
    · refine exists_integrable_exp_sqrt_of_le_sq_size hQ hsub (c := c) fun w => ?_
      refine derivFringeTotal_le_sq_size hc (fun T u => ?_) S w
      rw [accumulatedCharge_eq_derivAccum]
      exact le_rfl
    · exact exists_integrable_exp_sqrt_of_le_sq_size hQ hsub (c := c) fun w =>
        derivFringeTotal_le_sq_size hc (pieceAccumulatedCharge_le γ) S w

end Skeleton

end PricedGrammars

/-! ### The two rates of the maximal weight share compared -/

namespace PricedGrammars

namespace WeightedSLLN

/-- For positive weights, a maximal weight share `o(1/(ln n)²)` is `o(1/ln n)`. -/
theorem tendsto_maxShare_mul_log_of_log_sq {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i)
    (h : Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2)) atTop (𝓝 0) := by
  have h0 : ∀ n : ℕ, 0 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) := fun n =>
    div_nonneg ((hwt 0).le.trans (Finset.le_sup' wt (Finset.mem_range.2 (Nat.succ_pos n))))
      (Finset.sum_nonneg fun i _ => (hwt i).le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => mul_nonneg (h0 n)
      (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ Real.log (n + 2) := by
    have h3 : (3 : ℝ) ≤ n + 2 := by linarith [(Nat.one_le_cast (α := ℝ)).2 hn]
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (h0 n)

/-- The sum over `i ≤ 2^N` of `i` at the powers of two and `0` elsewhere is at most `2·2^N`. -/
private theorem sum_range_ite_two_pow_le (N : ℕ) [DecidablePred fun i : ℕ => ∃ k, i = 2 ^ k] :
    ∑ i ∈ Finset.range (2 ^ N + 1), (if ∃ k, i = 2 ^ k then (i : ℝ) else 0) ≤
      2 * ((2 ^ N : ℕ) : ℝ) := by
  have hsub : (Finset.range (2 ^ N + 1)).filter (fun i => ∃ k, i = 2 ^ k) ⊆
      (Finset.range (N + 1)).image (fun k => (2 : ℕ) ^ k) := by
    intro i hi
    obtain ⟨hi1, k, rfl⟩ := Finset.mem_filter.1 hi
    refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_iff.2 ?_), rfl⟩
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi1))
  have hgeom : ∀ K : ℕ,
      ∑ k ∈ Finset.range (K + 1), ((2 ^ k : ℕ) : ℝ) ≤ 2 * ((2 ^ K : ℕ) : ℝ) := by
    intro K
    induction K with
    | zero => norm_num
    | succ K ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add_left ih _).trans (le_of_eq ?_)
      push_cast
      ring
  calc ∑ i ∈ Finset.range (2 ^ N + 1), (if ∃ k, i = 2 ^ k then (i : ℝ) else 0)
      = ∑ i ∈ (Finset.range (2 ^ N + 1)).filter (fun i => ∃ k, i = 2 ^ k), (i : ℝ) :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ i ∈ (Finset.range (N + 1)).image (fun k => (2 : ℕ) ^ k), ((i : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => Nat.cast_nonneg _
    _ = ∑ k ∈ Finset.range (N + 1), ((2 ^ k : ℕ) : ℝ) :=
        Finset.sum_image fun a _ b _ h => Nat.pow_right_injective le_rfl h
    _ ≤ 2 * ((2 ^ N : ℕ) : ℝ) := hgeom N

/-- For `1 ≤ i ≤ n`, `i / (ln(i+2))^{3/2} · ln(n+2)/(n+1) ≤ 2 / √(ln(i+2))`, since `ln x / x`
decreases. -/
private theorem div_sqrt_log_mul_log_div_le {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    (i : ℝ) / (Real.log (i + 2) * √(Real.log (i + 2))) * (Real.log (n + 2) / ((n : ℝ) + 1)) ≤
      2 / √(Real.log (i + 2)) := by
  have hi1' : (1 : ℝ) ≤ i := Nat.one_le_cast.2 hi
  have hin' : (i : ℝ) ≤ n := Nat.cast_le.2 hin
  have hli : 0 < Real.log (i + 2) := Real.log_pos (by linarith)
  have hLn : 0 ≤ Real.log (n + 2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  have hanti : Real.log (n + 2) / ((n : ℝ) + 2) ≤ Real.log (i + 2) / ((i : ℝ) + 2) :=
    Real.log_div_self_antitoneOn (show Real.exp 1 ≤ (i : ℝ) + 2 by
        linarith [Real.exp_one_lt_d9])
      (show Real.exp 1 ≤ (n : ℝ) + 2 by linarith [Real.exp_one_lt_d9]) (by linarith)
  have h2 : Real.log (n + 2) / ((n : ℝ) + 1) ≤ 2 * (Real.log (i + 2) / ((i : ℝ) + 2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hanti zero_le_two)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_nonneg hLn (n.cast_nonneg (α := ℝ))
    linarith
  calc (i : ℝ) / (Real.log (i + 2) * √(Real.log (i + 2))) *
        (Real.log (n + 2) / ((n : ℝ) + 1))
      ≤ (i : ℝ) / (Real.log (i + 2) * √(Real.log (i + 2))) *
        (2 * (Real.log (i + 2) / ((i : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 / √(Real.log (i + 2)) * ((i : ℝ) / ((i : ℝ) + 2)) := by
        have : Real.log (i + 2) ≠ 0 := hli.ne'
        field_simp
    _ ≤ 2 / √(Real.log (i + 2)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]
        linarith
    _ = 2 / √(Real.log (i + 2)) := mul_one _

/-- **The converse fails**: some positive weights have a maximal weight share `o(1/ln n)` that is
not `o(1/(ln n)²)`. The weights are `1`, with `i/(ln(i + 2))^{3/2}` added at the powers of two: at a
power of two `n` the largest share is at least `1/(4(ln(n + 2))^{3/2})`, and it is never of larger
order. -/
theorem exists_maxShare_log_not_log_sq : ∃ wt : ℕ → ℝ, (∀ i, 0 < wt i) ∧
    Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2)) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n : ℕ => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
      (∑ i ∈ Finset.range (n + 1), wt i) * Real.log (n + 2) ^ 2) atTop (𝓝 0) := by
  classical
  let L : ℕ → ℝ := fun i => Real.log (i + 2)
  let sp : ℕ → ℝ := fun i => if ∃ k, i = 2 ^ k then (i : ℝ) / (L i * √(L i)) else 0
  let wt : ℕ → ℝ := fun i => 1 + sp i
  have hL1 : ∀ i : ℕ, 1 ≤ i → 1 ≤ L i := fun i hi => by
    have h3 : (3 : ℝ) ≤ i + 2 := by linarith [(Nat.one_le_cast (α := ℝ)).2 hi]
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hL0 : ∀ i : ℕ, 0 ≤ L i := fun i =>
    Real.log_nonneg (by linarith [i.cast_nonneg (α := ℝ)])
  have hsp0 : ∀ i, 0 ≤ sp i := fun i => by
    simp only [sp]
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (hL0 i) (Real.sqrt_nonneg _))
    · exact le_rfl
  have hspi : ∀ i, sp i ≤ if ∃ k, i = 2 ^ k then (i : ℝ) else 0 := fun i => by
    simp only [sp]
    split_ifs with h
    · have hi : 1 ≤ i := by
        obtain ⟨k, rfl⟩ := h
        exact Nat.one_le_two_pow
      exact div_le_self (Nat.cast_nonneg _)
        (one_le_mul_of_one_le_of_one_le (hL1 i hi) (Real.one_le_sqrt.2 (hL1 i hi)))
    · exact le_rfl
  have hspi' : ∀ i, sp i ≤ i := fun i => (hspi i).trans (by split_ifs <;> simp)
  have hwt : ∀ i, 0 < wt i := fun i => add_pos_of_pos_of_nonneg one_pos (hsp0 i)
  have hsum : ∀ n : ℕ, ((n : ℝ) + 1) ≤ ∑ i ∈ Finset.range (n + 1), wt i := fun n => by
    simp only [wt, Finset.sum_add_distrib]
    simpa using Finset.sum_nonneg fun i (_ : i ∈ Finset.range (n + 1)) => hsp0 i
  refine ⟨wt, hwt, ?_, fun hlim => ?_⟩
  · -- the largest share, times `ln n`
    have hδ : Tendsto (fun n : ℕ => L n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      refine squeeze_zero (fun n => div_nonneg (hL0 n) (by positivity)) (fun n => ?_)
        (by simpa using h1.const_mul 2)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hL0 n, n.cast_nonneg (α := ℝ), mul_nonneg (hL0 n) (n.cast_nonneg (α := ℝ))]
    refine (Metric.tendsto_atTop.2 fun ε hε => ?_)
    have hsq : Tendsto (fun i : ℕ => √(L i)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    obtain ⟨I, hI⟩ := eventually_atTop.1 (hsq.eventually_ge_atTop (4 / ε))
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hδ.const_mul (1 + (I : ℝ))).eventually (gt_mem_nhds (show (1 + (I : ℝ)) * 0 < ε / 2 by
        rw [mul_zero]; exact half_pos hε)))
    refine ⟨N, fun n hn => ?_⟩
    have hSpos : (0 : ℝ) < ∑ i ∈ Finset.range (n + 1), wt i :=
      lt_of_lt_of_le (by positivity) (hsum n)
    have hδn : 0 ≤ L n / ((n : ℝ) + 1) := div_nonneg (hL0 n) (by positivity)
    have hterm : ∀ i ∈ Finset.range (n + 1),
        wt i * (L n / ((n : ℝ) + 1)) ≤ (1 + (I : ℝ)) * (L n / ((n : ℝ) + 1)) + ε / 2 := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rcases lt_or_ge i I with hiI | hiI
      · have : wt i ≤ 1 + (I : ℝ) :=
          add_le_add_right ((hspi' i).trans (Nat.cast_le.2 hiI.le)) 1
        have := mul_le_mul_of_nonneg_right this hδn
        linarith
      · have hI0 : (0 : ℝ) ≤ (I : ℝ) * (L n / ((n : ℝ) + 1)) := mul_nonneg (Nat.cast_nonneg _) hδn
        have key : sp i * (L n / ((n : ℝ) + 1)) ≤ ε / 2 := by
          by_cases hk : ∃ k, i = 2 ^ k
          swap
          · rw [show sp i = 0 from if_neg hk, zero_mul]
            exact (half_pos hε).le
          have hi1 : 1 ≤ i := by
            obtain ⟨k, rfl⟩ := hk
            exact Nat.one_le_two_pow
          have hs4 := hI i hiI
          have hs0 : 0 < √(L i) := lt_of_lt_of_le (by positivity) hs4
          rw [show sp i = (i : ℝ) / (L i * √(L i)) from if_pos hk]
          refine (div_sqrt_log_mul_log_div_le hi1 hin).trans ?_
          change 2 / √(L i) ≤ ε / 2
          rw [div_le_iff₀ hs0]
          have := mul_le_mul_of_nonneg_left hs4 hε.le
          rw [mul_div_cancel₀ _ hε.ne'] at this
          linarith
        have : wt i * (L n / ((n : ℝ) + 1)) =
            L n / ((n : ℝ) + 1) + sp i * (L n / ((n : ℝ) + 1)) := by simp only [wt]; ring
        nlinarith
    obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := n)) wt
    have hnn : 0 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
        (∑ i ∈ Finset.range (n + 1), wt i) * L n := by
      rw [hsup]
      exact mul_nonneg (div_nonneg (hwt i).le hSpos.le) (hL0 n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    calc (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
          (∑ i ∈ Finset.range (n + 1), wt i) * L n
        ≤ wt i / ((n : ℝ) + 1) * L n := by
          rw [hsup]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (hwt i).le (by positivity) (hsum n)) (hL0 n)
      _ = wt i * (L n / ((n : ℝ) + 1)) := by ring
      _ ≤ (1 + (I : ℝ)) * (L n / ((n : ℝ) + 1)) + ε / 2 := hterm i hi
      _ < ε := by linarith [hN n hn]
  · -- at a power of two the largest share is at least `1/(4 (ln n)^{3/2})`
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds
      (show (0 : ℝ) < 1 / 4 by norm_num)))
    set n := 2 ^ N with hn
    have hNn : N ≤ n := N.lt_two_pow_self.le
    have hn1 : 1 ≤ n := Nat.one_le_two_pow
    have hn1' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
    have hspsum : ∑ i ∈ Finset.range (n + 1), sp i ≤ 2 * n :=
      (Finset.sum_le_sum fun i _ => hspi i).trans (sum_range_ite_two_pow_le N)
    have hS : ∑ i ∈ Finset.range (n + 1), wt i ≤ 4 * n := by
      have : ∑ i ∈ Finset.range (n + 1), wt i =
          ((n : ℝ) + 1) + ∑ i ∈ Finset.range (n + 1), sp i := by
        simp only [wt, Finset.sum_add_distrib]
        simp
      linarith
    have hSpos : (0 : ℝ) < ∑ i ∈ Finset.range (n + 1), wt i :=
      lt_of_lt_of_le (by positivity) (hsum n)
    have hl := hL1 n hn1
    have hs1 : 1 ≤ √(L n) := Real.one_le_sqrt.2 hl
    have hwn : (n : ℝ) / (L n * √(L n)) ≤ wt n := by
      have : sp n = (n : ℝ) / (L n * √(L n)) := if_pos ⟨N, rfl⟩
      simp only [wt, this]
      linarith
    have hlow : 1 / 4 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one wt /
        (∑ i ∈ Finset.range (n + 1), wt i) * L n ^ 2 := by
      have hle := hwn.trans (Finset.le_sup' wt (Finset.mem_range.2 (Nat.lt_succ_self n)))
      have hp : 0 < L n * √(L n) := by positivity
      calc (1 : ℝ) / 4 ≤ √(L n) / 4 := by linarith
        _ = (n : ℝ) / (L n * √(L n)) / (4 * n) * L n ^ 2 := by
            have h1 := Real.mul_self_sqrt (hL0 n)
            have : √(L n) ≠ 0 := by positivity
            have h3 : L n ≠ 0 := by positivity
            field_simp
            nlinarith
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact div_le_div₀ ((by positivity : (0 : ℝ) ≤ (n : ℝ) / (L n * √(L n))).trans hle) hle
              hSpos hS
    exact absurd (hN n hNn) (not_lt.2 hlow)

end WeightedSLLN

end PricedGrammars
