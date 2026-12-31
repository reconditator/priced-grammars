/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.HasLaw
public import PricedGrammars.Classical.Probability.SumRatio
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.InfinitePi
import PricedGrammars.Classical.Analysis.LeaveOneOutSums
import PricedGrammars.Classical.Probability.LeaveOneOutMaximal

/-!
# The maximal inequality of ratios of sums of independent draws

Three statistics `e ≤ v` and `α` of independent draws from one law give, over the first `n` draws,
the ratio `E·A / (n·V)` of their sums. Let the mean of `α` given the values of `e` and `v` be at
most `g·v`. The mean of the ratio and the means of all its errors up to that time, one draw left
out, are together at most the bound `g·𝔼[e]` of its mean times a factor that grows with the
logarithm of the mean of `v` over the draws where `v` is not `0`. This gives a maximal inequality
for a countable family of such ratios carried by the same draws.

## Main definitions

* `MeasureTheory.logOneAddFirstSum`, `MeasureTheory.harmonicSupportSum` — the logarithm of one plus
  the sum of a statistic over the first draws, and the harmonic number at one more than the number
  of draws where it is not `0`.

## Main results

* `MeasureTheory.sum_lintegral_squareRatio_le` — the means of the sums of squares of `v` over the
  squares of one plus its sums, each divided by its time, add up to at most `2·(1 + log (1 + μ))`,
  where `𝔼[v] ≤ μ·P(v ≠ 0)`.
* `MeasureTheory.HasMeanLeGiven.lintegral_add_sum_le` — the mean of the ratio and the means of all
  its errors are at most `g·𝔼[e]·(4 + 2·log (1 + μ))` in all, `μ = 𝔼[v] / P(v ≠ 0)`.
* `MeasureTheory.mul_measure_exists_ge_tsum_sumRatio_le` — the maximal inequality of the sum of a
  countable family of ratios.
* `MeasureTheory.ae_exists_finset_tsum_sumRatio_le` — where the bounds sum to a finite number,
  almost surely, for every `c > 0`, the ratios outside a finite set of indices sum to at most `c` at
  every number of draws.

## Modeling decisions

* The statistics take values in `ℝ≥0`; a ratio with denominator `0` is `0`.
* The logarithm of a number of `[1, ∞]` is `ENNReal.log` read in `[0, ∞]`, `∞` at `∞`.
* The harmonic number at one more than a natural number is read at a nonnegative real number through
  its integer part (`NNReal.harmonicAfter`), so that it can be integrated as a function of a sum.

## Scope

* The draws are independent with one law; nothing is stated for dependent draws.
* The statistic `v` is `0` or at least `1`.
* The constants `4` and `2` are not claimed to be the best.

## Tags

maximal inequality, leave one out, ratio of sums, harmonic number, independent draws
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Function
open scoped ENNReal NNReal Topology

namespace NNReal

/-- The harmonic number at `⌊x⌋ + 1`, for a nonnegative real number `x`. -/
def harmonicAfter (x : ℝ≥0) : ℝ := harmonic (⌊x⌋₊ + 1)

theorem harmonicAfter_natCast (k : ℕ) : harmonicAfter k = harmonic (k + 1) := by
  rw [harmonicAfter, Nat.floor_natCast]

theorem harmonicAfter_natCast_add_one (k : ℕ) :
    harmonicAfter (k + 1) = harmonicAfter k + 1 / (1 + ((k : ℝ) + 1)) := by
  rw [← Nat.cast_add_one, harmonicAfter_natCast, harmonicAfter_natCast, harmonic_succ (k + 1)]
  push_cast
  rw [one_div]
  ring_nf

theorem harmonicAfter_nonneg (x : ℝ≥0) : 0 ≤ harmonicAfter x := by
  rw [harmonicAfter, harmonic]
  positivity

@[fun_prop]
theorem measurable_harmonicAfter : Measurable harmonicAfter :=
  (measurable_from_nat (f := fun k : ℕ => ((harmonic (k + 1) : ℚ) : ℝ))).comp Nat.measurable_floor

end NNReal

namespace MeasureTheory

open NNReal (harmonicAfter harmonicAfter_natCast harmonicAfter_natCast_add_one harmonicAfter_nonneg)

/-! ### The logarithm of the conditional mean -/

section Logarithm

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D} [IsProbabilityMeasure ρ]

open Classical in
/-- `1` where a statistic is not `0`, and `0` elsewhere. -/
def supportIndicator (v : D → ℝ≥0) (d : D) : ℝ≥0 := if v d = 0 then 0 else 1

theorem measurable_supportIndicator {v : D → ℝ≥0} (hv : Measurable v) :
    Measurable (supportIndicator v) := by
  unfold supportIndicator
  exact Measurable.ite (hv (measurableSet_singleton 0)) measurable_const measurable_const

omit [MeasurableSpace D] in
theorem exists_natCast_eq_sum_supportIndicator (v : D → ℝ≥0) (s : Finset ℕ) (u : ℕ → D) :
    ∃ k : ℕ, ∑ i ∈ s, supportIndicator v (u i) = k := by
  classical
  refine ⟨∑ i ∈ s, if v (u i) = 0 then 0 else 1, ?_⟩
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [supportIndicator]; split_ifs <;> simp

/-- The logarithm of one plus the sum of a statistic over the first `m` terms of a sequence, as a
number of `[0, ∞]`. -/
def logOneAddFirstSum (v : D → ℝ≥0) (m : ℕ) (u : ℕ → D) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (1 + firstSum v m u))

/-- The harmonic number at one more than the number of the first `m` terms of a sequence where a
statistic is not `0`, as a number of `[0, ∞]`. -/
def harmonicSupportSum (v : D → ℝ≥0) (m : ℕ) (u : ℕ → D) : ℝ≥0∞ :=
  ENNReal.ofReal (harmonicAfter (firstSum (supportIndicator v) m u))

/-- The common step of the two functions, `V / ((1 + V)·m)` with `V` the sum of the statistic over
the first `m` terms; `0` at `m = 0`. -/
def firstSumStep (v : D → ℝ≥0) (m : ℕ) (u : ℕ → D) : ℝ≥0 :=
  firstSum v m u / (1 + firstSum v m u) / m

theorem measurable_logOneAddFirstSum {v : D → ℝ≥0} (hv : Measurable v) (m : ℕ) :
    Measurable (logOneAddFirstSum v m) := by
  unfold logOneAddFirstSum
  fun_prop

theorem measurable_harmonicSupportSum {v : D → ℝ≥0} (hv : Measurable v) (m : ℕ) :
    Measurable (harmonicSupportSum v m) := by
  have := measurable_supportIndicator hv
  unfold harmonicSupportSum
  fun_prop

theorem measurable_firstSumStep {v : D → ℝ≥0} (hv : Measurable v) (m : ℕ) :
    Measurable (firstSumStep v m) := by
  unfold firstSumStep
  fun_prop

/-- The step of the logarithm: from `m` to `m + 1` draws its mean grows by at least the mean of the
common step at `m + 1` and half the mean of `squareRatio v (m + 1) / (m + 1)`. Here the draws are
independent with law `ρ`. -/
theorem lintegral_logOneAddFirstSum_step {v : D → ℝ≥0} (hv : Measurable v) (m : ℕ) :
    ∫⁻ u, logOneAddFirstSum v m u ∂(Measure.infinitePi fun _ : ℕ => ρ) +
      (∫⁻ u, firstSumStep v (m + 1) u ∂(Measure.infinitePi fun _ : ℕ => ρ) +
        (∫⁻ u, (squareRatio v (m + 1) u / (m + 1 : ℕ) : ℝ≥0)
          ∂(Measure.infinitePi fun _ : ℕ => ρ)) / 2) ≤
      ∫⁻ u, logOneAddFirstSum v (m + 1) u ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  have h1 := measurable_logOneAddFirstSum hv
  have h2 := measurable_firstSumStep hv
  have h3 := measurable_squareRatio hv
  rw [div_eq_mul_inv, ← lintegral_mul_const _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_add_le_of_sum_swap_add_le m (h1 m) (by fun_prop) (h1 (m + 1)) fun u => ?_
  have h := sum_leaveOneOut_log_le (range (m + 1)) (fun i => (v (u i) : ℝ)) fun i _ => (v (u i)).2
  have hl : ∀ x : ℝ≥0, 0 ≤ Real.log (1 + x) := fun x =>
    Real.log_nonneg (le_add_of_nonneg_right x.2)
  have h4 : ∑ i ∈ range (m + 1), logOneAddFirstSum v m (u ∘ Equiv.swap i m) =
      ENNReal.ofReal (∑ i ∈ range (m + 1),
        Real.log (1 + (∑ j ∈ range (m + 1), (v (u j) : ℝ) - v (u i)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i hi => by rw [← coe_sumWithout v hi]; exact hl _]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [logOneAddFirstSum, firstSum_comp_swap _ hi, coe_sumWithout _ hi]
  have h5 : (m + 1 : ℝ≥0∞) * ((firstSumStep v (m + 1) u : ℝ≥0∞) +
      (squareRatio v (m + 1) u / (m + 1 : ℕ) : ℝ≥0) * 2⁻¹) =
        ENNReal.ofReal ((∑ j ∈ range (m + 1), (v (u j) : ℝ)) /
          (1 + ∑ j ∈ range (m + 1), (v (u j) : ℝ)) + (∑ j ∈ range (m + 1), (v (u j) : ℝ) ^ 2) /
            (1 + ∑ j ∈ range (m + 1), (v (u j) : ℝ)) ^ 2 / 2) := by
    have h6 : (m + 1 : ℝ≥0∞) * ((firstSumStep v (m + 1) u : ℝ≥0∞) +
        (squareRatio v (m + 1) u / (m + 1 : ℕ) : ℝ≥0) * 2⁻¹) =
          (((m + 1) * (firstSumStep v (m + 1) u + squareRatio v (m + 1) u / (m + 1 : ℕ) * 2⁻¹) :
            ℝ≥0) : ℝ≥0∞) := by
      rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_inv two_ne_zero]; rfl]
      push_cast
      rfl
    rw [h6, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp only [firstSumStep, squareRatio]
    push_cast
    simp only [coe_firstSum, NNReal.coe_pow]
    field_simp
  rw [h4, h5, ← ENNReal.ofReal_add (Finset.sum_nonneg fun i hi => by
    rw [← coe_sumWithout v hi]; exact hl _) (by positivity), logOneAddFirstSum, coe_firstSum,
    show (m + 1 : ℝ≥0∞) = ENNReal.ofReal (m + 1) by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one], ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [card_range, Nat.cast_add_one] at h
  linarith

/-- The step of the harmonic number: from `m` to `m + 1` draws its mean grows by at most the mean of
the common step at `m + 1`, where `v` is `0` or at least `1`. Here the draws are independent with
law `ρ`. -/
theorem lintegral_harmonicSupportSum_step {v : D → ℝ≥0} (hv : Measurable v)
    (h1 : ∀ d, v d ≠ 0 → 1 ≤ v d) (m : ℕ) :
    ∫⁻ u, harmonicSupportSum v (m + 1) u ∂(Measure.infinitePi fun _ : ℕ => ρ) ≤
      ∫⁻ u, harmonicSupportSum v m u ∂(Measure.infinitePi fun _ : ℕ => ρ) +
        ∫⁻ u, firstSumStep v (m + 1) u ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  have h2 := measurable_firstSumStep hv
  refine lintegral_le_add_of_le_sum_swap_add m (measurable_harmonicSupportSum hv m) (by fun_prop)
    (measurable_harmonicSupportSum hv (m + 1)) fun u => ?_
  set b := supportIndicator v with hb
  have hbv : firstSum b (m + 1) u ≤ firstSum v (m + 1) u := Finset.sum_le_sum fun i _ => by
    simp only [hb, supportIndicator]
    split_ifs with h
    · exact zero_le
    · exact h1 _ h
  -- one term left out
  have hterm : ∀ i ∈ range (m + 1), harmonicAfter (firstSum b (m + 1) u) ≤
      harmonicAfter (sumWithout b (m + 1) i u) + b (u i) / (1 + firstSum b (m + 1) u) := by
    intro i hi
    rw [← sumWithout_add b hi]
    by_cases h : v (u i) = 0
    · simp [hb, supportIndicator, h]
    · obtain ⟨k, hk⟩ := exists_natCast_eq_sum_supportIndicator v ((range (m + 1)).erase i) u
      have hk' : sumWithout b (m + 1) i u = k := hk
      have hb1 : b (u i) = 1 := if_neg h
      rw [hk', hb1, harmonicAfter_natCast_add_one]
      push_cast
      exact le_rfl
  have h3 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← coe_firstSum, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_add_one] at h3
  have h4 : (firstSum b (m + 1) u : ℝ) / (1 + firstSum b (m + 1) u) ≤
      firstSum v (m + 1) u / (1 + firstSum v (m + 1) u) := by
    have h5 : (firstSum b (m + 1) u : ℝ) ≤ firstSum v (m + 1) u := hbv
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h6 : (m + 1 : ℝ≥0∞) * (firstSumStep v (m + 1) u : ℝ≥0∞) =
      ENNReal.ofReal (firstSum v (m + 1) u / (1 + firstSum v (m + 1) u)) := by
    have h7 : (m + 1 : ℝ≥0∞) * (firstSumStep v (m + 1) u : ℝ≥0∞) =
        (((m + 1) * firstSumStep v (m + 1) u : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
    rw [h7, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp only [firstSumStep]
    push_cast
    field_simp
  have h8 : ∑ i ∈ range (m + 1), harmonicSupportSum v m (u ∘ Equiv.swap i m) =
      ENNReal.ofReal (∑ i ∈ range (m + 1), harmonicAfter (sumWithout b (m + 1) i u)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => harmonicAfter_nonneg _]
    exact Finset.sum_congr rfl fun i hi => by rw [harmonicSupportSum, firstSum_comp_swap _ hi]
  rw [h6, h8, ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => harmonicAfter_nonneg _)
    (by positivity), harmonicSupportSum, show (m + 1 : ℝ≥0∞) = ENNReal.ofReal (m + 1) by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one], ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The mean of the ratio of one plus the sum of `v` to one plus the number of terms where `v` is
not `0` is at most `1 + μ`, where `𝔼[v] ≤ μ·P(v ≠ 0)`. Here the draws are independent with law `ρ`.
-/
theorem lintegral_one_add_div_le {v : D → ℝ≥0} (hv : Measurable v) {μ : ℝ≥0}
    (hμ : ∫⁻ d, v d ∂ρ ≤ μ * ρ {d | v d ≠ 0}) (m : ℕ) :
    ∫⁻ u, ((1 + firstSum v m u) / (1 + firstSum (supportIndicator v) m u) : ℝ≥0)
      ∂(Measure.infinitePi fun _ : ℕ => ρ) ≤ 1 + μ := by
  set ν := Measure.infinitePi fun _ : ℕ => ρ with hν
  set b := supportIndicator v with hb
  have hbm : Measurable b := measurable_supportIndicator hv
  have hbint : ∫⁻ d, b d ∂ρ = ρ {d | v d ≠ 0} := by
    have hs : MeasurableSet {d | v d ≠ 0} := (hv (measurableSet_singleton 0)).compl
    rw [← lintegral_indicator_one hs]
    refine lintegral_congr fun d => ?_
    by_cases h : v d = 0 <;> simp [hb, supportIndicator, h]
  let K : ℕ → (ℕ → D) → ℝ≥0 := fun i u => (1 + sumWithout b m i u)⁻¹
  have hK : ∀ i, Measurable (K i) := fun i => by fun_prop
  have hKi : ∀ i u d, K i (update u i d) = K i u := fun i u d => by
    simp only [K, sumWithout_update_self]
  have h1 : ∀ u, (1 + firstSum v m u) / (1 + firstSum b m u) ≤
      1 + ∑ i ∈ range m, v (u i) * K i u := fun u => by
    rw [add_div]
    refine add_le_add (div_le_one_of_le₀ le_self_add zero_le) ?_
    rw [firstSum, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_right (inv_anti₀ (by positivity) ?_) _
    rw [← sumWithout_add b hi]
    exact add_le_add le_rfl le_self_add
  have h2 : ∀ u, ∑ i ∈ range m, b (u i) * K i u ≤ 1 := fun u => by
    have h3 : ∀ i ∈ range m, b (u i) * K i u ≤ b (u i) / firstSum b m u := fun i hi => by
      by_cases h : v (u i) = 0
      · simp [hb, supportIndicator, h]
      · have hb1 : b (u i) = 1 := if_neg h
        rw [← sumWithout_add b hi, hb1, div_eq_mul_inv, add_comm]
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.sum_div]
    exact div_self_le_one _
  calc ∫⁻ u, ((1 + firstSum v m u) / (1 + firstSum b m u) : ℝ≥0) ∂ν
      ≤ ∫⁻ u, (1 + ∑ i ∈ range m, v (u i) * K i u : ℝ≥0) ∂ν :=
        lintegral_mono fun u => ENNReal.coe_le_coe.2 (h1 u)
    _ = 1 + ∑ i ∈ range m, (∫⁻ d, v d ∂ρ) * ∫⁻ u, K i u ∂ν := by
        simp only [ENNReal.coe_add, ENNReal.ofNNReal_finsetSum]
        rw [lintegral_add_left (by fun_prop), lintegral_finsetSum _ fun i _ => by fun_prop]
        simp only [ENNReal.coe_one, lintegral_const, measure_univ, mul_one]
        exact congrArg _ (Finset.sum_congr rfl fun i _ =>
          lintegral_apply_mul ρ hv i (hK i) (hKi i))
    _ ≤ 1 + ∑ i ∈ range m, μ * ∫⁻ u, (b (u i) * K i u : ℝ≥0) ∂ν := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
        rw [hν, lintegral_apply_mul ρ hbm i (hK i) (hKi i), ← mul_assoc, hbint]
        exact mul_le_mul_left hμ _
    _ = 1 + μ * ∫⁻ u, (∑ i ∈ range m, b (u i) * K i u : ℝ≥0) ∂ν := by
        simp only [ENNReal.ofNNReal_finsetSum]
        rw [lintegral_finsetSum _ fun i _ => by fun_prop, Finset.mul_sum]
    _ ≤ 1 + μ * ∫⁻ _, 1 ∂ν := by
        gcongr with u
        exact_mod_cast h2 u
    _ = 1 + μ := by simp

/-- The two functions compared: the mean of the logarithm is at most the mean of the harmonic number
plus `log (1 + μ)`, where `𝔼[v] ≤ μ·P(v ≠ 0)`. Both sides carry one more. Here the draws are
independent with law `ρ`. -/
theorem lintegral_logOneAddFirstSum_le {v : D → ℝ≥0} (hv : Measurable v) {μ : ℝ≥0}
    (hμ : ∫⁻ d, v d ∂ρ ≤ μ * ρ {d | v d ≠ 0}) (m : ℕ) :
    ∫⁻ u, logOneAddFirstSum v m u ∂(Measure.infinitePi fun _ : ℕ => ρ) + 1 ≤
      ∫⁻ u, harmonicSupportSum v m u ∂(Measure.infinitePi fun _ : ℕ => ρ) +
        (ENNReal.ofReal (Real.log (1 + μ)) + 1) := by
  set ν := Measure.infinitePi fun _ : ℕ => ρ with hν
  have h1 := measurable_logOneAddFirstSum hv m
  have h2 := measurable_harmonicSupportSum hv m
  have hbm := measurable_supportIndicator hv
  have hpt : ∀ u, logOneAddFirstSum v m u + 1 ≤ harmonicSupportSum v m u +
      (ENNReal.ofReal (Real.log (1 + μ)) + ((1 + firstSum v m u) /
        (1 + firstSum (supportIndicator v) m u) : ℝ≥0) * ((1 + μ : ℝ≥0)⁻¹ : ℝ≥0)) := fun u => by
    set x := firstSum v m u
    obtain ⟨k, hk⟩ := exists_natCast_eq_sum_supportIndicator v (range m) u
    have hk' : firstSum (supportIndicator v) m u = k := hk
    have hlog0 : 0 ≤ Real.log (1 + (μ : ℝ)) := Real.log_nonneg (le_add_of_nonneg_right μ.2)
    have hlogx : 0 ≤ Real.log (1 + (x : ℝ)) := Real.log_nonneg (le_add_of_nonneg_right x.2)
    have hx0 : (0 : ℝ) < 1 + x := by positivity
    have hk0 : (0 : ℝ) < 1 + k := by positivity
    have hm0 : (0 : ℝ) < 1 + μ := by positivity
    have h3 := Real.log_le_sub_one_of_pos (x := (1 + (x : ℝ)) / (1 + k) * (1 + (μ : ℝ))⁻¹)
      (by positivity)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div hx0.ne' hk0.ne',
      Real.log_inv] at h3
    have h4 := log_add_one_le_harmonic k
    have h5 : (harmonic k : ℝ) ≤ harmonic (k + 1) := by
      rw [harmonic_succ]
      push_cast
      exact le_add_of_nonneg_right (by positivity)
    rw [logOneAddFirstSum, harmonicSupportSum, hk', harmonicAfter_natCast, ← ENNReal.coe_mul,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hlogx zero_le_one,
      ← ENNReal.ofReal_add hlog0 (NNReal.coe_nonneg _), ← ENNReal.ofReal_add
        (by rw [harmonic]; positivity) (add_nonneg hlog0 (NNReal.coe_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    rw [Nat.cast_add_one, add_comm (k : ℝ) 1] at h4
    linarith
  have h6 : (1 + μ : ℝ≥0∞) * ((1 + μ : ℝ≥0)⁻¹ : ℝ≥0) = 1 := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.coe_mul, mul_inv_cancel₀ (by positivity)]
  calc ∫⁻ u, logOneAddFirstSum v m u ∂ν + 1 = ∫⁻ u, (logOneAddFirstSum v m u + 1) ∂ν := by
        rw [lintegral_add_left h1]
        simp
    _ ≤ _ := lintegral_mono hpt
    _ = ∫⁻ u, harmonicSupportSum v m u ∂ν + (ENNReal.ofReal (Real.log (1 + μ)) +
          (∫⁻ u, ((1 + firstSum v m u) / (1 + firstSum (supportIndicator v) m u) : ℝ≥0) ∂ν) *
            ((1 + μ : ℝ≥0)⁻¹ : ℝ≥0)) := by
        rw [lintegral_add_left h2, lintegral_add_left measurable_const,
          lintegral_mul_const _ (by fun_prop)]
        simp
    _ ≤ _ := by
        gcongr
        refine (mul_le_mul_left (lintegral_one_add_div_le hv hμ m) _).trans h6.le

/-- **The means of the squares** `squareRatio v m / m`, over the times `m` before any `M`, sum to at
most `2·(1 + log (1 + μ))`, where `v` is `0` or at least `1` and `𝔼[v] ≤ μ·P(v ≠ 0)`. Here the draws
are independent with law `ρ`. -/
theorem sum_lintegral_squareRatio_le {v : D → ℝ≥0} (hv : Measurable v)
    (h1 : ∀ d, v d ≠ 0 → 1 ≤ v d) {μ : ℝ≥0} (hμ : ∫⁻ d, v d ∂ρ ≤ μ * ρ {d | v d ≠ 0}) (M : ℕ) :
    ∑ m ∈ range M, ∫⁻ u, (squareRatio v m u / m : ℝ≥0) ∂(Measure.infinitePi fun _ : ℕ => ρ) ≤
      2 * (1 + ENNReal.ofReal (Real.log (1 + μ))) := by
  set ν := Measure.infinitePi fun _ : ℕ => ρ with hν
  set S : ℕ → ℝ≥0∞ := fun m => ∫⁻ u, (squareRatio v m u / m : ℝ≥0) ∂ν with hS
  have key : ∀ m, (∑ k ∈ range (m + 1), S k) / 2 + ∫⁻ u, harmonicSupportSum v m u ∂ν ≤
      ∫⁻ u, logOneAddFirstSum v m u ∂ν + 1 := by
    intro m
    induction m with
    | zero =>
      simp [S, harmonicSupportSum, firstSum, logOneAddFirstSum, harmonicAfter]
    | succ m ih =>
      have ha := lintegral_logOneAddFirstSum_step (ρ := ρ) hv m
      have hb := lintegral_harmonicSupportSum_step (ρ := ρ) hv h1 m
      rw [← hν] at ha hb
      rw [sum_range_succ, ENNReal.add_div]
      calc _ ≤ (∑ k ∈ range (m + 1), S k) / 2 + S (m + 1) / 2 +
            (∫⁻ u, harmonicSupportSum v m u ∂ν + ∫⁻ u, firstSumStep v (m + 1) u ∂ν) := by gcongr
        _ = ((∑ k ∈ range (m + 1), S k) / 2 + ∫⁻ u, harmonicSupportSum v m u ∂ν) +
            (∫⁻ u, firstSumStep v (m + 1) u ∂ν + S (m + 1) / 2) := by ring
        _ ≤ (∫⁻ u, logOneAddFirstSum v m u ∂ν + 1) +
            (∫⁻ u, firstSumStep v (m + 1) u ∂ν + S (m + 1) / 2) := by gcongr
        _ = (∫⁻ u, logOneAddFirstSum v m u ∂ν +
            (∫⁻ u, firstSumStep v (m + 1) u ∂ν + S (m + 1) / 2)) + 1 := by ring
        _ ≤ _ := by gcongr
  have hH : ∫⁻ u, harmonicSupportSum v M u ∂ν ≠ ⊤ := by
    have h2 : ∀ u, harmonicSupportSum v M u ≤ ENNReal.ofReal (harmonic (M + 1)) := fun u => by
      obtain ⟨k, hk⟩ := exists_natCast_eq_sum_supportIndicator v (range M) u
      have hk' : firstSum (supportIndicator v) M u = k := hk
      have hkM : k ≤ M := by
        have : (k : ℝ≥0) ≤ M := by
          rw [← hk]
          refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
          simp only [supportIndicator]
          split_ifs <;> simp
        exact_mod_cast this
      rw [harmonicSupportSum, hk', harmonicAfter_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have : harmonic (k + 1) ≤ harmonic (M + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => by positivity
      exact_mod_cast this
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (harmonic (M + 1))) ENNReal.ofReal_ne_top
      ((lintegral_mono h2).trans ?_)
    simp
  have h3 := (key M).trans (lintegral_logOneAddFirstSum_le hv hμ M)
  rw [add_comm (∫⁻ u, harmonicSupportSum v M u ∂ν)] at h3
  have h4 := (ENNReal.add_le_add_iff_right hH).1 h3
  rw [ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top] at h4
  rw [mul_comm, add_comm 1]
  exact (Finset.sum_le_sum_of_subset (range_mono (Nat.le_succ M))).trans h4

end Logarithm

/-! ### Families of ratios carried by the same draws -/

section Families

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D} [IsProbabilityMeasure ρ]

/-- **The mean and the errors of one ratio of sums**: with `μ` the mean of `v` over the draws where
it is not `0`, the mean of the ratio at the time `M` and the means of its errors before `M` are at
most `g·𝔼[e]·(4 + 2·log (1 + μ))` in all. Here the draws are independent with law `ρ`, `e ≤ v`, `v`
is `0` or at least `1`, and the mean of `α` given the values of `e` and `v` is at most `g·v`. -/
theorem HasMeanLeGiven.lintegral_add_sum_le {e v α : D → ℝ≥0} {g : ℝ≥0∞}
    (h : HasMeanLeGiven ρ e v α g) (M : ℕ) :
    ∫⁻ u, sumRatio e v α M u ∂(Measure.infinitePi fun _ : ℕ => ρ) +
        ∑ m ∈ range M, ∫⁻ u, sumRatioError e v α m u ∂(Measure.infinitePi fun _ : ℕ => ρ) ≤
      g * (∫⁻ d, e d ∂ρ) *
        (4 + 2 * (ENNReal.log (1 + (∫⁻ d, v d ∂ρ) / ρ {d | v d ≠ 0})).toENNReal) := by
  have he := h.measurable_left
  have hv := h.measurable_right
  set ν := Measure.infinitePi fun _ : ℕ => ρ with hν
  set E := ∫⁻ d, e d ∂ρ with hE
  set μ := (∫⁻ d, v d ∂ρ) / ρ {d | v d ≠ 0} with hμ
  set l := (ENNReal.log (1 + μ)).toENNReal with hl
  have hsq : ∑ m ∈ range M, ∫⁻ u, (squareRatio v m u / m : ℝ≥0) ∂ν ≤ 2 * (1 + l) := by
    by_cases hμt : μ = ⊤
    · have : l = ⊤ := by rw [hl, hμt]; simp
      rw [this]
      simp
    · have h1 : ((μ.toNNReal : ℝ≥0) : ℝ≥0∞) = μ := ENNReal.coe_toNNReal hμt
      have h2 : ∫⁻ d, v d ∂ρ ≤ μ.toNNReal * ρ {d | v d ≠ 0} := by
        rw [h1, hμ]
        by_cases h0 : ρ {d | v d ≠ 0} = 0
        · have h3 : ∫⁻ d, (v d : ℝ≥0∞) ∂ρ = 0 := by
            rw [lintegral_eq_zero_iff (by fun_prop)]
            refine (ae_iff.2 ?_ : ∀ᵐ d ∂ρ, (v d : ℝ≥0∞) = 0)
            simpa using h0
          rw [h3]
          exact zero_le
        · rw [ENNReal.div_mul_cancel h0 (measure_ne_top _ _)]
      refine (sum_lintegral_squareRatio_le hv h.one_le h2 M).trans (le_of_eq ?_)
      rw [hl, ← h1, ← ENNReal.coe_one, ← ENNReal.coe_add, ENNReal.log_of_nnreal (by positivity)]
      simp
  have hE' : ∑ m ∈ range M, ∫⁻ u, sumRatioError e v α m u ∂ν ≤ g * (E + E * (2 * (1 + l))) := by
    refine (Finset.sum_le_sum fun m _ => h.lintegral_sumRatioError_le m).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_right (add_le_add (sum_lintegral_crossError_le he hv M) ?_) _
    refine (Finset.sum_le_sum fun m _ => lintegral_squareError_le he hv h.le h.one_le m).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_right hsq _
  refine (add_le_add (h.lintegral_sumRatio_le M) hE').trans (le_of_eq ?_)
  ring

variable {ι : Type*} [Countable ι] {e v α : ι → D → ℝ≥0} {g : ι → ℝ≥0∞}
  (h : ∀ S, HasMeanLeGiven ρ (e S) (v S) (α S) (g S))
include h

/-- **The maximal inequality of a family of ratios of sums**: for the ratios `E·A/(n·V)` of a
countable family of statistics of the same independent draws from one law, each with `e_S ≤ v_S`,
`v_S` either `0` or at least `1`, and the mean of `α_S` given the values of `e_S` and `v_S` at most
`g_S·v_S`, the level `r` times the probability that their sum reaches it at some `n` is at most
`Σ_S g_S·𝔼[e_S]·(4 + 2·log (1 + μ_S))`, `μ_S` the mean of `v_S` over the draws where it is not `0`.
-/
theorem mul_measure_exists_ge_tsum_sumRatio_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → D} (hm : ∀ i, Measurable (Y i))
    (hlaw : ∀ i, HasLaw (Y i) ρ P) (hind : iIndepFun Y P) (r : ℝ≥0∞) :
    r * P {ω | ∃ n, r ≤ ∑' S, (sumRatio (e S) (v S) (α S) n (fun i => Y i ω) : ℝ≥0∞)} ≤
      ∑' S, g S * (∫⁻ d, e S d ∂ρ) *
        (4 + 2 * (ENNReal.log (1 + (∫⁻ d, v S d ∂ρ) / ρ {d | v S d ≠ 0})).toENNReal) := by
  have he := fun S => (h S).measurable_left
  have hv := fun S => (h S).measurable_right
  have hα := fun S => (h S).measurable_statistic
  have hX : ∀ S n, Measurable (sumRatio (e S) (v S) (α S) n) := fun S n => by
    have := he S; have := hv S; have := hα S
    unfold sumRatio
    fun_prop
  have hδ : ∀ S n, Measurable (sumRatioError (e S) (v S) (α S) n) := fun S n => by
    have := he S; have := hv S; have := hα S
    unfold sumRatioError
    fun_prop
  have hXs : ∀ n, Measurable fun u => ∑' S, (sumRatio (e S) (v S) (α S) n u : ℝ≥0∞) := fun n =>
    Measurable.tsum fun S => (hX S n).coe_nnreal_ennreal
  have hY : Measurable fun ω i => Y i ω := measurable_pi_iff.2 hm
  have hmap : P.map (fun ω i => Y i ω) = Measure.infinitePi fun _ : ℕ => ρ := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hm).1 hind]
    congr 1
    funext i
    exact (hlaw i).map_eq
  have hset : MeasurableSet
      {u : ℕ → D | ∃ n, r ≤ ∑' S, (sumRatio (e S) (v S) (α S) n u : ℝ≥0∞)} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_le measurable_const (hXs n)
  have hP : P {ω | ∃ n, r ≤ ∑' S, (sumRatio (e S) (v S) (α S) n (fun i => Y i ω) : ℝ≥0∞)} =
      (Measure.infinitePi fun _ : ℕ => ρ)
        {u | ∃ n, r ≤ ∑' S, (sumRatio (e S) (v S) (α S) n u : ℝ≥0∞)} := by
    rw [← hmap, Measure.map_apply hY hset]
    rfl
  rw [hP]
  refine mul_measure_exists_ge_le_of_leaveOneOut ρ
    (δ := fun n u => ∑' S, (sumRatioError (e S) (v S) (α S) n u : ℝ≥0∞)) hXs
    (fun n => Measurable.tsum fun S => (hδ S n).coe_nnreal_ennreal)
    (fun n σ hσ u => by simp only [sumRatio_comp_perm _ _ _ hσ]) (fun n u => ?_) (fun M => ?_) r
  · rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun S => ?_
    exact_mod_cast sum_sumRatio_comp_swap_le (α S) (h S).le n u
  · simp only [lintegral_tsum fun S => (hX S _).coe_nnreal_ennreal.aemeasurable,
      lintegral_tsum fun S => (hδ S _).coe_nnreal_ennreal.aemeasurable]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun S => (h S).lintegral_add_sum_le M

/-- **The tails of a family of ratios of sums are small at all times**: where
`Σ_S g_S·𝔼[e_S]·(4 + 2·log (1 + μ_S)) < ∞`, almost surely, for every `c > 0`, the ratios outside
some finite set of indices sum to at most `c` at every `n`. Here the ratios `E·A/(n·V)` are those of
a countable family of statistics of the same independent draws from one law, each with `e_S ≤ v_S`,
`v_S` either `0` or at least `1`, and the mean of `α_S` given the values of `e_S` and `v_S` at most
`g_S·v_S`, and `μ_S` is the mean of `v_S` over the draws where it is not `0`. -/
theorem ae_exists_finset_tsum_sumRatio_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → D} (hm : ∀ i, Measurable (Y i))
    (hlaw : ∀ i, HasLaw (Y i) ρ P) (hind : iIndepFun Y P)
    (hfin : ∑' S, g S * (∫⁻ d, e S d ∂ρ) *
      (4 + 2 * (ENNReal.log (1 + (∫⁻ d, v S d ∂ρ) / ρ {d | v S d ≠ 0})).toENNReal) ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ c : ℝ≥0∞, c ≠ 0 → ∃ F : Finset ι, ∀ n,
      ∑' S : {S // S ∉ F}, (sumRatio (e S) (v S) (α S) n (fun i => Y i ω) : ℝ≥0∞) ≤ c := by
  have key : ∀ k : ℕ, ∀ᵐ ω ∂P, ∃ F : Finset ι, ∀ n, ∑' S : {S // S ∉ F},
      (sumRatio (e S) (v S) (α S) n (fun i => Y i ω) : ℝ≥0∞) < (k : ℝ≥0∞)⁻¹ := by
    intro k
    rw [ae_iff]
    push Not
    have h0 : (k : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k)
    have h1 := ENNReal.tendsto_tsum_compl_atTop_zero hfin
    refine (mul_eq_zero.1 (le_antisymm (ge_of_tendsto' h1 fun F => ?_) zero_le)).resolve_left h0
    refine le_trans (mul_le_mul_right (measure_mono ?_) _)
      (mul_measure_exists_ge_tsum_sumRatio_le (fun S : {S // S ∉ F} => h S) hm hlaw hind _)
    exact fun ω hω => (show ∀ F : Finset ι, ∃ n, (k : ℝ≥0∞)⁻¹ ≤
      ∑' S : {S // S ∉ F}, (sumRatio (e S) (v S) (α S) n (fun i => Y i ω) : ℝ≥0∞) from hω) F
  filter_upwards [ae_all_iff.2 key] with ω hω c hc
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hc
  obtain ⟨F, hF⟩ := hω k
  exact ⟨F, fun n => ((hF n).trans hk).le⟩

end Families

end MeasureTheory
