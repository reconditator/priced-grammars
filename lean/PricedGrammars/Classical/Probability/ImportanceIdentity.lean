/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The importance identity on a countable set

On a countable set with measurable points, a law `P` is read from draws of another law `Q`
through the point-mass ratio `P{x} / Q{x}`: wherever `Q` charges every point at which the
statistic and `P` are both nonzero, the mean of the statistic under `P` is the mean under `Q` of
the statistic times the ratio. At the conditional law `Q = P(· | A)` the ratio is the mass
`P(A)` on the points of `A` that `P` charges, and both the mean and the sample mean of a
statistic supported on `A` are read with that constant ratio.

## Main results

* `MeasureTheory.lintegral_eq_lintegral_mul_singleton_div` — for `Q` finite and `f ≥ 0` with
  `Q{x} ≠ 0` wherever `f(x)·P{x} ≠ 0`: `∫⁻ f dP = ∫⁻ f·(P{x}/Q{x}) dQ`.
* `MeasureTheory.integral_eq_integral_mul_singleton_div` — for `P`, `Q` finite and `f` real and
  bounded with `Q{x} ≠ 0` wherever `f(x) ≠ 0` and `P{x} ≠ 0`: `∫ f dP = ∫ f·(P{x}/Q{x}) dQ`, the
  ratio read in `ℝ`.
* `ProbabilityTheory.cond_singleton_of_mem` — `P(· | A){x} = P(A)⁻¹·P{x}` for `x ∈ A`.
* `ProbabilityTheory.singleton_div_cond_singleton` — `P{x} / P(· | A){x} = P(A)` for `x ∈ A`
  with `P{x} ≠ 0`, `P` finite.
* `ProbabilityTheory.cond_singleton_ne_zero` — `P(· | A){x} ≠ 0` for `x ∈ A` with `P{x} ≠ 0`,
  `P` finite.
* `ProbabilityTheory.lintegral_indicator_mul_singleton_div_cond` — for `P` finite:
  `∫⁻ 1_A·f·(P{x}/P(·|A){x}) dP(·|A) = P(A)·∫⁻ f dP(·|A)` (no hypothesis on `A`).
* `ProbabilityTheory.sum_indicator_mul_singleton_div_cond` — for `P` finite and draws
  `x_i ∈ A` with `P{x_i} ≠ 0`: the sample mean of `1_A·f·(P/P(·|A))` is `P(A)` times
  the sample mean of `f`.
* `ProbabilityTheory.cond_importance_reading` — the four statements on the conditional law
  together, for a finite `P` and any event `A`.

## Modeling decisions

* The ratio `P{x} / Q{x}` is taken in `[0, ∞]`, with `0/0 = 0` and `a/0 = ⊤` for `a ≠ 0`; the
  domination hypotheses keep the second case out of every mean.
* The conditional law is Mathlib's `ProbabilityTheory.cond` (the zero measure on a null event).
* The sample mean of `N` values is their sum divided by `N` in `[0, ∞]` (`0` at `N = 0`).

## Scope

* Only countable sets with measurable points are treated: every identity is a sum over points.
  The general change of measure through a Radon–Nikodym derivative is Mathlib's and is not used.
* The real form assumes the statistic bounded and both measures finite; unbounded integrable
  statistics are not treated.

## Tags

importance sampling, change of measure, likelihood ratio, conditional law
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace MeasureTheory

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **The importance identity in `[0, ∞]`**: on a countable set with measurable points, for a
finite `Q` charging every point where `f·P` is nonzero, the mean of `f ≥ 0` under `P` is the mean
under `Q` of `f` times the point-mass ratio `P{x} / Q{x}`. -/
theorem lintegral_eq_lintegral_mul_singleton_div (Q P : Measure T) [IsFiniteMeasure Q]
    (f : T → ℝ≥0∞) (hf : ∀ x, f x * P {x} ≠ 0 → Q {x} ≠ 0) :
    ∫⁻ x, f x ∂P = ∫⁻ x, f x * (P {x} / Q {x}) ∂Q := by
  rw [lintegral_countable', lintegral_countable']
  refine tsum_congr fun x => ?_
  by_cases h : f x * P {x} = 0
  · rcases mul_eq_zero.1 h with h | h <;> simp [h]
  · rw [mul_assoc, ENNReal.div_mul_cancel (hf x h) (measure_ne_top _ _)]

/-- **The importance identity for a bounded real statistic**: on a countable set with
measurable points, for finite `P`, `Q` and a bounded `f` with `Q{x} ≠ 0` wherever `f(x) ≠ 0` and
`P{x} ≠ 0`, the mean of `f` under `P` is the mean under `Q` of `f` times the point-mass ratio
`P{x} / Q{x}` read in `ℝ`. -/
theorem integral_eq_integral_mul_singleton_div (Q P : Measure T) [IsFiniteMeasure Q]
    [IsFiniteMeasure P] (f : T → ℝ) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    (hf : ∀ x, f x ≠ 0 → P {x} ≠ 0 → Q {x} ≠ 0) :
    ∫ x, f x ∂P = ∫ x, f x * (P {x} / Q {x}).toReal ∂Q := by
  obtain ⟨C, hC⟩ := hfb
  have hfP : Integrable f P :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hdom : ∀ x, ‖f x‖ₑ * P {x} ≠ 0 → Q {x} ≠ 0 := fun x h =>
    hf x (enorm_ne_zero.1 (left_ne_zero_of_mul h)) (right_ne_zero_of_mul h)
  have hgQ : Integrable (fun x => f x * (P {x} / Q {x}).toReal) Q := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
      ((lintegral_eq_lintegral_mul_singleton_div Q P (fun x => ‖f x‖ₑ) hdom).symm.trans_lt
        hfP.2)
    rw [enorm_mul]
    gcongr
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  rw [integral_countable hfP, integral_countable hgQ]
  refine tsum_congr fun x => ?_
  simp only [measureReal_def, smul_eq_mul]
  by_cases h0 : f x = 0
  · simp [h0]
  by_cases hP : P {x} = 0
  · simp [hP]
  have key : (P {x} / Q {x}).toReal * (Q {x}).toReal = (P {x}).toReal := by
    rw [← ENNReal.toReal_mul, ENNReal.div_mul_cancel (hf x h0 hP) (measure_ne_top _ _)]
  rw [← key]
  ring

end MeasureTheory

namespace ProbabilityTheory

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  (μ : Measure T) {A : Set T}

/-- The conditional law given `A` charges a point of `A` with its mass divided by the mass of
`A`. -/
theorem cond_singleton_of_mem {x : T} (hx : x ∈ A) : μ[|A] {x} = (μ A)⁻¹ * μ {x} := by
  rw [cond_apply A.to_countable.measurableSet, Set.inter_singleton_of_mem hx]

/-- The conditional law given `A` charges no point outside `A`. -/
theorem cond_singleton_of_not_mem {x : T} (hx : x ∉ A) : μ[|A] {x} = 0 := by
  rw [cond_apply A.to_countable.measurableSet, Set.inter_singleton_eq_empty.2 hx,
    measure_empty, mul_zero]

variable [IsFiniteMeasure μ]

/-- **The importance weight at the conditional law is the mass of the event**: for a finite
`μ` and a point `x ∈ A` with `μ{x} ≠ 0`, `μ{x} / μ(· | A){x} = μ(A)`. -/
theorem singleton_div_cond_singleton {x : T} (hx : x ∈ A) (hμx : μ {x} ≠ 0) :
    μ {x} / μ[|A] {x} = μ A := by
  have hA : μ A ≠ 0 := fun h => hμx (measure_mono_null (Set.singleton_subset_iff.2 hx) h)
  rw [cond_singleton_of_mem μ hx, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inr hμx), inv_inv, mul_comm,
    mul_comm (μ A), ← mul_assoc, ENNReal.mul_inv_cancel hμx (measure_ne_top _ _), one_mul]

/-- For a finite `μ`, the conditional law given `A` charges every point of `A` that `μ`
charges. -/
theorem cond_singleton_ne_zero {x : T} (hx : x ∈ A) (hμx : μ {x} ≠ 0) : μ[|A] {x} ≠ 0 := by
  rw [cond_singleton_of_mem μ hx]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hμx

/-- **The conditional mean read through the importance weight**: for a finite `μ`, the mean
under `μ(· | A)` of `1_A·f` times the point-mass ratio `μ{x} / μ(· | A){x}` is `μ(A)` times the
mean of `f` under `μ(· | A)`. -/
theorem lintegral_indicator_mul_singleton_div_cond (f : T → ℝ≥0∞) :
    ∫⁻ x, A.indicator f x * (μ {x} / μ[|A] {x}) ∂μ[|A] = μ A * ∫⁻ x, f x ∂μ[|A] := by
  rw [lintegral_countable', lintegral_countable', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases hc : μ[|A] {x} = 0
  · simp [hc]
  have hx : x ∈ A := by
    by_contra hx
    exact hc (cond_singleton_of_not_mem μ hx)
  have hμx : μ {x} ≠ 0 := by
    intro h
    exact hc (by rw [cond_singleton_of_mem μ hx, h, mul_zero])
  rw [Set.indicator_of_mem hx, singleton_div_cond_singleton μ hx hμx]
  ring

/-- **The sample mean read through the importance weight**: for a finite `μ` and draws
`x_0, …, x_{N-1}` in `A` charged by `μ`, the sample mean of `1_A·f` times the point-mass
ratio `μ{x} / μ(· | A){x}` is `μ(A)` times the sample mean of `f`. -/
theorem sum_indicator_mul_singleton_div_cond (f : T → ℝ≥0∞) {N : ℕ} (xs : Fin N → T)
    (hxs : ∀ i, xs i ∈ A ∧ μ {xs i} ≠ 0) :
    (∑ i, A.indicator f (xs i) * (μ {xs i} / μ[|A] {xs i})) / (N : ℝ≥0∞) =
      μ A * ((∑ i, f (xs i)) / (N : ℝ≥0∞)) := by
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Set.indicator_of_mem (hxs i).1, singleton_div_cond_singleton μ (hxs i).1 (hxs i).2,
    mul_comm]

/-- **The conditional law read through the importance weight.** For a finite `μ` and an event
`A`: the point-mass ratio `μ{x} / μ(· | A){x}` is `μ(A)` at every point of `A` charged by `μ`;
every statistic `f ≥ 0` vanishing off `A` has `μ(· | A){x} ≠ 0` wherever `f(x)·μ{x} ≠ 0`; the
mean under `μ(· | A)` of `1_A·f` times the ratio is `μ(A)` times the conditional mean of `f`; and
the sample mean of `1_A·f` times the ratio, over draws in `A` charged by `μ`, is `μ(A)` times the
sample mean of `f`. -/
theorem cond_importance_reading :
    (∀ x ∈ A, μ {x} ≠ 0 → μ {x} / μ[|A] {x} = μ A) ∧
    (∀ f : T → ℝ≥0∞, (∀ x, f x ≠ 0 → x ∈ A) → ∀ x, f x * μ {x} ≠ 0 → μ[|A] {x} ≠ 0) ∧
    (∀ f : T → ℝ≥0∞,
      ∫⁻ x, A.indicator f x * (μ {x} / μ[|A] {x}) ∂μ[|A] = μ A * ∫⁻ x, f x ∂μ[|A]) ∧
    (∀ (f : T → ℝ≥0∞) {N : ℕ} (xs : Fin N → T), (∀ i, xs i ∈ A ∧ μ {xs i} ≠ 0) →
      (∑ i, A.indicator f (xs i) * (μ {xs i} / μ[|A] {xs i})) / (N : ℝ≥0∞) =
        μ A * ((∑ i, f (xs i)) / (N : ℝ≥0∞))) :=
  ⟨fun _ hx hμx => singleton_div_cond_singleton μ hx hμx,
    fun _ hf x h => cond_singleton_ne_zero μ (hf x (left_ne_zero_of_mul h))
      (right_ne_zero_of_mul h),
    lintegral_indicator_mul_singleton_div_cond μ,
    fun f _ xs hxs => sum_indicator_mul_singleton_div_cond μ f xs hxs⟩

end ProbabilityTheory
