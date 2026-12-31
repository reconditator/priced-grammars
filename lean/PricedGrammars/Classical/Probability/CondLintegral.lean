/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Conditional means of a finite measure

Identities and bounds for the conditional mean `𝔼_μ[f | A] = ∫⁻ f ∂(cond μ A)` of a nonnegative
function under a finite measure: multiplied by the mass of the event it is the restricted integral;
a lower bound on the mass bounds the mean through the conditional mean; and the mean of a
natural-valued size at or beyond a level `L`, multiplied out, is the full mean minus the mean below
`L`. Conditioning on the preimage of a measurable set commutes with the pushforward.

## Main results

* `MeasureTheory.lintegral_cond_mul_measure` — `𝔼_μ[f | A]·μ(A) = ∫_A f dμ`.
* `MeasureTheory.mul_lintegral_cond_le` — `a ≤ μ(A) → a·𝔼_μ[f | A] ≤ 𝔼_μ f`.
* `MeasureTheory.lintegral_cond_mul_measure_eq_sub` — `𝔼_μ[sz | sz ≥ L]·μ(sz ≥ L) =
  𝔼_μ sz − 𝔼_μ[sz; sz < L]` on a countable space with measurable singletons.
* `MeasureTheory.Integrable.cond` — a function integrable under a measure is integrable under its
  conditioning on any set.
* `ProbabilityTheory.map_cond_preimage` — for every measure `μ`, a measurable map `f` and a
  measurable set `s`, `(μ[|f ⁻¹' s]).map f = (μ.map f)[|s]`.

## Modeling decisions

* Means are lower Lebesgue integrals in `[0, ∞]`, and the conditional measure is Mathlib's
  `ProbabilityTheory.cond` (the zero measure on a null event, where both sides of the identities
  vanish).

## Scope

* The conditional means are treated for finite measures and nonnegative functions only; the
  subtraction in the identity at or beyond `L` is truncated subtraction in `[0, ∞]`, exact because
  the subtracted term is at most `L` times a finite mass. The pushforward identity and the
  integrability under conditioning need neither.

## Tags

conditional expectation, conditional measure, lower Lebesgue integral
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace MeasureTheory

variable {T : Type*} [MeasurableSpace T]

/-- **The conditional mean times the mass of the event is the restricted integral**:
`𝔼_μ[f | A] · μ(A) = ∫_A f dμ` for a finite measure, in `[0, ∞]`, with Mathlib's conditional
measure (the zero measure on a null event, where both sides vanish). -/
theorem lintegral_cond_mul_measure (μ : Measure T) [IsFiniteMeasure μ] (A : Set T)
    (f : T → ℝ≥0∞) :
    (∫⁻ x, f x ∂(ProbabilityTheory.cond μ A)) * μ A = ∫⁻ x in A, f x ∂μ := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure]
  rcases eq_or_ne (μ A) 0 with h | h
  · rw [h, Measure.restrict_eq_zero.2 h, lintegral_zero_measure, mul_zero]
  · rw [smul_eq_mul, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h (measure_ne_top _ _),
      one_mul]

/-- **A mass floor bounds the mean through the conditional mean**: if `a ≤ μ(A)` then
`a · 𝔼_μ[f | A] ≤ 𝔼_μ f`, for a finite measure and every `f ≥ 0`. -/
theorem mul_lintegral_cond_le (μ : Measure T) [IsFiniteMeasure μ] {A : Set T} {a : ℝ≥0∞}
    (ha : a ≤ μ A) (f : T → ℝ≥0∞) :
    a * ∫⁻ x, f x ∂(ProbabilityTheory.cond μ A) ≤ ∫⁻ x, f x ∂μ :=
  calc a * ∫⁻ x, f x ∂(ProbabilityTheory.cond μ A)
      ≤ (∫⁻ x, f x ∂(ProbabilityTheory.cond μ A)) * μ A := by
        rw [mul_comm]; gcongr
    _ = ∫⁻ x in A, f x ∂μ := lintegral_cond_mul_measure μ A f
    _ ≤ ∫⁻ x, f x ∂μ := setLIntegral_le_lintegral A f

variable [MeasurableSingletonClass T] [Countable T]

/-- **The mean size at or beyond `L`, multiplied out**: for a finite measure on a countable set with
a size `sz`, `𝔼_μ[sz | sz ≥ L] · μ(sz ≥ L) = 𝔼_μ sz − 𝔼_μ[sz; sz < L]`, in `[0, ∞]` (the subtracted
term is at most `L·μ(T)`, which is finite, so the identity holds when the mean is infinite, both
sides then `⊤`). -/
theorem lintegral_cond_mul_measure_eq_sub (μ : Measure T) [IsFiniteMeasure μ] (sz : T → ℕ)
    (L : ℕ) :
    (∫⁻ x, (sz x : ℝ≥0∞) ∂(ProbabilityTheory.cond μ {x | L ≤ sz x})) * μ {x | L ≤ sz x} =
      ∫⁻ x, (sz x : ℝ≥0∞) ∂μ - ∫⁻ x in {x | sz x < L}, (sz x : ℝ≥0∞) ∂μ := by
  have hc : {x | L ≤ sz x}ᶜ = {x | sz x < L} := by ext x; simp
  have hfin : ∫⁻ x in {x | sz x < L}, (sz x : ℝ≥0∞) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in {x | sz x < L}, (L : ℝ≥0∞) ∂μ) ?_ ?_
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) (measure_ne_top _ _)
    · refine setLIntegral_mono measurable_const fun x hx => ?_
      exact_mod_cast (le_of_lt hx)
  rw [lintegral_cond_mul_measure, ← lintegral_add_compl (μ := μ) _ (MeasurableSet.of_discrete :
    MeasurableSet {x | L ≤ sz x}), hc, ENNReal.add_sub_cancel_right hfin]

end MeasureTheory

namespace ProbabilityTheory

/-- **A function integrable under a measure is integrable under its conditioning** on any set `s`.
-/
theorem _root_.MeasureTheory.Integrable.cond {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {f : α → E} {μ : Measure α} (hf : Integrable f μ) (s : Set α) :
    Integrable f (μ[|s]) := by
  by_cases h : μ s = 0
  · rw [cond_eq_zero_of_meas_eq_zero h]
    exact integrable_zero_measure
  · exact hf.restrict.smul_measure (ENNReal.inv_ne_top.2 h)

/-- Conditioning on the preimage of a measurable set commutes with the pushforward. -/
theorem map_cond_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ[|f ⁻¹' s]).map f = (μ.map f)[|s] := by
  rw [cond, cond, Measure.map_smul, ← Measure.restrict_map hf hs, Measure.map_apply hf hs]

end ProbabilityTheory
