/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The geometric filter of a sequence

The geometric filter of an input sequence `u` with factor `c` is the recursion `0` at time `0` and
`c·(previous value) + u t` at time `t + 1`, that is `Σ_{k<t} c^{t−1−k}·u k`. It is monotone in its
input and nonnegative for a nonnegative input when `c ≥ 0`, and bounded by `B/(1 − c)` for a
constant input `B ≥ 0` when `0 ≤ c < 1`. It bounds every solution of a perturbed contraction up to
the decay of the start, its square is bounded by the filter of the scaled squares when `0 ≤ c < 1`,
and for random inputs it commutes with the integral.

## Main definitions

* `Real.geomFilter` — the geometric filter.

## Main results

* `Real.geomFilter_mono`, `Real.geomFilter_nonneg`, `Real.geomFilter_const_le`.
* `Real.le_pow_mul_add_geomFilter` — a perturbed contraction `a_{t+1} ≤ c·a_t + u_t` (`c ≥ 0`)
  unrolls to `a_t ≤ c^t·a_0 + geomFilter c u t`.
* `Real.sq_geomFilter_le` — `(geomFilter c u t)² ≤ geomFilter c (u²/(1 − c)) t` for `c ∈ [0, 1)`.
* `Real.integrable_geomFilter`, `Real.integral_geomFilter`, `Real.aestronglyMeasurable_geomFilter`
  — the filter of random inputs is integrable (a.e.-strongly measurable) when the inputs are,
  and its integral is the filter of the integrals.

## Modeling decisions

* The factor `c` and the input are real; the filter is defined by recursion on the time index.
  For random inputs `u : ℕ → Ω → ℝ` it is applied pathwise, at each `ω`.

## Scope

* Only the comparison facts, the unrolling bound, the square bound and the integral identity are
  proved; no closed form is stated as a lemma.

## Tags

geometric filter, linear recursion, exponential smoothing
-/

@[expose] public section

namespace Real

/-- **The geometric filter** of an input sequence `u` with factor `c`: `0` at time `0` and
`c·(previous value) + u t` at time `t + 1`, that is `Σ_{k<t} c^{t−1−k}·u k`. -/
def geomFilter (c : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => c * geomFilter c u t + u t

section GeomFilter

variable {c : ℝ} {u v : ℕ → ℝ}

/-- The geometric filter of a nonnegative input with a nonnegative factor is nonnegative. -/
theorem geomFilter_nonneg (hc : 0 ≤ c) (hu : ∀ t, 0 ≤ u t) (t : ℕ) : 0 ≤ geomFilter c u t := by
  induction t with
  | zero => exact le_refl 0
  | succ t ih => exact add_nonneg (mul_nonneg hc ih) (hu t)

/-- The geometric filter is monotone in its input, for a nonnegative factor. -/
theorem geomFilter_mono (hc : 0 ≤ c) (h : ∀ t, u t ≤ v t) (t : ℕ) :
    geomFilter c u t ≤ geomFilter c v t := by
  induction t with
  | zero => exact le_refl 0
  | succ t ih => exact add_le_add (mul_le_mul_of_nonneg_left ih hc) (h t)

/-- The geometric filter of a constant `B ≥ 0` is at most `B/(1 − c)`, for `0 ≤ c < 1`. -/
theorem geomFilter_const_le (hc0 : 0 ≤ c) (hc1 : c < 1) {B : ℝ} (hB : 0 ≤ B) (t : ℕ) :
    geomFilter c (fun _ => B) t ≤ B / (1 - c) := by
  have h1c : 0 < 1 - c := by linarith
  induction t with
  | zero => exact div_nonneg hB h1c.le
  | succ t ih =>
    rw [geomFilter]
    calc c * geomFilter c (fun _ => B) t + B ≤ c * (B / (1 - c)) + B := by gcongr
      _ = B / (1 - c) := by field_simp; ring

/-- **Unrolling a perturbed contraction.** If `a (t + 1) ≤ c·a t + u t` with `c ≥ 0`, then
`a t ≤ c^t·a 0 + geomFilter c u t`. -/
theorem le_pow_mul_add_geomFilter {c : ℝ} {u a : ℕ → ℝ} (hc : (0 : ℝ) ≤ c)
    (h : ∀ (t : ℕ), a (t + (1 : ℕ)) ≤ c * a t + u t) (t : ℕ) : a t ≤ c ^ t * a (0 : ℕ) +
    c.geomFilter u t := by
  induction t with
  | zero => simp [Real.geomFilter]
  | succ t ih =>
    rw [Real.geomFilter, pow_succ]
    calc a (t + 1) ≤ c * a t + u t := h t
      _ ≤ c * (c ^ t * a 0 + Real.geomFilter c u t) + u t := by gcongr
      _ = c ^ t * c * a 0 + (c * Real.geomFilter c u t + u t) := by ring

/-- **The square of a geometric filter** is at most the geometric filter of the squared input
divided by `1 − c`, for `0 ≤ c < 1` (convexity of the square). -/
theorem sq_geomFilter_le {c : ℝ} {u : ℕ → ℝ} (hc0 : (0 : ℝ) ≤ c) (hc1 : c < (1 : ℝ)) (t : ℕ) :
    c.geomFilter u t ^ (2 : ℕ) ≤ c.geomFilter (fun k ↦ u k ^ (2 : ℕ) / ((1 : ℝ) - c)) t := by
  induction t with
  | zero => simp [Real.geomFilter]
  | succ t ih =>
    rw [Real.geomFilter, Real.geomFilter]
    have h1c : 0 < 1 - c := by linarith
    have key : (c * Real.geomFilter c u t + u t) ^ 2 ≤
        c * Real.geomFilter c u t ^ 2 + u t ^ 2 / (1 - c) := by
      rw [← sub_nonneg]
      have hid : c * Real.geomFilter c u t ^ 2 + u t ^ 2 / (1 - c) -
          (c * Real.geomFilter c u t + u t) ^ 2 =
          c / (1 - c) * ((1 - c) * Real.geomFilter c u t - u t) ^ 2 := by
        field_simp
        ring
      rw [hid]
      exact mul_nonneg (div_nonneg hc0 h1c.le) (sq_nonneg _)
    calc (c * Real.geomFilter c u t + u t) ^ 2 ≤ c * Real.geomFilter c u t ^ 2 + u t ^ 2 / (1 - c)
        := key
      _ ≤ c * Real.geomFilter c (fun k => u k ^ 2 / (1 - c)) t + u t ^ 2 / (1 - c) := by gcongr

open MeasureTheory in
/-- The geometric filter of integrable inputs is integrable. -/
theorem integrable_geomFilter {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {c : ℝ}
    {u : ℕ → Ω → ℝ} (hu : ∀ (k : ℕ), MeasureTheory.Integrable (u k) P) (t : ℕ) :
    MeasureTheory.Integrable (fun ω ↦ c.geomFilter (fun k ↦ u k ω) t) P := by
  induction t with
  | zero => exact integrable_zero _ _ _
  | succ t ih => exact (ih.const_mul c).add (hu t)

open MeasureTheory in
/-- The integral of the geometric filter of integrable inputs is the geometric filter of their
integrals. -/
theorem integral_geomFilter {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {c : ℝ}
    {u : ℕ → Ω → ℝ} (hu : ∀ (k : ℕ), MeasureTheory.Integrable (u k) P) (t : ℕ) : ∫ (ω : Ω),
    c.geomFilter (fun k ↦ u k ω) t ∂P = c.geomFilter (fun k ↦ ∫ (ω : Ω), u k ω ∂P) t := by
  induction t with
  | zero => simp [Real.geomFilter]
  | succ t ih =>
    simp only [Real.geomFilter]
    rw [integral_add ((Real.integrable_geomFilter hu t).const_mul c) (hu t), integral_const_mul, ih]

open MeasureTheory in
/-- The geometric filter of almost-everywhere strongly measurable inputs is almost-everywhere
strongly measurable. -/
theorem aestronglyMeasurable_geomFilter {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {c : ℝ} {u : ℕ → Ω → ℝ}
    (hu : ∀ (k : ℕ), MeasureTheory.AEStronglyMeasurable (u k) P) (t : ℕ) :
    MeasureTheory.AEStronglyMeasurable (fun ω ↦ c.geomFilter (fun k ↦ u k ω) t) P := by
  induction t with
  | zero => exact aestronglyMeasurable_const
  | succ t ih => exact (ih.const_mul c).add (hu t)

end GeomFilter

end Real
