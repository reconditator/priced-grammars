/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A term at most the weighted average, for series in `[0, ∞]`

For weights `w` with a finite positive total and values `f` in `[0, ∞]`, if the weighted sum
`Σ_a w(a) f(a)` is at most `c Σ_a w(a)` with `c` finite, then some index of positive weight has
`f(a) ≤ c`: a weighted average is not below every value it averages.

## Main results

* `ENNReal.exists_ne_zero_le_of_tsum_mul_le` — the statement above, over any index type.

## Modeling decisions

* Values in `[0, ∞]`, with no summability hypothesis on `f`; the weights have a finite positive
  total and the bound `c` is finite.

## Scope

* The finite-sum form is Mathlib's `ENNReal.exists_le_of_sum_le`; this is the series form, with a
  weight.

## Tags

weighted average, series, extended nonnegative reals
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

/-- **Some value of positive weight is at most the weighted average**: for weights of finite
positive total and a finite `c` with `Σ_a w(a) f(a) ≤ c Σ_a w(a)`, some `a` has `w(a) ≠ 0` and
`f(a) ≤ c`. -/
theorem exists_ne_zero_le_of_tsum_mul_le {α : Type*} {w f : α → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hw0 : ∑' a, w a ≠ 0) (hw : ∑' a, w a ≠ ⊤) (h : ∑' a, w a * f a ≤ c * ∑' a, w a) :
    ∃ a, w a ≠ 0 ∧ f a ≤ c := by
  by_contra hne
  push Not at hne
  obtain ⟨a₀, ha₀⟩ : ∃ a, w a ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hw0 (ENNReal.tsum_eq_zero.mpr h')
  have hle : ∀ a, w a * c ≤ w a * f a := fun a => by
    rcases eq_or_ne (w a) 0 with h0 | h0
    · simp [h0]
    · gcongr
      exact (hne a h0).le
  have hlt : w a₀ * c < w a₀ * f a₀ :=
    ENNReal.mul_lt_mul_right ha₀ (ne_top_of_le_ne_top hw (ENNReal.le_tsum a₀)) (hne a₀ ha₀)
  have hfin : ∑' a, w a * c ≠ ⊤ := by
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hw hc
  have hsum := ENNReal.tsum_lt_tsum hfin hle hlt
  rw [ENNReal.tsum_mul_right, mul_comm] at hsum
  exact absurd h (not_le.mpr hsum)

end ENNReal
