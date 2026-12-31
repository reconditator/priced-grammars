/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.Star.Real

/-!
# Interval enclosures of `−t ln t` and of a signed linear reading

For an interval `[a, b] ⊆ [0, 1]`, the least value of `t ↦ −t ln t` on it is the smaller of the
end values (by concavity) and the greatest is its value at the point of `[a, b]` nearest `1/e`.
Both ends close onto `−t ln t` when `a` and `b` tend to `t`. A linear reading `Σ q·g` of a row
`q` that lies entrywise between `lo` and `hi` is enclosed by splitting `g` into its positive and
negative parts.

## Main definitions

* `Real.negMulLogLo`, `Real.negMulLogHi` — the lower and upper ends of `−t ln t` on `[a, b]`.

## Main results

* `Real.negMulLogLo_le_negMulLog` — for `0 ≤ a ≤ t ≤ b`, `negMulLogLo a b ≤ −t ln t`.
* `Real.tendsto_negMulLogLo_negMulLogHi` — both ends tend to `−t ln t` when `a → t` and `b → t`.
* `Real.sum_signed_row_enclosure` — `Σ (lo·g⁺ − hi·g⁻) ≤ Σ q·g ≤ Σ (hi·g⁺ − lo·g⁻)` for
  `lo ≤ q ≤ hi` entrywise.

## Modeling decisions

* `negMulLogHi a b` is defined by a clamp, `−t ln t` at `max a (min b e⁻¹)`; it is the greatest
  value on `[a, b]` when `0 ≤ a ≤ b`. The enclosure of a signed reading needs no sign
  condition on `lo`, `q`, `hi` or `g`.

## Scope

* This module proves the lower enclosure `negMulLogLo a b ≤ −t ln t` and the closing of both
  ends; the upper inequality `−t ln t ≤ negMulLogHi a b` is not stated here. It is
  `Real.negMulLog_le_of_mem_Icc` (module
  `PricedGrammars.Classical.InformationTheory.NegMulLogBounds`), for `0 ≤ a` and
  `t ∈ [a, b]`, with no upper bound on `b`.

## Tags

entropy, negMulLog, interval enclosure, concavity
-/

@[expose] public section

noncomputable section

namespace Real

/-- The **least value of `-t ln t` on `[a, b] ⊆ [0, 1]`**: the smaller end value, by
concavity. -/
def negMulLogLo (a b : ℝ) : ℝ := min (Real.negMulLog a) (Real.negMulLog b)

open Filter in
open scoped Matrix Topology in
/-- **The lower end of `−t ln t` on an interval** is below every value on it: for
`0 ≤ a ≤ t ≤ b`, `negMulLogLo a b ≤ −t ln t`, by concavity. -/
theorem negMulLogLo_le_negMulLog {a b t : ℝ} (ha : (0 : ℝ) ≤ a) (hat : a ≤ t) (htb : t ≤ b) :
    Real.negMulLogLo a b ≤ t.negMulLog :=
  Real.concaveOn_negMulLog.min_le_of_mem_Icc ha (ha.trans (hat.trans htb)) ⟨hat, htb⟩

open Filter in
open scoped Matrix Topology in
/-- **A signed row reading under row bounds.** For entrywise bounds `lo ≤ q ≤ hi` and any
numbers `g` (either sign), `Σ (lo·g⁺ − hi·g⁻) ≤ Σ q·g ≤ Σ (hi·g⁺ − lo·g⁻)`, with
`g⁺ = max g 0` and `g⁻ = max (−g) 0`. -/
theorem sum_signed_row_enclosure {α : Type*} [Fintype α] {lo q hi g : α → ℝ}
    (hlo : ∀ (a : α), lo a ≤ q a) (hhi : ∀ (a : α), q a ≤ hi a) : ∑ a, (lo a * Max.max (g a) (0 : ℝ)
    - hi a * Max.max (-g a) (0 : ℝ)) ≤ ∑ a, q a * g a ∧ ∑ a, q a * g a ≤ ∑ a, (hi a * Max.max (g a)
    (0 : ℝ) - lo a * Max.max (-g a) (0 : ℝ)) := by
  have e : ∀ a, q a * g a = q a * max (g a) 0 - q a * max (-g a) 0 := fun a => by
    rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]
  refine ⟨Finset.sum_le_sum fun a _ => ?_, Finset.sum_le_sum fun a _ => ?_⟩ <;> rw [e a]
  · exact sub_le_sub (mul_le_mul_of_nonneg_right (hlo a) (le_max_right _ _))
      (mul_le_mul_of_nonneg_right (hhi a) (le_max_right _ _))
  · exact sub_le_sub (mul_le_mul_of_nonneg_right (hhi a) (le_max_right _ _))
      (mul_le_mul_of_nonneg_right (hlo a) (le_max_right _ _))

/-- The **greatest value of `-t ln t` on `[a, b]`, for `0 ≤ a ≤ b`**: its value at the point of
`[a, b]` nearest `1/e`. -/
def negMulLogHi (a b : ℝ) : ℝ := Real.negMulLog (max a (min b (Real.exp (-1))))

open Filter in
open scoped Matrix Topology in
/-- **The ends of `−t ln t` close.** If `a i → t` and `b i → t` along a filter, then
`negMulLogLo (a i) (b i)` and `negMulLogHi (a i) (b i)` both tend to `−t ln t`. -/
theorem tendsto_negMulLogLo_negMulLogHi {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {t : ℝ}
    (ha : Filter.Tendsto a l (nhds t)) (hb : Filter.Tendsto b l (nhds t)) : Filter.Tendsto (fun i
        ↦ Real.negMulLogLo
    (a i) (b i)) l (nhds t.negMulLog) ∧ Filter.Tendsto (fun i ↦ Real.negMulLogHi
    (a i) (b i)) l (nhds t.negMulLog) := by
  have hc := Real.continuous_negMulLog.tendsto t
  refine ⟨?_, ?_⟩
  · have h := (hc.comp ha).min (hc.comp hb)
    rw [min_self] at h
    exact h
  · have h : Tendsto (fun i => max (a i) (min (b i) (Real.exp (-1)))) l
        (𝓝 (max t (min t (Real.exp (-1))))) := ha.max (hb.min tendsto_const_nhds)
    rw [max_eq_left (min_le_left _ _)] at h
    exact hc.comp h

end Real
