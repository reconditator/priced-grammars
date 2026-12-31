/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gibbs' inequality for a log-ratio sum

A log-ratio sum `∑ i, a i · log (a i / b i)` over finitely many cells, with `a` and `b` nonnegative,
`b` positive wherever `a` is nonzero and of no larger total mass than `a`, is nonnegative. This is
the log sum inequality, the finite form of Gibbs' inequality.

## Main results

* `sum_mul_log_div_nonneg` — **Gibbs' inequality**: for nonnegative `a` and `b` on a finite
  type, with `b` positive wherever `a` is nonzero and `∑ b ≤ ∑ a`, the sum
  `∑ i, a i · log (a i / b i)` is nonnegative.

## Modeling decisions

* The data are real vectors on a finite index type; nonnegativity, the support condition and
  the mass comparison are hypotheses.
* Logarithms are natural; Lean's `Real.log 0 = 0` and `x / 0 = 0` conventions make a zero cell
  of `a` contribute nothing.

## Scope

* The support condition cannot be dropped in this real-valued form: where `a i ≠ 0` and
  `b i = 0` the true term is infinite, which the convention `log 0 = 0` does not express.
* The file is one finite-sum inequality; no relative entropy of measures and no mutual
  information appears in it.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Theorem 2.7.1 (the log sum inequality).

## Tags

Gibbs inequality, relative entropy, log-sum, refinement gain
-/

@[expose] public section

open scoped BigOperators

namespace Real

/-! ### The Gibbs inequality -/

/-- **Gibbs' inequality.** For nonnegative masses `a` dominating a
nonnegative comparison `b` in total mass, and with `b` positive wherever `a`
is, the log-ratio sum is nonnegative. -/
theorem sum_mul_log_div_nonneg {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hac : ∀ i, a i ≠ 0 → 0 < b i)
    (hmass : ∑ i, b i ≤ ∑ i, a i) :
    0 ≤ ∑ i, a i * Real.log (a i / b i) := by
  have hkey : ∀ i, a i * Real.log (b i / a i) ≤ b i - a i := by
    intro i
    rcases eq_or_lt_of_le (ha i) with h0 | hpos
    · rw [← h0]
      simpa using hb i
    · have hbpos : 0 < b i := hac i (ne_of_gt hpos)
      have hlog : Real.log (b i / a i) ≤ b i / a i - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hbpos hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hpos)] at hmul
      linarith
  have hsum : ∑ i, a i * Real.log (b i / a i) ≤ ∑ i, (b i - a i) :=
    Finset.sum_le_sum fun i _ => hkey i
  rw [Finset.sum_sub_distrib] at hsum
  have hflip : ∑ i, a i * Real.log (a i / b i)
      = -∑ i, a i * Real.log (b i / a i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlog : Real.log (a i / b i) = -Real.log (b i / a i) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog]
    ring
  rw [hflip]
  linarith

variable {α β : Type*} [Fintype α] [Fintype β]

end Real
