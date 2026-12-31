/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import PricedGrammars.Classical.InformationTheory.Gibbs

/-!
# The Gibbs bound on a finite type

**A probability vector cannot beat the log of a total.** Over probability vectors `q` on a finite
type, the total `H(q) + Σ_i q_i·log b_i` is at most `log (Σ_i b_i)` for positive masses `b`,
with equality exactly at `q = b / Σ b`.

## Main results

* `Real.sum_negMulLog_add_le_log_sum`,
  `Real.sum_negMulLog_add_eq_log_sum_iff` — for a
  probability row and positive masses on a finite type, the entropy-plus-linear total is
  bounded by the log of the total, attained exactly at the normalised masses (the
  `Finset.univ` case of `Real.sum_negMulLog_add_sum_mul_log_le` and
  `Real.sum_negMulLog_add_sum_mul_log_eq_iff`).

The finite log-sum-exp bound, its strict form and its equality case on an arbitrary `Finset`
are declared in `PricedGrammars.Classical.InformationTheory.Gibbs`.

## Modeling decisions

* **Probability rows as competitors.** The Gibbs bound compares any nonnegative vector summing
  to one with the normalised masses. Those vectors are competitors in an inequality, never a
  law that is built.

## Scope

Only the `Finset.univ` case of the finite bound and its equality case are stated; the bound is
stated for an arbitrary positive mass vector on a finite type.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, ch. 2.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.

## Tags

entropy, Gibbs inequality, log-sum-exp
-/

@[expose] public section

open scoped BigOperators

namespace Real

/-! ### The finite log-sum-exp bound on a finite type

The `Finset.univ` case of `Real.sum_negMulLog_add_sum_mul_log_le` and its equality case. -/

variable {ι : Type*} [Fintype ι]

/-- **The entropy of a probability vector, plus a linear total of logs, is at
most the log of the total.** For a probability vector `q` and positive masses
`b`, `Σ_i −q_i·log q_i + Σ_i q_i·log b_i ≤ log (Σ_i b_i)`.

This is Gibbs' inequality against the normalised masses `b / Σ b`, summed. -/
theorem sum_negMulLog_add_le_log_sum (q b : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i = 1) (hb : ∀ i, 0 < b i) :
    ∑ i, Real.negMulLog (q i) + ∑ i, q i * Real.log (b i) ≤ Real.log (∑ i, b i) :=
  Real.sum_negMulLog_add_sum_mul_log_le (fun i _ => hq0 i) hq1 fun i _ => hb i

/-- **The maximiser is unique.** A probability vector attains the bound exactly when it is the
normalised mass vector. Here the masses `b` are positive, and the bound is
`Σ_i −q_i·log q_i + Σ_i q_i·log b_i ≤ log (Σ_i b_i)`. -/
theorem sum_negMulLog_add_eq_log_sum_iff (q b : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i = 1) (hb : ∀ i, 0 < b i) :
    ∑ i, Real.negMulLog (q i) + ∑ i, q i * Real.log (b i) = Real.log (∑ i, b i)
      ↔ ∀ i, q i = b i / ∑ j, b j := by
  rw [Real.sum_negMulLog_add_sum_mul_log_eq_iff (fun i _ => hq0 i) hq1 fun i _ => hb i]
  simp only [Finset.mem_univ, true_imp_iff]

end Real
