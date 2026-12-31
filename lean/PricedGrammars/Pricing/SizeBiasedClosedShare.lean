/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Pricing.PricingOutput

/-!
# The closed share vector of the size-biased family at a positive fixed vector of the mean matrix

For a strictly positive law `Q` and a positive vector `v` fixed by the mean matrix, `M_Q v = v`, the
family `p ↦ n_R · Q(p|R) · Σ_S c_p(S) v_S / v_R` (the production count times the size-biased law of
`Q` at `v`) is a closed share vector: nonnegative, summing to `n_R` at every rule. This is the form
of the limit of the share-scale read-off as the scale falls to the spectral radius
(`Skeleton.tendsto_shareScaleReadOff_of_isIrreducible` in
`PricedGrammars.Pricing.SizeBiasedIrreducible`), here at any positive vector fixed by `M_Q`.

## Main results

* `Skeleton.isClosedShare_n_mul_sizeBiased_of_mulVec_eq` — strictly positive `Q`, `v > 0` with
  `M_Q v = v`: the family is a closed share vector.

## Modeling decisions

* The family vanishes at every production with no reference (the sum `Σ_S c_p(S) v_S` is then
  empty), so the statement is `Skeleton.IsClosedShare`; positivity of every share
  (`Skeleton.IsShareVector`) is not claimed.

## Scope

* Only the eigenvalue one is treated; nothing is said about uniqueness of `v`.

## Tags

size-biased law, closed share vector, eigenvector
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open scoped Matrix

/-- **The size-biased family at a fixed vector of the mean matrix is a closed share vector.** For a
strictly positive law `Q` and a positive vector `v` with `M_Q v = v`, the family
`p ↦ n_R · Q(p|R) · Σ_S c_p(S) v_S / v_R` is nonnegative and sums to `n_R` at every rule. -/
theorem isClosedShare_n_mul_sizeBiased_of_mulVec_eq {V : Type*} [Fintype V] (G : Skeleton V)
    (Q : G.ProdFun) (hQpos : G.IsPositiveLaw Q) {v : V → ℝ} (hv : ∀ R, 0 < v R)
    (hvm : G.meanMatrix Q *ᵥ v = v) :
    G.IsClosedShare fun R p => (G.n R : ℝ) * (Q R p * (∑ S, (G.mult R p S : ℝ) * v S) / v R) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (hQpos R p).le
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hv S).le)) (hv R).le)
  · have h := congrFun hvm R
    simp only [Matrix.mulVec, dotProduct, meanMatrix_apply] at h
    have key : ∑ p, Q R p * ∑ S, (G.mult R p S : ℝ) * v S = v R := by
      rw [← h]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [← Finset.mul_sum, ← Finset.sum_div, key, div_self (hv R).ne', mul_one]

end Skeleton

end PricedGrammars
