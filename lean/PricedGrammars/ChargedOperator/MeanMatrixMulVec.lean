/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.Skeleton.GrammarSkeleton

/-!
# The mean matrix applied to a vector

The mean matrix `M[R,S] = Σ_p P(p|R)·c_p(S)` of a production function `P` (`Skeleton.meanMatrix`)
applied to a vector `x`, written production by production:
`(M·x)(R) = Σ_p P(p|R)·Σ_S c_p(S)·x(S)`.

## Main results

* `Skeleton.mulVec_meanMatrix_apply` — the formula above, for every finite skeleton, every
  production function and every real vector; no hypothesis on the production function.

## Modeling decisions

* **The assignment is a production function.** `P` is any value of `Skeleton.ProdFun` (a charge,
  shares, rows); no sign or normalisation is assumed. The statement is phrased through
  `Skeleton.ProdFun`, which is why it sits after `PricedGrammars.Skeleton.GrammarSkeleton` rather
  than beside the definition of the mean matrix in `PricedGrammars.ChargedOperator.Moments`.

## Scope

An unfolding identity only: nothing about the spectrum, the powers or the Neumann series of the
mean matrix is stated here.

## Tags

mean matrix, production function, matrix-vector product
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

/-- The mean matrix of a production function `Q` applied to a vector `x`, production by production.
-/
theorem mulVec_meanMatrix_apply {W : Type*} [Fintype W] (H : Skeleton W)
    (Q : H.ProdFun) (x : W → ℝ) (R : W) :
    (H.meanMatrix Q).mulVec x R = ∑ p : H.Production R, Q R p * ∑ S, (H.mult R p S : ℝ) * x S := by
  rw [Matrix.mulVec, dotProduct]
  simp only [meanMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring

end Skeleton

end PricedGrammars
