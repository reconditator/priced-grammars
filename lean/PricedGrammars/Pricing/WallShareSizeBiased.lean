/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeBiasedShares

/-!
# The wall share in a Perron direction at eigenvalue one, and the size-biased shares

Let `Q` be rows on a skeleton, `C` a cyclic component and `y` a vector on the rules that is a
right Perron vector of the block of the mean matrix `M_Q` on `C`, vanishes off `C`, and is fixed
by the whole mean matrix, `M_Q y = y`. Then the block radius `ρ(M_Q|_C)` is one, and at every rule
`R ∈ C` the wall share in the direction `y`,
`n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)`, is the share vector of the size-biased production law of `Q`
at `C` (`Skeleton.sizeBiasedShares`) when `Q` is strictly positive.

## Main results

* `Skeleton.componentRadius_eq_one_of_mulVec_eq` — a right Perron vector of the block on `C`
  that vanishes off `C` and is fixed by `M_Q` forces `ρ(M_Q|_C) = 1`.
* `Skeleton.wallShare_eq_sizeBiasedShares` — under the same hypotheses, at strictly positive
  rows `Q` and a cyclic component `C`, the wall share at every rule of `C` equals
  `sizeBiasedShares Q C`.

## Modeling decisions

* The wall share is written out as `n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)`, the sum running over every
  rule; since `y` vanishes off `C`, it is the sum over `C` that the size-biased law reads.
* "A Perron vector of the block" is `Skeleton.IsRightPerronVectorOn` together with `y = 0` off
  `C`; the radius is `Matrix.componentRadius`.

## Scope

* The rows `Q` need not be proper; strict positivity is asked only for the identification with
  the size-biased shares (where the size-biased law is defined through the block's Perron vector).
* Nothing is said at rules outside `C`.

## Tags

size-biased law, Perron vector, wall share
-/

@[expose] public section

open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A fixed Perron direction makes the block critical.** If `y` is a right Perron vector of the
block of `M_Q` on a nonempty set `C` of rules, vanishes off `C` and is fixed by `M_Q`, the block
radius is one. -/
theorem componentRadius_eq_one_of_mulVec_eq {Q : G.ProdFun} {C : Finset V} {y : V → ℝ}
    (hy : G.IsRightPerronVectorOn Q C y) (hyC : ∀ R, R ∉ C → y R = 0)
    (hMy : G.meanMatrix Q *ᵥ y = y) {R : V} (hR : R ∈ C) :
    (G.meanMatrix Q).componentRadius C = 1 := by
  have hsum : ∑ S ∈ C, G.meanMatrix Q R S * y S = y R := by
    have h := congrFun hMy R
    rw [Matrix.mulVec, dotProduct] at h
    rw [← h, ← Finset.sum_subset (Finset.subset_univ C) fun S _ hS => by rw [hyC S hS, mul_zero]]
  have h := hy.2 R hR
  rw [hsum] at h
  have hpos := hy.1 R hR
  have : ((G.meanMatrix Q).componentRadius C - 1) * y R = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · exact absurd h1 hpos.ne'

/-- **The wall share in a Perron direction is the size-biased share vector.** At strictly
positive rows `Q`, a cyclic component `C` and a right Perron vector `y` of the block of `M_Q` on
`C` that vanishes off `C` and is fixed by `M_Q`: at every rule `R ∈ C` and production `p`,
`n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)` is the size-biased share `m^sb_C(Q)_p`. -/
theorem wallShare_eq_sizeBiasedShares {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {y : V → ℝ} (hy : G.IsRightPerronVectorOn Q C y)
    (hyC : ∀ R, R ∉ C → y R = 0) (hMy : G.meanMatrix Q *ᵥ y = y) {R : V} (hR : R ∈ C)
    (p : G.Production R) :
    (G.n R : ℝ) * Q R p * (∑ S, (G.mult R p S : ℝ) * y S) / y R = G.sizeBiasedShares Q C R p := by
  rw [sizeBiasedShares, sizeBiasedLaw_eq hQ hC hy hR p,
    componentRadius_eq_one_of_mulVec_eq hy hyC hMy hR, one_mul,
    ← Finset.sum_subset (Finset.subset_univ C) fun S _ hS => by rw [hyC S hS, mul_zero]]
  ring

end Skeleton

end PricedGrammars
