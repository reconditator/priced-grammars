/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.DerivationLaw.Collision.PoweredSums

/-!
# The likelihood of pointwise-transformed rows, and the powered sum as a weighted series

The likelihood of a derivation is the product of its rows over its applications, so it commutes
with every pointwise operation on rows that is multiplicative: raising nonnegative rows to a real
power raises the likelihood to that power, and the product of two row assignments gives the
product of the two likelihoods. Read through the weighted series of a nonnegative weighted
grammar (the size transform at multiplier one), the first fact says that the powered sum
`Y_β(R) = Σ_τ P(τ)^β` is the weighted series of the powered rows `P(p|R)^β` at every order
`β ≥ 0`; and the tilted assignment of the powered rows at the vector `Y_β` (read in `ℝ`) is the
named law of the powered rows.

## Main results

* `Skeleton.Derivation.prob_rpow` — at nonnegative rows, the likelihood under the rows
  `Q(p|R)^β` is `Q(τ)^β`, at every real `β`.
* `Skeleton.Derivation.prob_mul` — the likelihood under the rows `P(p|R)·Q(p|R)` is
  `P(τ)·Q(τ)`, at all rows.
* `BranchingGap.sizeTransform_rpow_one` — at nonnegative rows and `β ≥ 0`, the size transform of
  the powered rows at multiplier one is the powered sum `Y_β`.
* `Skeleton.tiltProb_rpow_poweredSum_eq_namedRows` — at nonnegative rows and `β ≥ 0`,
  the tilted assignment of the powered rows at multiplier one and the vector `Y_β` (read in `ℝ`)
  is the named law of the powered rows (`Skeleton.namedRows` of
  `SizeTilt`).

## Modeling decisions

* **Rows are real functions on productions** (`ProdFun`); the powered rows are written out as
  `fun R p => Q R p ^ β` with the real power `Real.rpow`, so no new object is introduced.
* **The powered sum lives in `[0, ∞]`** and its terms are `ENNReal.ofReal (P(τ)) ^ β`; the order
  must be nonnegative to move the power inside `ENNReal.ofReal`, which is why the two statements
  about the powered sum carry `0 ≤ β`.
* **The vector `Y_β` is read in `ℝ` through `ENNReal.toReal`**, with its junk value `0` where
  `Y_β = ∞`; the identity with the named rows is an identity of definitions and
  holds with the same junk on both sides.
* **These are identities about likelihoods**, read off given row assignments; they describe no
  pricing operation. The powered rows are not proper rows and are not installed by anything
  here: a law named by them is reached through a share vector, as in `PoweredEscort`.

## Scope

The power statements need nonnegative rows (a negative row has no real power with the expected
product law) and, for the powered sum, a nonnegative order. Nothing here says that the powered
sum is finite or that the named rows are proper: those need finiteness and
positivity of `Y_β`, supplied elsewhere.

## Tags

likelihood, powered sum, weighted series, partition function, escort
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The likelihood under powered rows is the powered likelihood**: at nonnegative rows,
`Q^β(τ) = Q(τ)^β` at every real order. -/
theorem Derivation.prob_rpow {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (β : ℝ)
    {R : V} (τ : G.Derivation R) : τ.prob (fun R p => Q R p ^ β) = τ.prob Q ^ β := by
  rw [Derivation.prob_eq, Derivation.prob_eq]
  exact Real.multiset_prod_map_rpow τ.uses (fun q => Q q.1 q.2) (fun q _ => hQ q.1 q.2) β

/-- **The likelihood under product rows is the product of the likelihoods**:
`(P·Q)(τ) = P(τ)·Q(τ)`. -/
theorem Derivation.prob_mul (P Q : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.prob (fun R p => P R p * Q R p) = τ.prob P * τ.prob Q := by
  rw [Derivation.prob_eq, Derivation.prob_eq, Derivation.prob_eq]
  exact Multiset.prod_map_mul

end Skeleton

namespace BranchingGap

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The powered sum is the weighted series of the powered rows**: at nonnegative rows and a
nonnegative order, `Σ_τ Q^β(τ) = Y_β`. -/
theorem sizeTransform_rpow_one {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {β : ℝ}
    (hβ : 0 ≤ β) (R : V) :
    sizeTransform G (fun R p => Q R p ^ β) 1 R = G.poweredSum Q β R := by
  rw [sizeTransform_one, poweredSum_eq]
  refine tsum_congr fun τ => ?_
  rw [Derivation.prob_rpow hQ, ENNReal.ofReal_rpow_of_nonneg (Derivation.prob_nonneg hQ τ) hβ]

end BranchingGap

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The tilted powered rows at the powered sums are the named rows of the powered weights**: at
nonnegative rows and a nonnegative order, `Q^β(p|R)·Π_S Y_β(S)^{c_p(S)}/Y_β(R)` is the
named law of the weights `Q^β`. -/
theorem tiltProb_rpow_poweredSum_eq_namedRows {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {β : ℝ} (hβ : 0 ≤ β) :
    G.tiltProb (fun R p => Q R p ^ β) 1 (fun S => (G.poweredSum Q β S).toReal)
      = G.namedRows (fun R p => Q R p ^ β) := by
  have h : (fun S => (G.poweredSum Q β S).toReal)
      = fun S => (BranchingGap.sizeTransform G (fun R p => Q R p ^ β) 1 S).toReal := by
    funext S
    rw [BranchingGap.sizeTransform_rpow_one hQ hβ]
  rw [h]
  rfl

end Skeleton

end PricedGrammars
