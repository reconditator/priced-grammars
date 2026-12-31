/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
import PricedGrammars.Countable.FiniteSkeletonReach
import PricedGrammars.Countable.FixedPointUniqueOffProductive
import PricedGrammars.Countable.LeastFixedPoint

/-!
# A finite skeleton that need not be productive, read in the countable frame

The solved charge of a finite skeleton is real-valued and is read in the countable frame only on a
productive skeleton (`PricedGrammars.Skeleton.chargedLfp_toCountableSkeleton`). On any finite
skeleton, at a positive charge and unnormalised shares, the countable image's least
fixed point is `∞` exactly at the rules that are not productive, when the share scale is at most
one at those rules; with the share scale at most one at every rule, the image's charged operator
has one fixed point in `[0, ∞]^V`.

## Main results

* `PricedGrammars.Skeleton.chargedLfp_toCountableSkeleton_eq_top_iff` — the countable image's least
  fixed point is `∞` at a rule exactly when the rule is not productive, at share scale at most one
  at the rules that are not productive.
* `PricedGrammars.Skeleton.eq_chargedLfp_toCountableSkeleton_of_isFixedPt` — at share scale at most
  one at every rule, every fixed point in `[0, ∞]^V` of the image's charged operator is the image's
  least fixed point.

## Modeling decisions

* The image is `PricedGrammars.Skeleton.toCountableSkeleton`, with the charge
  `PricedGrammars.Skeleton.toCountableCharge` and the shares
  `PricedGrammars.Skeleton.toCountableShares` (the finite shares divided by the production count);
  the finite share scale `PricedGrammars.Skeleton.shareScale` is the image's share scale
  (`PricedGrammars.Skeleton.shareScale_toCountableShares`).

## Scope

* At a productive rule the value is finite
  (`PricedGrammars.CountableSkeleton.chargedLfp_ne_top_of_isProductive`), and on a productive
  skeleton it is the real solved charge; on a skeleton that is not productive the finite frame has
  no real-valued solved charge, and these statements live in the countable frame only.

## Tags

finite skeleton, countable skeleton, least fixed point, productive rule, bridge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The least fixed point of the countable image of a finite skeleton is `∞` exactly off the
productive rules**: at a positive charge and unnormalised shares of share scale at most one at the
rules that are not productive, on a finite skeleton that need not be productive. -/
theorem chargedLfp_toCountableSkeleton_eq_top_iff {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hs : ∀ R, ¬ G.IsProductive R → G.shareScale m R ≤ 1) (R : V) :
    (G.toCountableSkeleton).chargedLfp (G.toCountableCharge γ) (G.toCountableShares m) R =
      ⊤ ↔ ¬ G.IsProductive R := by
  rw [CountableSkeleton.chargedLfp_eq_top_iff_of_nonProductiveScale
    (isUnnormalizedShares_toCountableShares hm) (hγ.hasChargeFloor_toCountableCharge)
    (fun S hS ↦ ?_), isProductive_toCountableSkeleton_iff]
  rw [isProductive_toCountableSkeleton_iff] at hS
  rw [shareScale_toCountableShares (fun R p ↦ (hm R p).le)]
  exact ENNReal.ofReal_le_one.mpr (hs S hS)

/-- **The countable image of a finite skeleton has one fixed point in `[0, ∞]^V`**: at a positive
charge and unnormalised shares of share scale at most one at every rule, on a finite skeleton
that need not be productive, every fixed point of the image's charged operator is
its least fixed point. -/
theorem eq_chargedLfp_toCountableSkeleton_of_isFixedPt {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hs : ∀ R, G.shareScale m R ≤ 1) {x : V → ℝ≥0∞}
    (hx : (G.toCountableSkeleton).chargedPhiAtShares (G.toCountableCharge γ)
      (G.toCountableShares m) x = x) :
    x = (G.toCountableSkeleton).chargedLfp (G.toCountableCharge γ)
      (G.toCountableShares m) :=
  CountableSkeleton.eq_chargedLfp_of_isFixedPt_of_hasChargeFloor
    (isUnnormalizedShares_toCountableShares hm) (hγ.hasChargeFloor_toCountableCharge)
    (fun R ↦ (shareScale_toCountableShares (fun R p ↦ (hm R p).le) R).trans_le
      (ENNReal.ofReal_le_one.mpr (hs R))) hx

end Skeleton

end PricedGrammars
