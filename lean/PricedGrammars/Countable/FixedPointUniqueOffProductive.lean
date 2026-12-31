/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ProductiveRestriction
import PricedGrammars.Countable.GreatestFixedPointAgreement
import PricedGrammars.Countable.Merge
import PricedGrammars.Countable.ProductiveRestrictionHarmonicPart

/-!
# Under a charge floor and share scale at most one there is one fixed point in `[0, ∞]`

On a countable skeleton that need not be productive, the charged operator under a charge floor at
unnormalised shares of share scale at most one at every rule has exactly one fixed point in
`[0, ∞]^V`: every fixed point lies between the least and the greatest, which agree. On finitely
many rules with finitely many productions at a positive charge the floor holds, and the one fixed
point is `∞` exactly at the rules that are not productive and, on the productive rules, the least
fixed point of the productive restriction at the restricted shares (not renormalised).

## Main results

* `CountableSkeleton.eq_chargedLfp_of_isFixedPt_of_hasChargeFloor` — under a charge floor, at
  unnormalised shares of share scale at most one at every rule, every fixed point in `[0, ∞]^V`
  is the least fixed point; no productive skeleton.
* `CountableSkeleton.eq_chargedLfp_of_isFixedPt_of_finite` — on finitely many rules with finitely
  many productions, at a positive charge and unnormalised shares of share scale at most one: every
  fixed point is the least, `∞` exactly off the productive rules, and on the productive rules the
  productive restriction's least fixed point at the restricted shares.

## Modeling decisions

* A fixed point is any `x : V → ℝ≥0∞` with `Φ_m(x) = x`; values `∞` are allowed. A solved charge
  is such a fixed point finite and positive everywhere; the statements here are about all of them.
* The restricted shares on the productive restriction are the composition with the inclusions,
  as in `CountableSkeleton.productiveRestriction`; no row is rescaled.

## Scope

* Uniqueness is stated with the share scale at most one at EVERY rule (the agreement of the
  greatest and least fixed points on the productive restriction reads it there); whether it can be
  weakened at the productive rules is not decided here. Without the share scale at most one at a
  rule that is not productive, or without a charge floor, the fixed point is not unique:
  `PricedGrammars.Witness.CountableFixedPointUniquenessWitness`.
* The convergence of the iterates from zero to the least fixed point, at every rule and with no
  productive skeleton, is `CountableSkeleton.tendsto_iterate_zero_chargedLfp` (under the positive
  rule floor (RF)); it is not restated here.

## Tags

countable skeleton, charged operator, fixed point, uniqueness, productive rule, share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Uniqueness of the fixed point -/

/-- **Under a charge floor the charged operator has one fixed point in `[0, ∞]^V`**, at unnormalised
shares of share scale at most one at every rule, on every countable skeleton, productive or not:
every fixed point lies between the least and the greatest fixed point, and the two agree. -/
theorem eq_chargedLfp_of_isFixedPt_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) {x : V → ℝ≥0∞} (hx : G.chargedPhiAtShares γ m x = x) :
    x = G.chargedLfp γ m :=
  le_antisymm
    ((chargedLfp_le_and_le_gfp hx).2.trans_eq
      (gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one hm hfl hms))
    (chargedLfp_le_and_le_gfp hx).1

/-- **On finitely many rules the fixed point in `[0, ∞]^V` is unique, infinite exactly off the
productive rules, and on the productive rules the restriction's least fixed point**: with finitely
many productions at every rule, at a positive charge and unnormalised shares of share scale at most
one at every rule, on a skeleton that need not be productive. The restriction is read at the
restricted shares, not renormalised. -/
theorem eq_chargedLfp_of_isFixedPt_of_finite [Finite V] (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, G.shareScale m R ≤ 1) {x : V → ℝ≥0∞} (hx : G.chargedPhiAtShares γ m x = x) :
    x = G.chargedLfp γ m ∧ (∀ R, x R = ⊤ ↔ ¬ G.IsProductive R) ∧
      (fun S : {R // G.IsProductive R} ↦ x S.1) =
        G.productiveRestriction.chargedLfp (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1) := by
  have hfl := IsPositiveCharge.hasChargeFloor_of_finite hrow hγ
  have hxl := eq_chargedLfp_of_isFixedPt_of_hasChargeFloor hm hfl hms hx
  have htop : ∀ R, G.chargedLfp γ m R = ⊤ ↔ ¬ G.IsProductive R := fun _ ↦
    chargedLfp_eq_top_iff_not_isProductive hm hfl hms
  refine ⟨hxl, fun R ↦ hxl ▸ htop R, ?_⟩
  rw [hxl, chargedLfp_productiveRestriction γ m fun S hS ↦ (htop S).2 hS]

end CountableSkeleton

end PricedGrammars
