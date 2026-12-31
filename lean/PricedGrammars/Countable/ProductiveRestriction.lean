/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SetRestriction
import PricedGrammars.Countable.GreatestFixedPointAgreement
import PricedGrammars.Countable.LeastFixedPoint

/-!
# The productive restriction of a countable skeleton

The productive restriction of a countable skeleton keeps its productive rules and, at each, the
productions that reference productive rules only. It is a productive skeleton, and the charged
operator of the skeleton, read at a vector that is `∞` at every rule that is not productive, is the
charged operator of the restriction on the productive rules. Hence, under a charge floor at
unnormalised shares of share scale at most one, the greatest and the least fixed point of the
charged operator agree on every skeleton, productive or not.

## Main definitions

* `CountableSkeleton.productiveRestriction` — the skeleton on the productive rules whose
  productions are the productions that reference productive rules only, with the same references.

## Main results

* `CountableSkeleton.productive_productiveRestriction`: the productive restriction is productive.
* `CountableSkeleton.chargedPhiAtShares_productiveRestriction`: for any charge and any shares, at
  a vector equal to `∞` at every rule that is not productive, the charged operator at a productive
  rule is that of the productive restriction at the restricted data.
* `CountableSkeleton.gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one`: under a
  charge floor, at unnormalised shares of share scale at most one at every rule, the greatest fixed
  point of the charged operator is the least fixed point, on a skeleton that need not be productive.
* `CountableSkeleton.chargedLfp_eq_top_iff_not_isProductive`: under the same hypotheses
  the least fixed point is `∞` at a rule exactly when the rule is not productive.

## Modeling decisions

* The rules of the restriction are the subtype of the productive rules, its productions the
  subtype of the productions all of whose references are productive; a production's references are
  the references of the skeleton read on the subtype (`Finsupp.comapDomain`). A charge, shares or a
  vector are restricted by composition with the two inclusions; no row is rescaled, so restricted
  shares have share scale at most the original one.
* A production with a reference at `∞` has production charge `∞` and contributes `m / ∞ = 0` to the
  charged operator, whatever its share; `CountableSkeleton.chargedPhiAtShares_productiveRestriction`
  accordingly takes no hypothesis on the shares.

## Scope

* The agreement of the two fixed points is stated under a charge floor only; the statement under
  path divergence keeps its assumption that the skeleton is productive
  (`CountableSkeleton.gfp_eq_chargedLfp_of_isPathDivergent`), and whether it can be
  dropped there is not decided here.
* The pricing output, the mean matrix and the harmonic part on the restriction are in
  `PricedGrammars/Countable/ProductiveRestrictionHarmonicPart.lean`; its derivations, their masses
  and heights, and the finishing probabilities are in
  `PricedGrammars/Countable/ProductiveRestrictionDerivations.lean`.

## Tags

countable skeleton, productive rule, charged operator, greatest fixed point, charge floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- The **productive restriction** of a countable skeleton: its productive rules, each with those
of its productions that reference productive rules only, and the same references. -/
def productiveRestriction : CountableSkeleton {R : V // G.IsProductive R} :=
  G.setRestriction {R | G.IsProductive R} (fun _ ↦ {p | ∀ S, G.mult _ p S ≠ 0 → G.IsProductive S})
    fun _ hR ↦ by
      cases hR with
      | step p h => exact ⟨p, h⟩

/-- The reference multiset of a production of the productive restriction is the one it has in the
skeleton. -/
@[simp]
theorem productiveRestriction_mult_apply (R : {R : V // G.IsProductive R})
    (p : G.productiveRestriction.Production R) (S : {R : V // G.IsProductive R}) :
    G.productiveRestriction.mult R p S = G.mult R.1 p.1 S.1 := rfl

/-- The productive restriction is a productive skeleton. -/
theorem productive_productiveRestriction : G.productiveRestriction.Productive := by
  suffices ∀ R, G.IsProductive R → ∀ h : G.IsProductive R,
      G.productiveRestriction.IsProductive ⟨R, h⟩ from fun R ↦ this R.1 R.2 R.2
  intro R hR
  induction hR with
  | step p hp ih =>
    intro h
    exact IsProductive.step (⟨p, hp⟩ : G.productiveRestriction.Production ⟨_, h⟩)
      fun S hS ↦ ih S.1 hS S.2

variable {G}

/-- The production charge of a production of the productive restriction is the production charge of
the same production in the skeleton, at the restricted charge and vector. -/
theorem prodCharge_productiveRestriction (γ : ∀ R, G.Production R → ℝ≥0) (x : V → ℝ≥0∞)
    {R : {R : V // G.IsProductive R}} (p : G.productiveRestriction.Production R) :
    G.productiveRestriction.prodCharge (fun R p ↦ γ R.1 p.1) (fun S ↦ x S.1) p =
      G.prodCharge γ x p.1 :=
  prodCharge_setRestriction (P := {R | G.IsProductive R}) (fun _ _ _ hp ↦ hp) γ x p

/-- **The charged operator of the productive restriction**: at a vector that is `∞` at every rule
that is not productive, the charged operator of the skeleton at a productive rule is the charged
operator of the productive restriction, at the restricted charge, shares and vector. -/
theorem chargedPhiAtShares_productiveRestriction (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {x : V → ℝ≥0∞}
    (hx : ∀ S, ¬ G.IsProductive S → x S = ⊤) (R : {R : V // G.IsProductive R}) :
    G.productiveRestriction.chargedPhiAtShares (fun R p ↦ γ R.1 p.1) (fun R p ↦ m R.1 p.1)
      (fun S ↦ x S.1) R = G.chargedPhiAtShares γ m x R.1 := by
  refine chargedPhiAtShares_setRestriction (P := {R | G.IsProductive R}) (fun _ _ _ hp ↦ hp) γ m R
    fun p hp ↦ ?_
  obtain ⟨S, hS, hSn⟩ : ∃ S, G.mult R.1 p S ≠ 0 ∧ ¬ G.IsProductive S := by
    by_contra h
    push Not at h
    exact hp h
  have htop : G.prodCharge γ x p = ⊤ := by
    refine top_le_iff.1 (le_trans ?_ (le_add_self.trans_eq (prodCharge_eq_tsum γ x p).symm))
    refine le_trans ?_ (ENNReal.le_tsum S)
    rw [hx S hSn, ENNReal.mul_top (by exact_mod_cast hS)]
  simp [htop]

/-- **Under a charge floor the greatest fixed point is the least, on every skeleton**: at
unnormalised shares of share scale at most one at every rule, with no assumption that the skeleton
is productive. Both fixed points are `∞` at the rules that are not productive, and on the
productive rules they are fixed points of the charged operator of the productive restriction. -/
theorem gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    OrderHom.gfp (G.chargedPhiAtShares γ m) = G.chargedLfp γ m := by
  have hxfix : G.chargedPhiAtShares γ m (G.chargedLfp γ m) = G.chargedLfp γ m :=
    OrderHom.map_lfp _
  have hyfix : G.chargedPhiAtShares γ m (OrderHom.gfp (G.chargedPhiAtShares γ m)) =
      OrderHom.gfp (G.chargedPhiAtShares γ m) := OrderHom.map_gfp _
  have hxy := (chargedLfp_le_and_le_gfp hyfix).1
  have hxtop : ∀ S, ¬ G.IsProductive S → G.chargedLfp γ m S = ⊤ := fun S hS ↦
    eq_top_of_isSupersolution_of_not_isProductive hfl hms (le_of_eq hxfix) hS
  have hytop : ∀ S, ¬ G.IsProductive S → OrderHom.gfp (G.chargedPhiAtShares γ m) S = ⊤ :=
    fun S hS ↦ top_le_iff.1 ((hxtop S hS).symm.trans_le (hxy S))
  have hm' : G.productiveRestriction.IsUnnormalizedShares fun R p ↦ m R.1 p.1 :=
    fun R p ↦ hm R.1 p.1
  have hfl' : G.productiveRestriction.HasChargeFloor fun R p ↦ γ R.1 p.1 := by
    obtain ⟨c, hc, h⟩ := hfl
    exact ⟨c, hc, fun R p ↦ h R.1 p.1⟩
  have hms' : ∀ R, G.productiveRestriction.shareScale (fun R p ↦ m R.1 p.1) R ≤ 1 := fun R ↦
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans (hms R.1)
  have heq := gfp_eq_chargedLfp_of_hasChargeFloor G.productive_productiveRestriction
    hm' hfl' hms'
  have hx' := (chargedLfp_le_and_le_gfp (G := G.productiveRestriction)
    (x := fun S ↦ G.chargedLfp γ m S.1) (funext fun R ↦
      (chargedPhiAtShares_productiveRestriction γ m hxtop R).trans
        (congrFun hxfix R.1))).1
  have hy' := (chargedLfp_le_and_le_gfp (G := G.productiveRestriction)
    (x := fun S ↦ OrderHom.gfp (G.chargedPhiAtShares γ m) S.1) (funext fun R ↦
      (chargedPhiAtShares_productiveRestriction γ m hytop R).trans
        (congrFun hyfix R.1))).2
  funext R
  by_cases hR : G.IsProductive R
  · exact le_antisymm ((hy' ⟨R, hR⟩).trans ((congrFun heq ⟨R, hR⟩).trans_le (hx' ⟨R, hR⟩)))
      (hxy R)
  · rw [hytop R hR, hxtop R hR]

/-- **Under a charge floor the least fixed point is `∞` exactly at the rules that are not
productive**, at unnormalised shares of share scale at most one at every rule. -/
theorem chargedLfp_eq_top_iff_not_isProductive {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) {R : V} :
    G.chargedLfp γ m R = ⊤ ↔ ¬ G.IsProductive R :=
  chargedLfp_eq_top_iff_of_nonProductiveScale hm hfl fun R _ ↦ hms R

end CountableSkeleton

end PricedGrammars
