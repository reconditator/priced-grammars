/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Mask
public import PricedGrammars.Countable.ProductiveRestriction
import PricedGrammars.Countable.FixedPointUniqueOffProductive

/-!
# Deleting productions of share zero, where every rule keeps a production

A production whose share is zero contributes `0 / γ_x(p) = 0` to the charged operator, whatever its
references. Deleting it — keeping, at every rule, a set of productions outside which every share is
zero — leaves the charged operator unchanged as a map on `[0, ∞]^V`, hence its least and greatest
fixed points, and the pricing output at every kept production. Shares with zeros (a closed share
vector, kept shares) are therefore priced as the skeleton of their support at positive shares, and
what "productive" means for them is productivity of that support skeleton.

## Main results

* `CountableSkeleton.chargedPhiAtShares_maskSub_of_eq_zero` — when every share outside the kept
  sets is zero, the charged operator of the masked skeleton at the restricted charge and shares is
  the charged operator of the skeleton; any charge, any shares.
* `CountableSkeleton.chargedLfp_maskSub_of_eq_zero`, `CountableSkeleton.gfp_maskSub_of_eq_zero` —
  the least and greatest fixed points agree.
* `CountableSkeleton.pricingOutput_maskSub` — the pricing output at a kept production is the
  skeleton's; `CountableSkeleton.pricingOutput_eq_zero_of_eq_zero` — at a production of share zero
  the pricing output is zero.
* `CountableSkeleton.eq_chargedLfp_of_isFixedPt_of_support_of_finite` — on finitely many rules with
  finitely many productions at a positive charge, at finite shares with a production of positive
  share at every rule and share scale at most one: every fixed point in `[0, ∞]^V` is the least
  fixed point, `∞` exactly at the rules that are not productive in the support skeleton, and on
  those that are, the least fixed point of the support skeleton's productive restriction.

## Modeling decisions

* Deletion is `CountableSkeleton.maskSub`: the same rules, at every rule the kept productions with
  their references. The support skeleton keeps the productions of nonzero share.
* The charge and shares on the masked skeleton are the restrictions `fun R p ↦ γ R p.1`,
  `fun R p ↦ m R p.1`; no row is rescaled.

## Scope

* Only shares that are finite are treated in the support form; a rule all of whose shares are zero
  is excluded (the masked skeleton keeps a production at every rule).

## Tags

countable skeleton, share zero, mask, support, charged operator, closed share vector
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {A : ∀ R, Set (G.Production R)}
  {hA : ∀ R, (A R).Nonempty}

/-- **Deleting productions of share zero leaves the charged operator unchanged**: when every share
outside the kept sets is zero, the charged operator of the masked skeleton at the restricted charge
and shares is the charged operator of the skeleton. -/
theorem chargedPhiAtShares_maskSub_of_eq_zero (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm0 : ∀ R p, p ∉ A R → m R p = 0) :
    ⇑((G.maskSub A hA).chargedPhiAtShares (fun R p ↦ γ R p.1) (fun R p ↦ m R p.1)) =
      ⇑(G.chargedPhiAtShares γ m) := by
  funext x R
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  congr 1
  refine tsum_subtype_eq_of_support_subset (s := A R)
    (f := fun p ↦ m R p / G.prodCharge γ x p) fun p hp ↦ ?_
  by_contra hpA
  exact hp (by simp [hm0 R p hpA])

/-- **Deleting productions of share zero leaves the least fixed point unchanged.** -/
theorem chargedLfp_maskSub_of_eq_zero (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm0 : ∀ R p, p ∉ A R → m R p = 0) :
    (G.maskSub A hA).chargedLfp (fun R p ↦ γ R p.1) (fun R p ↦ m R p.1) = G.chargedLfp γ m := by
  have h : (G.maskSub A hA).chargedPhiAtShares (fun R p ↦ γ R p.1) (fun R p ↦ m R p.1) =
      G.chargedPhiAtShares γ m := OrderHom.ext _ _ (chargedPhiAtShares_maskSub_of_eq_zero γ hm0)
  rw [chargedLfp, chargedLfp, h]

/-- **Deleting productions of share zero leaves the greatest fixed point unchanged.** -/
theorem gfp_maskSub_of_eq_zero (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm0 : ∀ R p, p ∉ A R → m R p = 0) :
    OrderHom.gfp ((G.maskSub A hA).chargedPhiAtShares (fun R p ↦ γ R p.1) (fun R p ↦ m R p.1)) =
      OrderHom.gfp (G.chargedPhiAtShares γ m) := by
  have h : (G.maskSub A hA).chargedPhiAtShares (fun R p ↦ γ R p.1) (fun R p ↦ m R p.1) =
      G.chargedPhiAtShares γ m := OrderHom.ext _ _ (chargedPhiAtShares_maskSub_of_eq_zero γ hm0)
  rw [h]

/-- The pricing output of the masked skeleton at a kept production is the skeleton's, at any
vector. -/
theorem pricingOutput_maskSub (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R : V) (p : (G.maskSub A hA).Production R) :
    (G.maskSub A hA).pricingOutput (fun R p ↦ γ R p.1) (fun R p ↦ m R p.1) x R p =
      G.pricingOutput γ m x R p.1 := rfl

/-- The pricing output at a production of share zero is zero, at any vector. -/
theorem pricingOutput_eq_zero_of_eq_zero (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (x : V → ℝ≥0∞) {R : V} {p : G.Production R}
    (hp : m R p = 0) : G.pricingOutput γ m x R p = 0 := by
  simp [pricingOutput, hp]

/-- **At shares with zeros the fixed point in `[0, ∞]^V` is unique and read on the support
skeleton**: on finitely many rules with finitely many productions at a positive charge, at finite
shares with a production of positive share at every rule and share scale at most one at every rule,
every fixed point is the least fixed point; it is `∞` exactly at the rules that are not productive
in the skeleton of the productions of positive share, and on the rules that are, it is the least
fixed point of that skeleton's productive restriction at the restricted shares. -/
theorem eq_chargedLfp_of_isFixedPt_of_support_of_finite [Finite V]
    (hrow : G.HasFiniteProductions) {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hfin : ∀ R p, m R p ≠ ⊤)
    (hne : ∀ R, ({p | m R p ≠ 0} : Set (G.Production R)).Nonempty)
    (hms : ∀ R, G.shareScale m R ≤ 1) {x : V → ℝ≥0∞} (hx : G.chargedPhiAtShares γ m x = x) :
    x = G.chargedLfp γ m ∧
      (∀ R, x R = ⊤ ↔ ¬ (G.maskSub (fun R ↦ {p | m R p ≠ 0}) hne).IsProductive R) ∧
      (fun S : {R // (G.maskSub (fun R ↦ {p | m R p ≠ 0}) hne).IsProductive R} ↦ x S.1) =
        (G.maskSub (fun R ↦ {p | m R p ≠ 0}) hne).productiveRestriction.chargedLfp
          (fun R p ↦ γ R.1 p.1.1) (fun R p ↦ m R.1 p.1.1) := by
  set H := G.maskSub (fun R ↦ {p | m R p ≠ 0}) hne
  have hm0 : ∀ R p, p ∉ {p | m R p ≠ 0} → m R p = 0 := fun R p hp ↦ by
    simpa using hp
  have hrowH : H.HasFiniteProductions := fun R ↦
    haveI := hrow R
    Subtype.finite
  have hγH : H.IsPositiveCharge fun R p ↦ γ R p.1 := fun R p ↦ hγ R p.1
  have hmH : H.IsUnnormalizedShares fun R p ↦ m R p.1 :=
    fun R p ↦ ⟨pos_iff_ne_zero.mpr p.2, hfin R p.1⟩
  have hmsH : ∀ R, H.shareScale (fun R p ↦ m R p.1) R ≤ 1 :=
    fun R ↦ (shareScale_maskSub_le m R).trans (hms R)
  have hxH : H.chargedPhiAtShares (fun R p ↦ γ R p.1) (fun R p ↦ m R p.1) x = x := by
    rw [chargedPhiAtShares_maskSub_of_eq_zero γ hm0]
    exact hx
  obtain ⟨h1, h2, h3⟩ := eq_chargedLfp_of_isFixedPt_of_finite hrowH hγH hmH hmsH hxH
  exact ⟨h1.trans (chargedLfp_maskSub_of_eq_zero γ hm0), h2, h3⟩

end CountableSkeleton

end PricedGrammars
