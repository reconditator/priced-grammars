/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Countable.GreatestFixedPointAgreement
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricingMap

/-!
# The lattice of fixed points, and of solved charges on a productive skeleton under the rule floor

On a countable skeleton, at a charge and unnormalised shares, the fixed points of the charged
operator `Φ_m` form a complete lattice (the Knaster–Tarski theorem, Mathlib's complete lattice on
the fixed points of an order homomorphism), and every fixed point lies between the least and the
greatest one. This module reads that lattice in the program's terms. On a productive skeleton every
fixed point is finite, so a fixed point is a solved charge exactly when it is positive at every
rule; where the least fixed point is positive at every rule (under the positive rule floor, for
instance) the solved charges ARE the fixed points, and so form a complete lattice. The join of two
solved charges is the limit of the iterates of `Φ_m` from their rule-by-rule maximum, and it is the
least solved charge above both; the meet is the limit of the iterates from their rule-by-rule
minimum, and it is the greatest solved charge below both where the least fixed point is positive.

## Main results

* `CountableSkeleton.setOf_isSolvedCharge_eq_fixedPoints` — on a productive skeleton, at
  unnormalised shares, with the least fixed point positive at every rule, the set of solved
  charges is the set of fixed points of `Φ_m`;
  `CountableSkeleton.setOf_isSolvedCharge_eq_fixedPoints_of_hasPositiveRuleFloor` — the same under
  the positive rule floor.
* `CountableSkeleton.isLeast_iSup_iterate_sup` — for two fixed points `x`, `x'` with `x` positive
  at every rule, `⨆ n, Φ_m^n(x ⊔ x')` is the least fixed point above both; no hypothesis on the
  charge, the shares or the skeleton.
* `CountableSkeleton.isGreatest_iInf_iterate_inf` — for any two fixed points, `⨅ n, Φ_m^n(x ⊓ x')`
  is the greatest fixed point below both.
* `CountableSkeleton.coe_sup_fixedPoints`, `CountableSkeleton.coe_inf_fixedPoints` — the join and
  the meet of Mathlib's lattice of fixed points are these limits.
* `CountableSkeleton.IsSolvedCharge.isLeast_iSup_iterate_sup` — on a productive skeleton, at
  unnormalised shares, the join of two solved charges is a solved charge, the least one above both.
* `CountableSkeleton.IsSolvedCharge.isGreatest_iInf_iterate_inf` — with the least fixed point
  positive at every rule, the meet of two solved charges is a solved charge, the greatest one below
  both.

## Modeling decisions

* A solved charge is a fixed point finite and positive at every rule (`IsSolvedCharge`). On a
  productive skeleton at unnormalised shares the greatest fixed point is finite
  (`CountableSkeleton.gfp_lt_top`), so finiteness adds nothing to "fixed point"; positivity is what
  it adds, and nothing where the least fixed point is positive.
* "The limit of the iterates" is the supremum of the increasing sequence `Φ_m^n(x ⊔ x')`
  (respectively the infimum of the decreasing sequence `Φ_m^n(x ⊓ x')`) in `[0, ∞]^V`. The join
  uses the continuity of `Φ_m` from below at a rule where `Σ_p m_p/γ_y(p)` is finite, which holds
  above a fixed point positive at that rule; the meet uses the continuity from above, which holds
  at every charge and all shares. Concavity of `Φ_m` is not used.
* The lattice is the order of `[0, ∞]^V` rule by rule; Mathlib's fixed-point lattice is used as it
  stands, on `Function.fixedPoints (G.chargedPhiAtShares γ m)`.

## Scope

* Without positivity of the least fixed point the meet of two solved charges is the greatest
  fixed point below both; whether it is positive at every rule is not claimed.
* Off a productive skeleton nothing is claimed of the set of solved charges or of the join of two
  solved charges.
* The lattice is not a chain in general
  (`CountableSkeleton.SolvedChargeNotChainWitness.not_isChain_isSolvedCharge`); no witness of that
  is given in this module.

## Tags

countable skeleton, solved charge, fixed point, complete lattice, Knaster–Tarski, join, meet
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-! ### Solved charges and fixed points -/

/-- **The solved charges are the fixed points**: on a productive skeleton, at unnormalised shares,
if the least fixed point is positive at every rule, then a vector is a solved charge exactly when
the charged operator fixes it. -/
theorem setOf_isSolvedCharge_eq_fixedPoints (hG : G.Productive) (hm : G.IsUnnormalizedShares m)
    (hpos : ∀ R, 0 < G.chargedLfp γ m R) :
    {x | G.IsSolvedCharge γ m x} = Function.fixedPoints (G.chargedPhiAtShares γ m) := by
  ext x
  refine ⟨fun hx ↦ hx.fixed, fun hx ↦ ⟨fun R ↦ ?_, fun R ↦ ?_, hx⟩⟩
  · exact (hpos R).trans_le ((chargedLfp_le_and_le_gfp (G := G) hx).1 R)
  · exact (((chargedLfp_le_and_le_gfp (G := G) hx).2 R).trans_lt (gfp_lt_top hG hm R)).ne

/-- **Under the positive rule floor the solved charges are the fixed points**, on a productive
skeleton at unnormalised shares; they form Mathlib's complete lattice of fixed points. -/
theorem setOf_isSolvedCharge_eq_fixedPoints_of_hasPositiveRuleFloor (hG : G.Productive)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) :
    {x | G.IsSolvedCharge γ m x} = Function.fixedPoints (G.chargedPhiAtShares γ m) :=
  setOf_isSolvedCharge_eq_fixedPoints hG hm (chargedLfp_pos hRF)

/-! ### The join and the meet as limits of iterates -/

/-- **The join of two fixed points is the limit of the iterates from their maximum**: if `x` and
`x'` are fixed by the charged operator and `x` is positive at every rule, then
`⨆ n, Φ_m^n(x ⊔ x')` is the least fixed point above both. -/
theorem isLeast_iSup_iterate_sup {x x' : V → ℝ≥0∞} (hx : G.chargedPhiAtShares γ m x = x)
    (hx' : G.chargedPhiAtShares γ m x' = x') (hx0 : ∀ R, x R ≠ 0) :
    IsLeast {z | G.chargedPhiAtShares γ m z = z ∧ x ≤ z ∧ x' ≤ z}
      (⨆ n, (G.chargedPhiAtShares γ m)^[n] (x ⊔ x')) := by
  set f := G.chargedPhiAtShares γ m
  have hle : x ⊔ x' ≤ f (x ⊔ x') :=
    sup_le (hx.ge.trans (f.monotone le_sup_left)) (hx'.ge.trans (f.monotone le_sup_right))
  have hmono : Monotone fun n ↦ f^[n] (x ⊔ x') := f.monotone.monotone_iterate_of_le_map hle
  have hfix : f (⨆ n, f^[n] (x ⊔ x')) = ⨆ n, f^[n] (x ⊔ x') := by
    funext R
    rw [chargedPhiAtShares_iSup_apply_of_exists γ m hmono ⟨0, ?_⟩, iSup_apply]
    · have hR : Monotone fun n ↦ f^[n] (x ⊔ x') R := fun _ _ h ↦ hmono h R
      exact (iSup_congr fun n ↦ congrFun (Function.iterate_succ_apply' f n (x ⊔ x')).symm R).trans
        (hR.iSup_nat_add 1)
    · refine ne_top_of_le_ne_top (b := (x R)⁻¹) (ENNReal.inv_ne_top.mpr (hx0 R)) ?_
      have e : (x R)⁻¹ = ∑' p, m R p / G.prodCharge γ x p := by
        rw [← congrFun hx R, chargedPhiAtShares_apply, inv_inv]
      rw [e]
      exact ENNReal.tsum_le_tsum fun p ↦
        ENNReal.div_le_div_left (prodCharge_mono γ le_sup_left p) _
  refine ⟨⟨hfix, ?_, ?_⟩, fun z ⟨hz, hxz, hx'z⟩ ↦ iSup_le fun n ↦ ?_⟩
  · exact le_sup_left.trans (le_iSup (fun n ↦ f^[n] (x ⊔ x')) 0)
  · exact le_sup_right.trans (le_iSup (fun n ↦ f^[n] (x ⊔ x')) 0)
  · induction n with
    | zero => exact sup_le hxz hx'z
    | succ n ih => rw [Function.iterate_succ_apply', ← hz]; exact f.monotone ih

/-- **The meet of two fixed points is the limit of the iterates from their minimum**: for any two
fixed points `x`, `x'` of the charged operator, `⨅ n, Φ_m^n(x ⊓ x')` is the greatest fixed point
below both. No hypothesis on the charge, the shares or the skeleton. -/
theorem isGreatest_iInf_iterate_inf {x x' : V → ℝ≥0∞} (hx : G.chargedPhiAtShares γ m x = x)
    (hx' : G.chargedPhiAtShares γ m x' = x') :
    IsGreatest {z | G.chargedPhiAtShares γ m z = z ∧ z ≤ x ∧ z ≤ x'}
      (⨅ n, (G.chargedPhiAtShares γ m)^[n] (x ⊓ x')) := by
  set f := G.chargedPhiAtShares γ m
  have hle : f (x ⊓ x') ≤ x ⊓ x' :=
    le_inf ((f.monotone inf_le_left).trans hx.le) ((f.monotone inf_le_right).trans hx'.le)
  have hanti : Antitone fun n ↦ f^[n] (x ⊓ x') := f.monotone.antitone_iterate_of_map_le hle
  have hfix : f (⨅ n, f^[n] (x ⊓ x')) = ⨅ n, f^[n] (x ⊓ x') := by
    rw [chargedPhiAtShares_iInf γ m hanti]
    refine (iInf_congr fun n ↦ (Function.iterate_succ_apply' f n (x ⊓ x')).symm).trans ?_
    exact le_antisymm (le_iInf fun n ↦ (iInf_le _ n).trans (hanti n.le_succ))
      (le_iInf fun n ↦ iInf_le _ (n + 1))
  refine ⟨⟨hfix, ?_, ?_⟩, fun z ⟨hz, hzx, hzx'⟩ ↦ le_iInf fun n ↦ ?_⟩
  · exact (iInf_le (fun n ↦ f^[n] (x ⊓ x')) 0).trans inf_le_left
  · exact (iInf_le (fun n ↦ f^[n] (x ⊓ x')) 0).trans inf_le_right
  · induction n with
    | zero => exact le_inf hzx hzx'
    | succ n ih => rw [Function.iterate_succ_apply', ← hz]; exact f.monotone ih

/-- **Mathlib's join of fixed points is the limit of the iterates**: in the complete lattice of
fixed points of the charged operator, the join of `a` and `b`, with `a` positive at every rule, is
`⨆ n, Φ_m^n(a ⊔ b)`. -/
theorem coe_sup_fixedPoints (a b : Function.fixedPoints (G.chargedPhiAtShares γ m))
    (ha0 : ∀ R, (a : V → ℝ≥0∞) R ≠ 0) :
    ((a ⊔ b : Function.fixedPoints (G.chargedPhiAtShares γ m)) : V → ℝ≥0∞) =
      ⨆ n, (G.chargedPhiAtShares γ m)^[n] ((a : V → ℝ≥0∞) ⊔ b) := by
  refine ((isLeast_iSup_iterate_sup a.2 b.2 ha0).unique ?_).symm
  refine ⟨⟨(a ⊔ b).2, ?_, ?_⟩, fun z ⟨hz, haz, hbz⟩ ↦ ?_⟩
  · exact Subtype.coe_le_coe.mpr (le_sup_left (a := a) (b := b))
  · exact Subtype.coe_le_coe.mpr (le_sup_right (a := a) (b := b))
  · have h1 : a ≤ (⟨z, hz⟩ : Function.fixedPoints (G.chargedPhiAtShares γ m)) := haz
    have h2 : b ≤ (⟨z, hz⟩ : Function.fixedPoints (G.chargedPhiAtShares γ m)) := hbz
    exact (sup_le h1 h2 : a ⊔ b ≤ _)

/-- **Mathlib's meet of fixed points is the limit of the iterates**: in the complete lattice of
fixed points of the charged operator, the meet of `a` and `b` is `⨅ n, Φ_m^n(a ⊓ b)`. -/
theorem coe_inf_fixedPoints (a b : Function.fixedPoints (G.chargedPhiAtShares γ m)) :
    ((a ⊓ b : Function.fixedPoints (G.chargedPhiAtShares γ m)) : V → ℝ≥0∞) =
      ⨅ n, (G.chargedPhiAtShares γ m)^[n] ((a : V → ℝ≥0∞) ⊓ b) := by
  refine ((isGreatest_iInf_iterate_inf a.2 b.2).unique ?_).symm
  refine ⟨⟨(a ⊓ b).2, ?_, ?_⟩, fun z ⟨hz, hza, hzb⟩ ↦ ?_⟩
  · exact Subtype.coe_le_coe.mpr (inf_le_left (a := a) (b := b))
  · exact Subtype.coe_le_coe.mpr (inf_le_right (a := a) (b := b))
  · have h1 : (⟨z, hz⟩ : Function.fixedPoints (G.chargedPhiAtShares γ m)) ≤ a := hza
    have h2 : (⟨z, hz⟩ : Function.fixedPoints (G.chargedPhiAtShares γ m)) ≤ b := hzb
    exact (le_inf h1 h2 : _ ≤ a ⊓ b)

/-! ### The join and the meet of two solved charges -/

/-- **The join of two solved charges**: on a productive skeleton, at unnormalised shares, the
limit `⨆ n, Φ_m^n(x ⊔ x')` of the iterates from the maximum of two solved charges is a solved
charge, the least solved charge above both. -/
theorem IsSolvedCharge.isLeast_iSup_iterate_sup (hG : G.Productive)
    (hm : G.IsUnnormalizedShares m) {x x' : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x)
    (hx' : G.IsSolvedCharge γ m x') :
    IsLeast {z | G.IsSolvedCharge γ m z ∧ x ≤ z ∧ x' ≤ z}
      (⨆ n, (G.chargedPhiAtShares γ m)^[n] (x ⊔ x')) := by
  obtain ⟨⟨hfix, hxy, hx'y⟩, hleast⟩ :=
    CountableSkeleton.isLeast_iSup_iterate_sup hx.fixed hx'.fixed fun R ↦ (hx.pos R).ne'
  refine ⟨⟨⟨fun R ↦ (hx.pos R).trans_le (hxy R), fun R ↦ ?_, hfix⟩, hxy, hx'y⟩,
    fun z ⟨hz, hxz, hx'z⟩ ↦ hleast ⟨hz.fixed, hxz, hx'z⟩⟩
  exact (((chargedLfp_le_and_le_gfp (G := G) hfix).2 R).trans_lt (gfp_lt_top hG hm R)).ne

/-- **The meet of two solved charges**: if the least fixed point is positive at every rule, the
limit `⨅ n, Φ_m^n(x ⊓ x')` of the iterates from the minimum of two solved charges is a solved
charge, the greatest solved charge below both. -/
theorem IsSolvedCharge.isGreatest_iInf_iterate_inf {x x' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x')
    (hpos : ∀ R, 0 < G.chargedLfp γ m R) :
    IsGreatest {z | G.IsSolvedCharge γ m z ∧ z ≤ x ∧ z ≤ x'}
      (⨅ n, (G.chargedPhiAtShares γ m)^[n] (x ⊓ x')) := by
  obtain ⟨⟨hfix, hyx, hyx'⟩, hgreatest⟩ :=
    CountableSkeleton.isGreatest_iInf_iterate_inf hx.fixed hx'.fixed
  refine ⟨⟨⟨fun R ↦ (hpos R).trans_le ((chargedLfp_le_and_le_gfp (G := G) hfix).1 R),
    fun R ↦ ne_top_of_le_ne_top (hx.ne_top R) (hyx R), hfix⟩, hyx, hyx'⟩,
    fun z ⟨hz, hzx, hzx'⟩ ↦ hgreatest ⟨hz.fixed, hzx, hzx'⟩⟩

end CountableSkeleton

end PricedGrammars
