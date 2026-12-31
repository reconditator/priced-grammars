/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence
public import PricedGrammars.Witness.CountableDoublingOnlyWitness
import PricedGrammars.Countable.RuleCutKeepAllBound
import PricedGrammars.Witness.CountableZeroChargeComparisonWitness
import PricedGrammars.Witness.CountableZeroChargeUniquenessWitness

/-!
# The rule cut under uniform bounds at the zero charge: an order isomorphism, not a unique one

On the rule that only doubles, `S → ⟨S⟩⟨S⟩` (`DoublingOnlyWitness.doublingOnly`), at the zero
charge and the share `2`, with every production kept (the rule cut is the grammar), the charged
operator is the identity: the solved charges of the grammar and of the rule cut are the positive
finite vectors, and any two vectors agree at infinity. The constant `1` is an upper and a lower
cut-output bound at EVERY vector (`CountableSkeleton.isUpperCutOutputBound_univ_one`,
`CountableSkeleton.isLowerCutOutputBound_univ_one`), so the uniform bounds asked by
`CountableSkeleton.keptSharesSolvedChargeOrderIso` and the bounds asked by the two
correspondences of `PricedGrammars.Countable.RuleCutBoundTransfer` hold at every solved charge of
either side, the positive charge alone failing.

## Main results

* `CountableSkeleton.ZeroChargeUniquenessWitness.exists_orderIso_agreeAtInfinity_le_doublingOnly`
  — there, an order isomorphism from the solved charges of the grammar onto those of the rule cut
  pairs each solved charge with one that agrees with it at infinity and lies above it (the
  identity): the conclusion of `CountableSkeleton.keptSharesSolvedChargeOrderIso`,
  `CountableSkeleton.agreeAtInfinity_keptSharesSolvedChargeOrderIso` and
  `CountableSkeleton.le_keptSharesSolvedChargeOrderIso`, read as an existence, holds.
* `CountableSkeleton.ZeroChargeUniquenessWitness.witness_doublingOnly_ruleCut_uniformBound_fails` —
  every hypothesis of those statements other than a positive charge holds, with the bound `1` at
  every solved charge of either side; yet no solved charge of the grammar is the only one agreeing
  with the partner of a given one, nor of the rule cut, and another order isomorphism (halving) also
  pairs by agreement at infinity while sending the solved charge `1` below itself: the pairing by
  agreement at infinity does not determine the isomorphism, and "each solved charge at most its
  partner" fails for it.

## Modeling decisions

* The skeleton is the shipped one-rule doubling skeleton; the charge `fun _ _ ↦ 0`, the shares
  `fun _ _ ↦ 2`, the kept set `fun _ ↦ Set.univ` and the bound `fun _ ↦ 1` are literals.
* The order isomorphisms are between the subtypes of solved charges, as in
  `CountableSkeleton.keptSharesSolvedChargeOrderIso`; the halving one is built inside the proof.

## Scope

* A witness on one skeleton that is not productive
  (`CountableSkeleton.DoublingOnlyWitness.not_productive`), at the zero charge.
* This module does not refute the existence of a pairing order isomorphism with each solved charge
  at most its partner: it holds here
  (`CountableSkeleton.ZeroChargeUniquenessWitness.exists_orderIso_agreeAtInfinity_le_doublingOnly`).
  What fails is that agreement at infinity determines the partner.

## Tags

witness, countable skeleton, rule cut, order isomorphism, agree at infinity, zero charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter

namespace PricedGrammars

namespace CountableSkeleton

namespace ZeroChargeUniquenessWitness

open DoublingOnlyWitness ZeroChargeComparisonWitness

/-- At the zero charge and the share `2`, every positive finite vector is a solved charge. -/
theorem isSolvedCharge_of_pos_of_ne_top {x : Unit → ℝ≥0∞} (h0 : ∀ R, 0 < x R)
    (ht : ∀ R, x R ≠ ⊤) : doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) x :=
  ⟨h0, ht, chargedPhiAtShares_eq_self x⟩

/-- **At the zero charge the uniform-bound pairing exists**: on the doubling rule at the share
`2`, every production kept, some order isomorphism from the solved charges of the grammar onto
those of the rule cut sends each solved charge to one that agrees with it at infinity and lies
above it. -/
theorem exists_orderIso_agreeAtInfinity_le_doublingOnly :
    ∃ e : {x // doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) x} ≃o
        {y // doublingOnly.IsSolvedCharge (fun _ _ ↦ 0)
          (doublingOnly.keptShares (fun _ _ ↦ 2) (fun _ ↦ Set.univ)) y},
      (∀ x, AgreeAtInfinity (e x).1 x.1) ∧ ∀ x, x.1 ≤ (e x).1 := by
  rw [keptShares_univ]
  exact ⟨OrderIso.refl _, fun _ ↦ agreeAtInfinity_of_unit _ _, fun _ ↦ le_rfl⟩

/-- **The pairing of the rule cut under uniform bounds needs a positive charge to be determined.**
On the doubling rule at the zero charge and the share `2`, every production kept, with the bound
`1`: the charge is not positive; the shares are unnormalised; the bound is finite, tends to one, and
is an upper and a lower cut-output bound at every vector, so at every solved charge of the grammar
and of the rule cut. Yet for every vector no solved charge of the grammar is the only one agreeing
with it at infinity, nor of the rule cut; and an order isomorphism from the solved charges of the
grammar onto those of the rule cut pairs every solved charge with one that agrees with it at
infinity while some solved charge is larger than its image. -/
theorem witness_doublingOnly_ruleCut_uniformBound_fails :
    ¬ doublingOnly.IsPositiveCharge (fun _ _ ↦ 0) ∧
    doublingOnly.IsUnnormalizedShares (fun _ _ ↦ 2) ∧
    (∀ _ : Unit, (1 : ℝ≥0∞) ≠ ⊤) ∧
    Tendsto (fun _ : Unit ↦ (1 : ℝ≥0∞)) cofinite (𝓝 1) ∧
    (∀ x, doublingOnly.IsUpperCutOutputBound (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ Set.univ) x
      (fun _ ↦ 1)) ∧
    (∀ y, doublingOnly.IsLowerCutOutputBound (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ Set.univ) y
      (fun _ ↦ 1)) ∧
    (∀ y, ¬ ∃ x, ∀ x', doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) x' →
      AgreeAtInfinity x' y → x' = x) ∧
    (∀ x, ¬ ∃ y, ∀ y', doublingOnly.IsSolvedCharge (fun _ _ ↦ 0)
      (doublingOnly.keptShares (fun _ _ ↦ 2) (fun _ ↦ Set.univ)) y' →
      AgreeAtInfinity y' x → y' = y) ∧
    ∃ e : {x // doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) x} ≃o
        {y // doublingOnly.IsSolvedCharge (fun _ _ ↦ 0)
          (doublingOnly.keptShares (fun _ _ ↦ 2) (fun _ ↦ Set.univ)) y},
      (∀ x, AgreeAtInfinity (e x).1 x.1) ∧ ∃ x, ¬ x.1 ≤ (e x).1 := by
  obtain ⟨h1, h2, -, -, -, -, -, -, h9, h10, -⟩ := witness_doublingOnly_ruleCut_pairing_fails
  refine ⟨h1, h2, fun _ ↦ ENNReal.one_ne_top, tendsto_const_nhds,
    isUpperCutOutputBound_univ_one, isLowerCutOutputBound_univ_one, h9, h10, ?_⟩
  rw [keptShares_univ]
  have h2ne : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top
  have h2nt : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 two_ne_zero
  let e : {x // doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) x} ≃o
      {y // doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) y} :=
    { toFun := fun x ↦ ⟨fun R ↦ 2⁻¹ * x.1 R, isSolvedCharge_of_pos_of_ne_top
        (fun R ↦ ENNReal.mul_pos h2ne (x.2.pos R).ne')
        (fun R ↦ ENNReal.mul_ne_top h2nt (x.2.ne_top R))⟩
      invFun := fun y ↦ ⟨fun R ↦ 2 * y.1 R, isSolvedCharge_of_pos_of_ne_top
        (fun R ↦ ENNReal.mul_pos two_ne_zero (y.2.pos R).ne')
        (fun R ↦ ENNReal.mul_ne_top ENNReal.ofNat_ne_top (y.2.ne_top R))⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun R ↦ by
        simp only [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      right_inv := fun y ↦ Subtype.ext <| funext fun R ↦ by
        simp only [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      map_rel_iff' := fun {x x'} ↦ by
        change (∀ R, 2⁻¹ * x.1 R ≤ 2⁻¹ * x'.1 R) ↔ ∀ R, x.1 R ≤ x'.1 R
        simp only [ENNReal.mul_le_mul_iff_right h2ne h2nt] }
  refine ⟨e, fun _ ↦ agreeAtInfinity_of_unit _ _,
    ⟨fun _ ↦ 1, isSolvedCharge_const one_pos ENNReal.one_ne_top⟩, fun h ↦ ?_⟩
  have := h ()
  change (1 : ℝ≥0∞) ≤ 2⁻¹ * 1 at this
  rw [mul_one, ENNReal.le_inv_iff_mul_le, one_mul] at this
  norm_num at this

end ZeroChargeUniquenessWitness

end CountableSkeleton

end PricedGrammars
