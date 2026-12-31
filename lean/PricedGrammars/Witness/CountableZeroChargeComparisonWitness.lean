/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComparisonAtInfinity
public import PricedGrammars.Witness.CountableDoublingOnlyWitness

/-!
# Comparison at infinity needs a production of positive charge

The comparison at infinity at shares that may vanish
(`CountableSkeleton.mul_le_of_eventually_mul_le_of_share`) and the equality of two solved charges
that agree at infinity (`CountableSkeleton.IsSolvedCharge.eq_of_agreeAtInfinity_of_share`) assume
that every rule has a production of positive charge and positive finite share. This module shows
that the positivity of the charge in that hypothesis cannot be dropped. On the rule that only
doubles, `S → ⟨S⟩⟨S⟩` (`DoublingOnlyWitness.doublingOnly`), at the zero charge and the share `2`,
the charged operator is the identity: every positive finite constant is a solved charge. The share
part of the hypothesis holds, and with one rule every comparison holds outside a finite set, yet
the solved charges `1` and `2` differ and `1·2 ≤ 1` fails.

## Main results

* `CountableSkeleton.ZeroChargeComparisonWitness.chargedPhiAtShares_eq_self` — at the zero charge
  and the share `2` the charged operator of the doubling rule fixes every vector.
* `CountableSkeleton.ZeroChargeComparisonWitness.isSolvedCharge_const` — every positive finite
  constant is a solved charge there.
* `CountableSkeleton.ZeroChargeComparisonWitness.witness_doublingOnly_zero_charge_comparison_fails`
  — the shares are unnormalised shares and every rule has a production of positive finite share,
  while not every rule has a production of positive charge and positive finite share; the
  constants `2` (a subsolution, finite) and `1` (a supersolution, positive) satisfy
  `1·2 ≤ 1` outside a finite set but not everywhere, so the conclusion of
  `CountableSkeleton.mul_le_of_eventually_mul_le_of_share` fails; the solved charges
  `1` and `2` agree at infinity and differ, so the conclusion of
  `CountableSkeleton.IsSolvedCharge.eq_of_agreeAtInfinity_of_share` fails.

## Modeling decisions

* The skeleton is the shipped one-rule doubling skeleton; the charge `fun _ _ ↦ 0` and the
  shares `fun _ _ ↦ 2` are written as literals.
* With one rule the cofinite filter is trivial, so "outside a finite set" holds of every
  comparison; this is the case where the finite set is every rule.

## Scope

* A witness on one non-productive skeleton at the zero charge; it is not an admissible grammar.
  Whether a productive witness at a charge zero on some productions exists is not treated here.

## Tags

witness, countable skeleton, comparison at infinity, agree at infinity, zero charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ZeroChargeComparisonWitness

open DoublingOnlyWitness

/-- **At the zero charge and the share `2` the charged operator of the doubling rule is the
identity**: `(2 / (0 + 2·x))⁻¹ = x`. -/
theorem chargedPhiAtShares_eq_self (x : Unit → ℝ≥0∞) :
    doublingOnly.chargedPhiAtShares (fun _ _ ↦ 0) (fun _ _ ↦ 2) x = x := by
  funext R
  have h2 : (2 : ℝ≥0∞) / (2 * x ()) = (x ())⁻¹ := by
    calc (2 : ℝ≥0∞) / (2 * x ()) = 2 * 1 / (2 * x ()) := by rw [mul_one]
      _ = 1 / x () := ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top
      _ = (x ())⁻¹ := one_div _
  simp [chargedPhiAtShares, prodCharge, h2]

/-- **Every positive finite constant is a solved charge** of the doubling rule at the zero charge
and the share `2`. -/
theorem isSolvedCharge_const {t : ℝ≥0∞} (ht : 0 < t) (htt : t ≠ ⊤) :
    doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ t) :=
  ⟨fun _ ↦ ht, fun _ ↦ htt, chargedPhiAtShares_eq_self _⟩

/-- **Some positivity of the charge is needed in the comparison at infinity.** On the doubling
rule at the zero charge and the share `2`: the shares are unnormalised shares and every rule has a
production of positive finite share, but not one of positive charge and positive finite share.
The constant `2` is a
finite subsolution and the constant `1` a positive supersolution with `1·2 ≤ 1` outside a finite
set, yet not everywhere; the constants `1` and `2` are solved charges that agree at infinity and
differ. -/
theorem witness_doublingOnly_zero_charge_comparison_fails :
    doublingOnly.IsUnnormalizedShares (fun _ _ ↦ 2) ∧
    (∀ R, ∃ q : doublingOnly.Production R,
      0 < (fun _ _ ↦ 2 : ∀ R, doublingOnly.Production R → ℝ≥0∞) R q ∧
      (fun _ _ ↦ 2 : ∀ R, doublingOnly.Production R → ℝ≥0∞) R q ≠ ⊤) ∧
    ¬ (∀ R, ∃ q : doublingOnly.Production R,
      0 < (fun _ _ ↦ 0 : ∀ R, doublingOnly.Production R → ℝ≥0) R q ∧
      0 < (fun _ _ ↦ 2 : ∀ R, doublingOnly.Production R → ℝ≥0∞) R q ∧
      (fun _ _ ↦ 2 : ∀ R, doublingOnly.Production R → ℝ≥0∞) R q ≠ ⊤) ∧
    doublingOnly.IsSubsolution (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ 2) ∧
    doublingOnly.IsSupersolution (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ 1) ∧
    (∀ᶠ R in Filter.cofinite,
      (1 : ℝ≥0∞) * (fun _ : Unit ↦ (2 : ℝ≥0∞)) R ≤ (fun _ : Unit ↦ (1 : ℝ≥0∞)) R) ∧
    ¬ (∀ R, (1 : ℝ≥0∞) * (fun _ : Unit ↦ (2 : ℝ≥0∞)) R ≤ (fun _ : Unit ↦ (1 : ℝ≥0∞)) R) ∧
    doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ 1) ∧
    doublingOnly.IsSolvedCharge (fun _ _ ↦ 0) (fun _ _ ↦ 2) (fun _ ↦ 2) ∧
    AgreeAtInfinity (fun _ : Unit ↦ (1 : ℝ≥0∞)) (fun _ ↦ 2) ∧
    (fun _ : Unit ↦ (1 : ℝ≥0∞)) ≠ fun _ ↦ 2 := by
  refine ⟨fun _ _ ↦ ⟨two_pos, ENNReal.ofNat_ne_top⟩, fun _ ↦ ⟨(), two_pos,
    ENNReal.ofNat_ne_top⟩, fun h ↦ ?_, (chargedPhiAtShares_eq_self _).ge,
    (chargedPhiAtShares_eq_self _).le,
    Filter.eventually_cofinite.mpr (Set.toFinite _), fun h ↦ ?_,
    isSolvedCharge_const one_pos ENNReal.one_ne_top,
    isSolvedCharge_const two_pos ENNReal.ofNat_ne_top, fun _ _ ↦ by simp, fun h ↦ ?_⟩
  · obtain ⟨_, h, -⟩ := h ()
    exact lt_irrefl _ h
  · have := h ()
    norm_num at this
  · have := congrFun h ()
    norm_num at this

end ZeroChargeComparisonWitness

end CountableSkeleton

end PricedGrammars
