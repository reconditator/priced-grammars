/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableRuleCutConstantWitness
import Mathlib.Algebra.Order.Star.Real

/-!
# Two rules, a stop and a reference: the solved charges are the only ones, and the failing values

On `R → r | ⟨S⟩`, `S → s | t` at the unit charge and unit shares, with the two rule cuts of
`PricedGrammars.Witness.CountableRuleCutConstantWitness`: the three named solved charges are the
only ones of
their pricing equations, and the two inequalities that fail are evaluated at `R`.

## Main results

* `CountableSkeleton.RuleCutConstantWitness.isSolvedCharge_oneShares_iff`,
  `CountableSkeleton.RuleCutConstantWitness.isSolvedCharge_keepRef_iff`,
  `CountableSkeleton.RuleCutConstantWitness.isSolvedCharge_keepTerminal_iff` — the solved charge of
  the grammar is `(3/5, 1/2)` and no other, that of the cut grammar keeping `⟨S⟩` and `s` is
  `(2, 1)` and no other, that of the cut grammar keeping `r` and `s` is `(1, 1)` and no other.
* `CountableSkeleton.RuleCutConstantWitness.one_add_cutOutput_yRef_mul_thetaRef`,
  `CountableSkeleton.RuleCutConstantWitness.thetaTerm_mul_one_sub_cutOutput_xSol` — the value `6`
  at `R` against the bound's `5`, and the value `9/5` at `R` against the bound's `2` at `S`.

## Modeling decisions

* The rule `R` is `false` and the rule `S` is `true`, as in `twoRules`.

## Scope

* One hand-built grammar at one charge and one choice of shares; nothing is stated on any other.

## Tags

witness, countable skeleton, rule cut, cut-output bound, solved charge, uniqueness
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleCutConstantWitness

/-- **The grammar has one solved charge**, `x = (3/5, 1/2)` at `(R, S)`. Here the grammar is the
two-rule grammar, at the unit charge and the unit shares. -/
theorem isSolvedCharge_oneShares_iff (z : Bool → ℝ≥0∞) :
    twoRules.IsSolvedCharge twoRules.unitCharge oneShares z ↔ z = xSol :=
  ⟨fun h => h.eq_of_agreeAtInfinity_of_share (exists_share_of_isPositiveCharge
    isPositiveCharge_unitCharge isUnnormalizedShares_oneShares) isSolvedCharge_xSol
      (agreeAtInfinity_bool _ _), fun h => h ▸ isSolvedCharge_xSol⟩

/-- **The cut grammar that keeps `⟨S⟩` and `s` has one solved charge**, `y = (2, 1)` at `(R, S)`.
Here the grammar is the two-rule grammar, at the unit charge and the unit shares. -/
theorem isSolvedCharge_keepRef_iff (z : Bool → ℝ≥0∞) :
    twoRules.IsSolvedCharge twoRules.unitCharge (twoRules.keptShares oneShares keepRef) z ↔
      z = yRef := by
  refine ⟨fun h => h.eq_of_agreeAtInfinity_of_share (fun R => ?_) isSolvedCharge_yRef
    (agreeAtInfinity_bool _ _), fun h => h ▸ isSolvedCharge_yRef⟩
  cases R
  · exact ⟨true, by simp [unitCharge, keptShares_apply, keepRef, oneShares]⟩
  · exact ⟨false, by simp [unitCharge, keptShares_apply, keepRef, oneShares]⟩

/-- **The cut grammar that keeps `r` and `s` has one solved charge**, `y = (1, 1)` at `(R, S)`. Here
the grammar is the two-rule grammar, at the unit charge and the unit shares. -/
theorem isSolvedCharge_keepTerminal_iff (z : Bool → ℝ≥0∞) :
    twoRules.IsSolvedCharge twoRules.unitCharge (twoRules.keptShares oneShares keepTerminal) z ↔
      z = yTerm :=
  ⟨fun h => h.eq_of_agreeAtInfinity_of_share
    (fun _ => ⟨false, by simp [unitCharge, keptShares_apply, keepTerminal, oneShares]⟩)
    isSolvedCharge_yTerm (agreeAtInfinity_bool _ _), fun h => h ▸ isSolvedCharge_yTerm⟩

/-- **Where the lower bound fails**: with `r` and `t` cut, one plus the cut output at `R` of the cut
grammar's solved charge, times the bound at `S`, is `6`, and the bound at `R` is `5`. Here the
grammar is the two-rule grammar, at the unit charge and the unit shares. -/
theorem one_add_cutOutput_yRef_mul_thetaRef :
    (1 + ∑' p, (keepRef false)ᶜ.indicator
      (twoRules.pricingOutput twoRules.unitCharge oneShares yRef false) p) * thetaRef true = 6 ∧
      thetaRef false = 5 := by
  rw [cutOutput_keepRef_false]
  refine ⟨?_, rfl⟩
  simp only [yRef, thetaRef, cond_false, cond_true]
  norm_num

/-- **Where the upper bound fails**: with `⟨S⟩` and `t` cut, the bound at `R`, times one minus the
cut output at `R` of the grammar's solved charge, is `9/5`, and the bound at `S` is `2`. Here the
grammar is the two-rule grammar, at the unit charge and the unit shares. -/
theorem thetaTerm_mul_one_sub_cutOutput_xSol :
    thetaTerm false * (1 - ∑' p, (keepTerminal false)ᶜ.indicator
      (twoRules.pricingOutput twoRules.unitCharge oneShares xSol false) p) = 9 / 5 ∧
      thetaTerm true = 2 := by
  rw [cutOutput_keepTerminal_false]
  refine ⟨?_, rfl⟩
  simp only [xSol, thetaTerm, cond_false, cond_true, div_one_add_inv_two, three_mul_one_sub]

end RuleCutConstantWitness

end CountableSkeleton

end PricedGrammars
