/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import PricedGrammars.Countable.RuleCutSolvedChargeCorrespondence
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Logic.Equiv.PartialEquiv
import PricedGrammars.Countable.RuleCutBoundTransfer

/-!
# The rule cut's constant: neither cut-output bound carries with the same constant

A bound `θ` of the cut productions' output, read at a solved charge of one side of the rule cut,
carries to the partner on the other side with the constant `e^(θ−1)`
(`CountableSkeleton.isLowerCutOutputBound_of_isUpperCutOutputBound`,
`CountableSkeleton.isUpperCutOutputBound_of_isLowerCutOutputBound`). This module shows that the
constant cannot be `θ` itself, in either direction, on one two-rule grammar `R → r | ⟨S⟩`,
`S → s | t` at the unit charge and unit shares, whose solved charge is `x = (3/5, 1/2)`:

* `W1` cuts `r` and `t`. The cut grammar's solved charge is `y = (2, 1)`, and `θ = (5, 2)` is an
  upper cut-output bound at `x`, but not a lower cut-output bound at `y`: at `R`,
  `(1 + c_y(R))·θ(S) = 3·2 = 6 > 5`.
* `W2` cuts `⟨S⟩` and `t`. The cut grammar's solved charge is `y = (1, 1)`, and `θ = (3, 2)` is a
  lower cut-output bound at `y`, but not an upper cut-output bound at `x`: at `R`,
  `θ(R)·(1 − c_x(R)) = 3·(1 − 2/5) = 9/5 < 2 = θ(S)`.

Every hypothesis of the transfer is checked on each: a positive charge, unnormalised shares, the
two solved charges, `x ≤ y ≤ θ·x`, `θ` finite and tending to one along the rules (the rules are
finite), the two solved charges agreeing at infinity, and the bound on the side it starts from.

## Main definitions

* `CountableSkeleton.RuleCutConstantWitness.twoRules` — the skeleton `R → r | ⟨S⟩`, `S → s | t`.
* `CountableSkeleton.RuleCutConstantWitness.oneShares` — the unit shares.
* `CountableSkeleton.RuleCutConstantWitness.keepRef`,
  `CountableSkeleton.RuleCutConstantWitness.keepTerminal` — the kept sets of `W1` and `W2`.
* `CountableSkeleton.RuleCutConstantWitness.xSol`, `CountableSkeleton.RuleCutConstantWitness.yRef`,
  `CountableSkeleton.RuleCutConstantWitness.yTerm` — the three solved charges.
* `CountableSkeleton.RuleCutConstantWitness.thetaRef`,
  `CountableSkeleton.RuleCutConstantWitness.thetaTerm` — the two bounds.

## Main results

* `CountableSkeleton.RuleCutConstantWitness.witness_keepRef_isUpperCutOutputBound_not_isLower` —
  `W1`: every hypothesis of the transfer from the grammar to the cut grammar holds, `θ` is an
  upper cut-output bound at `x`, it is not a lower cut-output bound at `y`, and `e^(θ−1)` is.
* `CountableSkeleton.RuleCutConstantWitness.witness_keepTerminal_isLowerCutOutputBound_not_isUpper`
  — `W2`: the mirror, from the cut grammar to the grammar.

## Modeling decisions

* **Rules and productions are booleans**, as in `twoRules`'s docstring. The cut-output bounds are
  the library's `CountableSkeleton.IsUpperCutOutputBound` and
  `CountableSkeleton.IsLowerCutOutputBound`, read at the solved charge of their own side.
* On two rules the cofinite filter is trivial, so agreement at infinity and `θ → 1` along the
  rules hold for every vector; the partner the transfer produces is therefore the solved charge
  named here, by the uniqueness half of the transfer.

## Scope

* This module is a witness: one hand-built grammar at the unit charge and unit shares.
* That no constant below `e^(θ−1)` carries, in either direction, is proved in other modules
  (`CountableSkeleton.RuleCutSharpConstantWitness.exists_isUpperCutOutputBound_lt`,
  `CountableSkeleton.RuleCutReverseConstantWitness.exists_isLowerCutOutputBound_lt`).

## Tags

witness, countable skeleton, rule cut, cut-output bound, solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleCutConstantWitness

/-- **Two rules** `R → r | ⟨S⟩` and `S → s | t`: the rule `R` is `false`, `S` is `true`; at `R`
the production `false` is `r` and `true` is `⟨S⟩`; at `S` the production `false` is `s` and
`true` is `t`. -/
abbrev twoRules : CountableSkeleton Bool where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult v := match v with
    | false => fun b => if b then Finsupp.single true 1 else 0
    | true => fun _ => 0

/-- **The unit shares**: share `1` at every production. -/
def oneShares : ∀ R, twoRules.Production R → ℝ≥0∞ := fun _ _ => 1

/-- The sum of a function over the productions of a rule of the two-rule grammar is the sum of its
two values. -/
theorem tsum_twoRules {R : Bool} (f : twoRules.Production R → ℝ≥0∞) :
    ∑' b, f b = f false + f true := by
  change ∑' b : Bool, f b = _
  rw [tsum_fintype, add_comm]
  exact Fintype.sum_bool f

/-- The production charge of `r` is `1`. Here the grammar is the two-rule grammar and the charge the
unit charge. -/
theorem prodCharge_false_false (x : Bool → ℝ≥0∞) :
    twoRules.prodCharge twoRules.unitCharge x (R := false) false = 1 := by
  simp [prodCharge, unitCharge]

/-- The production charge of `⟨S⟩` at a vector `x` is `1 + x(S)`. Here the grammar is the two-rule
grammar and the charge the unit charge. -/
theorem prodCharge_false_true (x : Bool → ℝ≥0∞) :
    twoRules.prodCharge twoRules.unitCharge x (R := false) true = 1 + x true := by
  simp [prodCharge, unitCharge]

/-- The production charge of either production of `S` is `1`. Here the grammar is the two-rule
grammar and the charge the unit charge. -/
theorem prodCharge_true (x : Bool → ℝ≥0∞) (b : Bool) :
    twoRules.prodCharge twoRules.unitCharge x (R := true) b = 1 := by
  simp [prodCharge, unitCharge]

/-- The only reference of the two-rule grammar is `R → S`. -/
theorem refs_iff {R S : Bool} : twoRules.Refs R S ↔ R = false ∧ S = true := by
  constructor
  · rintro ⟨p, hp⟩
    cases R <;> cases p <;> cases S <;> simp_all
  · rintro ⟨rfl, rfl⟩
    exact ⟨true, by simp⟩

/-- The pricing output of `r` at `R`, priced at a vector `x`, is `x(R)`. Here the grammar is the
two-rule grammar, at the unit charge and the unit shares. -/
theorem pricingOutput_false_false (x : Bool → ℝ≥0∞) :
    twoRules.pricingOutput twoRules.unitCharge oneShares x false false = x false := by
  rw [pricingOutput_apply, prodCharge_false_false]
  simp [oneShares]

/-- The pricing output of `⟨S⟩` at `R`, priced at a vector `x`, is `x(R)/(1 + x(S))`. Here the
grammar is the two-rule grammar, at the unit charge and the unit shares. -/
theorem pricingOutput_false_true (x : Bool → ℝ≥0∞) :
    twoRules.pricingOutput twoRules.unitCharge oneShares x false true = x false / (1 + x true) := by
  rw [pricingOutput_apply, prodCharge_false_true]
  simp [oneShares]

/-- The pricing output of either production of `S`, priced at a vector `x`, is `x(S)`. Here the
grammar is the two-rule grammar, at the unit charge and the unit shares. -/
theorem pricingOutput_true (x : Bool → ℝ≥0∞) (b : Bool) :
    twoRules.pricingOutput twoRules.unitCharge oneShares x true b = x true := by
  rw [pricingOutput_apply, prodCharge_true]
  simp [oneShares]

/-- The kept sets of `W1`: `⟨S⟩` at `R`, `s` at `S`. -/
def keepRef : ∀ R, Set (twoRules.Production R) := fun v => cond v {false} {true}

/-- The kept sets of `W2`: `r` at `R`, `s` at `S`. -/
def keepTerminal : ∀ R, Set (twoRules.Production R) := fun _ => {false}

/-- The cut output of `W1` at `R`, priced at a vector `x`, is `x(R)`. Here the grammar is the
two-rule grammar, at the unit charge and the unit shares. -/
theorem cutOutput_keepRef_false (x : Bool → ℝ≥0∞) :
    ∑' p, (keepRef false)ᶜ.indicator
      (twoRules.pricingOutput twoRules.unitCharge oneShares x false) p = x false := by
  rw [tsum_twoRules]
  simp [keepRef, pricingOutput_false_false]

/-- The cut output of `W1` at `S`, priced at a vector `x`, is `x(S)`. Here the grammar is the
two-rule grammar, at the unit charge and the unit shares. -/
theorem cutOutput_keepRef_true (x : Bool → ℝ≥0∞) :
    ∑' p, (keepRef true)ᶜ.indicator
      (twoRules.pricingOutput twoRules.unitCharge oneShares x true) p = x true := by
  rw [tsum_twoRules]
  simp [keepRef, pricingOutput_true]

/-- The cut output of `W2` at `R`, priced at a vector `x`, is `x(R)/(1 + x(S))`. Here the grammar is
the two-rule grammar, at the unit charge and the unit shares. -/
theorem cutOutput_keepTerminal_false (x : Bool → ℝ≥0∞) :
    ∑' p, (keepTerminal false)ᶜ.indicator
      (twoRules.pricingOutput twoRules.unitCharge oneShares x false) p =
      x false / (1 + x true) := by
  rw [tsum_twoRules]
  simp [keepTerminal, pricingOutput_false_true]

/-- The cut output of `W2` at `S`, priced at a vector `x`, is `x(S)`. Here the grammar is the
two-rule grammar, at the unit charge and the unit shares. -/
theorem cutOutput_keepTerminal_true (x : Bool → ℝ≥0∞) :
    ∑' p, (keepTerminal true)ᶜ.indicator
      (twoRules.pricingOutput twoRules.unitCharge oneShares x true) p = x true := by
  rw [tsum_twoRules]
  simp [keepTerminal, pricingOutput_true]

/-- **The solved charge of the two-rule grammar at the unit charge and the unit shares**:
`x(R) = 3/5`, `x(S) = 1/2`. -/
def xSol : Bool → ℝ≥0∞ := fun v => cond v 2⁻¹ (3 / 5)

/-- `x = (3/5, 1/2)` is a solved charge of the grammar. Here the grammar is the two-rule grammar, at
the unit charge and the unit shares. -/
theorem isSolvedCharge_xSol : twoRules.IsSolvedCharge twoRules.unitCharge oneShares xSol := by
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · cases v <;> simp [xSol]
  · cases v <;> simp [xSol, ENNReal.div_eq_top]
  · funext v
    cases v
    · rw [chargedPhiAtShares_apply, tsum_twoRules, prodCharge_false_false, prodCharge_false_true]
      simp only [oneShares, xSol, cond_true, cond_false]
      norm_num
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp [ENNReal.div_eq_top])]
      norm_num [ENNReal.toReal_inv, ENNReal.toReal_add, ENNReal.toReal_div]
    · rw [chargedPhiAtShares_apply, tsum_twoRules, prodCharge_true, prodCharge_true]
      simp only [oneShares, xSol, cond_true]
      norm_num

/-- **The solved charge of the cut grammar of `W1`**: `y(R) = 2`, `y(S) = 1`. -/
def yRef : Bool → ℝ≥0∞ := fun v => cond v 1 2

/-- `y = (2, 1)` is a solved charge of the cut grammar of `W1`. Here the grammar is the two-rule
grammar, at the unit charge and the unit shares. -/
theorem isSolvedCharge_yRef :
    twoRules.IsSolvedCharge twoRules.unitCharge (twoRules.keptShares oneShares keepRef) yRef := by
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · cases v <;> simp [yRef]
  · cases v <;> simp [yRef]
  · funext v
    cases v
    · rw [chargedPhiAtShares_apply, tsum_twoRules, prodCharge_false_false, prodCharge_false_true]
      simp [keptShares_apply, keepRef, oneShares, yRef]
      norm_num
    · rw [chargedPhiAtShares_apply, tsum_twoRules, prodCharge_true, prodCharge_true]
      simp [keptShares_apply, keepRef, oneShares, yRef]

/-- **The solved charge of the cut grammar of `W2`**: `y = 1` at both rules. -/
def yTerm : Bool → ℝ≥0∞ := fun _ => 1

/-- `y = (1, 1)` is a solved charge of the cut grammar of `W2`. Here the grammar is the two-rule
grammar, at the unit charge and the unit shares. -/
theorem isSolvedCharge_yTerm :
    twoRules.IsSolvedCharge twoRules.unitCharge
      (twoRules.keptShares oneShares keepTerminal) yTerm := by
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · simp [yTerm]
  · simp [yTerm]
  · funext v
    cases v
    · rw [chargedPhiAtShares_apply, tsum_twoRules, prodCharge_false_false, prodCharge_false_true]
      simp [keptShares_apply, keepTerminal, oneShares, yTerm]
    · rw [chargedPhiAtShares_apply, tsum_twoRules, prodCharge_true, prodCharge_true]
      simp [keptShares_apply, keepTerminal, oneShares, yTerm]

/-- Along the cofinite filter of the two rules every statement holds eventually, so any two vectors
agree at infinity. -/
theorem agreeAtInfinity_bool (x y : Bool → ℝ≥0∞) : AgreeAtInfinity x y := fun _ _ => by
  simp [Filter.cofinite_eq_bot]

/-- Every vector on the two rules tends to every limit along the cofinite filter. -/
theorem tendsto_cofinite_bool (θ : Bool → ℝ≥0∞) (a : ℝ≥0∞) : Tendsto θ cofinite (𝓝 a) := by
  rw [Filter.cofinite_eq_bot]
  exact tendsto_bot

/-- The unit charge of the two-rule grammar is positive. -/
theorem isPositiveCharge_unitCharge : twoRules.IsPositiveCharge twoRules.unitCharge :=
  fun _ _ => by simp [unitCharge]

/-- The unit shares are unnormalised shares of the two-rule grammar. -/
theorem isUnnormalizedShares_oneShares : twoRules.IsUnnormalizedShares oneShares :=
  fun _ _ => by simp [oneShares]

/-- The bound of `W1`: `θ(R) = 5`, `θ(S) = 2`. -/
def thetaRef : Bool → ℝ≥0∞ := fun v => cond v 2 5

/-- The bound of `W2`: `θ(R) = 3`, `θ(S) = 2`. -/
def thetaTerm : Bool → ℝ≥0∞ := fun v => cond v 2 3

/-- `x ≤ y` in `W1`, for the solved charges `x` of the grammar and `y` of the cut grammar. -/
theorem xSol_le_yRef : xSol ≤ yRef := by
  intro v
  cases v
  · simp only [xSol, yRef, cond_false]
    rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top]) (by simp)]
    norm_num [ENNReal.toReal_div]
  · simp only [xSol, yRef, cond_true]
    norm_num

/-- `y ≤ θ·x` in `W1`, for the solved charges `x` of the grammar and `y` of the cut grammar and the
bound `θ`. -/
theorem yRef_le_thetaRef_mul (v : Bool) : yRef v ≤ thetaRef v * xSol v := by
  cases v
  · simp only [xSol, yRef, thetaRef, cond_false]
    rw [← ENNReal.toReal_le_toReal (by simp) (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top])]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul]
  · simp [xSol, yRef, thetaRef, ENNReal.mul_inv_cancel]

/-- `5·(1 − 3/5) = 2`. -/
theorem five_mul_one_sub : (5 : ℝ≥0∞) * (1 - 3 / 5) = 2 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top]) (by simp),
    ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le (ENNReal.div_le_of_le_mul (by norm_num)) (by simp)]
  norm_num [ENNReal.toReal_div]

/-- `(3/5)/(1 + 1/2) = 2/5`. -/
theorem div_one_add_inv_two : (3 / 5 / (1 + 2⁻¹) : ℝ≥0∞) = 2 / 5 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.div_eq_top]) (by simp [ENNReal.div_eq_top])]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_add, ENNReal.toReal_inv]

/-- `3·(1 − 2/5) = 9/5`. -/
theorem three_mul_one_sub : (3 : ℝ≥0∞) * (1 - 2 / 5) = 9 / 5 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top])
      (by simp [ENNReal.div_eq_top]), ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le (ENNReal.div_le_of_le_mul (by norm_num)) (by simp)]
  norm_num [ENNReal.toReal_div]

/-- `2·(1 − 1/2) = 1`. -/
theorem two_mul_one_sub_inv_two : (2 : ℝ≥0∞) * (1 - 2⁻¹) = 1 := by
  rw [ENNReal.one_sub_inv_two, ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- **The upper bound holds at the grammar's solved charge in `W1`**: `θ = (5, 2)` bounds
`1/(1 − c_x)` and dies along references, where `c_x` is the cut output at the solved charge
`x = (3/5, 1/2)`: `c_x(R) = 3/5`, `c_x(S) = 1/2`. Here the grammar is the two-rule grammar, at the
unit charge and the unit shares. -/
theorem isUpperCutOutputBound_xSol_thetaRef :
    twoRules.IsUpperCutOutputBound twoRules.unitCharge oneShares keepRef xSol thetaRef := by
  intro v
  cases v
  · rw [cutOutput_keepRef_false]
    simp only [thetaRef, xSol, cond_false, five_mul_one_sub]
    refine ⟨by norm_num, fun S hS => ?_⟩
    obtain ⟨-, rfl⟩ := refs_iff.mp hS
    simp
  · rw [cutOutput_keepRef_true]
    simp only [thetaRef, xSol, cond_true, two_mul_one_sub_inv_two]
    exact ⟨le_rfl, fun S hS => absurd (refs_iff.mp hS).1 (by simp)⟩

/-- **The lower bound fails at the cut grammar's solved charge in `W1`**: at `R`,
`(1 + c_y(R))·θ(S) = 3·2 = 6 > 5 = θ(R)`, where `θ = (5, 2)` and `c_y` is the cut output at the
solved charge `y = (2, 1)`. Here the grammar is the two-rule grammar, at the unit charge and the
unit shares. -/
theorem not_isLowerCutOutputBound_yRef_thetaRef :
    ¬ twoRules.IsLowerCutOutputBound twoRules.unitCharge oneShares keepRef yRef thetaRef := by
  intro h
  have := (h false).2 true (refs_iff.mpr ⟨rfl, rfl⟩)
  rw [cutOutput_keepRef_false] at this
  simp only [yRef, thetaRef, cond_false, cond_true] at this
  norm_num at this

/-- `x ≤ y` in `W2`, for the solved charges `x` of the grammar and `y` of the cut grammar. -/
theorem xSol_le_yTerm : xSol ≤ yTerm := by
  intro v
  cases v
  · simp only [xSol, yTerm, cond_false]
    exact ENNReal.div_le_of_le_mul (by norm_num)
  · simp [xSol, yTerm]

/-- `y ≤ θ·x` in `W2`, for the solved charges `x` of the grammar and `y` of the cut grammar and the
bound `θ`. -/
theorem yTerm_le_thetaTerm_mul (v : Bool) : yTerm v ≤ thetaTerm v * xSol v := by
  cases v
  · simp only [xSol, yTerm, thetaTerm, cond_false]
    rw [← ENNReal.toReal_le_toReal (by simp) (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top])]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul]
  · simp [xSol, yTerm, thetaTerm, ENNReal.mul_inv_cancel]

/-- **The lower bound holds at the cut grammar's solved charge in `W2`**: `θ = (3, 2)` bounds
`1 + c_y` and dies along references, where `c_y` is the cut output at the solved charge
`y = (1, 1)`: `c_y(R) = 1/2`, `c_y(S) = 1`. Here the grammar is the two-rule grammar, at the unit
charge and the unit shares. -/
theorem isLowerCutOutputBound_yTerm_thetaTerm :
    twoRules.IsLowerCutOutputBound twoRules.unitCharge oneShares keepTerminal yTerm thetaTerm := by
  have h : (1 + 1 / (1 + 1) : ℝ≥0∞) = 3 / 2 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp [ENNReal.div_eq_top])]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_add]
  intro v
  cases v
  · rw [cutOutput_keepTerminal_false]
    simp only [thetaTerm, yTerm, cond_false, h]
    refine ⟨?_, fun S hS => ?_⟩
    · rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top]) (by simp)]
      norm_num [ENNReal.toReal_div]
    · obtain ⟨-, rfl⟩ := refs_iff.mp hS
      simp only [cond_true]
      rw [ENNReal.div_mul_cancel (by simp) (by simp)]
  · rw [cutOutput_keepTerminal_true]
    simp only [thetaTerm, yTerm, cond_true]
    exact ⟨by norm_num, fun S hS => absurd (refs_iff.mp hS).1 (by simp)⟩

/-- **The upper bound fails at the grammar's solved charge in `W2`**: at `R`,
`θ(R)·(1 − c_x(R)) = 3·(1 − 2/5) = 9/5 < 2 = θ(S)`, where `θ = (3, 2)` and `c_x` is the cut output
at the solved charge `x = (3/5, 1/2)`. Here the grammar is the two-rule grammar, at the unit charge
and the unit shares. -/
theorem not_isUpperCutOutputBound_xSol_thetaTerm :
    ¬ twoRules.IsUpperCutOutputBound twoRules.unitCharge oneShares keepTerminal xSol thetaTerm := by
  intro h
  have := (h false).2 true (refs_iff.mpr ⟨rfl, rfl⟩)
  rw [cutOutput_keepTerminal_false] at this
  simp only [xSol, thetaTerm, cond_false, cond_true, div_one_add_inv_two,
    three_mul_one_sub] at this
  rw [← ENNReal.toReal_le_toReal (by simp) (by simp [ENNReal.div_eq_top])] at this
  norm_num [ENNReal.toReal_div] at this

/-- **`W1`: an upper cut-output bound does not carry to the partner with the same constant.** On
`R → r | ⟨S⟩`, `S → s | t` at the unit charge and unit shares, cutting `r` and `t`: the charge is
positive, the shares unnormalised, `x = (3/5, 1/2)` is a solved charge of the grammar and
`y = (2, 1)` one of the cut grammar, they agree at infinity, `x ≤ y ≤ θ·x` with `θ = (5, 2)`
finite and tending to one along the rules, and `θ` is an upper cut-output bound at `x`; but `θ` is
not a lower cut-output bound at `y`, while `e^(θ−1)` is. -/
theorem witness_keepRef_isUpperCutOutputBound_not_isLower :
    twoRules.IsPositiveCharge twoRules.unitCharge ∧ twoRules.IsUnnormalizedShares oneShares ∧
      twoRules.IsSolvedCharge twoRules.unitCharge oneShares xSol ∧
      twoRules.IsSolvedCharge twoRules.unitCharge (twoRules.keptShares oneShares keepRef) yRef ∧
      AgreeAtInfinity yRef xSol ∧ xSol ≤ yRef ∧ (∀ R, yRef R ≤ thetaRef R * xSol R) ∧
      (∀ R, thetaRef R ≠ ⊤) ∧ Tendsto thetaRef cofinite (𝓝 1) ∧
      twoRules.IsUpperCutOutputBound twoRules.unitCharge oneShares keepRef xSol thetaRef ∧
      ¬ twoRules.IsLowerCutOutputBound twoRules.unitCharge oneShares keepRef yRef thetaRef ∧
      twoRules.IsLowerCutOutputBound twoRules.unitCharge oneShares keepRef yRef
        (fun R ↦ ENNReal.ofReal (Real.exp ((thetaRef R).toReal - 1))) := by
  have hθ : ∀ R, thetaRef R ≠ ⊤ := fun R ↦ by cases R <;> simp [thetaRef]
  exact ⟨isPositiveCharge_unitCharge, isUnnormalizedShares_oneShares, isSolvedCharge_xSol,
    isSolvedCharge_yRef, agreeAtInfinity_bool _ _, xSol_le_yRef, yRef_le_thetaRef_mul, hθ,
    tendsto_cofinite_bool _ _, isUpperCutOutputBound_xSol_thetaRef,
    not_isLowerCutOutputBound_yRef_thetaRef,
    isLowerCutOutputBound_of_isUpperCutOutputBound xSol_le_yRef yRef_le_thetaRef_mul hθ
      isUpperCutOutputBound_xSol_thetaRef⟩

/-- **`W2`: a lower cut-output bound does not carry to the partner with the same constant.** On
`R → r | ⟨S⟩`, `S → s | t` at the unit charge and unit shares, cutting `⟨S⟩` and `t`: the charge is
positive, the shares unnormalised, `x = (3/5, 1/2)` is a solved charge of the grammar and
`y = (1, 1)` one of the cut grammar, they agree at infinity, `x ≤ y ≤ θ·x` with `θ = (3, 2)` finite
and tending to one along the rules, and `θ` is a lower cut-output bound at `y`; but `θ` is not an
upper cut-output bound at `x`, while `e^(θ−1)` is. -/
theorem witness_keepTerminal_isLowerCutOutputBound_not_isUpper :
    twoRules.IsPositiveCharge twoRules.unitCharge ∧ twoRules.IsUnnormalizedShares oneShares ∧
      twoRules.IsSolvedCharge twoRules.unitCharge oneShares xSol ∧
      twoRules.IsSolvedCharge twoRules.unitCharge
        (twoRules.keptShares oneShares keepTerminal) yTerm ∧
      AgreeAtInfinity xSol yTerm ∧ xSol ≤ yTerm ∧ (∀ R, yTerm R ≤ thetaTerm R * xSol R) ∧
      (∀ R, thetaTerm R ≠ ⊤) ∧ Tendsto thetaTerm cofinite (𝓝 1) ∧
      twoRules.IsLowerCutOutputBound twoRules.unitCharge oneShares keepTerminal yTerm
        thetaTerm ∧
      ¬ twoRules.IsUpperCutOutputBound twoRules.unitCharge oneShares keepTerminal xSol
        thetaTerm ∧
      twoRules.IsUpperCutOutputBound twoRules.unitCharge oneShares keepTerminal xSol
        (fun R ↦ ENNReal.ofReal (Real.exp ((thetaTerm R).toReal - 1))) := by
  have hθ : ∀ R, thetaTerm R ≠ ⊤ := fun R ↦ by cases R <;> simp [thetaTerm]
  exact ⟨isPositiveCharge_unitCharge, isUnnormalizedShares_oneShares, isSolvedCharge_xSol,
    isSolvedCharge_yTerm, agreeAtInfinity_bool _ _, xSol_le_yTerm, yTerm_le_thetaTerm_mul, hθ,
    tendsto_cofinite_bool _ _, isLowerCutOutputBound_yTerm_thetaTerm,
    not_isUpperCutOutputBound_xSol_thetaTerm,
    isUpperCutOutputBound_of_isLowerCutOutputBound isSolvedCharge_xSol isSolvedCharge_yTerm
      xSol_le_yTerm yTerm_le_thetaTerm_mul hθ isLowerCutOutputBound_yTerm_thetaTerm⟩

end RuleCutConstantWitness

end CountableSkeleton

end PricedGrammars
