/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SkeletonRuleIso
public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountableFamilyOfALawWitness
public import PricedGrammars.Witness.CountableHeavyTerminalPassChainWitness

/-!
# Witness: the pass/stop chain is the choice chain of the terminal rule

The one rule `R → t_0 | t_1 | …` with its natural production enumeration has the choice chain
`(R, k) → t_k | ⟨(R, k + 1)⟩`; this module shows it is the pass/stop chain
`R_n → a | ⟨R_{n+1}⟩` up to an isomorphism of skeletons (`R_n` read as `(R, n)`, the stop `a` as
the choice of `t_n`, the pass as the pass). Along the isomorphism the chain charge with charge one
at every choice and every pass is the unit charge, and the rows the choice chain carries from the
law `2^{−(k+1)}` of the row are the rows `(1/2, 1/2)` at every rule.

## Main results

* `PricedGrammars.CountableSkeleton.InexactChainWitness.passStopChoiceChainIso` — the
  isomorphism of the pass/stop chain onto the choice chain of the natural production enumeration.
* `PricedGrammars.CountableSkeleton.InexactChainWitness.passStop_choiceChain` — an isomorphism
  carrying the unit chain charge to the unit charge and the carried rows of `2^{−(k+1)}` to
  `(1/2, 1/2)`.

## Modeling decisions

* The terminal skeleton is
  `PricedGrammars.CountableSkeleton.LeastFixedPointWitness.terminalSkeleton` (production `k` is
  `t_k`), its enumeration
  `PricedGrammars.CountableSkeleton.HeavyTerminalProductionsWitness.natProductionEnumeration`, the
  law `PricedGrammars.CountableSkeleton.FamilyOfALawWitness.halvingLaw`; the carried rows are
  `PricedGrammars.CountableSkeleton.chainRows`, the conditionals of the law along the enumeration,
  read and not installed.

## Scope

* Witness facts at this one rule, enumeration and law only.

## Tags

witness, choice chain, pass/stop chain, skeleton isomorphism
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

open HeavyTerminalProductionsWitness LeastFixedPointWitness FamilyOfALawWitness

/-- **The rules of the pass/stop chain as the rules of the choice chain**: `R_n` is `(R, n)`. -/
def passStopRuleEquiv : ℕ ≃ natProductionEnumeration.ChainRule where
  toFun := passChainRule
  invFun r := r.2.1
  left_inv _ := rfl
  right_inv r := (eq_passChainRule r).symm

/-- **The productions of `R_n` as those of `(R, n)`**: the stop is the choice of `t_n`, the pass
the pass. -/
def passStopProductionEquiv (n : ℕ) :
    passStop.Production n ≃ (choiceChain natProductionEnumeration).Production (passStopRuleEquiv n)
        where
  toFun b := if b then chainPass n else none
  invFun o := o.isSome
  left_inv b := by cases b <;> rfl
  right_inv o := by
    rcases o with _ | ⟨⟨⟩, h⟩
    · rfl
    · rfl

/-- **The isomorphism of the pass/stop chain onto the choice chain** of the natural enumeration of
the terminal rule. -/
def passStopChoiceChainIso : SkeletonRuleIso passStop (choiceChain natProductionEnumeration) :=
  SkeletonRuleIso.ofMultEq passStopRuleEquiv passStopProductionEquiv fun n b S => by
    cases b
    · change (Finsupp.mapDomain natProductionEnumeration.start (0 : Unit →₀ ℕ)) _ =
        Finsupp.single (n + 1) 0 S
      simp
    · change Finsupp.single (passChainRule (n + 1)) 1 (passChainRule S) =
        Finsupp.single (n + 1) 1 S
      simp only [Finsupp.single_apply]
      congr 1
      exact propext ⟨fun h => congrArg (fun r : natProductionEnumeration.ChainRule => r.2.1) h,
        fun h => h ▸ rfl⟩

/-- The tails of the law `2^{−(k+1)}` along the natural enumeration are `2^{−j}`. -/
theorem rowTail_halvingLaw (j : ℕ) :
    rowTail natProductionEnumeration halvingLaw.rows () j = 2⁻¹ ^ j := by
  rw [rowTail_natProductionEnumeration]
  simp only [halvingLaw_rows]
  calc ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + i + 1) = 2⁻¹ ^ (j + 1) * ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ i := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i => by rw [← pow_add]; ring_nf
    _ = 2⁻¹ ^ j := by
        rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, pow_succ, mul_assoc,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- **The pass/stop chain is the choice chain of the terminal rule**: an isomorphism of skeletons
carries the unit chain charge (charge one at every choice and every pass) to the unit charge, and
the rows the choice chain carries from the law `2^{−(k+1)}` to `(1/2, 1/2)` at every rule. -/
theorem passStop_choiceChain :
    ∃ i : SkeletonRuleIso passStop (choiceChain natProductionEnumeration),
      (∀ n p, chainCharge natProductionEnumeration terminalSkeleton.unitCharge (fun _ => 1)
          (i.ruleEquiv n) (i.productionEquiv n p) = passStop.unitCharge n p) ∧
        ∀ n p, chainRows natProductionEnumeration halvingLaw.rows (i.ruleEquiv n)
          (i.productionEquiv n p) = halfLaw.rows n p := by
  refine ⟨passStopChoiceChainIso, fun n b => ?_, fun n b => ?_⟩
  · cases b <;> rfl
  · have hq : halfLaw.rows n b = 2⁻¹ := rfl
    rw [hq]
    have ht : ∀ j, (2⁻¹ : ℝ≥0∞) ^ (j + 1) / 2⁻¹ ^ j = 2⁻¹ := fun j => by
      rw [pow_succ, mul_comm, mul_div_assoc, ENNReal.div_self
        (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
        (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)), mul_one]
    cases b
    · change halvingLaw.rows () (natProductionEnumeration.chosen (passChainRule n)) /
          rowTail natProductionEnumeration halvingLaw.rows () n = 2⁻¹
      rw [rowTail_halvingLaw]
      exact ht n
    · change rowTail natProductionEnumeration halvingLaw.rows () (n + 1) /
          rowTail natProductionEnumeration halvingLaw.rows () n = 2⁻¹
      rw [rowTail_halvingLaw, rowTail_halvingLaw]
      exact ht n

end InexactChainWitness

end CountableSkeleton

end PricedGrammars
