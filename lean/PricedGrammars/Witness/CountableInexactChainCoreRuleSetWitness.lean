/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainCoreRuleSet
public import PricedGrammars.Witness.CountableChainWitness
import PricedGrammars.Countable.InliningShareScale
import PricedGrammars.Countable.PassStopHarmonicRay

/-!
# The inexact chain inlined onto its start rule: a sub-normalised row

The chain `R_n → a | ⟨R_{n+1}⟩` at the unit charge and the profile
`sp(a at R_n) = 1/(2(2 + 2^n))`
(`PricedGrammars.CountableSkeleton.InexactChainWitness`), whose solved charge is
`2 + 2^n` and whose output law is `(1/2, 1/2)`, read at the core rule set `{R_0}`. No production
references `R_0`, so the blocks at `R_0` are the paths `t_k` (`k` passes, then `a`), and the reduced
profile gives `t_k` the share `2^{−(k+1)}(k+1)/3`: the profile is the unnormalised shares of the
one rule `R_0 → t_k`, of share scale `2/3`. The deficit `1/3` is the spine's escape from `R_0`.
Production by production: the terminal block keeps its share `1/6`, the blocks rooted at the
climbing production carry `1/2` of its share `5/6`. The profile's own root-choice law, multiplying
shares along a block, gives the blocks at `R_0` the row mass `1 − Π_n sp(⟨R_{n+1}⟩ at R_n)`, in
`(0.4004, 0.401)`; its unfinished mass, in `(0.599, 0.5996)`, exceeds the deficit `1/3`.

## Main results

* `reducedProfile_passStopBlockEquiv_eq` — the reduced profile of the block `t_k` is
  `2^{−(k+1)}(k+1)/3`.
* `coreShareScaleDeficit_eq`, `coreShareScaleDeficit_eq_escapeProbability`, `coreShareScale_eq`
  — the deficit at `R_0` is `1/3`, the spine's escape probability; the core rule's share scale is
  `2/3`.
* `reducedProfile_terminal`, `tsum_reducedProfile_climbing`, `shares_zero_true` — the terminal
  block keeps the share `1/6`; the climbing blocks total `1/2`, against the climbing share `5/6`.
* `rowMass_shares`, `unfinishedMass_shares` — the row mass of the root-choice law at `{R_0}` is
  its finishing probability, and its unfinished mass the infimum of the products of the climbing
  shares.
* `rowMass_shares_bracket`, `unfinishedMass_shares_bracket` — `0.4004 < rm < 0.401` and
  `0.599 < em < 0.5996`.
* `coreShareScaleDeficit_lt_unfinishedMass` — the deficit is strictly below the unfinished mass.
(All names are in this module's witness namespace.)

## Modeling decisions

* **The general block enumeration.** The blocks are read through
  `CountableSkeleton.passStopBlockEquiv` and
  `CountableSkeleton.reducedProfile_passStopBlockEquiv`; the deficit through the general identity
  `CountableSkeleton.coreShareScaleDeficit_mul_eq_harmonicPart`, whose taboo kernel is the mean
  matrix here (`CountableSkeleton.taboo_meanMatrix_eq_of_mult_eq_zero`).
* **The vector** is the least fixed point `Γ̄_sp`, equal to `2 + 2^n`
  (`CountableSkeleton.InexactChainWitness.chargedLfp_eq`).

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules; nothing here is
a result about every admissible grammar. The row mass and the unfinished mass of the root-choice
law are bracketed, not computed in closed form beyond the infinite product.

## Tags

witness, countable skeleton, chain grammar, core rule set, reduced profile, share scale, block
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainCoreRuleSetWitness

open InexactChainWitness

/-- The unit charge of the chain is `1` at every production. -/
theorem unitCharge_passStop (n : ℕ) (b : passStop.Production n) : passStop.unitCharge n b = 1 :=
  rfl

/-- **The reduced profile of the block `t_k`** at `R_0`: `2^{−(k+1)}(k+1)/3`. Here the charge is the
unit charge and the shares are `InexactChainWitness.shares`. -/
theorem reducedProfile_passStopBlockEquiv_eq (k : ℕ) :
    passStop.reducedProfile passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) {0} ⟨0, Set.mem_singleton 0⟩
        (passStopBlockEquiv 0 k) =
      2⁻¹ ^ (k + 1) * (k + 1) / 3 := by
  rw [reducedProfile_passStopBlockEquiv, pricingOutput_chargedLfp, chargedLfp_eq]
  simp only [halfLaw_rows, unitCharge_passStop, prod_const, card_range, ENNReal.coe_one, sum_const,
    nsmul_eq_mul, mul_one, pow_succ]
  congr 1
  simp [solvedCharge]
  norm_num

/-- The priced law at the solved charge has row mass one at `R_0`. Here the charge is the unit
charge and the shares are `InexactChainWitness.shares`. -/
theorem rowMass_pricingOutput (R : ({0} : Set ℕ)) :
    passStop.rowMass (passStop.pricingOutput passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares)) {0} R = 1 :=
  rowMass_pricingOutput_chargedLfp_eq_one {0} passStop_productive isShareProfile_shares
    passStop.hasChargeFloor_unitCharge R

/-- The least fixed point of the profile is a solved charge. Here the charge is the unit charge and
the shares are `InexactChainWitness.shares`. -/
theorem isSolvedCharge_shares :
    passStop.IsSolvedCharge passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares) := by
  rw [chargedLfp_eq]
  exact isSolvedCharge_solvedCharge

/-- **The deficit at `R_0` is `1/3`.** Here the charge is the unit charge and the shares are
`InexactChainWitness.shares`. -/
theorem coreShareScaleDeficit_eq :
    passStop.coreShareScaleDeficit passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) {0} ⟨0, Set.mem_singleton 0⟩ =
      3⁻¹ := by
  have h := coreShareScaleDeficit_mul_eq_harmonicPart {0} passStop.isPositiveCharge_unitCharge
    isShareProfile_shares.isClosedShareProfile isSolvedCharge_shares
    rowMass_pricingOutput ⟨0, Set.mem_singleton 0⟩
  rw [taboo_meanMatrix_eq_of_mult_eq_zero (fun R p => chain_mult_eq_zero_of_mem _ R p)] at h
  change _ = passStop.harmonicPart _ _ _ 0 at h
  rw [harmonicPart_chargedLfp, pow_zero, chargedLfp_eq] at h
  rw [chargedLfp_eq]
  have h3 : solvedCharge ((⟨0, Set.mem_singleton 0⟩ : ({0} : Set ℕ)) : ℕ) = 3 := by
    norm_num [solvedCharge]
  rw [h3] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left h

/-- **The deficit at `R_0` is the spine's escape probability from `R_0`.** Here the charge is the
unit charge and the shares are `InexactChainWitness.shares`. -/
theorem coreShareScaleDeficit_eq_escapeProbability :
    passStop.coreShareScaleDeficit passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) {0} ⟨0, Set.mem_singleton 0⟩ =
      passStop.escapeProbability passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) 0 := by
  rw [coreShareScaleDeficit_eq, escapeProbability_zero]

/-- **The core rule's share scale at `R_0` is `2/3`**: the reduced profile is a sub-normalised row.
Here the charge is the unit charge and the shares are `InexactChainWitness.shares`. -/
theorem coreShareScale_eq :
    passStop.coreShareScale passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) {0} ⟨0, Set.mem_singleton 0⟩ =
      2 / 3 := by
  have hle := coreShareScale_le_one {0} passStop.isPositiveCharge_unitCharge
    isShareProfile_shares.isClosedShareProfile isSolvedCharge_shares
    rowMass_pricingOutput ⟨0, Set.mem_singleton 0⟩
  have hd := coreShareScaleDeficit_eq
  rw [coreShareScaleDeficit] at hd
  rw [← ENNReal.sub_sub_cancel ENNReal.one_ne_top hle, hd]
  refine ENNReal.sub_eq_of_eq_add (by simp) ?_
  rw [← one_div, ENNReal.div_add_div_same, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

/-- **The terminal block keeps its share**: the reduced profile of the one-node block `t_0` is
`1/6`, the share of `a` at `R_0`. Here the charge is the unit charge and the shares are
`InexactChainWitness.shares`. -/
theorem reducedProfile_terminal :
    passStop.reducedProfile passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) {0} ⟨0, Set.mem_singleton 0⟩
        (passStopBlockEquiv 0 0) = 6⁻¹ ∧ shares 0 false = 6⁻¹ := by
  rw [reducedProfile_passStopBlockEquiv_eq]
  refine ⟨?_, ?_⟩
  · rw [zero_add, pow_one, Nat.cast_zero, zero_add, mul_one, ENNReal.div_eq_inv_mul,
      ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  · simp only [shares, Bool.false_eq_true, if_false, pow_zero]
    norm_num

/-- **The climbing production's share** at `R_0` is `5/6`. Here the shares are
`InexactChainWitness.shares`. -/
theorem shares_zero_true : shares 0 true = 5 / 6 := by
  simp only [shares, if_true, pow_zero]
  norm_num

/-- **The blocks rooted at the climbing production total `1/2`** (the blocks `t_{k+1}`), against the
climbing share `5/6`. Here the charge is the unit charge and the shares are
`InexactChainWitness.shares`. -/
theorem tsum_reducedProfile_climbing :
    ∑' k : ℕ, passStop.reducedProfile passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) {0} ⟨0, Set.mem_singleton 0⟩
        (passStopBlockEquiv 0 (k + 1)) = 2⁻¹ := by
  have h := coreShareScale_eq
  rw [coreShareScale_eq_add_tsum_passStopBlockEquiv, reducedProfile_terminal.1] at h
  have h6 : (6⁻¹ : ℝ≥0∞) + 2⁻¹ = 2 / 3 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (ENNReal.div_ne_top (by norm_num) (by norm_num)),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num [ENNReal.toReal_inv, ENNReal.toReal_div]
  rw [← h6] at h
  exact (ENNReal.add_right_inj (by norm_num)).mp h

/-- **The row mass of the root-choice law at `{R_0}` is its finishing probability.** Here the shares
are `InexactChainWitness.shares`. -/
theorem rowMass_shares : passStop.rowMass shares {0} = passStop.extinctionVector shares :=
  rowMass_eq_extinctionVector_of_mult_eq_zero (fun R p => chain_mult_eq_zero_of_mem _ R p) shares

/-- **The unfinished mass of the root-choice law at `{R_0}`** is the infinite product of the
climbing shares, `Π_n sp(⟨R_{n+1}⟩ at R_n)`, the infimum of its finite products. Here the shares are
`InexactChainWitness.shares`. -/
theorem unfinishedMass_shares :
    passStop.unfinishedMass shares {0} 0 = ⨅ j, ∏ i ∈ range j, shares i true := by
  rw [unfinishedMass, rowMass_shares]
  exact one_sub_extinctionVector_rootChoice

/-- **The unfinished mass bracket**: `0.599 < em^sp_{R_0} < 0.5996`. Here the shares are
`InexactChainWitness.shares`. -/
theorem unfinishedMass_shares_bracket :
    (599 / 1000 : ℝ≥0∞) < passStop.unfinishedMass shares {0} 0 ∧
      passStop.unfinishedMass shares {0} 0 < 5996 / 10000 := by
  rw [unfinishedMass, rowMass_shares]
  exact rootChoice_survival_bracket

/-- **The row mass bracket**: `0.4004 < rm_{R_0} < 0.401` for the root-choice law. Here the shares
are `InexactChainWitness.shares`. -/
theorem rowMass_shares_bracket :
    (4004 / 10000 : ℝ≥0∞) < passStop.rowMass shares {0} 0 ∧
      passStop.rowMass shares {0} 0 < 401 / 1000 := by
  obtain ⟨hlo, hhi⟩ := rootChoice_survival_bracket
  have hle : passStop.extinctionVector shares 0 ≤ 1 := by
    simpa using extinctionVector_le_one isShareProfile_shares.rootChoiceLaw 0
  rw [rowMass_shares]
  set e := passStop.extinctionVector shares 0
  have he : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  rw [← ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num))
      (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top] at hlo
  rw [← ENNReal.toReal_lt_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top)
    (ENNReal.div_ne_top (by norm_num) (by norm_num)),
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top] at hhi
  constructor
  · rw [← ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num)) he]
    norm_num at hhi ⊢
    linarith
  · rw [← ENNReal.toReal_lt_toReal he (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num at hlo ⊢
    linarith

/-- **The deficit is strictly below the unfinished mass** of the root-choice law at `R_0`:
`1/3 < 0.599 < em^sp_{R_0}`. Here the charge is the unit charge and the shares are
`InexactChainWitness.shares`. -/
theorem coreShareScaleDeficit_lt_unfinishedMass :
    passStop.coreShareScaleDeficit passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) {0} ⟨0, Set.mem_singleton 0⟩ <
      passStop.unfinishedMass shares {0} 0 := by
  rw [coreShareScaleDeficit_eq]
  refine lt_trans ?_ unfinishedMass_shares_bracket.1
  rw [← ENNReal.toReal_lt_toReal (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  norm_num

end InexactChainCoreRuleSetWitness

end CountableSkeleton

end PricedGrammars

end
