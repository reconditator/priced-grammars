/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetMeans
public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import PricedGrammars.Countable.ChainCoreRuleSet
import PricedGrammars.Countable.CoreShareScaleShortfall

/-!
# Without a floor, a core rule's deficit exceeds the root-choice law's unfinished mass

The pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the equal shares, with `γ(a) = 1` and the passing
production of `R_n` charged `4^{−n}` (no charge floor;
`PricedGrammars.CountableSkeleton.SolvedChargeContinuumWitness`, one reference in the pass
production, `c = 4`), read at the core rule
set `{R_0}`, which no production references. The root-choice law of the equal shares finishes, so
its unfinished mass at `{R_0}` is zero. At the least fixed point `x`, the priced law does not
finish from `R_0`, so its row mass at `{R_0}` is below one; the core rule's share scale then falls
short of the share scale identity, the profile is exact (no escape), and the deficit
`1 − ms^{{R_0}}_{R_0}` is the shortfall over `x(R_0)`, positive. So the bound of the deficit by
the root-choice law's unfinished mass fails without row mass one of the priced law.

## Main results

* `unfinishedMass_halfShares` — the unfinished mass of the equal shares at `{R_0}` is zero.
* `rowMass_pricingOutput_lt_one` — the priced law at the least fixed point has row mass below one
  at `{R_0}`.
* `coreShareScaleDeficit_mul_eq` — the deficit times `x(R_0)` is the shortfall
  `d^{{R_0}}(R_0) + (M^{{R_0}} x|)(R_0) − ms·x(R_0)`.
* `coreShareScaleDeficit_pos` — the deficit at `R_0` is positive.
* `not_coreShareScaleDeficit_le_unfinishedMass` — the deficit is not at most the root-choice law's
  unfinished mass.
(All names are in this module's witness namespace.)

## Modeling decisions

* **The core rule set `{0}`**, with `R_0` read as `⟨0, Set.mem_singleton 0⟩`; no production
  references `R_0` (`CountableSkeleton.chain_mult_eq_zero_of_mem`), so the row mass at each rule is
  the finishing probability (`CountableSkeleton.rowMass_eq_extinctionVector_of_mult_eq_zero`) and
  the taboo kernel is the mean matrix (`CountableSkeleton.taboo_meanMatrix_eq_of_mult_eq_zero`).
* **The least fixed point** `CountableSkeleton.chargedLfp`; the chain's facts are
  `SolvedChargeContinuumWitness.isSolvedCharge_least`, `.isExactAt`,
  `.extinctionVector_pricingOutput_chargedLfp_lt_one`, `.isFinishing_rootChoiceLaw`.

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules and a charge with
no floor; nothing here is a result about every admissible grammar. The values of the survival
probability and of the deficit are not computed; only the positivity of the deficit is proved.

## Tags

witness, countable skeleton, core rule set, share scale, deficit, unfinished mass, no charge floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace CoreShareScaleShortfallWitness

open SolvedChargeContinuumWitness

/-- No production of the chain `R_n → a | ⟨R_{n+1}⟩` references `R_0`. -/
theorem mult_eq_zero (R : ℕ) (p : (passChain 1).Production R) :
    ∀ S ∈ ({0} : Set ℕ), (passChain 1).mult R p S = 0 :=
  chain_mult_eq_zero_of_mem _ R p

/-- **The root-choice law of the equal shares has no unfinished mass at `{R_0}`.** Here the grammar
is the chain `R_n → a | ⟨R_{n+1}⟩`. -/
theorem unfinishedMass_halfShares : (passChain 1).unfinishedMass halfShares {0} 0 = 0 := by
  have h1 : (passChain 1).extinctionVector halfShares 0 = 1 :=
    congrFun isFinishing_rootChoiceLaw 0
  rw [unfinishedMass, rowMass_eq_extinctionVector_of_mult_eq_zero mult_eq_zero, h1, tsub_self]

/-- **The priced law at the least fixed point has row mass below one at `{R_0}`.** Here the chain
`R_n → a | ⟨R_{n+1}⟩` has equal shares, terminal charge `1` and pass charge `4^{−n}`. -/
theorem rowMass_pricingOutput_lt_one :
    (passChain 1).rowMass ((passChain 1).pricingOutput (passCharge 4) halfShares
      ((passChain 1).chargedLfp (passCharge 4) halfShares)) {0} 0 < 1 := by
  rw [rowMass_eq_extinctionVector_of_mult_eq_zero mult_eq_zero]
  exact extinctionVector_pricingOutput_chargedLfp_lt_one (by norm_num)

/-- **The deficit is the shortfall**: at the least fixed point `x`, the deficit of the core rule's
share scale at `R_0` times `x(R_0)` is `d^{{R_0}}(R_0) + (M^{{R_0}} x|)(R_0) − ms·x(R_0)` (no
escape: the profile is exact). Here the chain `R_n → a | ⟨R_{n+1}⟩` has equal shares, terminal
charge `1` and pass charge `4^{−n}`. -/
theorem coreShareScaleDeficit_mul_eq :
    (passChain 1).coreShareScaleDeficit (passCharge 4) halfShares
        ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩ *
        (passChain 1).chargedLfp (passCharge 4) halfShares 0 =
      (passChain 1).pieceExpectedCharge (passCharge 4) ((passChain 1).pricingOutput (passCharge 4)
          halfShares ((passChain 1).chargedLfp (passCharge 4) halfShares)) {0} ⟨0, rfl⟩ +
        (((passChain 1).meanMatrix ((passChain 1).pricingOutput (passCharge 4) halfShares
          ((passChain 1).chargedLfp (passCharge 4) halfShares))).firstEntranceKernel
            {0} • fun S : ({0} : Set ℕ) =>
              (passChain 1).chargedLfp (passCharge 4) halfShares S) ⟨0, rfl⟩ -
        (passChain 1).coreShareScale (passCharge 4) halfShares
          ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩ *
          (passChain 1).chargedLfp (passCharge 4) halfShares 0 := by
  have hx := isSolvedCharge_least (bs := 1) (c := 4) (by norm_num)
  have hγ : (passChain 1).IsPositiveCharge (passCharge 4) := fun n b =>
    passCharge_pos (c := 4) (by norm_num) n b
  have h := coreShareScaleDeficit_mul_eq_add {0} hγ
    (isShareProfile_halfShares (bs := 1)).isClosedShareProfile hx ⟨0, rfl⟩
  have h0 : (passChain 1).harmonicPart (passCharge 4) halfShares
      ((passChain 1).chargedLfp (passCharge 4) halfShares) = 0 := isExactAt hx
  rw [taboo_meanMatrix_eq_of_mult_eq_zero mult_eq_zero] at h
  rw [harmonicPart] at h0
  rw [h, h0, Pi.zero_apply, zero_add]

/-- **The deficit at `R_0` is positive** at the least fixed point. Here the chain
`R_n → a | ⟨R_{n+1}⟩` has equal shares, terminal charge `1` and pass charge `4^{−n}`. -/
theorem coreShareScaleDeficit_pos :
    0 < (passChain 1).coreShareScaleDeficit (passCharge 4) halfShares
      ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩ := by
  have hx := isSolvedCharge_least (bs := 1) (c := 4) (by norm_num)
  have hγ : (passChain 1).IsPositiveCharge (passCharge 4) := fun n b =>
    passCharge_pos (c := 4) (by norm_num) n b
  have hr := rowMass_pricingOutput_lt_one
  have hlt := (coreShareScale_mul_lt_iff {0} hγ
    (isShareProfile_halfShares (bs := 1)).isClosedShareProfile hx ⟨0, rfl⟩).mpr hr
  have h := coreShareScaleDeficit_mul_eq
  have hpos : 0 < (passChain 1).coreShareScaleDeficit (passCharge 4) halfShares
      ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩ *
      (passChain 1).chargedLfp (passCharge 4) halfShares 0 := by
    rw [h]
    exact tsub_pos_of_lt hlt
  exact pos_of_mul_pos_left hpos zero_le

/-- **The bound fails**: at the least fixed point the deficit of the core rule's share scale at
`R_0` is not at most the unfinished mass of the root-choice law of the equal shares. Here the chain
`R_n → a | ⟨R_{n+1}⟩` has equal shares, terminal charge `1` and pass charge `4^{−n}`. -/
theorem not_coreShareScaleDeficit_le_unfinishedMass :
    ¬ (passChain 1).coreShareScaleDeficit (passCharge 4) halfShares
        ((passChain 1).chargedLfp (passCharge 4) halfShares) {0} ⟨0, rfl⟩ ≤
      (passChain 1).unfinishedMass halfShares {0} 0 := by
  rw [unfinishedMass_halfShares, nonpos_iff_eq_zero]
  exact coreShareScaleDeficit_pos.ne'

end CoreShareScaleShortfallWitness

end CountableSkeleton

end PricedGrammars

end
