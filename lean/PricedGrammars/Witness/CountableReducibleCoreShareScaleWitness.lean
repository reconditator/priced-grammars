/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Witness.CountableChainWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.InliningShareScale
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# A core rule with share scale one beside an inexact chain

The chain skeleton on `ℕ` whose rule `0` is `o → a | a'` (two terminal productions) and whose rules
`n + 1` are the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` of `CountableSkeleton.passStop`, at the unit
charge, with the shares `(1/2, 1/2)` at `o` and the inexact profile of that chain at the other
rules. Its solved charge is `1` at `o` and `2 + 2^n` at `R_n`, the least fixed point. The rule `o`
references no rule, so the mean matrix of the priced law has a zero row and is not irreducible, and
the harmonic part vanishes at `o` while it is `2^n` at `R_n`. At the core rule set `{o}` the priced
law has row mass one and the core rule's share scale is one: the inlining onto `{o}` shows no
deficit, yet the profile is inexact. So the equivalence "share scale one at every core rule iff the
harmonic part vanishes", proved at an irreducible mean matrix
(`CountableSkeleton.coreShareScale_eq_one_iff_harmonicPart_eq_zero`), can fail at a reducible one,
every other hypothesis holding.

## Main definitions

* `CountableSkeleton.ReducibleCoreShareScaleWitness.passCount` — the numbers of references.
* `CountableSkeleton.ReducibleCoreShareScaleWitness.stopBesideChain` — the skeleton.
* `CountableSkeleton.ReducibleCoreShareScaleWitness.shares` — the share profile.
* `CountableSkeleton.ReducibleCoreShareScaleWitness.solvedCharge` — `1` at `o`, `2 + 2^n` at
  `R_n`.

## Main results

* `CountableSkeleton.ReducibleCoreShareScaleWitness.productive`,
  `CountableSkeleton.ReducibleCoreShareScaleWitness.isShareProfile_shares`,
  `CountableSkeleton.ReducibleCoreShareScaleWitness.isSolvedCharge_solvedCharge`,
  `CountableSkeleton.ReducibleCoreShareScaleWitness.chargedLfp_eq` — a productive
  skeleton, a share profile, its solved charge, the least fixed point.
* `CountableSkeleton.ReducibleCoreShareScaleWitness.not_isIrreducible_meanMatrix` — the mean
  matrix of the priced law is not irreducible.
* `CountableSkeleton.ReducibleCoreShareScaleWitness.harmonicPart_zero`,
  `CountableSkeleton.ReducibleCoreShareScaleWitness.harmonicPart_succ` — `𝔥(o) = 0`,
  `𝔥(R_n) = 2^n`.
* `CountableSkeleton.ReducibleCoreShareScaleWitness.reach_zero_iff`,
  `CountableSkeleton.ReducibleCoreShareScaleWitness.not_forall_reach_core` — `o` reaches only
  itself, so not every rule is reached from the core rule set `{o}`.
* `CountableSkeleton.ReducibleCoreShareScaleWitness.rowMass_core`,
  `CountableSkeleton.ReducibleCoreShareScaleWitness.coreShareScale_core` — row mass one and share
  scale one at the core rule set `{o}`.
* `CountableSkeleton.ReducibleCoreShareScaleWitness.reducible_coreShareScale_witness` — the
  conjunction: every hypothesis of the irreducible equivalence but irreducibility, neither
  irreducibility nor reach from `{o}`, share scale one at every core rule, and a nonzero harmonic
  part.

## Modeling decisions

* **The chain skeleton** `CountableSkeleton.chain` with productions `Bool` at every rule: at rule
  `0` both productions reference nothing (count `0`), at rule `n + 1` the production `true`
  references rule `n + 2` once. Rule `n + 1` is the rule `R_n` of
  `CountableSkeleton.passStop`, and the shares, the solved charge and the
  priced law there are that witness's, read one level up.
* **No start rule**: the productions of `o` reference no rule and no production of the chain
  references `o` (`passCount` is `0` at rule `0`, and a chain rule references only the next
  rule); a variant with a start rule referencing both parts is not built here.

## Scope

This module is a witness: one hand-built grammar; nothing here is a result about every admissible
grammar. Neither irreducibility nor its weakening, that every rule be reached from the core rule set
(`CountableSkeleton.coreShareScale_eq_one_iff_harmonicPart_eq_zero_of_reach`), holds here
(`CountableSkeleton.ReducibleCoreShareScaleWitness.not_isIrreducible_meanMatrix`,
`CountableSkeleton.ReducibleCoreShareScaleWitness.not_forall_reach_core`), and the direction "share
scale one at every core rule implies exact" fails; so neither hypothesis can be dropped from that
direction. The other direction holds, at a closed share profile, a positive charge and a solved
charge, at every core rule set with row mass one
(`CountableSkeleton.coreShareScale_eq_one_of_harmonicPart_eq_zero`).

## Tags

witness, countable skeleton, core rule set, share scale, harmonic part, irreducible, inexact
profile
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ReducibleCoreShareScaleWitness

/-- **The numbers of references**: none at rule `0`; at rule `n + 1` the production `true`
references the next rule once and `false` references nothing. -/
def passCount : ∀ _ : ℕ, Bool → ℕ
  | 0, _ => 0
  | _ + 1, b => b.toNat

/-- **The skeleton** `o → a | a'` (rule `0`) beside the pass/stop chain `R_n → a | ⟨R_{n+1}⟩`
(rule `n + 1`). -/
abbrev stopBesideChain : CountableSkeleton ℕ := chain (fun _ => Bool) passCount

/-- **The share profile**: `(1/2, 1/2)` at `o`, the inexact chain profile at `R_n`. -/
def shares : ∀ n, stopBesideChain.Production n → ℝ≥0∞
  | 0, _ => 2⁻¹
  | n + 1, b => InexactChainWitness.shares n b

/-- **The solved charge**: `1` at `o`, `2 + 2^n` at `R_n`. -/
def solvedCharge : ℕ → ℝ≥0∞
  | 0 => 1
  | n + 1 => InexactChainWitness.solvedCharge n

/-- **The shares `(1/2, 1/2)` at `o` with the inexact chain profile at `R_n` are a share profile.**
Here the skeleton is `o → a | a'` beside the pass/stop chain.
-/
theorem isShareProfile_shares : stopBesideChain.IsShareProfile shares := by
  refine ⟨fun n b => ?_, fun n => ?_⟩
  · cases n with
    | zero => exact ⟨by simp [shares], by simp [shares]⟩
    | succ n => exact InexactChainWitness.isShareProfile_shares.1 n b
  · cases n with
    | zero =>
      change ∑' b : Bool, shares 0 b = 1
      simp only [tsum_bool, shares, ENNReal.inv_two_add_inv_two]
    | succ n => exact InexactChainWitness.isShareProfile_shares.2 n

/-- **The skeleton `o → a | a'` beside the pass/stop chain is productive**: every rule has a
production with no reference. -/
theorem productive : stopBesideChain.Productive := fun n =>
  (chain_isProductive_iff (P := fun _ => Bool) passCount).mpr
    ⟨n, le_rfl, false, by cases n <;> rfl⟩

/-- **`1` at `o` and `2 + 2^n` at `R_n` is a solved charge** of the profile. Here the shares are
`(1/2, 1/2)` at `o → a | a'` and the inexact profile on the pass/stop chain beside it, at the unit
charge. -/
theorem isSolvedCharge_solvedCharge :
    stopBesideChain.IsSolvedCharge stopBesideChain.unitCharge shares solvedCharge := by
  refine (chain_isSolvedCharge_iff _ _ _).mpr ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · cases n with
    | zero => simp [solvedCharge]
    | succ n => exact InexactChainWitness.solvedCharge_pos n
  · cases n with
    | zero => simp [solvedCharge]
    | succ n => exact InexactChainWitness.solvedCharge_ne_top n
  · cases n with
    | zero =>
      simp only [chainPricingStep, passCount, shares, solvedCharge, unitCharge, tsum_bool,
        Nat.cast_zero, zero_mul, add_zero, ENNReal.coe_one, div_one,
        ENNReal.inv_two_add_inv_two, inv_one]
    | succ n => exact InexactChainWitness.chainPricingStep_solvedCharge n

/-- **The solved charge is the least fixed point** `Γ̄_sp`. Here the shares are `(1/2, 1/2)` at
`o → a | a'` and the inexact profile on the pass/stop chain beside it, at the unit charge. -/
theorem chargedLfp_eq :
    stopBesideChain.chargedLfp stopBesideChain.unitCharge shares = solvedCharge :=
  (eq_chargedLfp_of_hasChargeFloor stopBesideChain.hasChargeFloor_unitCharge
    (fun n => (isShareProfile_shares.2 n).le) isSolvedCharge_solvedCharge).symm

/-- The chain mean of every row function at `o` is zero: `o` references no rule. Here the skeleton
is `o → a | a'` beside the pass/stop chain. -/
theorem chainMean_zero (Q : ∀ n, stopBesideChain.Production n → ℝ≥0∞) :
    chainMean passCount Q 0 = 0 := by
  simp [chainMean, passCount]

/-- The priced law at `R_n` is `(1/2, 1/2)`. Here the shares are `(1/2, 1/2)` at `o → a | a'` and
the inexact profile on the pass/stop chain beside it, at the unit charge and the solved charge. -/
theorem pricingOutput_succ (n : ℕ) (b : Bool) :
    stopBesideChain.pricingOutput stopBesideChain.unitCharge shares solvedCharge (n + 1) b =
      2⁻¹ := by
  have h := congrFun (congrFun InexactChainWitness.pricingOutput_solvedCharge n) b
  rw [chain_pricingOutput_apply] at h
  rw [chain_pricingOutput_apply]
  exact h

/-- The chain mean of the priced law at `R_n` is `1/2`. Here the shares are `(1/2, 1/2)` at
`o → a | a'` and the inexact profile on the pass/stop chain beside it, at the unit charge and the
solved charge. -/
theorem chainMean_pricingOutput_succ (n : ℕ) :
    chainMean passCount
      (stopBesideChain.pricingOutput stopBesideChain.unitCharge shares solvedCharge) (n + 1) =
      2⁻¹ := by
  rw [chainMean, tsum_bool, pricingOutput_succ, pricingOutput_succ]
  simp [passCount]

/-- **The harmonic part vanishes at `o`.** Here the shares are `(1/2, 1/2)` at `o → a | a'` and the
inexact profile on the pass/stop chain beside it, at the unit charge and the solved charge. -/
theorem harmonicPart_zero :
    stopBesideChain.harmonicPart stopBesideChain.unitCharge shares solvedCharge 0 = 0 := by
  rw [chain_harmonicPart_apply]
  refine le_antisymm ((iInf_le _ 1).trans_eq ?_) zero_le
  simp [chainMean_zero]

/-- **The harmonic part at `R_n` is `2^n`.** Here the shares are `(1/2, 1/2)` at `o → a | a'` and
the inexact profile on the pass/stop chain beside it, at the unit charge and the solved charge. -/
theorem harmonicPart_succ (n : ℕ) :
    stopBesideChain.harmonicPart stopBesideChain.unitCharge shares solvedCharge (n + 1) =
      2 ^ n := by
  rw [chain_harmonicPart_apply]
  have hj : ∀ j, (∏ i ∈ range j, chainMean passCount
      (stopBesideChain.pricingOutput stopBesideChain.unitCharge shares solvedCharge)
        (n + 1 + i)) * solvedCharge (n + 1 + j) = 2⁻¹ ^ j * 2 + 2 ^ n := fun j => by
    have hi : ∀ i ∈ range j, chainMean passCount
        (stopBesideChain.pricingOutput stopBesideChain.unitCharge shares solvedCharge)
          (n + 1 + i) = 2⁻¹ := fun i _ => by
      rw [Nat.add_right_comm]
      exact chainMean_pricingOutput_succ (n + i)
    rw [prod_congr rfl hi, prod_const, card_range, Nat.add_right_comm]
    simp only [solvedCharge, InexactChainWitness.solvedCharge, mul_add,
      InexactChainWitness.inv_two_pow_mul_two_pow_add]
  simp only [hj]
  rw [← ENNReal.iInf_add]
  convert zero_add (2 ^ n : ℝ≥0∞)
  refine le_antisymm ?_ zero_le
  have h : Tendsto (fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ j * 2) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (2⁻¹ : ℝ≥0∞)) (by norm_num)) (Or.inr ENNReal.ofNat_ne_top)
  exact ge_of_tendsto' h fun j => iInf_le _ j

/-- **The profile is inexact at its solved charge**: the harmonic part is not zero. Here the shares
are `(1/2, 1/2)` at `o → a | a'` and the inexact profile on the pass/stop chain beside it, at the
unit charge. -/
theorem harmonicPart_ne_zero :
    stopBesideChain.harmonicPart stopBesideChain.unitCharge shares solvedCharge ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  rw [harmonicPart_succ, Pi.zero_apply, pow_zero] at h1
  exact one_ne_zero h1

/-- **The mean matrix of the priced law is not irreducible**: its row at `o` is zero. Here the
shares are `(1/2, 1/2)` at `o → a | a'` and the inexact profile on the pass/stop chain beside it, at
the unit charge and the solved charge. -/
theorem not_isIrreducible_meanMatrix :
    ¬ (stopBesideChain.meanMatrix
      (stopBesideChain.pricingOutput stopBesideChain.unitCharge shares solvedCharge)).IsIrreducible
    := by
  intro h
  obtain ⟨j, hj⟩ := h.ne_zero_row 0
  rw [chain_meanMatrix_apply, chainMean_zero, ite_self] at hj
  exact hj rfl

/-- **`o` reaches only itself**: its productions reference no rule. Here the skeleton is
`o → a | a'` beside the pass/stop chain. -/
theorem reach_zero_iff (T : ℕ) : stopBesideChain.Reach 0 T ↔ T = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ Relation.ReflTransGen.refl⟩
  rcases Relation.ReflTransGen.cases_head h with h0 | ⟨c, hc, -⟩
  · exact h0.symm
  · obtain ⟨-, p, hp⟩ := chain_refs_iff.mp hc
    exact absurd rfl hp

/-- **Not every rule is reached from the core rule set `{o}`**: no rule of the chain is. Here the
skeleton is `o → a | a'` beside the pass/stop chain. -/
theorem not_forall_reach_core :
    ¬ ∀ T, ∃ R ∈ ({0} : Set ℕ), stopBesideChain.Reach R T := by
  intro h
  obtain ⟨R, hR, hRT⟩ := h 1
  rw [Set.mem_singleton_iff.mp hR, reach_zero_iff] at hRT
  exact one_ne_zero hRT

/-- **Row mass one at the core rule set `{o}`.** Here the shares are `(1/2, 1/2)` at `o → a | a'`
and the inexact profile on the pass/stop chain beside it, at the unit charge and the solved charge.
-/
theorem rowMass_core (R : ({0} : Set ℕ)) :
    stopBesideChain.rowMass
      (stopBesideChain.pricingOutput stopBesideChain.unitCharge shares solvedCharge) {0} R = 1 := by
  rw [← chargedLfp_eq]
  exact rowMass_pricingOutput_chargedLfp_eq_one {0} productive isShareProfile_shares
    stopBesideChain.hasChargeFloor_unitCharge R

/-- **No deficit at `{o}`**: the core rule's share scale is one. Here the shares are `(1/2, 1/2)` at
`o → a | a'` and the inexact profile on the pass/stop chain beside it, at the unit charge and the
solved charge. -/
theorem coreShareScale_core (R : ({0} : Set ℕ)) :
    stopBesideChain.coreShareScale stopBesideChain.unitCharge shares solvedCharge {0} R = 1 := by
  refine coreShareScale_eq_one_of_harmonicPart_eq_zero {0} isPositiveCharge_unitCharge
    isShareProfile_shares.isClosedShareProfile isSolvedCharge_solvedCharge rowMass_core ?_
  rw [Set.mem_singleton_iff.mp R.2]
  exact harmonicPart_zero

/-- **The witness**: a productive skeleton (`o → a | a'` beside the pass/stop chain), the unit
charge, which is positive, a share profile (`(1/2, 1/2)` at `o` and the inexact profile on the
chain), its solved charge, which is the least fixed point, the core rule set `{o}` with row mass
one, a mean matrix that is not irreducible, a rule not reached from `{o}`; the core rule's share
scale is one at every core rule, while the harmonic part is not zero. -/
theorem reducible_coreShareScale_witness :
    stopBesideChain.Productive ∧ stopBesideChain.IsPositiveCharge stopBesideChain.unitCharge ∧
      stopBesideChain.IsShareProfile shares ∧
      stopBesideChain.IsSolvedCharge stopBesideChain.unitCharge shares solvedCharge ∧
      stopBesideChain.chargedLfp stopBesideChain.unitCharge shares = solvedCharge ∧
      ({0} : Set ℕ).Nonempty ∧
      (∀ R : ({0} : Set ℕ), stopBesideChain.rowMass
        (stopBesideChain.pricingOutput stopBesideChain.unitCharge shares solvedCharge) {0} R =
          1) ∧
      ¬ (stopBesideChain.meanMatrix
        (stopBesideChain.pricingOutput stopBesideChain.unitCharge shares
          solvedCharge)).IsIrreducible ∧
      (¬ ∀ T, ∃ R ∈ ({0} : Set ℕ), stopBesideChain.Reach R T) ∧
      (∀ R : ({0} : Set ℕ),
        stopBesideChain.coreShareScale stopBesideChain.unitCharge shares solvedCharge {0} R =
          1) ∧
      stopBesideChain.harmonicPart stopBesideChain.unitCharge shares solvedCharge ≠ 0 :=
  ⟨productive, isPositiveCharge_unitCharge, isShareProfile_shares, isSolvedCharge_solvedCharge,
    chargedLfp_eq, Set.singleton_nonempty 0, rowMass_core, not_isIrreducible_meanMatrix,
    not_forall_reach_core, coreShareScale_core, harmonicPart_ne_zero⟩

end ReducibleCoreShareScaleWitness

end CountableSkeleton

end PricedGrammars

end
