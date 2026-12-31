/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.InexactnessResidual
public import PricedGrammars.Countable.TangentCalculus
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealProductConvergence
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.PassStopHarmonicRay
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProfileStopEscape
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# The pass/stop chain with an inexact least fixed point

The chain `R_n → a | ⟨R_{n+1}⟩` (`n ≥ 0`) at the unit charge and the share profile
`sp(a at R_n) = 1/(2(2 + 2^n))`, `sp(⟨R_{n+1}⟩ at R_n) = (3 + 2·2^n)/(2(2 + 2^n))`. Its solved
charge is `Γ̄_sp(R_n) = 2 + 2^n`, and it prices the law `(1/2, 1/2)` at every rule. That law has
expected charge `2` at every rule, so the solved charge exceeds the output law's expected charge by
the harmonic part `𝔥(R_n) = 2^n`: the profile is not exact, and the spine escapes from `R_0` with
probability `1/3`. The mean matrix of the output halves along the chain, so its `ℓ∞` spectral
radius is `1/2`. The output law is priced by a one-parameter family of distinct profiles: for every
finite `t ≥ 0` the family of the law at `x_n = 2 + t·2^n` is a share profile at which `x` is a
solved charge and the pricing output is the law.

## Main definitions

* `CountableSkeleton.InexactChainWitness.shares` — the profile above.
* `CountableSkeleton.InexactChainWitness.solvedCharge` — `n ↦ 2 + 2^n`.
* `CountableSkeleton.InexactChainWitness.halfLaw` — the law `(1/2, 1/2)` at every rule.
* `CountableSkeleton.InexactChainWitness.fibrePoint` — `n ↦ 2 + t·2^n`.

## Main results

* `CountableSkeleton.InexactChainWitness.isShareProfile_shares` — the shares are a share profile.
* `CountableSkeleton.InexactChainWitness.chargedLfp_eq` — `Γ̄_sp(R_n) = 2 + 2^n`.
* `CountableSkeleton.InexactChainWitness.pricedLaw_eq`,
  `CountableSkeleton.InexactChainWitness.pricingOutput_chargedLfp` — the law priced at the
  solved charge is `(1/2, 1/2)` at every rule.
* `CountableSkeleton.InexactChainWitness.expectedCharge_pricingOutput` — that law's expected
  charge is `2` at every rule.
* `CountableSkeleton.InexactChainWitness.harmonicPart_chargedLfp` — the harmonic part at
  the solved charge is `2^n` at `R_n`.
* `CountableSkeleton.InexactChainWitness.not_isExactProfile` — the profile is not exact.
* `CountableSkeleton.InexactChainWitness.escapeProbability_eq`,
  `CountableSkeleton.InexactChainWitness.escapeProbability_zero` — the escape probability is
  `2^n/(2 + 2^n)` at `R_n`, `1/3` at `R_0`.
* `CountableSkeleton.InexactChainWitness.linftySpectralRadius_eq` — the `ℓ∞` spectral radius of
  the output's mean matrix is `1/2`.
* `CountableSkeleton.InexactChainWitness.fibre`,
  `CountableSkeleton.InexactChainWitness.lawFamily_fibrePoint_injective` — for every finite `t`,
  the family of the output law at `2 + t·2^n` is a share profile with that solved charge and that
  pricing output, and two values of `t` give two different profiles;
  `CountableSkeleton.InexactChainWitness.mem_slice_iff` — these are exactly the vectors at which
  the family of the output law has share scale one;
  `CountableSkeleton.InexactChainWitness.isHarmonic_halfLaw_iff` — the output's harmonic vectors
  are `2^n·h(0)`.
* `CountableSkeleton.InexactChainWitness.not_isClassWF` — the components are single rules
  descending strictly: the chain is not in class WF.
* `CountableSkeleton.InexactChainWitness.chargePerNode_pricingOutput`,
  `CountableSkeleton.InexactChainWitness.spineKilling_eq`,
  `CountableSkeleton.InexactChainWitness.leastSpineKilling_eq_zero` — the charge per node is `1`,
  the spine stops at `R_n` with probability `1/(2 + 2^n)`, and the least killing is `0`.
* `CountableSkeleton.InexactChainWitness.chargedPhiAtShares_zero`,
  `CountableSkeleton.InexactChainWitness.iInf_chargedPhiAtShares_zero_div`,
  `CountableSkeleton.InexactChainWitness.iSup_iterate_zero`,
  `CountableSkeleton.InexactChainWitness.iSup_chargedLfp` — the rule floor is `1`, its ratio to the
  solved charge has infimum `0`, the supremum of the iterates from zero is `2 + 2^n`, and the solved
  charge is unbounded.
* `CountableSkeleton.InexactChainWitness.solverJacobian_eq`,
  `CountableSkeleton.InexactChainWitness.solverJacobian_lt_meanMatrix`,
  `CountableSkeleton.InexactChainWitness.tangentConst_div_eq`,
  `CountableSkeleton.InexactChainWitness.iInf_tangentConst_div` — the solver Jacobian
  `J(R_n, R_{n+1}) = (2 + 2^n)/(2(3 + 2·2^n)) < 1/2 = M(R_n, R_{n+1})`, the tangent margin
  `1/2 + 1/(2(3 + 2^{n+1}))` at `R_n`, of infimum `1/2`.
* `CountableSkeleton.InexactChainWitness.readOffPricedLaw_eq`,
  `CountableSkeleton.InexactChainWitness.readOffPricedLaw_ne_shares`,
  `CountableSkeleton.InexactChainWitness.sizeBiased_eq`,
  `CountableSkeleton.InexactChainWitness.shares_eq_stop_add_escape` — the read-off of the priced
  law is `(1/4, 3/4)` (not the profile `(1/6, 5/6)` at `R_0`), the escape row is `(0, 1)`, and the
  profile is their mixture by the stop and escape probabilities.
* `CountableSkeleton.InexactChainWitness.inexactnessResidual_ne_zero` — the inexactness residual
  from `R_0` is positive.
* `CountableSkeleton.InexactChainWitness.one_sub_extinctionVector_rootChoice`,
  `CountableSkeleton.InexactChainWitness.rootChoice_survival_bracket` — the root-choice law
  survives from `R_0` with probability `Π_n sp(⟨R_{n+1}⟩ at R_n)`, which lies in
  `(0.599, 0.5996)`.

## Modeling decisions

* **The chain builder.** The skeleton is `CountableSkeleton.chain` with `Bool` productions at every
  level and `k n b = b.toNat` references to the next level; every fact is read through the chain
  lemmas (`CountableSkeleton.chain_isSolvedCharge_iff`,
  `CountableSkeleton.chain_harmonicPart_apply`, `CountableSkeleton.chain_expectedCharge_apply`,
  …).
* **The least fixed point by uniqueness.** The unit charge has a floor and the profile has share
  scale one, so every solved charge is the least fixed point
  (`CountableSkeleton.eq_chargedLfp_of_hasChargeFloor`); exhibiting `2 + 2^n` as a solved
  charge identifies `Γ̄_sp`.

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules; nothing here is
a result about every admissible grammar. It shows that at a charge floor and a share profile the
least fixed point need not be exact, so the solved charge is not the expected charge of its output
law, and that distinct profiles price one law of finite expected charge. The survival of the
root-choice law is bracketed, not computed in closed form. Not proved: the value of the
inexactness residual in nats, the iterates from zero at given depths and their rate in `1/n`, and
the Newton iterates.

## Tags

witness, countable skeleton, chain grammar, inexact profile, harmonic part, escape probability
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

/-- **The profile** `sp(a at R_n) = 1/(2(2 + 2^n))`, `sp(⟨R_{n+1}⟩ at R_n) =
(3 + 2·2^n)/(2(2 + 2^n))`. -/
def shares : ∀ n, passStop.Production n → ℝ≥0∞ := fun n b =>
  if b then (3 + 2 * 2 ^ n) / (2 * (2 + 2 ^ n)) else (2 * (2 + 2 ^ n))⁻¹

/-- **The solved charge** `n ↦ 2 + 2^n`. -/
def solvedCharge : ℕ → ℝ≥0∞ := fun n => 2 + 2 ^ n

/-- **The shares are a share profile.** -/
theorem isShareProfile_shares : passStop.IsShareProfile shares := by
  refine ⟨fun n b => ?_, fun n => ?_⟩
  all_goals
    have hDt : 2 * (2 + 2 ^ n : ℝ≥0∞) ≠ ⊤ := by finiteness
    have hD0 : 2 * (2 + 2 ^ n : ℝ≥0∞) ≠ 0 := by simp
  · cases b
    · exact ⟨ENNReal.inv_pos.mpr hDt, ENNReal.inv_ne_top.mpr hD0⟩
    · exact ⟨ENNReal.div_pos (by simp) hDt, ENNReal.div_ne_top (by finiteness) hD0⟩
  · change ∑' b : Bool, shares n b = 1
    simp only [tsum_bool, shares, if_true, Bool.false_eq_true, if_false]
    rw [add_comm, ← one_div, ENNReal.div_add_div_same]
    refine (ENNReal.div_eq_one_iff hD0 hDt).mpr ?_
    ring

theorem solvedCharge_pos (n : ℕ) : 0 < solvedCharge n := by simp [solvedCharge]

theorem solvedCharge_ne_top (n : ℕ) : solvedCharge n ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.pow_ne_top (by norm_num)⟩

/-- `1 + x(n+1) = 3 + 2·2^n` for the solved charge `x(n) = 2 + 2^n`. -/
theorem one_add_solvedCharge_succ (n : ℕ) : 1 + solvedCharge (n + 1) = 3 + 2 * 2 ^ n := by
  simp only [solvedCharge, pow_succ]
  ring

/-- **`2 + 2^n` solves the pricing recurrence** of the chain at the profile. Here, on the pass/stop
chain, the charge is the unit charge and the profile is `shares`. -/
theorem chainPricingStep_solvedCharge (n : ℕ) :
    chainPricingStep (fun _ b => b.toNat) passStop.unitCharge shares n (solvedCharge (n + 1)) =
      solvedCharge n := by
  have hD0 : 2 * (2 + 2 ^ n : ℝ≥0∞) ≠ 0 := by simp
  have hDt : 2 * (2 + 2 ^ n : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hc0 : (3 + 2 * 2 ^ n : ℝ≥0∞) ≠ 0 := by simp
  have hct : (3 + 2 * 2 ^ n : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hsum : (2 * (2 + 2 ^ n))⁻¹ / 1 + (3 + 2 * 2 ^ n) / (2 * (2 + 2 ^ n)) / (3 + 2 * 2 ^ n) =
      (solvedCharge n)⁻¹ := by
    rw [add_comm, div_one, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm,
      ENNReal.inv_mul_cancel hc0 hct, mul_one, ← two_mul,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rfl
  rw [chainPricingStep, tsum_bool, ← inv_inv (solvedCharge n), ← hsum]
  congr 2
  · simp [shares, unitCharge]
  · simp only [shares, if_true, unitCharge, Bool.toNat_true, Nat.cast_one, one_mul,
      ENNReal.coe_one, one_add_solvedCharge_succ]

/-- **`2 + 2^n` is a solved charge** of the profile. Here, on the pass/stop chain, the charge is the
unit charge and the profile is `shares`. -/
theorem isSolvedCharge_solvedCharge :
    passStop.IsSolvedCharge passStop.unitCharge shares solvedCharge :=
  (chain_isSolvedCharge_iff _ _ _).mpr
    ⟨solvedCharge_pos, solvedCharge_ne_top, chainPricingStep_solvedCharge⟩

/-- **The solved charge of the profile is `Γ̄_sp(R_n) = 2 + 2^n`**: the least fixed point. Here, on
the pass/stop chain, the charge is the unit charge and the profile is `shares`. -/
theorem chargedLfp_eq :
    passStop.chargedLfp passStop.unitCharge shares = solvedCharge :=
  (eq_chargedLfp_of_hasChargeFloor passStop.hasChargeFloor_unitCharge
    (fun n => (isShareProfile_shares.2 n).le) isSolvedCharge_solvedCharge).symm

/-! ### The output law -/

/-- **The law `(1/2, 1/2)`** at every rule of the chain. -/
def halfLaw : passStop.ProperLaw where
  productionLaw _ := ⟨fun _ => 2⁻¹, ENNReal.summable.hasSum_iff.mpr (by
    rw [tsum_bool, ENNReal.inv_two_add_inv_two])⟩

@[simp]
theorem halfLaw_productionLaw (n : ℕ) (b : passStop.Production n) :
    halfLaw.productionLaw n b = 2⁻¹ := rfl

theorem halfLaw_rows (n : ℕ) (b : passStop.Production n) : halfLaw.rows n b = 2⁻¹ := rfl

/-- The law `(1/2, 1/2)` is strictly positive. -/
theorem isPositiveLaw_halfLaw : IsPositiveLaw halfLaw := fun _ _ => by
  change 0 < (2⁻¹ : ℝ≥0∞)
  simp

/-- The pricing output at `2 + 2^n` is `1/2` on both productions of every rule. Here, on the
pass/stop chain, the charge is the unit charge and the profile is `shares`. -/
theorem pricingOutput_solvedCharge :
    passStop.pricingOutput passStop.unitCharge shares solvedCharge = halfLaw.rows := by
  funext n b
  rw [chain_pricingOutput_apply, halfLaw_rows]
  have hz0 := (solvedCharge_pos n).ne'
  have hzt := solvedCharge_ne_top n
  cases b
  · simp only [shares, Bool.false_eq_true, if_false, unitCharge, Bool.toNat_false,
      Nat.cast_zero, zero_mul, add_zero, ENNReal.coe_one, div_one]
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc]
    change 2⁻¹ * ((solvedCharge n)⁻¹ * solvedCharge n) = 2⁻¹
    rw [ENNReal.inv_mul_cancel hz0 hzt, mul_one]
  · simp only [shares, if_true, unitCharge, Bool.toNat_true, Nat.cast_one, one_mul,
      ENNReal.coe_one, one_add_solvedCharge_succ]
    have hc0 : (3 + 2 * 2 ^ n : ℝ≥0∞) ≠ 0 := by simp
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    change (3 + 2 * 2 ^ n)⁻¹ * ((2⁻¹ * (solvedCharge n)⁻¹) * (3 + 2 * 2 ^ n) * solvedCharge n) =
      2⁻¹
    calc (3 + 2 * 2 ^ n : ℝ≥0∞)⁻¹ * ((2⁻¹ * (solvedCharge n)⁻¹) * (3 + 2 * 2 ^ n) *
          solvedCharge n)
        = 2⁻¹ * ((3 + 2 * 2 ^ n)⁻¹ * (3 + 2 * 2 ^ n)) * ((solvedCharge n)⁻¹ * solvedCharge n) := by
          ring
      _ = 2⁻¹ := by
          rw [ENNReal.inv_mul_cancel hz0 hzt, ENNReal.inv_mul_cancel hc0 (by finiteness), mul_one,
            mul_one]

/-- **The law priced at the solved charge is `(1/2, 1/2)`** at every rule. -/
theorem pricedLaw_eq : isSolvedCharge_solvedCharge.pricedLaw = halfLaw := by
  ext n b
  rw [IsSolvedCharge.pricedLaw_productionLaw, pricingOutput_solvedCharge]
  rfl

/-- The chain mean of the law `(1/2, 1/2)` is `1/2` at every level. -/
theorem chainMean_halfLaw (n : ℕ) : chainMean (fun _ b => b.toNat) halfLaw.rows n = 2⁻¹ := by
  rw [chainMean, tsum_bool]
  change 2⁻¹ * ((false.toNat : ℕ) : ℝ≥0∞) + 2⁻¹ * ((true.toNat : ℕ) : ℝ≥0∞) = 2⁻¹
  simp

/-- The charge per node of the law `(1/2, 1/2)` at the unit charge is `1` at every rule. -/
theorem chargePerNode_halfLaw (n : ℕ) :
    passStop.chargePerNode passStop.unitCharge halfLaw.rows n = 1 := by
  rw [chargePerNode_apply, tsum_bool]
  change 2⁻¹ * ((1 : ℝ≥0) : ℝ≥0∞) + 2⁻¹ * ((1 : ℝ≥0) : ℝ≥0∞) = 1
  simp [ENNReal.inv_two_add_inv_two]

/-- **The output law's expected charge at the unit charge is `2`** at every rule. -/
theorem expectedCharge_halfLaw (n : ℕ) :
    passStop.expectedCharge passStop.unitCharge halfLaw.rows n = 2 := by
  rw [chain_expectedCharge_apply]
  simp only [chainMean_halfLaw, prod_const, card_range, chargePerNode_halfLaw, mul_one]
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-! ### The harmonic part, inexactness, escape, the spectral radius -/

/-- `2^{-j}·2^{n+j} = 2^n`. -/
theorem inv_two_pow_mul_two_pow_add (n j : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ j * 2 ^ (n + j) = 2 ^ n := by
  rw [pow_add, mul_left_comm, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_pow, mul_one]

/-- **The harmonic part at the solved charge is `𝔥(R_n) = 2^n`.** Here, on the pass/stop chain, the
charge is the unit charge and the profile is `shares`. -/
theorem harmonicPart_eq (n : ℕ) :
    passStop.harmonicPart passStop.unitCharge shares solvedCharge n = 2 ^ n := by
  rw [chain_harmonicPart_apply, pricingOutput_solvedCharge]
  simp only [chainMean_halfLaw, prod_const, card_range, solvedCharge, mul_add,
    inv_two_pow_mul_two_pow_add]
  rw [← ENNReal.iInf_add]
  convert zero_add (2 ^ n : ℝ≥0∞)
  refine le_antisymm ?_ zero_le
  have h : Tendsto (fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ j * 2) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (2⁻¹ : ℝ≥0∞)) (by norm_num)) (Or.inr ENNReal.ofNat_ne_top)
  exact ge_of_tendsto' h fun j => iInf_le _ j

/-- **The profile is not exact**: its least fixed point has a nonzero harmonic part. Here, on the
pass/stop chain, the charge is the unit charge and the profile is `shares`. -/
theorem not_isExactProfile : ¬ passStop.IsExactProfile passStop.unitCharge shares := by
  rw [isExactProfile_iff, chargedLfp_eq]
  intro h
  have h0 := congrFun h 0
  rw [harmonicPart_eq, Pi.zero_apply, pow_zero] at h0
  exact one_ne_zero h0

/-- **The harmonic part at the least fixed point is `𝔥(R_n) = 2^n`.** Here, on the pass/stop chain,
the charge is the unit charge and the profile is `shares`. -/
theorem harmonicPart_chargedLfp (n : ℕ) :
    passStop.harmonicPart passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares) n = 2 ^ n := by
  rw [chargedLfp_eq, harmonicPart_eq]

/-- **The pricing output at the least fixed point is `(1/2, 1/2)`** at every rule. Here, on the
pass/stop chain, the charge is the unit charge and the profile is `shares`. -/
theorem pricingOutput_chargedLfp :
    passStop.pricingOutput passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares) = halfLaw.rows := by
  rw [chargedLfp_eq, pricingOutput_solvedCharge]

/-- **The expected charge of the output law is `Γ̄^γ_{P_sp}(R_n) = 2`**, below the solved charge
`2 + 2^n`. Here, on the pass/stop chain, the charge is the unit charge and the profile is `shares`.
-/
theorem expectedCharge_pricingOutput (n : ℕ) :
    passStop.expectedCharge passStop.unitCharge (passStop.pricingOutput passStop.unitCharge
      shares (passStop.chargedLfp passStop.unitCharge shares)) n = 2 := by
  rw [pricingOutput_chargedLfp, expectedCharge_halfLaw]

/-- **The spine escapes from `R_n` with probability `2^n/(2 + 2^n)`.** Here, on the pass/stop chain,
the charge is the unit charge and the profile is `shares`. -/
theorem escapeProbability_eq (n : ℕ) :
    passStop.escapeProbability passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares) n = 2 ^ n / (2 + 2 ^ n) := by
  rw [escapeProbability_apply, harmonicPart_chargedLfp, chargedLfp_eq]
  rfl

/-- **The spine escapes from `R_0` with probability `1/3`.** Here, on the pass/stop chain, the
charge is the unit charge and the profile is `shares`. -/
theorem escapeProbability_zero :
    passStop.escapeProbability passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares) 0 = 3⁻¹ := by
  rw [escapeProbability_eq, pow_zero, one_div]
  norm_num

/-- **The mean matrix of the output halves along the chain**: its `ℓ∞` spectral radius is `1/2`.
Here, on the pass/stop chain, the charge is the unit charge and the profile is `shares`. -/
theorem linftySpectralRadius_eq :
    NonnegKernel.linftySpectralRadius (passStop.meanMatrix (passStop.pricingOutput
      passStop.unitCharge shares (passStop.chargedLfp passStop.unitCharge shares))) =
      2⁻¹ := by
  rw [chargedLfp_eq, pricingOutput_solvedCharge]
  exact chain_linftySpectralRadius_of_chainMean_eq _ chainMean_halfLaw

/-! ### A one-parameter family of profiles pricing the output law -/

/-- **The fibre point** `n ↦ 2 + t·2^n`: the expected charge `2` of the output law plus `t` times
the harmonic vector `2^n`. -/
def fibrePoint (t : ℝ≥0∞) : ℕ → ℝ≥0∞ := fun n => 2 + t * 2 ^ n

theorem fibrePoint_pos (t : ℝ≥0∞) (n : ℕ) : 0 < fibrePoint t n := by simp [fibrePoint]

theorem fibrePoint_ne_top {t : ℝ≥0∞} (ht : t ≠ ⊤) (n : ℕ) : fibrePoint t n ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.mul_ne_top ht (ENNReal.pow_ne_top (by norm_num))⟩

/-- **The fibre over the output law**: for every finite `t ≥ 0`, the family of the law `(1/2, 1/2)`
at `x_n = 2 + t·2^n` is a share profile, `x` is a solved charge there, and the pricing output at `x`
is the law; distinct `t` give distinct profiles
(`CountableSkeleton.InexactChainWitness.lawFamily_fibrePoint_injective`). Here, on the pass/stop
chain, the charge is the unit charge. -/
theorem fibre {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    passStop.IsShareProfile (passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t)) ∧
      passStop.IsSolvedCharge passStop.unitCharge
        (passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t)) (fibrePoint t) ∧
      passStop.pricingOutput passStop.unitCharge
        (passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t)) (fibrePoint t) =
        halfLaw.rows := by
  obtain ⟨hpair, hout⟩ := lawFamily_prices passStop.isPositiveCharge_unitCharge
    isPositiveLaw_halfLaw (fibrePoint_pos t) (fibrePoint_ne_top ht)
  refine ⟨⟨hpair.shares, ?_⟩, hpair.solved, hout⟩
  refine (shareScale_lawFamily_eq_iff halfLaw (fibrePoint_pos t) (fibrePoint_ne_top ht) 1).mpr ?_
  funext n
  rw [Pi.add_apply, chargePerNode_halfLaw, chain_meanMatrix_smul_apply, chainMean_halfLaw,
    one_smul, fibrePoint, fibrePoint, pow_succ]
  have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  calc (1 : ℝ≥0∞) + 2⁻¹ * (2 + t * (2 ^ n * 2))
      = 1 + 2⁻¹ * 2 + t * 2 ^ n * (2⁻¹ * 2) := by ring
    _ = 2 + t * 2 ^ n := by rw [h2, mul_one, one_add_one_eq_two]

/-- **Distinct points of the fibre give distinct profiles.** Here, on the pass/stop chain at the
unit charge, the profiles are the families of the law `(1/2, 1/2)` at `2 + t·2^n`. -/
theorem lawFamily_fibrePoint_injective {t t' : ℝ≥0∞}
    (h : passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t) =
      passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t')) : t = t' := by
  have h0 := congrFun (congrFun h 0) false
  simp only [lawFamily_apply, chain_prodCharge, unitCharge, Bool.toNat_false, Nat.cast_zero,
    zero_mul, add_zero, ENNReal.coe_one, mul_one] at h0
  change (2⁻¹ : ℝ≥0∞) / fibrePoint t 0 = 2⁻¹ / fibrePoint t' 0 at h0
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_right_inj (by simp) (by simp),
    inv_inj] at h0
  simp only [fibrePoint, pow_zero, mul_one] at h0
  exact (ENNReal.add_right_inj (by norm_num)).mp h0

/-! ### The kind of the chain, the killings and the truncations -/

/-- Every level of the chain has a production that references the next level. -/
theorem exists_pass (n : ℕ) : ∃ p : passStop.Production n, (fun _ b => b.toNat) n p ≠ 0 :=
  ⟨true, by simp⟩

/-- **The chain is of the second kind**: its components are single rules descending strictly
along the levels, so it is not in class WF. -/
theorem not_isClassWF : ¬ passStop.IsClassWF := chain_not_isClassWF exists_pass

/-- **The charge per node of the output is `1`** at every rule. Here, on the pass/stop chain, the
charge is the unit charge and the profile is `shares`. -/
theorem chargePerNode_pricingOutput (n : ℕ) :
    passStop.chargePerNode passStop.unitCharge (passStop.pricingOutput passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares)) n = 1 := by
  rw [pricingOutput_chargedLfp, chargePerNode_halfLaw]

/-- **The spine stops at `R_n` with probability `1/(2 + 2^n)`.** Here, on the pass/stop chain, the
charge is the unit charge and the profile is `shares`. -/
theorem spineKilling_eq (n : ℕ) :
    passStop.spineKilling passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares) n = (2 + 2 ^ n)⁻¹ := by
  rw [spineKilling_apply, chargePerNode_pricingOutput, chargedLfp_eq, one_div]
  rfl

/-- `(2 + 2^n)⁻¹ → 0`, so its infimum over the levels is `0`. -/
theorem iInf_inv_two_add_two_pow : ⨅ n : ℕ, ((2 : ℝ≥0∞) + 2 ^ n)⁻¹ = 0 := by
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (2⁻¹ : ℝ≥0∞)) (by norm_num)) fun n => (iInf_le _ n).trans ?_) zero_le
  rw [← ENNReal.inv_pow]
  exact ENNReal.inv_le_inv.mpr le_add_self

/-- **The spine's least killing is `0`** where every rule has finitely many productions: the infimum
of `d/Γ̄` over the rules vanishes while the charge per node `d` is `1` everywhere. Here, on the
pass/stop chain, the charge is the unit charge and the profile is `shares`. -/
theorem leastSpineKilling_eq_zero :
    passStop.leastSpineKilling passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares) = 0 := by
  simp only [leastSpineKilling, spineKilling_eq, iInf_inv_two_add_two_pow]

/-- **The rule floor is `1`** at every rule: `Φ_sp(0)(R_n) = 1`. Here, on the pass/stop chain, the
charge is the unit charge and the profile is `shares`. -/
theorem chargedPhiAtShares_zero (n : ℕ) :
    passStop.chargedPhiAtShares passStop.unitCharge shares 0 n = 1 := by
  rw [chargedPhiAtShares_zero_apply]
  have h : ∀ b : passStop.Production n,
      shares n b / ((passStop.unitCharge n b : ℝ≥0) : ℝ≥0∞) = shares n b := fun b => by
    simp [unitCharge]
  simp_rw [h]
  rw [show ∑' p : Bool, shares n p = 1 from isShareProfile_shares.2 n, inv_one]

/-- **The linear-rate modulus `inf_R Φ_sp(0)(R)/Γ̄_sp(R)` is `0`.** Here, on the pass/stop chain,
the charge is the unit charge and the profile is `shares`. -/
theorem iInf_chargedPhiAtShares_zero_div :
    ⨅ n, passStop.chargedPhiAtShares passStop.unitCharge shares 0 n /
      passStop.chargedLfp passStop.unitCharge shares n = 0 := by
  simp only [chargedPhiAtShares_zero, chargedLfp_eq, one_div]
  exact iInf_inv_two_add_two_pow

/-- **The supremum of the iterates from zero is the solved charge `2 + 2^n`**, not the output law's
expected charge `2`. Here, on the pass/stop chain, the charge is the unit charge and the profile is
`shares`. -/
theorem iSup_iterate_zero (n : ℕ) :
    ⨆ j, (passStop.chargedPhiAtShares passStop.unitCharge shares)^[j] 0 n = 2 + 2 ^ n := by
  have hRF : passStop.HasPositiveRuleFloor passStop.unitCharge shares := by
    rw [hasPositiveRuleFloor_iff]
    intro n
    rw [chargedPhiAtShares_zero]
    exact one_pos
  rw [← iSup_apply, ← chargedLfp_eq_iSup_iterate hRF, chargedLfp_eq]
  rfl

/-- **The solved charge is unbounded over the rules.** Here, on the pass/stop chain, the charge is
the unit charge and the profile is `shares`. -/
theorem iSup_chargedLfp :
    ⨆ n, passStop.chargedLfp passStop.unitCharge shares n = ⊤ := by
  rw [chargedLfp_eq]
  exact top_unique (le_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr ENNReal.one_lt_two)
    fun n => le_add_self.trans (le_iSup solvedCharge n))

/-- **The inexactness residual from `R_0` is positive.** Here, on the pass/stop chain, the charge is
the unit charge and the profile is `shares`. -/
theorem inexactnessResidual_ne_zero :
    passStop.inexactnessResidual passStop.unitCharge shares 0 ≠ 0 := by
  rw [Ne, inexactnessResidual_eq_zero_iff passStop_productive passStop.hasChargeFloor_unitCharge
    isShareProfile_shares]
  intro h
  have h0 := h 0 Relation.ReflTransGen.refl
  rw [harmonicPart_chargedLfp, pow_zero] at h0
  exact one_ne_zero h0

/-- **The output law's harmonic cone is one-dimensional**: the harmonic vectors of the mean matrix
of `(1/2, 1/2)` are `h(n) = 2^n·h(0)`. -/
theorem isHarmonic_halfLaw_iff (h : ℕ → ℝ≥0∞) :
    (passStop.meanMatrix halfLaw.rows).IsHarmonic h ↔ ∀ n, h n = 2 ^ n * h 0 := by
  rw [chain_isHarmonic_iff]
  simp only [chainMean_halfLaw]
  have h2 : ∀ a b : ℝ≥0∞, 2⁻¹ * a = b ↔ a = 2 * b := fun a b => by
    constructor
    · rintro rfl
      rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    · rintro rfl
      rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  simp_rw [h2]
  constructor
  · intro hrec n
    induction n with
    | zero => simp
    | succ n ih => rw [hrec n, ih, pow_succ, mul_comm (2 ^ n : ℝ≥0∞) 2, mul_assoc]
  · intro hform n
    rw [hform (n + 1), hform n, pow_succ, mul_comm (2 ^ n : ℝ≥0∞) 2, mul_assoc]

/-- The real value of `3 + 2·2^n`. -/
theorem toReal_three_add (n : ℕ) : (3 + 2 * 2 ^ n : ℝ≥0∞).toReal = 3 + 2 * 2 ^ n := by
  rw [ENNReal.toReal_add (by norm_num) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_pow]
  norm_num

/-- The real value of the solved charge. -/
theorem toReal_solvedCharge (n : ℕ) : (solvedCharge n).toReal = 2 + 2 ^ n := by
  rw [solvedCharge, ENNReal.toReal_add (by norm_num) (by finiteness), ENNReal.toReal_pow]
  norm_num

/-! ### The tangent calculus at the solved charge -/

/-- The fixed-point identity at the solved charge, rule by rule. Here, on the pass/stop chain, the
charge is the unit charge and the profile is `shares`. -/
theorem chargedPhiAtShares_solvedCharge (n : ℕ) :
    passStop.chargedPhiAtShares passStop.unitCharge shares solvedCharge n = solvedCharge n :=
  congrFun isSolvedCharge_solvedCharge.fixed n

/-- The solved charge through the pass production is `3 + 2·2^n`. Here, on the pass/stop chain, the
charge is the unit charge and the profile is `shares`. -/
theorem prodCharge_solvedCharge_true (n : ℕ) :
    passStop.prodCharge passStop.unitCharge solvedCharge (R := n) true = 3 + 2 * 2 ^ n := by
  rw [chain_prodCharge]
  simp only [unitCharge, Bool.toNat_true, Nat.cast_one, one_mul, ENNReal.coe_one]
  exact one_add_solvedCharge_succ n

/-- The production charge of the terminal production, at any state, is its charge `1`. -/
theorem prodCharge_false (x : ℕ → ℝ≥0∞) (n : ℕ) :
    passStop.prodCharge passStop.unitCharge x (R := n) false = 1 := by
  rw [chain_prodCharge]
  simp [unitCharge]

/-- **The solver Jacobian** at the solved charge: `J(R_n, R_{n+1}) = (2 + 2^n)/(2(3 + 2·2^n))`, and
`0` off the next level. Here, on the pass/stop chain, the charge is the unit charge and the profile
is `shares`. -/
theorem solverJacobian_eq (n S : ℕ) :
    passStop.solverJacobian passStop.unitCharge shares n S =
      if S = n + 1 then solvedCharge n / (2 * (3 + 2 * 2 ^ n)) else 0 := by
  rw [solverJacobian, chargedLfp_eq, tangentMap, chain_meanMatrix_apply]
  split_ifs with h
  · rw [chainMean, tsum_bool]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, mul_zero,
      zero_add, mul_one]
    rw [chargedPhiAtShares_solvedCharge, prodCharge_solvedCharge_true]
    change solvedCharge n ^ 2 * ((3 + 2 * 2 ^ n) / (2 * solvedCharge n) / (3 + 2 * 2 ^ n) ^ 2) = _
    have hz0 := (solvedCharge_pos n).ne'
    have hzt := solvedCharge_ne_top n
    have hc0 : (3 + 2 * 2 ^ n : ℝ≥0∞) ≠ 0 := by simp
    have hct : (3 + 2 * 2 ^ n : ℝ≥0∞) ≠ ⊤ := by finiteness
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    have : (solvedCharge n).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hz0, hzt⟩
    have : (3 + 2 * 2 ^ n : ℝ≥0∞).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hc0, hct⟩
    field_simp
  · rfl

/-- **The solver Jacobian lies strictly below the mean matrix** on the chain's one nonzero entry of
each row: `J(R_n, R_{n+1}) < M(R_n, R_{n+1}) = 1/2` (the value `1/2` from
`InexactChainWitness.pricingOutput_chargedLfp`). Here, on the pass/stop chain, the charge is the
unit charge and the profile is `shares`. -/
theorem solverJacobian_lt_meanMatrix (n : ℕ) :
    passStop.solverJacobian passStop.unitCharge shares n (n + 1) <
      passStop.meanMatrix (passStop.pricingOutput passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares)) n (n + 1) := by
  rw [solverJacobian_eq, if_pos rfl, pricingOutput_chargedLfp, chain_meanMatrix_apply,
    if_pos rfl, chainMean_halfLaw]
  have hc0 : (3 + 2 * 2 ^ n : ℝ≥0∞) ≠ 0 := by simp
  have hzt := solvedCharge_ne_top n
  rw [← ENNReal.toReal_lt_toReal (by finiteness) (by norm_num)]
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, toReal_three_add, toReal_solvedCharge,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, div_lt_iff₀ (by positivity)]
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]

/-- The solver Jacobian lies below the mean matrix entrywise. Here, on the pass/stop chain, the
charge is the unit charge and the profile is `shares`. -/
theorem solverJacobian_le_meanMatrix (n S : ℕ) :
    passStop.solverJacobian passStop.unitCharge shares n S ≤
      passStop.meanMatrix (passStop.pricingOutput passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares)) n S := by
  by_cases h : S = n + 1
  · subst h
    exact (solverJacobian_lt_meanMatrix n).le
  · rw [solverJacobian_eq, if_neg h]
    exact zero_le

/-- **The tangent margin at `R_n`**: `Φ^lin_{Γ̄}(0)(R_n)/Γ̄(R_n) = 1/2 + 1/(2(3 + 2^{n+1}))`. Here,
on the pass/stop chain, the charge is the unit charge and the profile is `shares`. -/
theorem tangentConst_div_eq (n : ℕ) :
    passStop.tangentConst passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) n /
      passStop.chargedLfp passStop.unitCharge shares n =
      2⁻¹ + (2 * (3 + 2 * 2 ^ n))⁻¹ := by
  rw [chargedLfp_eq, tangentConst_apply, tsum_bool, chargedPhiAtShares_solvedCharge,
    prodCharge_solvedCharge_true, prodCharge_false]
  change (solvedCharge n ^ 2 * ((2 * solvedCharge n)⁻¹ / 1 ^ 2) * ((1 : ℝ≥0) : ℝ≥0∞) +
    solvedCharge n ^ 2 * ((3 + 2 * 2 ^ n) / (2 * solvedCharge n) / (3 + 2 * 2 ^ n) ^ 2) *
      ((1 : ℝ≥0) : ℝ≥0∞)) / solvedCharge n = _
  have hz0 := (solvedCharge_pos n).ne'
  have hzt := solvedCharge_ne_top n
  have hc0 : (3 + 2 * 2 ^ n : ℝ≥0∞) ≠ 0 := by simp
  have hct : (3 + 2 * 2 ^ n : ℝ≥0∞) ≠ ⊤ := by finiteness
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_div, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_inv, ENNReal.coe_one, ENNReal.toReal_one, one_pow, toReal_three_add,
    toReal_solvedCharge]
  field_simp

/-- **The tangent margin's infimum over the rules is `1/2`**, while the rule floor over the solved
charge has infimum `0` (`iInf_chargedPhiAtShares_zero_div`). Here, on the pass/stop chain, the
charge is the unit charge and the profile is `shares`. -/
theorem iInf_tangentConst_div :
    ⨅ n, passStop.tangentConst passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) n /
      passStop.chargedLfp passStop.unitCharge shares n = 2⁻¹ := by
  simp only [tangentConst_div_eq]
  rw [← ENNReal.add_iInf]
  convert add_zero (2⁻¹ : ℝ≥0∞)
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (2⁻¹ : ℝ≥0∞)) (by norm_num)) fun n => (iInf_le _ n).trans ?_) zero_le
  rw [← ENNReal.inv_pow]
  refine ENNReal.inv_le_inv.mpr ((le_add_self : (2 : ℝ≥0∞) * 2 ^ n ≤ 3 + 2 * 2 ^ n).trans' ?_
    |>.trans (le_mul_of_one_le_left' (by norm_num)))
  exact le_mul_of_one_le_left' (by norm_num)

/-! ### The read-off of the priced law and the escape row -/

/-- **The read-off of the priced law is `rtr = (1/4, 3/4)`** at every rule. Here, on the pass/stop
chain, the charge is the unit charge and the profile is `shares`. -/
theorem readOffPricedLaw_eq (n : ℕ) (b : passStop.Production n) :
    passStop.readOffPricedLaw passStop.unitCharge shares n b = if b then 3 / 4 else 4⁻¹ := by
  rw [readOffPricedLaw, pricingOutput_chargedLfp, prodChargeAtExpected,
    halfLaw_rows, chain_prodCharge, expectedCharge_halfLaw, expectedCharge_halfLaw]
  cases b
  · simp only [unitCharge, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero, ENNReal.coe_one,
      mul_one, Bool.false_eq_true, if_false]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_div, ENNReal.toReal_inv]
    norm_num
  · simp only [unitCharge, Bool.toNat_true, Nat.cast_one, one_mul, ENNReal.coe_one, if_true]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_div]
    norm_num

/-- **The root choice is not the profile at `R_0`**: `rtr(a at R_0) = 1/4` while
`sp(a at R_0) = 1/6`. Here, on the pass/stop chain, the charge is the unit charge and the profile is
`shares`. -/
theorem readOffPricedLaw_ne_shares :
    passStop.readOffPricedLaw passStop.unitCharge shares 0 false ≠ shares 0 false := by
  rw [readOffPricedLaw_eq, if_neg Bool.false_ne_true]
  simp only [shares, Bool.false_eq_true, if_false, pow_zero]
  rw [Ne, inv_inj]
  norm_num

/-- **The size-biased escape row is `(0, 1)`**: at the harmonic part `𝔥(R_n) = 2^n`, the row
`P(p|R_n)·Σ_S c_p(S)𝔥(S)/𝔥(R_n)` puts mass `1` on the pass production. Here, on the pass/stop chain,
the charge is the unit charge and the profile is `shares`. -/
theorem sizeBiased_eq (n : ℕ) (b : passStop.Production n) :
    passStop.pricingOutput passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) n b *
      (∑ S ∈ (passStop.mult n b).support, (passStop.mult n b S : ℝ≥0∞) *
        passStop.harmonicPart passStop.unitCharge shares
          (passStop.chargedLfp passStop.unitCharge shares) S) /
      passStop.harmonicPart passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) n = if b then 1 else 0 := by
  rw [pricingOutput_chargedLfp, halfLaw_rows]
  simp only [harmonicPart_chargedLfp]
  cases b
  · simp
  · change 2⁻¹ * (∑ S ∈ (Finsupp.single (n + 1) 1).support,
      ((Finsupp.single (n + 1) 1 S : ℕ) : ℝ≥0∞) * 2 ^ S) / 2 ^ n = if true = true then 1 else 0
    rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, if_pos rfl, Nat.cast_one, one_mul, pow_succ, ← mul_assoc,
      mul_comm (2⁻¹ : ℝ≥0∞), mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      mul_one, ENNReal.div_self (by simp) (by simp)]

/-- **The stop–escape recombination**: at every rule the profile is `1 − esc(R_n)` times the
read-off `rtr` plus `esc(R_n)` times the escape row (the profile-side split at this chain). -/
theorem shares_eq_stop_add_escape (n : ℕ) (b : passStop.Production n) :
    shares n b = (1 - 2 ^ n / (2 + 2 ^ n)) * (if b then 3 / 4 else 4⁻¹) +
      2 ^ n / (2 + 2 ^ n) * (if b then 1 else 0) := by
  have hx : passStop.IsSolvedCharge passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares) :=
    chargedLfp_eq ▸ isSolvedCharge_solvedCharge
  have h := hx.eq_stop_add_escape_of_any_charge isShareProfile_shares.isClosedShareProfile n b
  rw [hx.readOffPricedLaw_eq, readOffPricedLaw_eq, escapeProbability_eq, sizeBiased_eq] at h
  exact h

/-! ### The root-choice law: survival as a bracket -/

/-- The chain mean of the profile at `R_i` is its pass share. -/
theorem chainMean_shares (i : ℕ) : chainMean (fun _ b => b.toNat) shares i = shares i true := by
  rw [chainMean, tsum_bool]
  change shares i false * ((false.toNat : ℕ) : ℝ≥0∞) + shares i true * ((true.toNat : ℕ) : ℝ≥0∞) =
    _
  simp

/-- **The root-choice law survives from `R_0` with probability `Π_n sp(⟨R_{n+1}⟩ at R_n)`**, the
infimum of the finite products. Here, on the pass/stop chain, the profile is `shares`. -/
theorem one_sub_extinctionVector_rootChoice :
    1 - passStop.extinctionVector shares 0 = ⨅ j, ∏ i ∈ range j, shares i true := by
  have h := chain_extinctionVector_eq_of_linear isShareProfile_shares.rootChoiceLaw
    (fun _ b => Bool.toNat_le b) 0
  simp only [IsShareProfile.rootChoiceLaw_rows, zero_add, chainMean_shares] at h
  rw [h, ENNReal.sub_sub_cancel ENNReal.one_ne_top]
  exact (iInf_le _ 0).trans (by simp)

/-- The pass share is the complement of the terminal share. Here the profile is `shares`. -/
theorem shares_true_eq (i : ℕ) : shares i true = 1 - shares i false := by
  refine ENNReal.eq_sub_of_add_eq (isShareProfile_shares.1 i false).2 ?_
  have h := isShareProfile_shares.2 i
  rw [shareScale_apply, tsum_bool] at h
  rw [add_comm]
  exact h

/-- The terminal share of `R_i` is at most `2^{−(i+1)}`. Here the profile is `shares`. -/
theorem shares_false_le (i : ℕ) : shares i false ≤ 2⁻¹ ^ (i + 1) := by
  simp only [shares, Bool.false_eq_true, if_false]
  rw [← ENNReal.inv_pow, pow_succ, mul_comm]
  refine ENNReal.inv_le_inv.mpr ?_
  gcongr
  exact le_add_self

/-- The terminal shares from level `10` on sum to at most `2^{−10}`. Here the profile is `shares`.
-/
theorem sum_shares_false_le (t : ℕ) : ∑ i ∈ range t, shares (10 + i) false ≤ 2⁻¹ ^ 10 := by
  calc ∑ i ∈ range t, shares (10 + i) false ≤ ∑' i, (2⁻¹ : ℝ≥0∞) ^ 11 * 2⁻¹ ^ i :=
        (sum_le_sum fun i _ => (shares_false_le _).trans_eq (by ring)).trans
          (ENNReal.sum_le_tsum _)
    _ = 2⁻¹ ^ 10 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          pow_succ, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- The real value of the pass share. Here the profile is `shares`. -/
theorem toReal_shares_true (i : ℕ) :
    (shares i true).toReal = (3 + 2 * 2 ^ i) / (2 * (2 + 2 ^ i)) := by
  simp only [shares, if_true]
  rw [ENNReal.toReal_div, toReal_three_add, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  rw [show ((2 : ℝ≥0∞) + 2 ^ i).toReal = 2 + 2 ^ i from toReal_solvedCharge i]

/-- The first ten pass shares multiply to less than `0.5996`, and, discounted by `1 − 2^{−10}`, to
more than `0.599`. Here the profile is `shares`. -/
theorem prod_ten_bracket :
    (599 / 1000 : ℝ≥0∞) < (∏ i ∈ range 10, shares i true) * (1 - 2⁻¹ ^ 10) ∧
      ∏ i ∈ range 10, shares i true < 5996 / 10000 := by
  have hne : ∀ i, shares i true ≠ ⊤ := fun i => (isShareProfile_shares.1 i true).2
  have hP : (∏ i ∈ range 10, shares i true).toReal =
      ∏ i ∈ range 10, ((3 + 2 * 2 ^ i) / (2 * (2 + 2 ^ i)) : ℝ) := by
    rw [ENNReal.toReal_prod]
    exact prod_congr rfl fun i _ => toReal_shares_true i
  have hPt : ∏ i ∈ range 10, shares i true ≠ ⊤ := ENNReal.prod_ne_top fun i _ => hne i
  constructor
  · rw [← ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num))
      (ENNReal.mul_ne_top hPt (by finiteness)), ENNReal.toReal_mul, hP,
      ENNReal.toReal_sub_of_le (pow_le_one₀ zero_le (by norm_num)) ENNReal.one_ne_top]
    simp only [prod_range_succ, prod_range_zero]
    norm_num
  · rw [← ENNReal.toReal_lt_toReal hPt (ENNReal.div_ne_top (by norm_num) (by norm_num)), hP]
    simp only [prod_range_succ, prod_range_zero]
    norm_num

/-- **The root-choice law survives from `R_0` with probability in `(0.599, 0.5996)`**. Here, on the
pass/stop chain, the profile is `shares`. -/
theorem rootChoice_survival_bracket :
    (599 / 1000 : ℝ≥0∞) < 1 - passStop.extinctionVector shares 0 ∧
      1 - passStop.extinctionVector shares 0 < 5996 / 10000 := by
  rw [one_sub_extinctionVector_rootChoice]
  obtain ⟨hlo, hhi⟩ := prod_ten_bracket
  have hle1 : ∀ i, shares i true ≤ 1 := fun i => by rw [shares_true_eq]; exact tsub_le_self
  refine ⟨hlo.trans_le (le_iInf fun j => ?_), (iInf_le _ 10).trans_lt hhi⟩
  rcases le_total j 10 with hj | hj
  · calc (∏ i ∈ range 10, shares i true) * (1 - 2⁻¹ ^ 10) ≤ ∏ i ∈ range 10, shares i true :=
          mul_le_of_le_one_right' tsub_le_self
      _ = (∏ i ∈ range j, shares i true) * ∏ i ∈ Ico j 10, shares i true :=
          (prod_range_mul_prod_Ico _ hj).symm
      _ ≤ ∏ i ∈ range j, shares i true := mul_le_of_le_one_right' (prod_le_one' fun i _ => hle1 i)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [prod_range_add]
    have key : 1 - (2⁻¹ : ℝ≥0∞) ^ 10 ≤ ∏ i ∈ range t, shares (10 + i) true := calc
      1 - (2⁻¹ : ℝ≥0∞) ^ 10 ≤ 1 - ∑ i ∈ range t, shares (10 + i) false :=
          tsub_le_tsub_left (sum_shares_false_le t) 1
      _ ≤ ∏ i ∈ range t, (1 - shares (10 + i) false) := ENNReal.one_sub_sum_le_prod_one_sub _ _
      _ = ∏ i ∈ range t, shares (10 + i) true := prod_congr rfl fun i _ => (shares_true_eq _).symm
    gcongr

/-- **The slice of the output law is exactly the fibre**: a vector `y` finite and positive at every
rule gives the law `(1/2, 1/2)` a family of share scale one at every rule iff `y = 2 + b·2^n` for a
finite `b ≥ 0`. Here, on the pass/stop chain, the charge is the unit charge. -/
theorem mem_slice_iff (y : ℕ → ℝ≥0∞) :
    ((∀ n, 0 < y n ∧ y n ≠ ⊤) ∧
        ∀ n, passStop.shareScale (passStop.lawFamily passStop.unitCharge halfLaw y) n = 1) ↔
      ∃ b, b ≠ ⊤ ∧ y = fibrePoint b := by
  have hd : passStop.discountedExpectedCharge passStop.unitCharge halfLaw.rows 1 = fun _ => 2 := by
    rw [discountedExpectedCharge_one]
    exact funext expectedCharge_halfLaw
  have hset := shareScale_lawFamily_eq_set passStop.isPositiveCharge_unitCharge halfLaw
    one_ne_zero ENNReal.one_ne_top (fun n => by rw [hd]; exact ENNReal.ofNat_ne_top)
  have hy := Set.ext_iff.mp hset y
  simp only [Set.mem_ofPred_eq, Set.mem_image, hd] at hy
  rw [hy]
  simp only [NonnegKernel.IsScaledHarmonic, one_smul]
  constructor
  · rintro ⟨h, ⟨hh, hfin⟩, rfl⟩
    have hform := (isHarmonic_halfLaw_iff h).mp hh
    refine ⟨h 0, hfin 0, funext fun n => ?_⟩
    rw [Pi.add_apply, hform n, fibrePoint, mul_comm]
  · rintro ⟨b, hb, rfl⟩
    refine ⟨fun n => b * 2 ^ n, ⟨(isHarmonic_halfLaw_iff _).mpr fun n => ?_, fun n =>
      ENNReal.mul_ne_top hb (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)⟩, rfl⟩
    simp [mul_comm]

end InexactChainWitness

end CountableSkeleton

end PricedGrammars

end
