/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.TangentCalculus
public import PricedGrammars.Witness.CountableDoubledTerminalShareWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastGreatestSecant
import PricedGrammars.Countable.PassStopHarmonicRay

/-!
# The harmonic part as a difference of potentials fails at unnormalised shares

At a share profile, a positive charge and a least fixed point `Γ̄` finite at every rule, with `P`
the pricing output, `M` its mean matrix and `d` its charge per node, three things hold:
`Γ̄ = d + M Γ̄`; the harmonic part `𝔥` is the potential `Σ_k J^k Φ^lin_{Γ̄}(0)` of the tangent
linearisation less the expected charge of `P`; and `M^n Γ̄ → 𝔥` at every rule
(`CountableSkeleton.eq_chargePerNode_add_meanMatrix_smul_pricingOutput`,
`CountableSkeleton.harmonicPart_chargedLfp_eq_sub`,
`CountableSkeleton.tendsto_meanMatrix_pow_smul_harmonicPart`). Here each is read at the unit charge
and unnormalised shares.

On one rule with one terminal production, at the share `s`, the first holds only at `s = 1`, the
second exactly when `s ≥ 1` (the truncated difference is then `0 = 0`), and the third at every `s`.
On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩`, at one share vector of share scale above one at every
rule, all three fail at once: `Γ̄` takes the values `1` and `3/2` in turn, the pricing output stops
at `R_n` with probability `2^{-n}/8`, the expected charge from `R_0` is infinite, and
`(M^n Γ̄)(R_0)` has no limit.

## Main definitions

* `CountableSkeleton.HarmonicSplitWitness.oneRuleShare` — the share `s` at the one terminal
  production.
* `CountableSkeleton.HarmonicSplitWitness.stopProb`,
  `CountableSkeleton.HarmonicSplitWitness.passProb`,
  `CountableSkeleton.HarmonicSplitWitness.altCharge`,
  `CountableSkeleton.HarmonicSplitWitness.shares` — on the chain, the two output probabilities, the
  solved charge and the shares.

## Main results

* `CountableSkeleton.HarmonicSplitWitness.terminalRule_harmonicPart_split_iff` — one terminal
  production at the share `s`, positive and finite: which of the three hold.
* `CountableSkeleton.HarmonicSplitWitness.chargedLfp_eq`,
  `CountableSkeleton.HarmonicSplitWitness.pricingOutput_eq`,
  `CountableSkeleton.HarmonicSplitWitness.one_lt_shareScale` — on the chain, the least fixed point,
  its output, and the share scale above one at every rule.
* `CountableSkeleton.HarmonicSplitWitness.passStop_harmonicPart_split_fails` — on the chain, a
  productive skeleton with a charge floor, all three fail.

## Modeling decisions

* **The shares from the output.** On the chain the solved charge `x` and the output `P` are chosen
  first, and the share of a production `p` of `R_n` is `P(p)·γ_x(p)/x(n)`, at which `x` is a fixed
  point with output `P`.
* **The least fixed point by boundedness.** `x` lies between `1` and `3/2`, within a bounded factor
  of the least fixed point, so it is the least fixed point
  (`CountableSkeleton.eq_chargedLfp_of_le_smul`).
* The difference of the potential and the expected charge is the truncated difference in `[0, ∞]`.

## Scope

This module is a witness: one rule and one hand-built chain grammar; nothing here is a result about
every admissible grammar. At share scale at most one at every rule the third holds on every
countable skeleton (`CountableSkeleton.tendsto_meanMatrix_pow_smul_harmonicPart`); below share scale
one the first two are read on the one-rule grammar only.

## Tags

witness, countable skeleton, chain grammar, harmonic part, expected charge, share scale,
unnormalised shares
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HarmonicSplitWitness

/-! ### One rule, one terminal production -/

section Terminal

open DoubledTerminalShareWitness

/-- **The share `s`** at the one terminal production of the one rule. -/
def oneRuleShare (s : ℝ≥0∞) : ∀ R, terminalRule.Production R → ℝ≥0∞ := fun _ _ => s

/-- **One terminal production at the share `s`, unit charge**: the skeleton is productive, the share
is positive and finite, the share scale is `s` and the least fixed point is `1/s`. The least fixed
point is `d + M Γ̄` exactly when `s = 1`; the harmonic part is the potential of the tangent
linearisation less the expected charge exactly when `1 ≤ s`; and the powers of the mean matrix
carry `Γ̄` to the harmonic part at every such `s`. -/
theorem terminalRule_harmonicPart_split_iff {s : ℝ≥0∞} (h0 : 0 < s) (ht : s ≠ ⊤) :
    let G := terminalRule
    let Γ := G.chargedLfp G.unitCharge (oneRuleShare s)
    let P := G.pricingOutput G.unitCharge (oneRuleShare s) Γ
    G.Productive ∧ G.IsUnnormalizedShares (oneRuleShare s) ∧
      (∀ R, G.shareScale (oneRuleShare s) R = s) ∧ (∀ R, Γ R = s⁻¹) ∧
      (Γ = G.chargePerNode G.unitCharge P + G.meanMatrix P • Γ ↔ s = 1) ∧
      (G.harmonicPart G.unitCharge (oneRuleShare s) Γ =
        (G.solverJacobian G.unitCharge (oneRuleShare s)).potential
          (G.tangentConst G.unitCharge (oneRuleShare s) Γ) - G.expectedCharge G.unitCharge P ↔
        1 ≤ s) ∧
      ∀ R, Tendsto (fun n => (G.meanMatrix P ^ n • Γ) R) atTop
        (𝓝 (G.harmonicPart G.unitCharge (oneRuleShare s) Γ R)) := by
  intro G Γ P
  have hm : G.IsUnnormalizedShares (oneRuleShare s) := fun _ _ => ⟨h0, ht⟩
  have hΓ : ∀ R, Γ R = s⁻¹ := fun R => by
    change G.chargedLfp G.unitCharge (oneRuleShare s) R = s⁻¹
    rw [← congrFun (chargedPhiAtShares_chargedLfp G.unitCharge (oneRuleShare s)) R]
    exact chargedPhiAtShares_terminalRule (oneRuleShare s) _ R
  have hfin : ∀ R, Γ R ≠ ⊤ := fun R => by rw [hΓ]; exact ENNReal.inv_ne_top.mpr h0.ne'
  have hP : ∀ R p, P R p = 1 := fun R p => by
    change G.pricingOutput _ _ _ R p = 1
    rw [pricingOutput_apply]
    change s * Γ R / G.prodCharge G.unitCharge Γ p = 1
    rw [hΓ, ENNReal.mul_inv_cancel h0.ne' ht]
    simp [prodCharge, unitCharge]
  have hM : ∀ v : Unit → ℝ≥0∞, G.meanMatrix P • v = 0 := fun v => by
    funext R
    simp [NonnegKernel.smul_apply, meanMatrix_apply]
  have hd : G.chargePerNode G.unitCharge P = 1 := by
    funext R
    rw [chargePerNode_apply]
    refine (tsum_production _).trans ?_
    simp [hP, unitCharge]
  have hE : G.expectedCharge G.unitCharge P = 1 := by
    rw [expectedCharge, NonnegKernel.potential_eq, hM, add_zero, hd]
  have hpow : ∀ n, 1 ≤ n → G.meanMatrix P ^ n • Γ = 0 := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_one, mul_smul, hM]
  have hh : G.harmonicPart G.unitCharge (oneRuleShare s) Γ = 0 := by
    funext R
    rw [harmonicPart_apply]
    exact le_antisymm ((iInf_le _ 1).trans (congrFun (hpow 1 le_rfl) R).le) bot_le
  refine ⟨productive_terminalRule, hm, fun R => tsum_production fun _ => s, hΓ, ?_, ?_, fun R => ?_⟩
  · rw [hM, add_zero, hd, funext_iff]
    simp [hΓ]
  · rw [hh, ← chargedLfp_eq_potential_solverJacobian hm hfin, hE, funext_iff]
    simp only [Pi.sub_apply, Pi.zero_apply, Pi.one_apply]
    change (∀ R, 0 = Γ R - 1) ↔ _
    simp [hΓ, eq_comm (a := (0 : ℝ≥0∞)), tsub_eq_zero_iff_le]
  · rw [hh]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hpow n hn]

end Terminal

/-! ### The pass/stop chain at share scale above one -/

/-- **The probability `2^{-n}/8`** with which the output stops at `R_n`. -/
def stopProb (n : ℕ) : ℝ≥0 := 8⁻¹ * 2⁻¹ ^ n

/-- **The probability `1 − 2^{-n}/8`** with which the output passes at `R_n`. -/
def passProb (n : ℕ) : ℝ≥0 := 1 - stopProb n

/-- **The solved charge** of the chain: `1` at the even levels, `3/2` at the odd ones. Here the
charge is the unit charge and the shares are `HarmonicSplitWitness.shares`. -/
def altCharge (n : ℕ) : ℝ≥0 := if Even n then 1 else 3 / 2

/-- **The shares** of the chain: the stop share `P(a)/x(n)` and the pass share
`P(⟨R_{n+1}⟩)·(1 + x(n+1))/x(n)`, with `P` the output and `x` the solved charge. -/
def shares : ∀ n, passStop.Production n → ℝ≥0∞ := fun n b =>
  ((if b then passProb n * (1 + altCharge (n + 1)) / altCharge n
    else stopProb n / altCharge n : ℝ≥0) : ℝ≥0∞)

theorem stopProb_pos (n : ℕ) : 0 < stopProb n := by unfold stopProb; positivity

theorem stopProb_le (n : ℕ) : stopProb n ≤ 8⁻¹ :=
  mul_le_of_le_one_right' (pow_le_one₀ zero_le (by norm_num))

theorem stopProb_le_one (n : ℕ) : stopProb n ≤ 1 :=
  (stopProb_le n).trans (inv_le_one_of_one_le₀ (by norm_num))

theorem coe_passProb (n : ℕ) : (passProb n : ℝ) = 1 - stopProb n :=
  NNReal.coe_sub (stopProb_le_one n)

theorem passProb_pos (n : ℕ) : 0 < passProb n :=
  tsub_pos_of_lt ((stopProb_le n).trans_lt (by norm_num))

theorem stopProb_add_passProb (n : ℕ) : stopProb n + passProb n = 1 :=
  add_tsub_cancel_of_le (stopProb_le_one n)

theorem one_le_altCharge (n : ℕ) : 1 ≤ altCharge n := by
  unfold altCharge; split_ifs
  · exact le_rfl
  · rw [← NNReal.coe_le_coe]; norm_num

theorem altCharge_le (n : ℕ) : altCharge n ≤ 3 / 2 := by
  unfold altCharge; split_ifs
  · rw [← NNReal.coe_le_coe]; norm_num
  · exact le_rfl

theorem altCharge_pos (n : ℕ) : 0 < altCharge n := one_pos.trans_le (one_le_altCharge n)

theorem isUnnormalizedShares_shares : passStop.IsUnnormalizedShares shares := by
  intro n b
  refine ⟨ENNReal.coe_pos.mpr ?_, ENNReal.coe_ne_top⟩
  have := altCharge_pos n
  have := altCharge_pos (n + 1)
  have := passProb_pos n
  have := stopProb_pos n
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> positivity

/-- **The share scale is above one at every rule.** Here the shares are
`HarmonicSplitWitness.shares`. -/
theorem one_lt_shareScale (n : ℕ) : 1 < passStop.shareScale shares n := by
  change 1 < ∑' b : Bool, shares n b
  rw [tsum_bool]
  simp only [shares, Bool.false_eq_true, if_false, if_true]
  rw [← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  push_cast
  rw [coe_passProb]
  have h : (stopProb n : ℝ) ≤ 8⁻¹ := by exact_mod_cast stopProb_le n
  rcases Nat.even_or_odd n with hn | hn
  · have hn' : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
    simp only [altCharge, hn, hn', if_true, if_false]
    push_cast
    linarith
  · have hn' : Even (n + 1) := by simpa [Nat.even_add_one] using hn
    simp only [altCharge, Nat.not_even_iff_odd.mpr hn, hn', if_true, if_false]
    push_cast
    linarith

theorem shareScale_ne_top (n : ℕ) : passStop.shareScale shares n ≠ ⊤ := by
  change ∑' b : Bool, shares n b ≠ ⊤
  rw [tsum_bool]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩

/-- **The alternating vector is a solved charge.** Here the charge is the unit charge and the shares
are `HarmonicSplitWitness.shares`. -/
theorem isSolvedCharge_altCharge :
    passStop.IsSolvedCharge passStop.unitCharge shares fun n => altCharge n := by
  refine (chain_isSolvedCharge_iff _ _ _).mpr
    ⟨fun n => ENNReal.coe_pos.mpr (altCharge_pos n), fun n => ENNReal.coe_ne_top, fun n => ?_⟩
  have h0 := (altCharge_pos n).ne'
  have h1 : (1 + altCharge (n + 1)) ≠ 0 := by positivity
  have hsum : stopProb n / altCharge n + passProb n * (1 + altCharge (n + 1)) / altCharge n /
      (1 + altCharge (n + 1)) = (altCharge n)⁻¹ := by
    rw [div_right_comm, mul_div_cancel_right₀ _ h1, ← add_div, stopProb_add_passProb, one_div]
  rw [chainPricingStep, tsum_bool]
  simp only [shares, unitCharge, Bool.false_eq_true, if_false, if_true, Bool.toNat_false,
    Bool.toNat_true, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, ENNReal.coe_one,
    div_one]
  rw [← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.coe_div h1, ← ENNReal.coe_add, hsum,
    ENNReal.coe_inv h0, inv_inv]

/-- The share scale is at most `5/2` at every rule. Here the shares are
`HarmonicSplitWitness.shares`. -/
theorem shareScale_le (n : ℕ) : passStop.shareScale shares n ≤ ((5 / 2 : ℝ≥0) : ℝ≥0∞) := by
  change ∑' b : Bool, shares n b ≤ _
  rw [tsum_bool]
  simp only [shares, Bool.false_eq_true, if_false, if_true]
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← add_div]
  refine (div_le_self zero_le (one_le_altCharge n)).trans ?_
  calc stopProb n + passProb n * (1 + altCharge (n + 1))
      = 1 + passProb n * altCharge (n + 1) := by
        rw [mul_add, mul_one, ← add_assoc, stopProb_add_passProb]
    _ ≤ 1 + 1 * (3 / 2) := by
        gcongr
        · exact tsub_le_self
        · exact altCharge_le _
    _ = 5 / 2 := by rw [← NNReal.coe_inj]; push_cast; norm_num

/-- The least fixed point is at least `2/5` at every rule. Here the charge is the unit charge and
the shares are `HarmonicSplitWitness.shares`. -/
theorem inv_le_chargedLfp (n : ℕ) :
    ((5 / 2 : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ passStop.chargedLfp passStop.unitCharge shares n := by
  rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_apply]
  refine ENNReal.inv_le_inv.mpr ((ENNReal.tsum_le_tsum fun p => ?_).trans (shareScale_le n))
  refine ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' ?_)
  rw [prodCharge_eq_tsum]
  exact le_add_right (by simp [unitCharge])

/-- **The least fixed point is the alternating vector** `1, 3/2, 1, 3/2, …`. Here the charge is the
unit charge and the shares are `HarmonicSplitWitness.shares`. -/
theorem chargedLfp_eq :
    passStop.chargedLfp passStop.unitCharge shares = fun n => (altCharge n : ℝ≥0∞) := by
  have hrf : passStop.HasPositiveRuleFloor passStop.unitCharge shares :=
    passStop.hasChargeFloor_unitCharge.hasPerRuleChargeFloor.hasPositiveRuleFloor shareScale_ne_top
  refine (eq_chargedLfp_of_le_smul passStop.isPositiveCharge_unitCharge isUnnormalizedShares_shares
    (isSolvedCharge_chargedLfp passStop_productive isUnnormalizedShares_shares hrf)
    isSolvedCharge_altCharge (c := 4) ENNReal.ofNat_ne_top fun n => ?_).symm
  calc (altCharge n : ℝ≥0∞) ≤ ((4 * (5 / 2)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr ((altCharge_le n).trans (by rw [← NNReal.coe_le_coe]; norm_num))
    _ = 4 * ((5 / 2 : ℝ≥0) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.coe_mul, ENNReal.coe_inv (by norm_num)]; rfl
    _ ≤ _ := mul_le_mul_right (inv_le_chargedLfp n) 4

/-- **The output stops at `R_n` with probability `2^{-n}/8`** and passes otherwise. Here the charge
is the unit charge and the shares are `HarmonicSplitWitness.shares`. -/
theorem pricingOutput_eq :
    passStop.pricingOutput passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) =
      fun n b => ((if b then passProb n else stopProb n : ℝ≥0) : ℝ≥0∞) := by
  funext n b
  have h0 := (altCharge_pos n).ne'
  have h1 : (1 + altCharge (n + 1)) ≠ 0 := by positivity
  rw [chargedLfp_eq, chain_pricingOutput_apply]
  cases b
  · simp only [shares, unitCharge, Bool.false_eq_true, if_false, Bool.toNat_false, Nat.cast_zero,
      zero_mul, add_zero, ENNReal.coe_one, div_one]
    rw [← ENNReal.coe_mul, div_mul_cancel₀ _ h0]
  · simp only [shares, unitCharge, if_true, Bool.toNat_true, Nat.cast_one, one_mul,
      ENNReal.coe_one]
    rw [← ENNReal.coe_mul, div_mul_cancel₀ _ h0, ← ENNReal.coe_one, ← ENNReal.coe_add,
      ← ENNReal.coe_div h1, mul_div_cancel_right₀ _ h1]

/-- The chain mean of the output at `R_n` is the pass probability. Here the charge is the unit
charge and the shares are `HarmonicSplitWitness.shares`. -/
theorem chainMean_eq (n : ℕ) :
    chainMean (fun _ b => b.toNat) (passStop.pricingOutput passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares)) n = passProb n := by
  rw [chainMean, tsum_bool, pricingOutput_eq]
  simp

/-- The charge per node of the output is `1` at every rule. Here the charge is the unit charge and
the shares are `HarmonicSplitWitness.shares`. -/
theorem chargePerNode_eq (n : ℕ) :
    passStop.chargePerNode passStop.unitCharge (passStop.pricingOutput passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares)) n = 1 := by
  rw [chargePerNode_apply, pricingOutput_eq]
  refine (tsum_bool _).trans ?_
  simp only [unitCharge, Bool.false_eq_true, if_false, if_true, ENNReal.coe_one, mul_one]
  rw [← ENNReal.coe_add, stopProb_add_passProb, ENNReal.coe_one]

/-- **The output passes at the first `j` rules with probability at least `3/4`.** -/
theorem three_quarters_le_prod (j : ℕ) :
    (3 / 4 : ℝ≥0) ≤ ∏ i ∈ range j, passProb i := by
  rw [← NNReal.coe_le_coe]
  push_cast
  refine le_trans ?_ (one_sub_sum_le_prod (range j) (b := fun i => (passProb i : ℝ))
    (fun i _ => NNReal.coe_nonneg _) fun i _ => by
      exact_mod_cast tsub_le_self (a := (1 : ℝ≥0)) (b := stopProb i))
  have h : ∑ i ∈ range j, (1 - (passProb i : ℝ)) ≤ 1 / 4 := by
    simp only [coe_passProb, sub_sub_cancel, stopProb]
    push_cast
    rw [← mul_sum]
    have := sum_le_hasSum (range j) (fun i _ => by positivity)
      (hasSum_geometric_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))
    norm_num at this ⊢
    linarith
  linarith

theorem prod_le_one (j : ℕ) : ∏ i ∈ range j, passProb i ≤ 1 :=
  prod_le_one' fun _ _ => tsub_le_self

/-- `(M^j Γ̄)(R_0) = (Π_{i<j} (1 − 2^{-i}/8))·Γ̄(R_j)`. Here `Γ̄` is the least fixed point at the
unit charge and the shares `HarmonicSplitWitness.shares`, and `M` is the mean matrix of its pricing
output. -/
theorem meanMatrix_pow_smul_zero (j : ℕ) :
    (passStop.meanMatrix (passStop.pricingOutput passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares)) ^ j •
      passStop.chargedLfp passStop.unitCharge shares) 0 =
      ((∏ i ∈ range j, passProb i) * altCharge j : ℝ≥0) := by
  rw [chain_meanMatrix_pow_smul_apply]
  simp only [chainMean_eq, zero_add]
  rw [chargedLfp_eq]
  push_cast
  rfl

/-- **The expected charge of the output from `R_0` is infinite.** Here the charge is the unit charge
and the shares are `HarmonicSplitWitness.shares`. -/
theorem expectedCharge_zero_eq_top :
    passStop.expectedCharge passStop.unitCharge (passStop.pricingOutput passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares)) 0 = ⊤ := by
  rw [chain_expectedCharge_apply]
  simp only [chainMean_eq, chargePerNode_eq, zero_add, mul_one]
  refine top_unique ?_
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := ((3 / 4 : ℝ≥0) : ℝ≥0∞))
    (by norm_num)]
  exact ENNReal.tsum_le_tsum fun j => by exact_mod_cast three_quarters_le_prod j

/-- **The harmonic part at `R_0` is positive**, at least `3/4`. Here the charge is the unit charge
and the shares are `HarmonicSplitWitness.shares`. -/
theorem three_quarters_le_harmonicPart :
    ((3 / 4 : ℝ≥0) : ℝ≥0∞) ≤ passStop.harmonicPart passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares) 0 := by
  rw [harmonicPart_apply]
  refine le_iInf fun j => ?_
  rw [meanMatrix_pow_smul_zero]
  exact ENNReal.coe_le_coe.mpr
    ((three_quarters_le_prod j).trans (le_mul_of_one_le_right' (one_le_altCharge j)))

/-- **The powers of the mean matrix applied to the least fixed point have no limit at `R_0`**: they
are at most `1` at the even powers and at least `9/8` at the odd ones. Here the charge is the unit
charge and the shares are `HarmonicSplitWitness.shares`. -/
theorem not_tendsto_meanMatrix_pow_smul_zero (l : ℝ≥0∞) :
    ¬ Tendsto (fun j => (passStop.meanMatrix (passStop.pricingOutput passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares)) ^ j •
      passStop.chargedLfp passStop.unitCharge shares) 0) atTop (𝓝 l) := by
  intro h
  simp only [meanMatrix_pow_smul_zero] at h
  have he : l ≤ 1 := by
    refine le_of_tendsto' (h.comp (tendsto_id.nsmul_atTop two_pos)) fun j => ?_
    have : Even (2 * j) := even_two_mul j
    simp only [Function.comp_apply, id, smul_eq_mul, altCharge, this, if_true, mul_one]
    exact_mod_cast prod_le_one (2 * j)
  have ho : ((9 / 8 : ℝ≥0) : ℝ≥0∞) ≤ l := by
    refine ge_of_tendsto' (h.comp (tendsto_atTop_mono (fun j => (by omega : j ≤ 2 * j + 1))
      tendsto_id)) fun j => ?_
    have : ¬ Even (2 * j + 1) := by simp
    simp only [Function.comp_apply, altCharge, this, if_false]
    refine ENNReal.coe_le_coe.mpr (le_trans ?_ (mul_le_mul_left (three_quarters_le_prod _) _))
    rw [← NNReal.coe_le_coe]; norm_num
  have : ((9 / 8 : ℝ≥0) : ℝ≥0∞) ≤ 1 := ho.trans he
  rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at this
  norm_num at this

/-- **The three readings of the harmonic part can fail together above share scale one.** On the
pass/stop chain at the unit charge and the shares `HarmonicSplitWitness.shares`: the skeleton is
productive, the charge has a floor, the shares are positive and finite, the share scale is above one
and the least fixed point `Γ̄` finite at every rule. Then `Γ̄ ≠ d + M Γ̄` at every rule; at `R_0`
the potential of the tangent linearisation less the expected charge is `0` while the harmonic part
is positive; and `(M^n Γ̄)(R_0)` has no limit. -/
theorem passStop_harmonicPart_split_fails :
    let G := passStop
    let Γ := G.chargedLfp G.unitCharge shares
    let P := G.pricingOutput G.unitCharge shares Γ
    G.Productive ∧ G.HasChargeFloor G.unitCharge ∧ G.IsUnnormalizedShares shares ∧
      (∀ n, 1 < G.shareScale shares n) ∧ (∀ n, Γ n ≠ ⊤) ∧
      (∀ n, Γ n ≠ (G.chargePerNode G.unitCharge P + G.meanMatrix P • Γ) n) ∧
      ((G.solverJacobian G.unitCharge shares).potential (G.tangentConst G.unitCharge shares Γ) -
        G.expectedCharge G.unitCharge P) 0 = 0 ∧
      0 < G.harmonicPart G.unitCharge shares Γ 0 ∧
      ∀ l, ¬ Tendsto (fun n => (G.meanMatrix P ^ n • Γ) 0) atTop (𝓝 l) := by
  intro G Γ P
  have hΓ : ∀ n, Γ n = altCharge n := fun n => congrFun chargedLfp_eq n
  have hfin : ∀ n, Γ n ≠ ⊤ := fun n => by rw [hΓ]; exact ENNReal.coe_ne_top
  refine ⟨passStop_productive, hasChargeFloor_unitCharge, isUnnormalizedShares_shares,
    one_lt_shareScale, hfin, fun n h => ?_, ?_, ?_, not_tendsto_meanMatrix_pow_smul_zero⟩
  · rw [chargePerNode_add_meanMatrix_smul_pricingOutput G.isPositiveCharge_unitCharge hfin] at h
    have h0 : Γ n ≠ 0 := by rw [hΓ]; exact_mod_cast (altCharge_pos n).ne'
    have hlt := ENNReal.mul_lt_mul_left h0 (hfin n) (one_lt_shareScale n)
    rw [one_mul, ← h] at hlt
    exact lt_irrefl _ hlt
  · rw [Pi.sub_apply, expectedCharge_zero_eq_top]
    exact tsub_eq_zero_of_le le_top
  · exact lt_of_lt_of_le (by norm_num) three_quarters_le_harmonicPart

end HarmonicSplitWitness

end CountableSkeleton

end PricedGrammars
