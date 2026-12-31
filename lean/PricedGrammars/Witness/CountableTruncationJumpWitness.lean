/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableChainWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.TruncationLimit

/-!
# Two pass/stop chains: the truncation jumps, and its gap decays like `1/n`

Both witnesses are the pass/stop chain `R_k → a | ⟨R_{k+1}⟩` at the unit charge, read through the
iterates from zero `Φ^n(0)`, the truncation brackets from below.

The inexact chain (the profile `CountableSkeleton.InexactChainWitness.shares`): its least fixed
point is `Γ̄(R_k) = 2 + 2^k`, its output law has expected charge `2` at every rule and the harmonic
part is `2^k`. The iterates from zero at `R_k` converge to `2 + 2^k`, not to `2`: the brackets close
on the solved charge, and the expected charge does not pass to the limit of the truncations. Its gap
at `R_0` is `3/(1 + ψ_n)` with `n/2 ≤ ψ_n ≤ 3n`, so it also decays like `1/n`. Its floor modulus
`inf_k Φ(0)(R_k)/Γ̄(R_k)` is `0`
(`CountableSkeleton.InexactChainWitness.iInf_chargedPhiAtShares_zero_div`).

The slow chain: at the pass share `(1 − 2^{−(k+1)})(1 + 2^{−(k+2)})` the least fixed point is
`Γ̄(R_k) = 2^{k+1}`, and the gap of the iterate from zero at `R_0` is exactly `2/(1 + φ_n)` for a
ratio `φ_n` with `n/2 ≤ φ_n ≤ 10n`: the gap lies between `2/(10n + 1)` and `4/(n + 2)`, so it decays
like `1/n` and is not bounded by any geometric sequence.

## Main definitions

* `CountableSkeleton.TruncationJumpWitness.levelScale` — `t_k = 2^{k+1}`.
* `CountableSkeleton.TruncationJumpWitness.stopShare`,
  `CountableSkeleton.TruncationJumpWitness.passShare` — `(t + 1)/(2t²)` and `(t − 1)(2t + 1)/(2t²)`
  at `t = t_k`.
* `CountableSkeleton.TruncationJumpWitness.slowShares` — that profile on the pass/stop chain.
* `CountableSkeleton.TruncationJumpWitness.gapRatio` — the ratio `φ_j(k)` of the iterate from zero
  to its gap: `φ_0 = 0`, `φ_{j+1}(k) = ((2t_k + 1)φ_j(k+1) + 1)/(t_k − 1)`.
* `CountableSkeleton.TruncationJumpWitness.inexactGapRatio` — the same ratio `ψ_j(k)` on the inexact
  chain: `ψ_{j+1}(k) = 2(1 + 1/x_{k+1})ψ_j(k+1) + 2/x_{k+1}`, `x_k = 2 + 2^k`.

## Main results

* `CountableSkeleton.TruncationJumpWitness.tendsto_iterate_zero_inexactChain`,
  `CountableSkeleton.TruncationJumpWitness.expectedCharge_lt_chargedLfp_inexactChain`
  — on the inexact chain the iterates from zero at `R_k` converge to `2 + 2^k`, while the output
  law's expected charge is `2 < 2 + 2^k`.
* `CountableSkeleton.TruncationJumpWitness.iterate_zero_shares`,
  `CountableSkeleton.TruncationJumpWitness.gap_inexactChain` — on the inexact chain
  `Φ^j(0)(R_k) = x_k ψ_j(k)/(1 + ψ_j(k))`, and at every `n` the gap at `R_0` lies in
  `[3/(3n + 1), 6/(n + 2)]`.
* `CountableSkeleton.TruncationJumpWitness.isShareProfile_slowShares` — the slow shares are a
  share profile.
* `CountableSkeleton.TruncationJumpWitness.iterate_zero_slowShares` — `Φ^j(0)(R_k) =
  t_k φ_j(k)/(1 + φ_j(k))`.
* `CountableSkeleton.TruncationJumpWitness.chargedLfp_slowShares` — `Γ̄(R_k) = 2^{k+1}`.
* `CountableSkeleton.TruncationJumpWitness.gap_slowShares` — at every `n`, the gap
  `Γ̄(R_0) − Φ^n(0)(R_0)` lies in `[2/(10n + 1), 4/(n + 2)]`.
* `CountableSkeleton.TruncationJumpWitness.not_geometric_gap_slowShares` — no `C` and `0 ≤ r < 1`
  bound that gap by `C·r^n` at every `n`.

## Modeling decisions

* **One skeleton for both.** The slow chain reuses the pass/stop chain
  `CountableSkeleton.passStop` with another profile.
* **Real arithmetic.** On the slow chain every iterate from zero is finite; it is computed as the
  real number `t_k φ_j(k)/(1 + φ_j(k))` read in `[0, ∞]`, and the gap is stated between the real
  values.

## Scope

These are witnesses: hand-built chains with infinitely many rules; nothing here is a result about
every admissible grammar. The decimal values of the iterates from zero on the inexact chain at
particular depths are not computed; its limit and the order `1/n` of its gap are.

## Tags

witness, countable skeleton, chain grammar, truncation, iterate from zero, harmonic part, rate
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TruncationJumpWitness

open InexactChainWitness

/-! ### The inexact chain: the truncation jumps -/

/-- **On the inexact chain the iterates from zero converge to `2 + 2^k`** at `R_k`. Here the charge
is the unit charge. -/
theorem tendsto_iterate_zero_inexactChain (k : ℕ) :
    Tendsto (fun n => (passStop.chargedPhiAtShares passStop.unitCharge shares)^[n] 0 k) atTop
      (𝓝 (2 + 2 ^ k)) := by
  have hRF : passStop.HasPositiveRuleFloor passStop.unitCharge shares :=
    passStop.hasChargeFloor_unitCharge.hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile
      isShareProfile_shares
  have h := tendsto_iterate_zero_chargedLfp hRF k
  rwa [chargedLfp_eq] at h

/-- **On the inexact chain the brackets do not close on the law's expected charge**: the output
law's expected charge at `R_k` is `2`, strictly below `Γ̄(R_k) = 2 + 2^k`, the limit of the iterates
from zero (`CountableSkeleton.TruncationJumpWitness.tendsto_iterate_zero_inexactChain`). Here the
charge is the unit charge. -/
theorem expectedCharge_lt_chargedLfp_inexactChain (k : ℕ) :
    passStop.expectedCharge passStop.unitCharge (passStop.pricingOutput passStop.unitCharge
        shares (passStop.chargedLfp passStop.unitCharge shares)) k = 2 ∧
      passStop.expectedCharge passStop.unitCharge (passStop.pricingOutput passStop.unitCharge
        shares (passStop.chargedLfp passStop.unitCharge shares)) k <
      passStop.chargedLfp passStop.unitCharge shares k := by
  have hfin : ∀ S, passStop.chargedLfp passStop.unitCharge shares S ≠ ⊤ := fun S => by
    rw [chargedLfp_eq]
    exact solvedCharge_ne_top S
  have hh : passStop.harmonicPart passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares) k ≠ 0 := by
    rw [harmonicPart_chargedLfp]
    exact pow_ne_zero _ two_ne_zero
  exact ⟨expectedCharge_pricingOutput k,
    expectedCharge_lt_chargedLfp_of_harmonicPart_ne_zero
      passStop.isPositiveCharge_unitCharge isShareProfile_shares.isClosedShareProfile hfin hh⟩

/-! ### The inexact chain: its gap also decays like `1/n` -/

/-- **The inexact chain's ratio of the iterate from zero to its gap** at `R_k` after `j` steps:
`ψ_0 = 0`, `ψ_{j+1}(k) = 2(1 + 1/x_{k+1})ψ_j(k+1) + 2/x_{k+1}`, `x_k = 2 + 2^k`. -/
def inexactGapRatio : ℕ → ℕ → ℝ
  | 0, _ => 0
  | j + 1, k => 2 * (1 + 1 / (2 + 2 ^ (k + 1))) * inexactGapRatio j (k + 1) +
      2 / (2 + 2 ^ (k + 1))

theorem shares_eq_ofReal (n : ℕ) (b : Bool) :
    shares n b = ENNReal.ofReal
      (if b then (3 + 2 * 2 ^ n) / (2 * (2 + 2 ^ n)) else (2 * (2 + 2 ^ n))⁻¹) := by
  have h2 : (0 : ℝ) < 2 * (2 + 2 ^ n) := by positivity
  cases b
  · simp only [shares, Bool.false_eq_true, if_false]
    rw [ENNReal.ofReal_inv_of_pos h2, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  · simp only [shares, if_true]
    rw [ENNReal.ofReal_div_of_pos h2, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (by norm_num) (by positivity),
      ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (by norm_num)]
    norm_num

theorem inexactGapRatio_nonneg : ∀ j k, 0 ≤ inexactGapRatio j k
  | 0, _ => le_rfl
  | j + 1, k => by
    have := inexactGapRatio_nonneg j (k + 1)
    simp only [inexactGapRatio]
    positivity

/-- One step of the charged operator on the inexact chain at a finite value `y ≥ 0` of the next rule
and at the unit charge. -/
theorem chainPricingStep_shares (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    chainPricingStep (fun _ b => b.toNat) passStop.unitCharge shares k (ENNReal.ofReal y) =
      ENNReal.ofReal (((2 * (2 + 2 ^ k))⁻¹ + (3 + 2 * 2 ^ k) / (2 * (2 + 2 ^ k)) / (1 + y))⁻¹) := by
  have h1y : (0 : ℝ) < 1 + y := by linarith
  have hs : (0 : ℝ) < (2 * (2 + 2 ^ k))⁻¹ := by positivity
  have hp : (0 : ℝ) < (3 + 2 * 2 ^ k) / (2 * (2 + 2 ^ k)) := by positivity
  have hsum : 0 < (2 * (2 + 2 ^ k))⁻¹ + (3 + 2 * 2 ^ k) / (2 * (2 + 2 ^ k)) / (1 + y) :=
    add_pos_of_pos_of_nonneg hs (div_pos hp h1y).le
  simp only [chainPricingStep, tsum_bool, shares_eq_ofReal, if_true, Bool.false_eq_true,
    if_false, unitCharge, Bool.toNat_true, Bool.toNat_false, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, add_zero, ENNReal.coe_one, div_one]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hy,
    ← ENNReal.ofReal_div_of_pos h1y, ← ENNReal.ofReal_add hs.le (div_pos hp h1y).le,
    ENNReal.ofReal_inv_of_pos hsum]

/-- The real step identity on the inexact chain, for `f ≥ 0`. -/
theorem inexact_step_identity (k : ℕ) {f : ℝ} (hf : 0 ≤ f) :
    ((2 * (2 + 2 ^ k))⁻¹ + (3 + 2 * 2 ^ k) / (2 * (2 + 2 ^ k)) /
        (1 + (2 + 2 ^ (k + 1)) * f / (1 + f)))⁻¹ =
      (2 + 2 ^ k) * (2 * (1 + 1 / (2 + 2 ^ (k + 1))) * f + 2 / (2 + 2 ^ (k + 1))) /
        (1 + (2 * (1 + 1 / (2 + 2 ^ (k + 1))) * f + 2 / (2 + 2 ^ (k + 1)))) := by
  rw [pow_succ]
  set T : ℝ := 2 ^ k
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have h2 : (1 + f) ≠ 0 := by linarith
  have e1 : 1 + (2 + T * 2) * f / (1 + f) = (1 + f + (2 + 2 * T) * f) / (1 + f) := by
    field_simp
  have h3 : (1 + f + (2 + 2 * T) * f) ≠ 0 := by nlinarith
  rw [e1]
  have h4 : (2 + T * 2) ≠ 0 := by linarith
  have h5 : (2 + T) ≠ 0 := by linarith
  have h6 : ((2 + T * 2) + 2 * (2 + T * 2 + 1) * f + 2) ≠ 0 := by nlinarith
  field_simp
  ring

/-- **The iterates from zero on the inexact chain**: `Φ^j(0)(R_k) = x_k ψ_j(k)/(1 + ψ_j(k))`,
`x_k = 2 + 2^k`. Here the charge is the unit charge. -/
theorem iterate_zero_shares (j k : ℕ) :
    (passStop.chargedPhiAtShares passStop.unitCharge shares)^[j] 0 k =
      ENNReal.ofReal ((2 + 2 ^ k) * inexactGapRatio j k / (1 + inexactGapRatio j k)) := by
  induction j generalizing k with
  | zero => simp [inexactGapRatio]
  | succ j ih =>
    rw [Function.iterate_succ_apply', chain_chargedPhiAtShares_apply, ih (k + 1),
      chainPricingStep_shares k (by
        have := inexactGapRatio_nonneg j (k + 1)
        positivity), inexact_step_identity k (inexactGapRatio_nonneg j (k + 1))]
    rfl

/-- The inexact chain's ratio grows at least linearly: `ψ_j(k) ≥ j/2^{k+1}`. -/
theorem div_le_inexactGapRatio : ∀ j k : ℕ, (j : ℝ) / 2 ^ (k + 1) ≤ inexactGapRatio j k
  | 0, _ => by simp [inexactGapRatio]
  | j + 1, k => by
    have ih := div_le_inexactGapRatio j (k + 1)
    have hg := inexactGapRatio_nonneg j (k + 1)
    simp only [inexactGapRatio]
    rw [pow_succ] at ih ⊢
    rw [pow_succ] at ih
    set T : ℝ := 2 ^ k
    have hT : (1 : ℝ) ≤ T := one_le_pow₀ (by norm_num)
    have h1 : (j : ℝ) / (T * 2) ≤ 2 * inexactGapRatio j (k + 1) := by
      have : (j : ℝ) / (T * 2) = 2 * ((j : ℝ) / (T * 2 * 2)) := by
        field_simp
      rw [this]
      linarith
    have h2 : 1 / (T * 2) ≤ 2 / (2 + T * 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : 2 * inexactGapRatio j (k + 1) ≤
        2 * (1 + 1 / (2 + T * 2)) * inexactGapRatio j (k + 1) := by
      have : (0 : ℝ) ≤ 1 / (2 + T * 2) := by positivity
      nlinarith
    push_cast
    rw [add_div]
    linarith

/-- The inexact chain's ratio grows at most linearly away from `R_0`: `ψ_j(k) ≤ j/(2^k − 1)`
for `k ≥ 1`. -/
theorem inexactGapRatio_le : ∀ j k : ℕ, 1 ≤ k → inexactGapRatio j k ≤ j / (2 ^ k - 1)
  | 0, _, _ => by simp [inexactGapRatio]
  | j + 1, k, hk => by
    have hT : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have ih := inexactGapRatio_le j (k + 1) (by omega)
    have hg := inexactGapRatio_nonneg j (k + 1)
    rw [pow_succ, le_div_iff₀ (by linarith)] at ih
    simp only [inexactGapRatio]
    rw [pow_succ, le_div_iff₀ (by linarith)]
    set T : ℝ := 2 ^ k
    have hb : 1 / (2 + T * 2) * (T - 1) ≤ (1 : ℝ) / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have key : (2 * (1 + 1 / (2 + T * 2)) * inexactGapRatio j (k + 1)) * (T - 1) ≤ j := by
      have : 2 * (1 + 1 / (2 + T * 2)) * (T - 1) ≤ T * 2 - 1 := by nlinarith
      nlinarith
    have hc : 2 / (2 + T * 2) * (T - 1) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    push_cast
    nlinarith

/-- At `R_0` the inexact chain's ratio grows at most like `3j`. -/
theorem inexactGapRatio_zero_le (j : ℕ) : inexactGapRatio j 0 ≤ 3 * j := by
  cases j with
  | zero => simp [inexactGapRatio]
  | succ j =>
    have h := inexactGapRatio_le j 1 le_rfl
    norm_num at h
    simp only [inexactGapRatio]
    norm_num
    linarith

/-- **On the inexact chain the gap of the iterate from zero at `R_0` also decays like `1/n`**: at
every `n`, `3/(3n + 1) ≤ Γ̄(R_0) − Φ^n(0)(R_0) ≤ 6/(n + 2)` (real values). Here the charge is the
unit charge. -/
theorem gap_inexactChain (n : ℕ) :
    3 / (3 * n + 1) ≤
        (passStop.chargedLfp passStop.unitCharge shares 0).toReal -
          ((passStop.chargedPhiAtShares passStop.unitCharge shares)^[n] 0 0).toReal ∧
      (passStop.chargedLfp passStop.unitCharge shares 0).toReal -
          ((passStop.chargedPhiAtShares passStop.unitCharge shares)^[n] 0 0).toReal ≤
        6 / (n + 2) := by
  have hg := inexactGapRatio_nonneg n 0
  have hlo := div_le_inexactGapRatio n 0
  have hhi := inexactGapRatio_zero_le n
  norm_num at hlo
  have h3 : passStop.chargedLfp passStop.unitCharge shares 0 = ENNReal.ofReal 3 := by
    rw [chargedLfp_eq]
    simp only [solvedCharge, pow_zero]
    rw [show (3 : ℝ) = 2 + 1 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [h3, iterate_zero_shares, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  have hgap : (3 : ℝ) - (2 + 2 ^ 0) * inexactGapRatio n 0 / (1 + inexactGapRatio n 0) =
      3 / (1 + inexactGapRatio n 0) := by
    field_simp
    ring
  rw [hgap]
  constructor
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-! ### The slow chain -/

/-- **The level scale** `t_k = 2^{k+1}`. -/
def levelScale (k : ℕ) : ℝ := 2 ^ (k + 1)

/-- **The stop share** `(t_k + 1)/(2t_k²)`. Here `t_k = 2^{k+1}`. -/
def stopShare (k : ℕ) : ℝ := (levelScale k + 1) / (2 * levelScale k ^ 2)

/-- **The pass share**, with `t_k = 2^{k+1}`:
`(t_k − 1)(2t_k + 1)/(2t_k²) = (1 − 2^{−(k+1)})(1 + 2^{−(k+2)})`. -/
def passShare (k : ℕ) : ℝ := (levelScale k - 1) * (2 * levelScale k + 1) / (2 * levelScale k ^ 2)

/-- **The slow profile** on the pass/stop chain: the pass share on `⟨R_{k+1}⟩`, the stop share
on `a`. -/
def slowShares : ∀ n, passStop.Production n → ℝ≥0∞ :=
  fun n b => ENNReal.ofReal (if b then passShare n else stopShare n)

/-- **The ratio of the iterate from zero to its gap** at `R_k` after `j` steps: `φ_0 = 0`,
`φ_{j+1}(k) = ((2t_k + 1)φ_j(k+1) + 1)/(t_k − 1)`. Here `t_k = 2^{k+1}`. -/
def gapRatio : ℕ → ℕ → ℝ
  | 0, _ => 0
  | j + 1, k => ((2 * levelScale k + 1) * gapRatio j (k + 1) + 1) / (levelScale k - 1)

theorem levelScale_succ (k : ℕ) : levelScale (k + 1) = 2 * levelScale k := by
  simp only [levelScale, pow_succ]
  ring

theorem two_le_levelScale (k : ℕ) : 2 ≤ levelScale k := by
  have h : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  simp only [levelScale, pow_succ]
  linarith

theorem four_le_levelScale {k : ℕ} (hk : 1 ≤ k) : 4 ≤ levelScale k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [levelScale_succ]
  linarith [two_le_levelScale i]

theorem stopShare_pos (k : ℕ) : 0 < stopShare k := by
  have := two_le_levelScale k
  unfold stopShare
  positivity

theorem passShare_pos (k : ℕ) : 0 < passShare k := by
  have := two_le_levelScale k
  unfold passShare
  apply div_pos _ (by positivity)
  exact mul_pos (by linarith) (by linarith)

theorem stopShare_add_passShare (k : ℕ) : stopShare k + passShare k = 1 := by
  have := two_le_levelScale k
  unfold stopShare passShare
  field_simp
  ring

/-- **The slow shares are a share profile.** -/
theorem isShareProfile_slowShares : passStop.IsShareProfile slowShares := by
  refine ⟨fun n b => ?_, fun n => ?_⟩
  · cases b
    · exact ⟨ENNReal.ofReal_pos.mpr (stopShare_pos n), ENNReal.ofReal_ne_top⟩
    · exact ⟨ENNReal.ofReal_pos.mpr (passShare_pos n), ENNReal.ofReal_ne_top⟩
  · change ∑' b : Bool, slowShares n b = 1
    simp only [tsum_bool, slowShares, if_true, Bool.false_eq_true, if_false]
    rw [← ENNReal.ofReal_add (stopShare_pos n).le (passShare_pos n).le, stopShare_add_passShare,
      ENNReal.ofReal_one]

/-- **One step of the charged operator at the slow profile**, at a finite value `y ≥ 0` of the next
rule and at the unit charge: `(sp_stop + sp_pass/(1 + y))⁻¹`. -/
theorem chainPricingStep_slowShares (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    chainPricingStep (fun _ b => b.toNat) passStop.unitCharge slowShares k (ENNReal.ofReal y) =
      ENNReal.ofReal ((stopShare k + passShare k / (1 + y))⁻¹) := by
  have h1y : (0 : ℝ) < 1 + y := by linarith
  have hsum : 0 < stopShare k + passShare k / (1 + y) :=
    add_pos_of_pos_of_nonneg (stopShare_pos k) (div_pos (passShare_pos k) h1y).le
  simp only [chainPricingStep, tsum_bool, slowShares, if_true, Bool.false_eq_true, if_false,
    unitCharge, Bool.toNat_true, Bool.toNat_false, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
    add_zero, ENNReal.coe_one, div_one]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hy,
    ← ENNReal.ofReal_div_of_pos h1y,
    ← ENNReal.ofReal_add (stopShare_pos k).le (div_pos (passShare_pos k) h1y).le,
    ENNReal.ofReal_inv_of_pos hsum]

theorem gapRatio_nonneg : ∀ j k, 0 ≤ gapRatio j k
  | 0, _ => le_rfl
  | j + 1, k => by
    have := two_le_levelScale k
    have := gapRatio_nonneg j (k + 1)
    simp only [gapRatio]
    apply div_nonneg _ (by linarith)
    positivity

/-- The real step identity behind the iterates on the slow chain, for `f ≥ 0`. -/
theorem step_identity (k : ℕ) {f : ℝ} (hf : 0 ≤ f) :
    (stopShare k + passShare k / (1 + levelScale (k + 1) * f / (1 + f)))⁻¹ =
      levelScale k * (((2 * levelScale k + 1) * f + 1) / (levelScale k - 1)) /
        (1 + ((2 * levelScale k + 1) * f + 1) / (levelScale k - 1)) := by
  have ht := two_le_levelScale k
  rw [levelScale_succ]
  unfold stopShare passShare
  set t := levelScale k
  have h1 : t - 1 ≠ 0 := by linarith
  have h2 : (1 + f) ≠ 0 := by linarith
  have e1 : 1 + 2 * t * f / (1 + f) = (1 + f + 2 * t * f) / (1 + f) := by field_simp
  have h3 : (1 + f + 2 * t * f) ≠ 0 := by nlinarith
  have e2 : (t + 1) / (2 * t ^ 2) + (t - 1) * (2 * t + 1) / (2 * t ^ 2) /
      ((1 + f + 2 * t * f) / (1 + f)) = ((2 * t + 1) * f + t) / (t * ((2 * t + 1) * f + 1)) := by
    have h5 : ((2 * t + 1) * f + 1) ≠ 0 := by nlinarith
    field_simp
    ring
  have e3 : 1 + ((2 * t + 1) * f + 1) / (t - 1) = ((2 * t + 1) * f + t) / (t - 1) := by
    field_simp
    ring
  have h6 : ((2 * t + 1) * f + t) ≠ 0 := by nlinarith
  rw [e1, e2, e3, inv_div]
  field_simp

/-- **The iterates from zero on the pass/stop chain at the slow profile**, with `t_k = 2^{k+1}` and
`Φ` the charged operator: `Φ^j(0)(R_k) = t_k φ_j(k)/(1 + φ_j(k))`. Here the charge is the unit
charge. -/
theorem iterate_zero_slowShares (j k : ℕ) :
    (passStop.chargedPhiAtShares passStop.unitCharge slowShares)^[j] 0 k =
      ENNReal.ofReal (levelScale k * gapRatio j k / (1 + gapRatio j k)) := by
  induction j generalizing k with
  | zero => simp [gapRatio]
  | succ j ih =>
    rw [Function.iterate_succ_apply', chain_chargedPhiAtShares_apply, ih (k + 1),
      chainPricingStep_slowShares k (by
        have := gapRatio_nonneg j (k + 1)
        have := two_le_levelScale (k + 1)
        positivity), step_identity k (gapRatio_nonneg j (k + 1))]
    rfl

/-- The slow chain's ratio grows at least linearly, with `t_k = 2^{k+1}`: `φ_j(k) ≥ j/t_k`. -/
theorem div_levelScale_le_gapRatio : ∀ j k : ℕ, (j : ℝ) / levelScale k ≤ gapRatio j k
  | 0, _ => by simp [gapRatio]
  | j + 1, k => by
    have ht := two_le_levelScale k
    have ih := div_levelScale_le_gapRatio j (k + 1)
    rw [levelScale_succ, div_le_iff₀ (by linarith)] at ih
    simp only [gapRatio]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hg := gapRatio_nonneg j (k + 1)
    push_cast
    nlinarith

/-- The slow chain's ratio grows at most linearly away from `R_0`, with `t_k = 2^{k+1}`:
`φ_j(k) ≤ 2j/(t_k − 3)` for `k ≥ 1`. -/
theorem gapRatio_le : ∀ j k : ℕ, 1 ≤ k → gapRatio j k ≤ 2 * j / (levelScale k - 3)
  | 0, _, _ => by simp [gapRatio]
  | j + 1, k, hk => by
    have ht := four_le_levelScale hk
    have ih := gapRatio_le j (k + 1) (by omega)
    rw [levelScale_succ, le_div_iff₀ (by linarith)] at ih
    have hg := gapRatio_nonneg j (k + 1)
    simp only [gapRatio]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    push_cast
    nlinarith

/-- At `R_0` the slow chain's ratio grows at most like `10j`. -/
theorem gapRatio_zero_le (j : ℕ) : gapRatio j 0 ≤ 10 * j := by
  cases j with
  | zero => simp [gapRatio]
  | succ j =>
    have h := gapRatio_le j 1 le_rfl
    have h1 : levelScale 1 = 4 := by norm_num [levelScale]
    have h0 : levelScale 0 = 2 := by norm_num [levelScale]
    rw [h1] at h
    simp only [gapRatio, h0]
    norm_num at h ⊢
    linarith

/-- **The least fixed point `Γ̄` of the charged operator of the pass/stop chain at the slow
profile** is `Γ̄(R_k) = 2^{k+1}`. Here the charge is the unit charge. -/
theorem chargedLfp_slowShares :
    passStop.chargedLfp passStop.unitCharge slowShares =
      fun k => ENNReal.ofReal (levelScale k) := by
  have hRF : passStop.HasPositiveRuleFloor passStop.unitCharge slowShares :=
    passStop.hasChargeFloor_unitCharge.hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile
      isShareProfile_slowShares
  funext k
  have ht := two_le_levelScale k
  refine tendsto_nhds_unique (tendsto_iterate_zero_chargedLfp hRF k) ?_
  simp only [iterate_zero_slowShares]
  refine ENNReal.tendsto_ofReal ?_
  have hg : Tendsto (fun j => gapRatio j k) atTop atTop :=
    tendsto_atTop_mono (fun j => div_levelScale_le_gapRatio j k)
      (Tendsto.atTop_div_const (by linarith) tendsto_natCast_atTop_atTop)
  have hinv : Tendsto (fun j => levelScale k / (1 + gapRatio j k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 hg)
  have h := (tendsto_const_nhds (x := levelScale k)).sub hinv
  rw [sub_zero] at h
  refine h.congr fun j => ?_
  have := gapRatio_nonneg j k
  field_simp
  ring

/-- **The gap of the iterate from zero at `R_0` decays like `1/n`**: at every `n`,
`2/(10n + 1) ≤ Γ̄(R_0) − Φ^n(0)(R_0) ≤ 4/(n + 2)` (real values). Here, on the pass/stop chain, the
charge is the unit charge, the shares are the slow profile, `Γ̄` is its least fixed point and `Φ` is
the charged operator.
-/
theorem gap_slowShares (n : ℕ) :
    2 / (10 * n + 1) ≤
        (passStop.chargedLfp passStop.unitCharge slowShares 0).toReal -
          ((passStop.chargedPhiAtShares passStop.unitCharge slowShares)^[n] 0 0).toReal ∧
      (passStop.chargedLfp passStop.unitCharge slowShares 0).toReal -
          ((passStop.chargedPhiAtShares passStop.unitCharge slowShares)^[n] 0 0).toReal ≤
        4 / (n + 2) := by
  have h0 : levelScale 0 = 2 := by norm_num [levelScale]
  have hg := gapRatio_nonneg n 0
  have hlo := div_levelScale_le_gapRatio n 0
  have hhi := gapRatio_zero_le n
  rw [h0] at hlo
  rw [chargedLfp_slowShares, iterate_zero_slowShares]
  simp only [h0]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity)]
  have hgap : (2 : ℝ) - 2 * gapRatio n 0 / (1 + gapRatio n 0) = 2 / (1 + gapRatio n 0) := by
    field_simp
    ring
  rw [hgap]
  constructor
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- **The gap is not geometric**: no constants `C` and `0 ≤ r < 1` bound `Γ̄(R_0) − Φ^n(0)(R_0)` by
`C·r^n` at every `n`. Here, on the pass/stop chain, the charge is the unit charge, the shares are
the slow profile, `Γ̄` is its least fixed point and `Φ` is the charged operator. -/
theorem not_geometric_gap_slowShares :
    ¬ ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ,
      (passStop.chargedLfp passStop.unitCharge slowShares 0).toReal -
          ((passStop.chargedPhiAtShares passStop.unitCharge slowShares)^[n] 0 0).toReal ≤
        C * r ^ n := by
  rintro ⟨C, r, hr0, hr1, hC⟩
  have hlim : Tendsto (fun n : ℕ => C * (10 * ((n : ℝ) * r ^ n) + r ^ n)) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one hr0 hr1
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have := (h1.const_mul 10).add h2
    simpa using this.const_mul C
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 2 by norm_num))).exists
  have hb := (gap_slowShares n).1.trans (hC n)
  rw [div_le_iff₀ (by positivity)] at hb
  have : C * r ^ n * (10 * n + 1) = C * (10 * ((n : ℝ) * r ^ n) + r ^ n) := by ring
  linarith

end TruncationJumpWitness

end CountableSkeleton

end PricedGrammars

end
