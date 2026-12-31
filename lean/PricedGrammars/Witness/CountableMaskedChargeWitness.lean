/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCut
public import PricedGrammars.Witness.CountableLeastFixedPointWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Logic.Equiv.PartialEquiv
import PricedGrammars.Countable.LeastFixedPoint

/-!
# Charging masked productions to infinity without (RF)

One rule with infinitely many terminal productions: a kept production `a` at share `1/2` and
charge `1`, and masked productions `b_k` (`k ≥ 0`) at shares `2^{−(k+2)}` charged `2^n·4^{−k}`.
As `n` grows the masked charges increase to `∞` and the kept charge stays fixed, but at every `n`
the series over the rule's productions `Σ_p sp_p/γ_n(p)` diverges: (RF) fails, the least fixed point
is `0`, while the least fixed point at the kept shares is `2`. So the masked-charge limit does not
reach the rule cut's fixed point from a charge without (RF).

## Main definitions

* `CountableSkeleton.MaskedChargeWitness.maskShares` — `sp(a) = 1/2`, `sp(b_k) = 2^{−(k+2)}`.
* `CountableSkeleton.MaskedChargeWitness.maskedCharge` — `γ_n(a) = 1`, `γ_n(b_k) = 2^n·4^{−k}`.
* `CountableSkeleton.MaskedChargeWitness.keptFirst` — the kept set `{a}`.

## Main results

* `CountableSkeleton.MaskedChargeWitness.isShareProfile_maskShares` — a share profile.
* `CountableSkeleton.MaskedChargeWitness.maskedCharge_hypotheses` — the charges are nondecreasing
  in `n`, fixed on the kept production and tend to `∞` on every masked one.
* `CountableSkeleton.MaskedChargeWitness.not_hasPositiveRuleFloor_maskedCharge` — (RF) fails at
  every `n`.
* `CountableSkeleton.MaskedChargeWitness.chargedLfp_maskedCharge` — the least fixed point
  is `0` at every `n`.
* `CountableSkeleton.MaskedChargeWitness.chargedLfp_keptShares` — the least fixed point
  at the kept shares is `2`.
* `CountableSkeleton.MaskedChargeWitness.not_tendsto_chargedLfp_maskedCharge` — so the
  least fixed points do not converge to the one at the kept shares.

## Modeling decisions

* **The one-row skeleton.** The skeleton is
  `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton` (one rule, productions `ℕ`, all
  terminal): production `0` is the kept `a`, production `k + 1` the masked `b_k`.

## Scope

This module is a witness: one hand-built rule with infinitely many productions; nothing here is a
result about every admissible grammar. It shows that the masked-charge limit needs (RF) at the first
charge (`CountableSkeleton.MaskedChargeWitness.not_tendsto_chargedLfp_maskedCharge`).

## Tags

witness, countable skeleton, rule with infinitely many productions, mask, masked charge, rule floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace MaskedChargeWitness

open LeastFixedPointWitness

/-- **The profile** `sp(a) = 1/2`, `sp(b_k) = 2^{−(k+2)}`. -/
def maskShares : ∀ R, terminalSkeleton.Production R → ℝ≥0∞
  | _, 0 => 2⁻¹
  | _, k + 1 => 2⁻¹ ^ (k + 2)

/-- **The charges** `γ_n(a) = 1`, `γ_n(b_k) = 2^n·4^{−k}`. -/
def maskedCharge (n : ℕ) : ∀ R, terminalSkeleton.Production R → ℝ≥0
  | _, 0 => 1
  | _, k + 1 => 2 ^ n * 4⁻¹ ^ k

/-- **The kept set** `{a}`. -/
def keptFirst : ∀ R, Set (terminalSkeleton.Production R) := fun _ => {0}

/-- On the one terminal rule the least fixed point is the rule floor. -/
theorem chargedLfp_terminalSkeleton (γ : ∀ R, terminalSkeleton.Production R → ℝ≥0)
    (m : ∀ R, terminalSkeleton.Production R → ℝ≥0∞) :
    terminalSkeleton.chargedLfp γ m = terminalSkeleton.chargedPhiAtShares γ m 0 := by
  have hconst : ∀ x, terminalSkeleton.chargedPhiAtShares γ m x = terminalSkeleton.chargedPhiAtShares
      γ m 0 :=
    fun x => by
      funext R
      simp only [chargedPhiAtShares_apply, prodCharge_terminalSkeleton]
  exact le_antisymm (chargedLfp_le_of_isSupersolution (hconst _).le)
    (chargedPhiAtShares_zero_le_chargedLfp γ m)

/-- **The shares `sp(a) = 1/2`, `sp(b_k) = 2^{−(k+2)}` are a share profile** on the one-rule
skeleton `R → a | b_0 | b_1 | …` of terminal productions. -/
theorem isShareProfile_maskShares : terminalSkeleton.IsShareProfile maskShares := by
  refine ⟨fun _ p => ?_, fun R => ?_⟩
  · cases p with
    | zero => exact ⟨by simp [maskShares], by simp [maskShares]⟩
    | succ k => exact ⟨ENNReal.pow_pos (by simp) _, by simp [maskShares]⟩
  · change ∑' p : ℕ, maskShares R p = 1
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [maskShares]
    have h : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 2) = 2⁻¹ := by
      simp_rw [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
        inv_inv]
      rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [h, ENNReal.inv_two_add_inv_two]

/-- **The charges increase to `∞` off the kept set and stay fixed on it**, on the one-rule skeleton
`R → a | b_0 | b_1 | …` of terminal productions. -/
theorem maskedCharge_hypotheses :
    (∀ n n', n ≤ n' → ∀ R p, maskedCharge n R p ≤ maskedCharge n' R p) ∧
      (∀ n R, ∀ p ∈ keptFirst R, maskedCharge n R p = maskedCharge 0 R p) ∧
      ∀ R, ∀ p ∉ keptFirst R,
        Tendsto (fun n => (maskedCharge n R p : ℝ≥0∞)) atTop (𝓝 ⊤) := by
  refine ⟨fun n n' h R p => ?_, fun n R p hp => ?_, fun R p hp => ?_⟩
  · cases p with
    | zero => exact le_rfl
    | succ k =>
      simp only [maskedCharge]
      gcongr
      · norm_num
  · rw [show p = 0 from hp]
    rfl
  · cases p with
    | zero => exact absurd rfl hp
    | succ k =>
      simp only [maskedCharge, ENNReal.coe_mul]
      have h0 : Tendsto (fun n : ℕ => ((2 ^ n : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 ⊤) := by
        refine (ENNReal.tendsto_nat_nhds_top.comp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))).congr fun n => ?_
        simp
      have h := ENNReal.Tendsto.mul_const h0 (Or.inr (ENNReal.coe_ne_top (r := 4⁻¹ ^ k)))
      rwa [ENNReal.top_mul (by simp)] at h

/-- The series `Σ_p sp_p/γ_n(p)` over the productions of the one terminal rule diverges at every
`n`. Here the charge `γ_n` is `maskedCharge n` and the shares `sp` are `maskShares`. -/
theorem tsum_maskShares_div_maskedCharge (n : ℕ) (R : Unit) :
    ∑' p : terminalSkeleton.Production R, maskShares R p / (maskedCharge n R p : ℝ≥0∞) = ⊤ := by
  refine top_le_iff.mp ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
    (pow_ne_zero (n + 2) (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0))).symm.trans_le ?_)
  refine (ENNReal.tsum_le_tsum fun k : ℕ => ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective fun p : ℕ =>
      maskShares R p / (maskedCharge n R p : ℝ≥0∞))
  change (2⁻¹ : ℝ≥0∞) ^ (n + 2) ≤ 2⁻¹ ^ (k + 2) / (((2 ^ n * 4⁻¹ ^ k : ℝ≥0)) : ℝ≥0∞)
  push_cast
  have hne : (2 : ℝ≥0∞) ^ n * 4⁻¹ ^ k ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)))
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl hne)]
  have e : (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  calc (2⁻¹ : ℝ≥0∞) ^ (n + 2) * (2 ^ n * 4⁻¹ ^ k) = 2⁻¹ ^ 2 * 4⁻¹ ^ k * (2⁻¹ ^ n * 2 ^ n) := by
        ring
    _ = 2⁻¹ ^ 2 * 4⁻¹ ^ k := by rw [e, mul_one]
    _ ≤ 2⁻¹ ^ 2 * 2⁻¹ ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le
          (ENNReal.inv_le_inv.mpr (by norm_num)) k) zero_le
    _ = 2⁻¹ ^ (k + 2) := by ring

/-- **The positive rule floor (RF) fails** at every `n`, on the one terminal rule at the charge
`maskedCharge n` and the shares `maskShares`. -/
theorem not_hasPositiveRuleFloor_maskedCharge (n : ℕ) :
    ¬ terminalSkeleton.HasPositiveRuleFloor (maskedCharge n) maskShares :=
  fun h => h () (tsum_maskShares_div_maskedCharge n ())

/-- **The least fixed point is `0`** at every `n`, at the charge `maskedCharge n` and the shares
`maskShares`. Here the skeleton is the one rule `R → a | b_0 | b_1 | …` of terminal productions. -/
theorem chargedLfp_maskedCharge (n : ℕ) :
    terminalSkeleton.chargedLfp (maskedCharge n) maskShares = 0 := by
  rw [chargedLfp_terminalSkeleton]
  funext R
  rw [chargedPhiAtShares_zero_apply, tsum_maskShares_div_maskedCharge, ENNReal.inv_top,
    Pi.zero_apply]

/-- **The least fixed point at the kept shares is `2`.** Here, on the one terminal rule, the charge
is `maskedCharge 0`, the shares are `maskShares` and the kept production is `a`. -/
theorem chargedLfp_keptShares :
    terminalSkeleton.chargedLfp (maskedCharge 0) (terminalSkeleton.keptShares maskShares keptFirst)
        =
      2 := by
  rw [chargedLfp_terminalSkeleton]
  funext R
  rw [chargedPhiAtShares_zero_apply, tsum_eq_single 0 fun p hp => by
    rw [keptShares_apply, Set.indicator_of_notMem (by simpa [keptFirst] using hp),
      ENNReal.zero_div]]
  rw [keptShares_apply, Set.indicator_of_mem (by simp [keptFirst])]
  simp [maskShares, maskedCharge]

/-- **The masked-charge limit misses the rule cut's fixed point without the positive rule floor
(RF)**: the least fixed points at the charges `γ_n` are `0`, and do not converge to the least fixed
point `2` at the kept shares and the charge `γ_0`. Here, on the one terminal rule, the charge `γ_n`
is `maskedCharge n`, the shares are `maskShares` and the kept production is `a`. -/
theorem not_tendsto_chargedLfp_maskedCharge :
    ¬ Tendsto (fun n => terminalSkeleton.chargedLfp (maskedCharge n) maskShares ()) atTop
      (𝓝 (terminalSkeleton.chargedLfp (maskedCharge 0)
        (terminalSkeleton.keptShares maskShares keptFirst) ())) := by
  simp only [chargedLfp_maskedCharge, chargedLfp_keptShares, Pi.zero_apply]
  intro h
  have := tendsto_nhds_unique tendsto_const_nhds h
  simp at this

end MaskedChargeWitness

end CountableSkeleton

end PricedGrammars

end
