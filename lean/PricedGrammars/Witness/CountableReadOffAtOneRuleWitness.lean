/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Witness.CountableChainWitness
import PricedGrammars.Countable.HarmonicPartSplit
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# Witness: a rule whose shares are read off although its harmonic part is positive

Above the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the shares of
`CountableSkeleton.InexactChainWitness.shares`, whose harmonic part is `2^n`, put a rule `T` whose
two productions `a⟨R_0⟩` and `b⟨R_0⟩` share `1/2` each, at the unit charge. The solved charge at `T`
is `4`, the expected charge of the output is `3`, and the harmonic part is `1`. At `T` the shares
read off the output law are `(1/2, 1/2)`, the shares that were priced; at `R_0` the share of `a` is
`1/6` and the one read off is `1/4`.

## Main definitions

* `CountableSkeleton.ReadOffAtOneRuleWitness.skeleton`: the chain with the rule `T` at index `0`
  and `R_n` at index `n + 1`.
* `CountableSkeleton.ReadOffAtOneRuleWitness.shares`,
  `CountableSkeleton.ReadOffAtOneRuleWitness.solvedCharge`: the shares and their solved charge.
* `CountableSkeleton.ReadOffAtOneRuleWitness.halfLaw`: the output law `(1/2, 1/2)`.

## Main results

* `CountableSkeleton.ReadOffAtOneRuleWitness.chartInv_eq_shares_harmonicPart_pos`: the read-off
  agrees with the shares at `T`, where the harmonic part is one, and differs at `R_0`.

## Modeling decisions

* **Two productions at `T`**, so that every rule has the same production type. Both reference
  `R_0` once.

## Scope

One skeleton and one profile. On a productive skeleton under a charge floor, at a share profile
whose harmonic part is zero at every rule, the exact read-off of the law it prices is the profile at
every rule (`CountableSkeleton.chartInv_eq_of_isExactProfile`).

## Tags

read-off, share profile, harmonic part, exact profile, chain, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ReadOffAtOneRuleWitness

/-- The references of the two productions to the next index: one each at `T`, and those of the
pass/stop chain below. -/
def refs : ℕ → Bool → ℕ
  | 0, _ => 1
  | _ + 1, b => b.toNat

/-- **The chain with a rule `T` on top**: `T` at index `0`, `R_n` at index `n + 1`. -/
abbrev skeleton : CountableSkeleton ℕ := chain (fun _ => Bool) refs

/-- **The shares**: `(1/2, 1/2)` at `T`, and those of the pass/stop chain below. -/
def shares : ∀ n, skeleton.Production n → ℝ≥0∞
  | 0, _ => 2⁻¹
  | n + 1, b => InexactChainWitness.shares n b

/-- **The solved charge**: `4` at `T` and `2 + 2^n` at `R_n`. -/
def solvedCharge : ℕ → ℝ≥0∞
  | 0 => 4
  | n + 1 => InexactChainWitness.solvedCharge n

/-- The shares of the pass/stop chain with a rule `T` on top are a share profile. -/
theorem isShareProfile_shares : skeleton.IsShareProfile shares := by
  refine ⟨fun n b => ?_, fun n => ?_⟩
  · cases n with
    | zero => exact ⟨ENNReal.inv_pos.2 ENNReal.ofNat_ne_top, ENNReal.inv_ne_top.2 two_ne_zero⟩
    | succ n => exact InexactChainWitness.isShareProfile_shares.1 n b
  · cases n with
    | zero =>
      change ∑' _ : Bool, (2⁻¹ : ℝ≥0∞) = 1
      rw [tsum_bool, ENNReal.inv_two_add_inv_two]
    | succ n => exact InexactChainWitness.isShareProfile_shares.2 n

/-- The solved charge at `R_0` is `3`. -/
theorem solvedCharge_one : solvedCharge 1 = 3 := by
  change (2 : ℝ≥0∞) + 2 ^ 0 = 3
  norm_num

/-- **The vector `4` at `T`, `2 + 2^n` at `R_n`, solves the pricing** at the unit charge and the
shares of the pass/stop chain with a rule `T` on top. -/
theorem isSolvedCharge_solvedCharge :
    skeleton.IsSolvedCharge skeleton.unitCharge shares solvedCharge := by
  refine (chain_isSolvedCharge_iff _ _ _).2 ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · cases n with
    | zero => simp [solvedCharge]
    | succ n => exact InexactChainWitness.solvedCharge_pos n
  · cases n with
    | zero => simp [solvedCharge]
    | succ n => exact InexactChainWitness.solvedCharge_ne_top n
  · cases n with
    | zero =>
      have h4 : (1 : ℝ≥0∞) + 3 = 4 := by norm_num
      have h : ∀ b : Bool, (2⁻¹ : ℝ≥0∞) / (((1 : ℝ≥0) : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞) *
          solvedCharge 1) = 2⁻¹ * 4⁻¹ := fun _ => by
        rw [solvedCharge_one, ENNReal.coe_one, Nat.cast_one, one_mul, h4, div_eq_mul_inv]
      change (∑' _ : Bool, (2⁻¹ : ℝ≥0∞) / (((1 : ℝ≥0) : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞) *
        solvedCharge 1))⁻¹ = 4
      rw [tsum_congr h, tsum_bool, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul, inv_inv]
    | succ n => exact InexactChainWitness.chainPricingStep_solvedCharge n

/-- The least fixed point at the unit charge and the shares of the pass/stop chain with a rule `T`
on top is the solved charge, `4` at `T` and `2 + 2^n` at `R_n`. -/
theorem chargedLfp_eq : skeleton.chargedLfp skeleton.unitCharge shares = solvedCharge :=
  (eq_chargedLfp_of_hasChargeFloor skeleton.hasChargeFloor_unitCharge
    (fun n => (isShareProfile_shares.2 n).le) isSolvedCharge_solvedCharge).symm

/-- **The law `(1/2, 1/2)`** at every rule. -/
def halfLaw : skeleton.ProperLaw where
  productionLaw _ := ⟨fun _ => 2⁻¹, ENNReal.summable.hasSum_iff.mpr (by
    rw [tsum_bool, ENNReal.inv_two_add_inv_two])⟩

/-- **The output at the unit charge is the law `(1/2, 1/2)`**, at the shares of the pass/stop chain
with a rule `T` on top. -/
theorem chart_eq : skeleton.chart skeleton.unitCharge shares = halfLaw.rows := by
  rw [chart, chargedLfp_eq]
  funext n b
  cases n with
  | zero =>
    have h4 : (1 : ℝ≥0∞) + 3 = 4 := by norm_num
    rw [chain_pricingOutput_apply]
    change (2⁻¹ : ℝ≥0∞) * 4 / (((1 : ℝ≥0) : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞) * solvedCharge 1) = 2⁻¹
    rw [solvedCharge_one, ENNReal.coe_one, Nat.cast_one, one_mul, h4,
      ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  | succ n =>
    have h := congrFun (congrFun InexactChainWitness.pricingOutput_solvedCharge n) b
    rw [chain_pricingOutput_apply] at h ⊢
    exact h

/-- At the unit charge the expected charge of the law `(1/2, 1/2)` on the pass/stop chain with a
rule `T` on top is `2` at every `R_n`, and `3` at `T`. -/
theorem expectedCharge_halfLaw (n : ℕ) :
    skeleton.expectedCharge skeleton.unitCharge halfLaw.rows n = if n = 0 then 3 else 2 := by
  have hc : ∀ n, skeleton.chargePerNode skeleton.unitCharge halfLaw.rows n = 1 := fun n =>
    InexactChainWitness.chargePerNode_halfLaw n
  have hsucc : ∀ n, skeleton.expectedCharge skeleton.unitCharge halfLaw.rows (n + 1) = 2 :=
    fun n => by
      have hm : ∀ i, chainMean refs halfLaw.rows (n + 1 + i) = 2⁻¹ := fun i => by
        rw [show n + 1 + i = (n + i) + 1 by omega]
        exact InexactChainWitness.chainMean_halfLaw (n + i)
      rw [chain_expectedCharge_apply]
      simp only [hm, Finset.prod_const, Finset.card_range, hc, mul_one]
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  cases n with
  | succ n => simp [hsucc]
  | zero =>
    have hm : chainMean refs halfLaw.rows 0 = 1 := by
      change ∑' _ : Bool, (2⁻¹ : ℝ≥0∞) * ((1 : ℕ) : ℝ≥0∞) = 1
      rw [tsum_bool, Nat.cast_one, mul_one, ENNReal.inv_two_add_inv_two]
    have h : skeleton.expectedCharge skeleton.unitCharge halfLaw.rows 0 =
        1 + skeleton.expectedCharge skeleton.unitCharge halfLaw.rows 1 := by
      conv_lhs => rw [expectedCharge, NonnegKernel.potential_eq, Pi.add_apply,
        chain_meanMatrix_smul_apply, hc, hm, one_mul]
      rfl
    rw [h, hsucc 0, if_pos rfl]
    norm_num

/-- The pass/stop chain with a rule `T` on top is productive. -/
theorem productive : skeleton.Productive := fun n =>
  (chain_isProductive_iff _).2 ⟨n + 1, n.le_succ, false, rfl⟩

/-- **The read-off can agree with the shares at a rule of positive harmonic part.** On the pass/stop
chain with a rule `T` on top, which is productive, at the unit charge and a share profile, the
output is the law `(1/2, 1/2)`; at `T` the harmonic part is one and the read-off is `1/2` at both
productions, the shares themselves; at `R_0` the read-off of the terminal production is `1/4` and
its share is `1/6`. So the agreement at one rule does not say that the harmonic part is zero there.
-/
theorem chartInv_eq_shares_harmonicPart_pos :
    skeleton.Productive ∧ skeleton.IsShareProfile shares ∧
      skeleton.chart skeleton.unitCharge shares = halfLaw.rows ∧
      (∀ b, skeleton.chartInv skeleton.unitCharge halfLaw 0 b = shares 0 b) ∧
      skeleton.harmonicPart skeleton.unitCharge shares
        (skeleton.chargedLfp skeleton.unitCharge shares) 0 = 1 ∧
      skeleton.chartInv skeleton.unitCharge halfLaw 1 false = 4⁻¹ ∧
      shares 1 false = 6⁻¹ := by
  refine ⟨productive, isShareProfile_shares, chart_eq, fun b => ?_, ?_, ?_, ?_⟩
  · have h : (1 : ℝ≥0∞) + 2 = 3 := by norm_num
    rw [chartInv, lawFamily_apply, chain_prodCharge, expectedCharge_halfLaw,
      expectedCharge_halfLaw]
    change (2⁻¹ : ℝ≥0∞) * (((1 : ℝ≥0) : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞) * 2) / 3 = 2⁻¹
    rw [ENNReal.coe_one, Nat.cast_one, one_mul, h,
      ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  · have h := chargedLfp_sub_expectedCharge_eq_harmonicPart productive
      skeleton.hasChargeFloor_unitCharge isShareProfile_shares 0
    rw [← h]
    change _ - skeleton.expectedCharge _ (skeleton.chart skeleton.unitCharge shares) 0 = 1
    rw [chart_eq, expectedCharge_halfLaw, chargedLfp_eq, if_pos rfl]
    change (4 : ℝ≥0∞) - 3 = 1
    rw [show (4 : ℝ≥0∞) = 1 + 3 by norm_num]
    exact ENNReal.add_sub_cancel_right (by norm_num)
  · rw [chartInv, lawFamily_apply, chain_prodCharge, expectedCharge_halfLaw,
      expectedCharge_halfLaw]
    change (2⁻¹ : ℝ≥0∞) * (((1 : ℝ≥0) : ℝ≥0∞) + ((0 : ℕ) : ℝ≥0∞) * 2) / 2 = 4⁻¹
    rw [ENNReal.coe_one, Nat.cast_zero, zero_mul, add_zero, mul_one, div_eq_mul_inv,
      ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  · change (2 * (2 + 2 ^ 0) : ℝ≥0∞)⁻¹ = 6⁻¹
    norm_num

end ReadOffAtOneRuleWitness

end CountableSkeleton

end PricedGrammars
