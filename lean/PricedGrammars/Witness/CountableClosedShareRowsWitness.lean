/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LoopRules
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap

/-!
# Converging shares whose pricing outputs have a row without a limit

On `R → ⟨D⟩ | ⟨E⟩`, `D → ⟨D⟩ | a`, `E → ⟨E⟩ | b` at the unit charge, share profiles can converge at
every production, the shares at `R` being `(1/2, 1/2)` throughout, while the solved charges at `D`
and `E` go to `∞`, now one far above the other and now the other way round. The rows of the pricing
output at `D` and `E` then converge to one on the loop, which is not the zero row that the pricing
output has at a rule of infinite value; and the row at `R` has no limit.

## Main results

* `CountableSkeleton.SwitchWitness.shares_tendsto_and_rows_not_tendsto` — the witness, at the share
  profiles `shares n` and their limit `limitShares`.
* `CountableSkeleton.SwitchWitness.exists_shares_tendsto_and_rows_not_tendsto` — the same with the
  shares left unnamed.

## Modeling decisions

* The rule `none` is `R`, the rule `some true` is `D` and the rule `some false` is `E`; at `D` and
  `E` the production `true` is the loop, and at `R` it is the reference to `D`.

## Scope

* One skeleton on three rules, at the unit charge, along one sequence of share profiles.

## Tags

witness, countable skeleton, closed share profile, pricing output, limit
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SwitchWitness

/-- **The switch**: `R → ⟨D⟩ | ⟨E⟩`, `D → ⟨D⟩ | a`, `E → ⟨E⟩ | b`. The rule `none` is `R`, the rule
`some true` is `D` and `some false` is `E`; the production `b` of `R` references `some b`, and at
the two others `true` is the loop and `false` the terminal. -/
abbrev switch : CountableSkeleton (Option Bool) where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R b := match R with
    | none => Finsupp.single (some b) 1
    | some c => if b then Finsupp.single (some c) 1 else 0

/-- The two rules `D` and `E` of the switch are loop rules. -/
theorem isLoopRule (c : Bool) : switch.IsLoopRule (some c) (false : Bool) (true : Bool) where
  ne := Bool.false_ne_true
  eq_or r := (Bool.eq_false_or_eq_true r).symm
  mult_stop := rfl
  mult_loop := rfl

/-- The solved charge aimed at: at even `n` it is `n + 2` at `D` and `(n + 2)²` at `E`, at odd `n`
the other way round. -/
def size (n : ℕ) (c : Bool) : ℝ≥0∞ :=
  if c = decide (Even n) then (n : ℝ≥0∞) + 2 else ((n : ℝ≥0∞) + 2) ^ 2

/-- The share profiles: `(1/2, 1/2)` at `R`, and at `D` and `E` the terminal's share is the inverse
square of `size`. -/
def shares (n : ℕ) : ∀ R, switch.Production R → ℝ≥0∞ := fun R b => match R, b with
  | none, _ => 2⁻¹
  | some c, true => 1 - (size n c ^ 2)⁻¹
  | some c, false => (size n c ^ 2)⁻¹

/-- The limiting shares: `(1/2, 1/2)` at `R`, one on the loop and zero on the terminal at `D` and
`E`. -/
def limitShares : ∀ R, switch.Production R → ℝ≥0∞ := fun R b => match R, b with
  | none, _ => 2⁻¹
  | some _, true => 1
  | some _, false => 0

/-- `size n c ≥ n + 2`. -/
theorem le_size (n : ℕ) (c : Bool) : (n : ℝ≥0∞) + 2 ≤ size n c := by
  unfold size
  split_ifs
  · exact le_rfl
  · rw [sq]
    exact le_mul_of_one_le_right' (one_le_two.trans le_add_self)

/-- `size n c` is finite. -/
theorem size_ne_top (n : ℕ) (c : Bool) : size n c ≠ ⊤ := by
  have h : (n : ℝ≥0∞) + 2 ≠ ⊤ := by simp
  unfold size
  split_ifs
  exacts [h, ENNReal.pow_ne_top h]

/-- `size n c` is not zero. -/
theorem size_ne_zero (n : ℕ) (c : Bool) : size n c ≠ 0 := fun h => by
  have := le_size n c
  simp [h] at this

/-- `(size n c)² > 1`. -/
theorem one_lt_size_sq (n : ℕ) (c : Bool) : 1 < size n c ^ 2 := by
  have h2 : (1 : ℝ≥0∞) < size n c := ENNReal.one_lt_two.trans_le (le_add_self.trans (le_size n c))
  exact one_lt_pow₀ h2 two_ne_zero

/-- The shares `shares n` of the switch are a share profile at every step `n`. -/
theorem isShareProfile_shares (n : ℕ) : switch.IsShareProfile (shares n) := by
  have hlt : ∀ c, (size n c ^ 2)⁻¹ < 1 := fun c => ENNReal.inv_lt_one.mpr (one_lt_size_sq n c)
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · cases R with
    | none => simp [shares]
    | some c =>
      cases p with
      | false =>
        exact ⟨ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (size_ne_top n c)),
          ((hlt c).trans ENNReal.one_lt_top).ne⟩
      | true =>
        exact ⟨tsub_pos_of_lt (hlt c), ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self⟩
  · cases R with
    | none =>
      refine (tsum_bool _).trans ?_
      exact ENNReal.inv_two_add_inv_two
    | some c =>
      refine (tsum_bool _).trans ?_
      exact add_tsub_cancel_of_le (hlt c).le

/-- The limiting shares of the switch are a closed share profile. -/
theorem isClosedShareProfile_limitShares : switch.IsClosedShareProfile limitShares := fun R => by
  cases R with
  | none => exact (tsum_bool _).trans ENNReal.inv_two_add_inv_two
  | some c => exact (tsum_bool _).trans (zero_add 1)

/-- `(size n c)⁻¹ → 0`. -/
theorem tendsto_inv_size (c : Bool) : Tendsto (fun n => (size n c)⁻¹) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) fun n => ?_
  exact ENNReal.inv_le_inv.mpr (le_self_add.trans (le_size n c))

/-- The shares `shares n` of the switch converge to the limiting shares at every production. -/
theorem tendsto_shares (R : Option Bool) (p : switch.Production R) :
    Tendsto (fun n => shares n R p) atTop (𝓝 (limitShares R p)) := by
  cases R with
  | none => exact tendsto_const_nhds
  | some c =>
    have h : Tendsto (fun n => (size n c ^ 2)⁻¹) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.pow (n := 2) (tendsto_inv_size c)
      simpa only [ENNReal.inv_pow, zero_pow two_ne_zero] using h1
    cases p with
    | false => exact h
    | true =>
      have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h
        (Or.inl ENNReal.one_ne_top)
      rw [tsub_zero] at h1
      exact h1

/-- The solved charge of the loop rules is `size`. Here the charge is the unit charge and the shares
are `shares n`, on `R → ⟨D⟩ | ⟨E⟩`, `D → ⟨D⟩ | a`, `E → ⟨E⟩ | b`. -/
theorem chargedLfp_some (n : ℕ) (c : Bool) :
    switch.chargedLfp switch.unitCharge (shares n) (some c) = size n c :=
  chargedLfp_eq_of_loop (isLoopRule c) (isShareProfile_shares n).1
    (add_tsub_cancel_of_le (ENNReal.inv_lt_one.mpr (one_lt_size_sq n c)).le) (size_ne_zero n c)
    (size_ne_top n c) rfl

/-- The switch is productive. -/
theorem productive_switch : switch.Productive := by
  have h : ∀ c, switch.IsProductive (some c) := fun c =>
    .step (false : Bool) fun S hS => absurd rfl hS
  intro R
  cases R with
  | some c => exact h c
  | none =>
    refine .step (true : Bool) fun S hS => ?_
    cases S with
    | some c => exact h c
    | none => exact absurd (Finsupp.single_eq_of_ne (by simp)) hS

/-- The least fixed point at the shares of step `n` is a solved charge. Here the charge is the unit
charge and the shares are `shares n`, on `R → ⟨D⟩ | ⟨E⟩`, `D → ⟨D⟩ | a`, `E → ⟨E⟩ | b`. -/
theorem isSolvedCharge (n : ℕ) : switch.IsSolvedCharge switch.unitCharge (shares n)
    (switch.chargedLfp switch.unitCharge (shares n)) :=
  isSolvedCharge_chargedLfp productive_switch (isShareProfile_shares n).1
    (hasPositiveRuleFloor_of_hasFiniteProductions (fun _ => inferInstanceAs (Finite Bool))
      (fun _ _ => one_pos) fun R p => ((isShareProfile_shares n).1 R p).2)

/-- At the unit charge and any vector `x`, a production of `R` in the switch costs one plus `x` at
the rule it references. -/
theorem prodCharge_none (x : Option Bool → ℝ≥0∞) (b : Bool) :
    switch.prodCharge switch.unitCharge x (R := none) b = 1 + x (some b) := by
  rw [prodCharge_eq_tsum, tsum_eq_single (some b) fun T hT => ?_]
  · change ((1 : ℝ≥0) : ℝ≥0∞) + ((Finsupp.single (some b) 1 (some b) : ℕ) : ℝ≥0∞) * _ = _
    simp
  · change ((Finsupp.single (some b) 1 T : ℕ) : ℝ≥0∞) * _ = _
    rw [Finsupp.single_eq_of_ne hT]
    simp

/-- The probability of the reference to the dearer of `D` and `E` is at most `2/(n + 2)`. Here the
charge is the unit charge and the shares are `shares n`, on `R → ⟨D⟩ | ⟨E⟩`, `D → ⟨D⟩ | a`,
`E → ⟨E⟩ | b`. -/
theorem pricingOutput_none_le (n : ℕ) :
    switch.pricingOutput switch.unitCharge (shares n)
      (switch.chargedLfp switch.unitCharge (shares n)) none (!decide (Even n)) ≤
        2 / ((n : ℝ≥0∞) + 2) := by
  set x := switch.chargedLfp switch.unitCharge (shares n) with hx
  set N : ℝ≥0∞ := (n : ℝ≥0∞) + 2 with hN
  have hNt : N ≠ ⊤ := by simp [hN]
  have hN1 : 1 ≤ N := one_le_two.trans le_add_self
  have hN0 : N ≠ 0 := (zero_lt_one.trans_le hN1).ne'
  have h1 : x (some (decide (Even n))) = N := by rw [hx, chargedLfp_some, size, if_pos rfl]
  have h2 : x (some (!decide (Even n))) = N ^ 2 := by
    rw [hx, chargedLfp_some, size, if_neg (by simp)]
  have h3 : x none ≤ (1 + N) / 2⁻¹ := by
    have h4 := chargedPhiAtShares_apply_le_prodCharge_div (m := shares n) switch.unitCharge x
      (R := none) (p := decide (Even n)) (by simp [shares]) (by simp [shares])
    rwa [hx, chargedPhiAtShares_chargedLfp, ← hx, prodCharge_none, h1] at h4
  rw [pricingOutput_apply, prodCharge_none, h2]
  change 2⁻¹ * x none / (1 + N ^ 2) ≤ 2 / N
  calc 2⁻¹ * x none / (1 + N ^ 2) ≤ (2 * N) / N ^ 2 := by
        refine ENNReal.div_le_div ?_ le_add_self
        calc 2⁻¹ * x none ≤ 2⁻¹ * ((1 + N) / 2⁻¹) := mul_le_mul' le_rfl h3
          _ = 1 + N := ENNReal.mul_div_cancel (by simp) (by simp)
          _ ≤ N + N := add_le_add hN1 le_rfl
          _ = 2 * N := (two_mul N).symm
    _ = 2 / N := by
      rw [sq, ENNReal.mul_div_mul_right _ _ hN0 hNt]

/-- **Rows of the pricing output along the shares `shares n`: at the loops they converge, not to the
limit's row, and at `R` they do not converge.** On `R → ⟨D⟩ | ⟨E⟩`, `D → ⟨D⟩ | a`, `E → ⟨E⟩ | b` at
the unit charge the shares `shares n`, `(1/2, 1/2)` at `R` and the inverse square of `size n` at the
terminals of `D` and `E`, are share profiles that converge at every production to the closed share
profile `limitShares`; every row of the pricing output at `limitShares` is zero; at `D` and at `E`
the rows along the sequence converge to one at the loop and zero at the terminal; at `R` neither
production's probability has a limit. -/
theorem shares_tendsto_and_rows_not_tendsto :
    (∀ n, switch.IsShareProfile (shares n)) ∧ switch.IsClosedShareProfile limitShares ∧
      (∀ n p, shares n none p = 2⁻¹) ∧
      (∀ R p, Tendsto (fun n => shares n R p) atTop (𝓝 (limitShares R p))) ∧
      (∀ R p, switch.pricingOutput switch.unitCharge limitShares
        (switch.chargedLfp switch.unitCharge limitShares) R p = 0) ∧
      (∀ c, Tendsto (fun n => switch.pricingOutput switch.unitCharge (shares n)
          (switch.chargedLfp switch.unitCharge (shares n)) (some c) true) atTop (𝓝 1) ∧
        Tendsto (fun n => switch.pricingOutput switch.unitCharge (shares n)
          (switch.chargedLfp switch.unitCharge (shares n)) (some c) false) atTop (𝓝 0)) ∧
      ∀ (p : Bool) (L : ℝ≥0∞), ¬ Tendsto (fun n => switch.pricingOutput switch.unitCharge
        (shares n) (switch.chargedLfp switch.unitCharge (shares n)) none p) atTop (𝓝 L) := by
  set P : ℕ → ∀ R, switch.Production R → ℝ≥0∞ := fun n => switch.pricingOutput switch.unitCharge
    (shares n) (switch.chargedLfp switch.unitCharge (shares n)) with hP
  have hrow : ∀ n R, P n R (false : Bool) + P n R (true : Bool) = 1 := fun n R =>
    (tsum_bool _).symm.trans (tsum_pricingOutput ((isSolvedCharge n).pos R)
      ((isSolvedCharge n).ne_top R) (congrFun (isSolvedCharge n).fixed R))
  refine ⟨isShareProfile_shares, isClosedShareProfile_limitShares, fun _ _ => rfl,
    tendsto_shares, ?_, fun c => ?_, ?_⟩
  · have htop : ∀ c, switch.chargedLfp switch.unitCharge limitShares (some c) = ⊤ := fun c =>
      chargedLfp_eq_top_of_loop (isLoopRule c) rfl rfl
    intro R p
    rw [pricingOutput_apply]
    cases R with
    | none => rw [prodCharge_none, htop, add_top, ENNReal.div_top]
    | some c =>
      cases p with
      | false => rw [show limitShares (some c) false = 0 from rfl, zero_mul, ENNReal.zero_div]
      | true => rw [(isLoopRule c).prodCharge_loop, htop, add_top, ENNReal.div_top]
  · have hf : ∀ n, P n (some c) (false : Bool) = (size n c)⁻¹ := fun n => by
      simp only [hP]
      rw [pricingOutput_apply, (isLoopRule c).prodCharge_stop, chargedLfp_some, div_one]
      change (size n c ^ 2)⁻¹ * size n c = _
      rw [sq, ENNReal.mul_inv (Or.inl (size_ne_zero n c)) (Or.inl (size_ne_top n c)), mul_assoc,
        ENNReal.inv_mul_cancel (size_ne_zero n c) (size_ne_top n c), mul_one]
    have h0 : Tendsto (fun n => P n (some c) (false : Bool)) atTop (𝓝 0) :=
      (tendsto_inv_size c).congr fun n => (hf n).symm
    refine ⟨?_, h0⟩
    have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h0
      (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h1
    refine h1.congr fun n => ?_
    rw [← hrow n (some c)]
    refine ENNReal.add_sub_cancel_left ?_
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans (hrow n (some c)).le)
  · -- along the steps of one parity the probability of `p` tends to zero
    have hsmall : Tendsto (fun n : ℕ => 2 / ((n : ℝ≥0∞) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 2 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 (2 * 0)) :=
        ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr ENNReal.ofNat_ne_top)
      rw [mul_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun _ => zero_le) fun n => ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr le_self_add)
    have hzero : ∀ (p : Bool) (L : ℝ≥0∞),
        Tendsto (fun n => P n none p) atTop (𝓝 L) → L = 0 := by
      intro p L hL
      -- the steps `2k` if `p` is `false`, the steps `2k + 1` if `p` is `true`
      have hφ : Tendsto (fun k : ℕ => 2 * k + p.toNat) atTop atTop :=
        tendsto_atTop_mono (fun k => show k ≤ 2 * k + p.toNat by omega) tendsto_id
      refine tendsto_nhds_unique (hL.comp hφ) ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsmall.comp hφ)
        (fun _ => zero_le) fun k => ?_
      have h := pricingOutput_none_le (2 * k + p.toNat)
      have hp : (!decide (Even (2 * k + p.toNat))) = p := by
        cases p <;> simp
      rw [hp] at h
      exact h
    intro p L hL
    have hL0 := hzero p L hL
    subst hL0
    have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hL
      (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h1
    refine one_ne_zero (hzero (!p) 1 (h1.congr fun n => ?_))
    have hr : P n none p + P n none (!p) = 1 := by
      cases p
      · exact hrow n none
      · exact (add_comm _ _).trans (hrow n none)
    rw [← hr]
    refine ENNReal.add_sub_cancel_left ?_
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hr.le)

/-- **Rows of the pricing output along converging shares: at the loops they converge, not to the
limit's row, and at `R` they do not converge.** On `R → ⟨D⟩ | ⟨E⟩`, `D → ⟨D⟩ | a`, `E → ⟨E⟩ | b` at
the unit charge there are share profiles that converge at every production to a closed share
profile, with the shares `(1/2, 1/2)` at `R` throughout, such that: every row of the pricing output
at the limiting shares is zero; at `D` and at `E` the rows along the sequence converge to one at the
loop and zero at the terminal; at `R` neither production's probability has a limit. -/
theorem exists_shares_tendsto_and_rows_not_tendsto :
    ∃ (m : ℕ → ∀ R, switch.Production R → ℝ≥0∞) (m' : ∀ R, switch.Production R → ℝ≥0∞),
      (∀ n, switch.IsShareProfile (m n)) ∧ switch.IsClosedShareProfile m' ∧
      (∀ n p, m n none p = 2⁻¹) ∧
      (∀ R p, Tendsto (fun n => m n R p) atTop (𝓝 (m' R p))) ∧
      (∀ R p, switch.pricingOutput switch.unitCharge m'
        (switch.chargedLfp switch.unitCharge m') R p = 0) ∧
      (∀ c, Tendsto (fun n => switch.pricingOutput switch.unitCharge (m n)
          (switch.chargedLfp switch.unitCharge (m n)) (some c) true) atTop (𝓝 1) ∧
        Tendsto (fun n => switch.pricingOutput switch.unitCharge (m n)
          (switch.chargedLfp switch.unitCharge (m n)) (some c) false) atTop (𝓝 0)) ∧
      ∀ (p : Bool) (L : ℝ≥0∞), ¬ Tendsto (fun n => switch.pricingOutput switch.unitCharge (m n)
        (switch.chargedLfp switch.unitCharge (m n)) none p) atTop (𝓝 L) := by
  exact ⟨shares, limitShares, shares_tendsto_and_rows_not_tendsto⟩

end SwitchWitness

/-! ### Newton steps -/

end CountableSkeleton

end PricedGrammars

end

end
