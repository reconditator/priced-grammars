/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutLowerEnd
public import PricedGrammars.Countable.SolveRate
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.LinearCombination
import PricedGrammars.Countable.LeastFixedPoint

/-!
# The error of the rule cut, up to the exact threshold

Dropping productions from a grammar and keeping the shares of the others raises the least fixed
point. With `ε` the tail ratio (the largest `tail share × solved charge / tail stop's charge`) and
`υ` the floor modulus of the least fixed point, the cut's least fixed point exceeds the grammar's by
at most the factor `ε(1 − υε)/(υ(1 − ε + ε²) − ε)` as soon as `ε < 1` and `ε < υ(1 − ε + ε²)`; the
second holds whenever `4ε < 3υ`.

## Main results

* `CountableSkeleton.chargedLfp_keptShares_le_mul` — the multiple of a fixed point that lies above
  the cut's least fixed point, at a positive charge.
* `CountableSkeleton.chargedLfp_keptShares_sub_le_of_lt_mul` — the bound up to the threshold.
* `CountableSkeleton.chargedLfp_keptShares_sub_le_of_two_mul_lt` — the bound `ε/(υ − 2ε)` where
  `2ε < υ`.
* `CountableSkeleton.chargedLfp_keptShares_ne_top_of_four_mul_lt` — where `4ε < 3υ` the cut stays
  finite at every rule where the grammar's least fixed point is.

## Modeling decisions

* The proof exhibits a multiple of the least fixed point that is a supersolution of the cut; the
  factor is the best one for a single number `ε` and a single number `υ`
  (`PricedGrammars.Witness.CountableRuleCutThresholdWitness`).

## Scope

* The error bounds and the finiteness are at unnormalised shares under a positive rule floor; the
  multiple of a fixed point is at a positive charge and any shares. All hold on every countable
  skeleton, productive or not.

## Tags

countable skeleton, rule cut, kept shares, tail ratio, floor modulus, error bound, supersolution
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The term of one production -/

/-- The real inequality of one production: for `0 ≤ ε < k`, `g > 0` and `ρ ≥ 0`,
`1/(g + ρ) ≤ (1 − ε)²·k/((k − ε)g + kρ) + εk/g`. -/
theorem inv_le_of_cut_real {ε k g ρ : ℝ} (hε : 0 ≤ ε) (hεk : ε < k) (hg : 0 < g) (hρ : 0 ≤ ρ) :
    1 / (g + ρ) ≤ (1 - ε) ^ 2 * (k / ((k - ε) * g + k * ρ)) + ε * k * (1 / g) := by
  have hk : 0 < k := hε.trans_lt hεk
  have hD1 : 0 < g + ρ := by positivity
  have hD2 : 0 < (k - ε) * g + k * ρ :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hεk) hg) (by positivity)
  have h : (1 - ε) ^ 2 * (k / ((k - ε) * g + k * ρ)) + ε * k * (1 / g) - 1 / (g + ρ) =
      ε * (k * (g + ρ) - g) ^ 2 / (g * (g + ρ) * ((k - ε) * g + k * ρ)) := by
    field_simp
    ring
  have h2 : 0 ≤ ε * (k * (g + ρ) - g) ^ 2 / (g * (g + ρ) * ((k - ε) * g + k * ρ)) := by
    positivity
  linarith

/-- The inequality of one kept production, in `[0, ∞]`: for `ε < k`, `ε ≤ 1`, `g > 0`, `a` and `ρ`
in `[0, ∞]`, with `L = k/(k − ε)`, `a/(g + ρ) ≤ (1 − ε)²·(L·a/(g + Lρ)) + εk·(a/g)`. -/
theorem div_le_of_cut {ε k g : ℝ≥0} (hεk : ε < k) (hε1 : ε ≤ 1) (hg : 0 < g) (a ρ : ℝ≥0∞) :
    a / (g + ρ) ≤ ((1 - ε) ^ 2 : ℝ≥0) * ((k / (k - ε) : ℝ≥0) * a / (g + (k / (k - ε) : ℝ≥0) * ρ)) +
      (ε * k : ℝ≥0) * (a / g) := by
  by_cases hρ : ρ = ⊤
  · rw [hρ, add_top, ENNReal.div_top]
    exact zero_le
  lift ρ to ℝ≥0 using hρ
  set L : ℝ≥0 := k / (k - ε) with hL
  have hD1 : g + ρ ≠ 0 := (add_pos_of_pos_of_nonneg hg zero_le).ne'
  have hD2 : g + L * ρ ≠ 0 := (add_pos_of_pos_of_nonneg hg zero_le).ne'
  have key : (g + ρ)⁻¹ ≤ (1 - ε) ^ 2 * (L * (g + L * ρ)⁻¹) + ε * k * g⁻¹ := by
    rw [← NNReal.coe_le_coe]
    have h := inv_le_of_cut_real (ε := ε) (k := k) (g := g) (ρ := ρ) ε.2 (by exact_mod_cast hεk)
      (by exact_mod_cast hg) ρ.2
    have hkε : (0 : ℝ) < k - ε := sub_pos.mpr (by exact_mod_cast hεk)
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    have hL' : (L : ℝ) = k / (k - ε) := by
      rw [hL, NNReal.coe_div, NNReal.coe_sub hεk.le]
    have h2 : (L : ℝ) * ((g : ℝ) + L * ρ)⁻¹ = k / ((k - ε) * g + k * ρ) := by
      rw [hL']
      have h3 : (0 : ℝ) < (k - ε) * g + k * ρ :=
        add_pos_of_pos_of_nonneg (mul_pos hkε hg') (by positivity)
      have h4 : (g : ℝ) + k / (k - ε) * ρ = ((k - ε) * g + k * ρ) / (k - ε) := by
        field_simp
      rw [h4, inv_div]
      field_simp
    push_cast [NNReal.coe_sub hε1]
    rw [h2]
    simpa only [one_div] using h
  have key' : ((g : ℝ≥0∞) + ρ)⁻¹ ≤
      ((1 - ε) ^ 2 : ℝ≥0) * (L * ((g : ℝ≥0∞) + L * ρ)⁻¹) + (ε * k : ℝ≥0) * (g : ℝ≥0∞)⁻¹ := by
    have h1 : ((g : ℝ≥0∞) + ρ)⁻¹ = ((g + ρ)⁻¹ : ℝ≥0) := by
      rw [ENNReal.coe_inv hD1, ENNReal.coe_add]
    have h2 : ((g : ℝ≥0∞) + L * ρ)⁻¹ = ((g + L * ρ)⁻¹ : ℝ≥0) := by
      rw [ENNReal.coe_inv hD2, ENNReal.coe_add, ENNReal.coe_mul]
    rw [h1, h2, ← ENNReal.coe_inv hg.ne']
    exact_mod_cast key
  calc a / (g + ρ) = a * ((g : ℝ≥0∞) + ρ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ a * (((1 - ε) ^ 2 : ℝ≥0) * (L * ((g : ℝ≥0∞) + L * ρ)⁻¹) +
          (ε * k : ℝ≥0) * (g : ℝ≥0∞)⁻¹) := mul_le_mul' le_rfl key'
    _ = _ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring

/-! ### A multiple of the least fixed point is a supersolution of the cut -/

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}

/-- The charge of a production at `L·x` is its own charge plus `L` times what its references cost
at `x`. -/
theorem prodCharge_smul (γ : ∀ R, G.Production R → ℝ≥0) (L : ℝ≥0∞) (x : V → ℝ≥0∞) {R : V}
    (p : G.Production R) :
    G.prodCharge γ (L • x) p = γ R p + L * ∑' S, (G.mult R p S : ℝ≥0∞) * x S := by
  rw [prodCharge_eq_tsum, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun S => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The cut's least fixed point lies below a multiple of the grammar's.** At a positive charge
and a vector `x` positive at every rule and fixed by the charged operator, if at every rule where
`x` is finite the dropped productions have `Σ_{p ∉ A} m_p x/γ(p) ≤ ε` and all productions have
`Σ_p m_p x/γ(p) ≤ Ω`, where `ε < 1`, `ε < k ≤ 1` and `kΩ + ε = 1 + kε`, then `(k/(k − ε))·x` lies
above the least fixed point at the kept shares. -/
theorem chargedLfp_keptShares_le_mul (hγ : ∀ R p, 0 < γ R p) {x : V → ℝ≥0∞} (h0 : ∀ R, 0 < x R)
    (hfix : G.chargedPhiAtShares γ m x = x) (A : ∀ R, Set (G.Production R)) {ε k Ω : ℝ≥0}
    (hε1 : ε < 1) (hεk : ε < k) (hk1 : k ≤ 1) (hk : k * Ω + ε = 1 + k * ε)
    (hD : ∀ R, x R ≠ ⊤ → ∑' p, (A R)ᶜ.indicator (fun p => m R p * x R / γ R p) p ≤ ε)
    (hΩ : ∀ R, x R ≠ ⊤ → ∑' p, m R p * x R / γ R p ≤ Ω) (R : V) :
    G.chargedLfp γ (G.keptShares m A) R ≤ (k / (k - ε) : ℝ≥0) * x R := by
  classical
  set L : ℝ≥0 := k / (k - ε) with hL
  have hL0 : L ≠ 0 := (div_pos (zero_le.trans_lt hεk) (tsub_pos_of_lt hεk)).ne'
  have hL0' : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast hL0
  refine chargedLfp_le_of_isSupersolution (y := (L : ℝ≥0∞) • x) (fun S => ?_) R
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hS : x S = ⊤
  · rw [hS, ENNReal.mul_top hL0']
    exact le_top
  -- the terms
  set T : G.Production S → ℝ≥0∞ := fun p =>
    G.keptShares m A S p / G.prodCharge γ ((L : ℝ≥0∞) • x) p with hT
  have hterm : ∀ p, m S p * x S / G.prodCharge γ x p ≤
      ((1 - ε) ^ 2 : ℝ≥0) * (L * x S * T p) + (ε * k : ℝ≥0) * (m S p * x S / γ S p) +
        (1 - ε * k : ℝ≥0) * (A S)ᶜ.indicator (fun p => m S p * x S / γ S p) p := by
    intro p
    by_cases hp : p ∈ A S
    · refine le_trans ?_ le_self_add
      have h := div_le_of_cut hεk hε1.le (hγ S p) (m S p * x S)
        (∑' W, (G.mult S p W : ℝ≥0∞) * x W)
      rw [prodCharge_eq_tsum]
      refine h.trans_eq ?_
      rw [← hL]
      simp only [hT, prodCharge_smul, keptShares_apply, Set.indicator_of_mem hp, div_eq_mul_inv]
      ring
    · have hek : ε * k ≤ 1 := mul_le_one' hε1.le hk1
      calc m S p * x S / G.prodCharge γ x p ≤ m S p * x S / γ S p := by
            refine ENNReal.div_le_div_left ?_ _
            rw [prodCharge_eq_tsum]
            exact le_self_add
        _ = (ε * k : ℝ≥0) * (m S p * x S / γ S p) +
              (1 - ε * k : ℝ≥0) * (m S p * x S / γ S p) := by
            rw [← add_mul, ← ENNReal.coe_add, add_tsub_cancel_of_le hek, ENNReal.coe_one, one_mul]
        _ ≤ _ := by
            rw [Set.indicator_of_mem (show p ∈ (A S)ᶜ from hp)]
            exact add_le_add le_add_self le_rfl
  have hsum : (1 : ℝ≥0∞) ≤ ((1 - ε) ^ 2 : ℝ≥0) * (L * x S * ∑' p, T p) +
      ((ε * k : ℝ≥0) * Ω + (1 - ε * k : ℝ≥0) * ε) := by
    calc (1 : ℝ≥0∞) = ∑' p, m S p * x S / G.prodCharge γ x p :=
          (tsum_pricingOutput (h0 S) hS (congrFun hfix S)).symm
      _ ≤ ∑' p, (((1 - ε) ^ 2 : ℝ≥0) * (L * x S * T p) + (ε * k : ℝ≥0) * (m S p * x S / γ S p) +
          (1 - ε * k : ℝ≥0) * (A S)ᶜ.indicator (fun p => m S p * x S / γ S p) p) :=
          ENNReal.tsum_le_tsum hterm
      _ = ((1 - ε) ^ 2 : ℝ≥0) * (L * x S * ∑' p, T p) +
          ((ε * k : ℝ≥0) * ∑' p, m S p * x S / γ S p +
            (1 - ε * k : ℝ≥0) * ∑' p, (A S)ᶜ.indicator (fun p => m S p * x S / γ S p) p) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, add_assoc]
      _ ≤ _ := add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl (hΩ S hS))
          (mul_le_mul' le_rfl (hD S hS)))
  -- the constants
  have hconst : (1 - ε) ^ 2 + (ε * k * Ω + (1 - ε * k) * ε) = 1 := by
    rw [← NNReal.coe_inj]
    have hk' : (k : ℝ) * Ω + ε = 1 + k * ε := by exact_mod_cast congrArg NNReal.toReal hk
    push_cast [NNReal.coe_sub hε1.le, NNReal.coe_sub (mul_le_one' hε1.le hk1)]
    linear_combination (ε : ℝ) * hk'
  have hc0 : (((1 - ε) ^ 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    have h : (1 - ε) ^ 2 ≠ 0 := pow_ne_zero 2 (tsub_pos_of_lt hε1).ne'
    exact_mod_cast h
  have hone : 1 ≤ L * x S * ∑' p, T p := by
    have h1 : (((1 - ε) ^ 2 : ℝ≥0) : ℝ≥0∞) ≤
        ((1 - ε) ^ 2 : ℝ≥0) * (L * x S * ∑' p, T p) := by
      refine (ENNReal.add_le_add_iff_right
        (a := ((ε * k * Ω + (1 - ε * k) * ε : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top).mp ?_
      rw [← ENNReal.coe_add, hconst, ENNReal.coe_one]
      refine hsum.trans_eq ?_
      push_cast
      rfl
    refine (ENNReal.mul_le_mul_iff_right hc0 ENNReal.coe_ne_top).mp ?_
    rwa [mul_one]
  have hLx0 : (L : ℝ≥0∞) * x S ≠ 0 := mul_ne_zero hL0' (h0 S).ne'
  have hLxt : (L : ℝ≥0∞) * x S ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hS
  rw [chargedPhiAtShares_apply, ENNReal.inv_le_iff_inv_le]
  refine (ENNReal.mul_le_mul_iff_right hLx0 hLxt).mp ?_
  rw [ENNReal.mul_inv_cancel hLx0 hLxt]
  exact hone

/-- **The error of the rule cut, up to the threshold.** On every countable skeleton, productive or
not, at unnormalised shares `m` under a positive rule floor, let `A` be kept sets of productions and
`g` a tail stop's charge with `g(R) ≤ γ(p)` at every dropped production; let
`ε = sup_R t_A(R)·Γ̄(R)/g(R)` be the tail ratio, `t_A(R)` the total share of the dropped
productions, and `υ = inf_R Φ(0)(R)/Γ̄(R)` the floor modulus at the least fixed point `Γ̄`. If
`ε < 1` and `ε + υε < υ(1 + ε²)`, that is `ε < υ(1 − ε + ε²)`, the least fixed point at the kept
shares exceeds `Γ̄(R)` by at most `ε(1 − υε)/(υ(1 − ε + ε²) − ε)·Γ̄(R)` at every rule. -/
theorem chargedLfp_keptShares_sub_le_of_lt_mul (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) (A : ∀ R, Set (G.Production R)) {g : V → ℝ≥0}
    (hg : ∀ R p, p ∉ A R → g R ≤ γ R p) {ε υ : ℝ≥0∞}
    (hεdef : ε = ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S)
    (hυdef : υ = G.chargedFloorModulus γ m (G.chargedLfp γ m)) (hε1 : ε < 1)
    (h : ε + υ * ε < υ * (1 + ε ^ 2)) (R : V) :
    G.chargedLfp γ (G.keptShares m A) R - G.chargedLfp γ m R ≤
      ε * (1 - υ * ε) / (υ * (1 + ε ^ 2) - (ε + υ * ε)) * G.chargedLfp γ m R := by
  have hγ : ∀ R p, 0 < γ R p := fun R p => by
    refine pos_iff_ne_zero.mpr fun h0 => hRF R (top_le_iff.mp ?_)
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum p)
    rw [h0, ENNReal.coe_zero, ENNReal.div_zero (hm R p).1.ne']
  have hx0 := chargedLfp_pos hRF
  by_cases hR : G.chargedLfp γ m R = ⊤
  · rw [hR, ENNReal.sub_top]
    exact zero_le
  have hfl : ∀ S, G.chargedPhiAtShares γ m 0 S / G.chargedLfp γ m S ≤ 1 := fun S =>
    ENNReal.div_le_of_le_mul (by
      rw [one_mul]; exact chargedPhiAtShares_zero_le_chargedLfp γ m S)
  have hυ1 : υ ≤ 1 := hυdef ▸ (chargedFloorModulus_le_div _ R).trans (hfl R)
  have hυ0 : υ ≠ 0 := fun h0 => by simp [h0] at h
  have hε' := hεdef
  have hυ' := hυdef
  lift ε to ℝ≥0 using (hε1.trans ENNReal.one_lt_top).ne
  lift υ to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hυ1
  norm_cast at hε1 h hυ1 hυ0
  -- the real numbers
  have hε1r : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hυ1r : (υ : ℝ) ≤ 1 := by exact_mod_cast hυ1
  have hυ0r : (0 : ℝ) < υ := by exact_mod_cast pos_iff_ne_zero.mpr hυ0
  have hε0r : (0 : ℝ) ≤ ε := ε.2
  have hr : (ε : ℝ) + υ * ε < υ * (1 + ε ^ 2) := by exact_mod_cast h
  have hυε : υ * ε < 1 := (mul_le_of_le_one_left' hυ1).trans_lt hε1
  have hυεr : (υ : ℝ) * ε < 1 := by exact_mod_cast hυε
  set k : ℝ≥0 := υ * (1 - ε) / (1 - υ * ε) with hk
  have hkr : (k : ℝ) = υ * (1 - ε) / (1 - υ * ε) := by
    rw [hk, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hε1.le, NNReal.coe_sub hυε.le]
    push_cast
    rfl
  have hden : (0 : ℝ) < 1 - υ * ε := sub_pos.mpr hυεr
  have hεk : ε < k := by
    rw [← NNReal.coe_lt_coe, hkr, lt_div_iff₀ hden]
    nlinarith
  have hk1 : k ≤ 1 := by
    rw [← NNReal.coe_le_coe, hkr, NNReal.coe_one, div_le_one hden]
    nlinarith
  have hkΩ : k * υ⁻¹ + ε = 1 + k * ε := by
    rw [← NNReal.coe_inj]
    push_cast
    rw [hkr]
    field_simp
    ring
  -- the two sums
  have hD : ∀ S, G.chargedLfp γ m S ≠ ⊤ →
      ∑' p, (A S)ᶜ.indicator (fun p => m S p * G.chargedLfp γ m S / γ S p) p ≤ ε := by
    intro S _
    rw [hε']
    refine le_trans ?_ (le_iSup (fun S => G.tailShare m A S * G.chargedLfp γ m S / g S) S)
    rw [tailShare, div_eq_mul_inv, mul_assoc, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ A S
    · rw [Set.indicator_of_notMem (by simpa using hp)]
      exact zero_le
    · rw [Set.indicator_of_mem (show p ∈ (A S)ᶜ from hp),
        Set.indicator_of_mem (show p ∈ (A S)ᶜ from hp), div_eq_mul_inv, mul_assoc]
      gcongr
      exact hg S p hp
  have hΩ : ∀ S, G.chargedLfp γ m S ≠ ⊤ →
      ∑' p, m S p * G.chargedLfp γ m S / γ S p ≤ (υ⁻¹ : ℝ≥0) := by
    intro S hS
    have h1 : (υ : ℝ≥0∞) ≤ G.chargedPhiAtShares γ m 0 S / G.chargedLfp γ m S := by
      rw [hυ']
      exact chargedFloorModulus_le_div _ S
    rw [ENNReal.coe_inv hυ0]
    refine ENNReal.le_inv_iff_le_inv.mpr (h1.trans_eq ?_)
    have h2 : ∑' p, m S p * G.chargedLfp γ m S / γ S p =
        (∑' p, m S p / γ S p) * G.chargedLfp γ m S := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun p => ?_
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [h2, chargedPhiAtShares_zero_apply, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr hS) (Or.inr (hx0 S).ne')]
  have hmain := chargedLfp_keptShares_le_mul hγ hx0 (chargedPhiAtShares_chargedLfp γ m) A hε1 hεk
    hk1 hkΩ hD hΩ R
  have hLval : k / (k - ε) = ε * (1 - υ * ε) / (υ * (1 + ε ^ 2) - (ε + υ * ε)) + 1 := by
    rw [← NNReal.coe_inj]
    have h1 : (0 : ℝ) < υ * (1 + ε ^ 2) - (ε + υ * ε) := sub_pos.mpr hr
    have h2 : (k : ℝ) - ε = (υ * (1 + ε ^ 2) - (ε + υ * ε)) / (1 - υ * ε) := by
      rw [hkr]
      field_simp
      ring
    push_cast [NNReal.coe_sub hεk.le, NNReal.coe_sub hυε.le, NNReal.coe_sub h.le]
    rw [h2, hkr, div_div_div_cancel_right₀ hden.ne', div_add_one h1.ne']
    congr 1
    ring
  rw [tsub_le_iff_right]
  refine hmain.trans_eq ?_
  have h3 : υ * (1 + ε ^ 2) - (ε + υ * ε) ≠ 0 := (tsub_pos_of_lt h).ne'
  rw [hLval, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul, ENNReal.coe_div h3]
  push_cast
  rfl

/-- **The error of the rule cut where the tail ratio is below half the floor modulus**: in the frame
of `chargedLfp_keptShares_sub_le_of_lt_mul`, if `2ε < υ`, the least fixed point at the kept shares
exceeds `Γ̄(R)` by at most `ε/(υ − 2ε)·Γ̄(R)` at every rule. Here the shares `m` are unnormalised
under a positive rule floor, `g(R) ≤ γ(p)` at every dropped production, `ε` is the tail ratio and
`υ` the floor modulus of the least fixed point `Γ̄`. -/
theorem chargedLfp_keptShares_sub_le_of_two_mul_lt (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) (A : ∀ R, Set (G.Production R)) {g : V → ℝ≥0}
    (hg : ∀ R p, p ∉ A R → g R ≤ γ R p) {ε υ : ℝ≥0∞}
    (hεdef : ε = ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S)
    (hυdef : υ = G.chargedFloorModulus γ m (G.chargedLfp γ m)) (h : 2 * ε < υ) (R : V) :
    G.chargedLfp γ (G.keptShares m A) R - G.chargedLfp γ m R ≤
      ε / (υ - 2 * ε) * G.chargedLfp γ m R := by
  have hυ1 : υ ≤ 1 := hυdef ▸ (chargedFloorModulus_le_div _ R).trans (ENNReal.div_le_of_le_mul (by
      rw [one_mul]; exact chargedPhiAtShares_zero_le_chargedLfp γ m R))
  have hεt : ε ≠ ⊤ := fun h0 => by simp [h0] at h
  have h' := h
  have hυ1' := hυ1
  have hε1 : ε < 1 := lt_of_le_of_lt (by rw [two_mul]; exact le_self_add) (h.trans_le hυ1)
  have hc : ε + υ * ε < υ * (1 + ε ^ 2) ∧
      ε * (1 - υ * ε) / (υ * (1 + ε ^ 2) - (ε + υ * ε)) ≤ ε / (υ - 2 * ε) := by
    lift ε to ℝ≥0 using hεt
    lift υ to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hυ1
    norm_cast at h hυ1 hε1
    have hr : 2 * (ε : ℝ) < υ := by exact_mod_cast h
    have hυr : (υ : ℝ) ≤ 1 := by exact_mod_cast hυ1
    have hε0 : (0 : ℝ) ≤ ε := ε.2
    have h1 : ε + υ * ε < υ * (1 + ε ^ 2) := by
      rw [← NNReal.coe_lt_coe]
      push_cast
      nlinarith [mul_nonneg hε0 (sub_nonneg.mpr hυr), mul_nonneg υ.2 (sq_nonneg (ε : ℝ))]
    refine ⟨by exact_mod_cast h1, ?_⟩
    have hυε : υ * ε ≤ 1 := (mul_le_of_le_one_left' hυ1).trans hε1.le
    have h2 : ε * (1 - υ * ε) / (υ * (1 + ε ^ 2) - (ε + υ * ε)) ≤ ε / (υ - 2 * ε) := by
      rw [← NNReal.coe_le_coe]
      push_cast [NNReal.coe_sub hυε, NNReal.coe_sub h1.le, NNReal.coe_sub h.le]
      have hd1 : (0 : ℝ) < υ * (1 + ε ^ 2) - (ε + υ * ε) := sub_pos.mpr (by exact_mod_cast h1)
      have hd2 : (0 : ℝ) < υ - 2 * ε := sub_pos.mpr hr
      rw [div_le_div_iff₀ hd1 hd2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hε0
      have h3 : (0 : ℝ) ≤ 1 + υ ^ 2 - υ * ε - υ := by nlinarith [sq_nonneg ((υ : ℝ) - 1)]
      nlinarith [mul_nonneg hε0 h3]
    have h1' : υ * (1 + ε ^ 2) - (ε + υ * ε) ≠ 0 := (tsub_pos_of_lt h1).ne'
    have h2' : υ - 2 * ε ≠ 0 := (tsub_pos_of_lt h).ne'
    have h4 := ENNReal.coe_le_coe.mpr h2
    rw [ENNReal.coe_div h1', ENNReal.coe_div h2'] at h4
    exact_mod_cast h4
  exact (chargedLfp_keptShares_sub_le_of_lt_mul hm hRF A hg hεdef hυdef hε1 hc.1 R).trans
    (mul_le_mul' hc.2 le_rfl)

/-- **Below three quarters of the floor modulus the cut stays finite**: in the frame of
`chargedLfp_keptShares_sub_le_of_lt_mul`, if `4ε < 3υ`, the least fixed point at the kept shares is
finite at every rule where the grammar's is. Here the shares `m` are unnormalised under a positive
rule floor, `g(R) ≤ γ(p)` at every dropped production, `ε` is the tail ratio and `υ` the floor
modulus of the least fixed point `Γ̄`. -/
theorem chargedLfp_keptShares_ne_top_of_four_mul_lt (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) (A : ∀ R, Set (G.Production R)) {g : V → ℝ≥0}
    (hg : ∀ R p, p ∉ A R → g R ≤ γ R p) {ε υ : ℝ≥0∞}
    (hεdef : ε = ⨆ S, G.tailShare m A S * G.chargedLfp γ m S / g S)
    (hυdef : υ = G.chargedFloorModulus γ m (G.chargedLfp γ m)) (h : 4 * ε < 3 * υ) {R : V}
    (hR : G.chargedLfp γ m R ≠ ⊤) : G.chargedLfp γ (G.keptShares m A) R ≠ ⊤ := by
  have hυ1 : υ ≤ 1 := hυdef ▸ (chargedFloorModulus_le_div _ R).trans (ENNReal.div_le_of_le_mul (by
      rw [one_mul]; exact chargedPhiAtShares_zero_le_chargedLfp γ m R))
  have hυt : υ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hυ1
  have hεt : ε ≠ ⊤ := fun h0 => by simp [h0] at h
  have hc : ε < 1 ∧ ε + υ * ε < υ * (1 + ε ^ 2) := by
    clear hεdef hυdef
    lift ε to ℝ≥0 using hεt
    lift υ to ℝ≥0 using hυt
    norm_cast at h hυ1 ⊢
    have hr : 4 * (ε : ℝ) < 3 * υ := by exact_mod_cast h
    have hυr : (υ : ℝ) ≤ 1 := by exact_mod_cast hυ1
    constructor
    · rw [← NNReal.coe_lt_coe]
      push_cast
      linarith
    · rw [← NNReal.coe_lt_coe]
      push_cast
      have hυ0 : (0 : ℝ) ≤ υ := υ.2
      nlinarith [mul_nonneg hυ0 (sq_nonneg (2 * (ε : ℝ) - 1))]
  have hle := chargedLfp_keptShares_sub_le_of_lt_mul hm hRF A hg hεdef hυdef hc.1 hc.2 R
  have hfin : ε * (1 - υ * ε) / (υ * (1 + ε ^ 2) - (ε + υ * ε)) * G.chargedLfp γ m R ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.div_ne_top ?_ (tsub_pos_of_lt hc.2).ne') hR
    exact ENNReal.mul_ne_top hεt (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  rw [tsub_le_iff_right] at hle
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin, hR⟩) hle

/-! ### The threshold and the bound are exact -/

end CountableSkeleton

end PricedGrammars

end

end
