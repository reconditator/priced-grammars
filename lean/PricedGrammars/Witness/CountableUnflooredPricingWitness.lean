/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import PricedGrammars.Countable.DerivationLaw
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries

/-!
# Pricing without a floor: infinitely many expected children

The skeleton `S_k → a_k`, `R → ⟨S_k⟩^k` (`k ≥ 1`), with rules `R = none` and `S_k = some (k − 1)`,
at the charge `γ(a_k) = k^{−3}`, `γ(⟨S_k⟩^k) = k^{−2}` (positive, with no floor) and the profile
`sp(⟨S_k⟩^k) = k^{−7/2}/Y` with `Y = Σ_{k ≥ 1} k^{−7/2}`. The least fixed point is
`Γ̄(S_k) = k^{−3}`, `Γ̄(⟨S_k⟩^k) = 2k^{−2}` through the production, and `Γ̄(R) = 2Y/ζ(3/2)`: finite
and positive at every rule. The output picks `⟨S_k⟩^k` with probability `k^{−3/2}/ζ(3/2)`, so an
`R`-node has `Σ_k k·k^{−3/2}/ζ(3/2) = ∞` expected children: a row of the mean matrix sums to `∞`
and the expected size from `R` is infinite; yet every derivation ends by height two.

## Main definitions

* `CountableSkeleton.UnflooredPricingWitness.skel` — the skeleton.
* `CountableSkeleton.UnflooredPricingWitness.charge`,
  `CountableSkeleton.UnflooredPricingWitness.profile` — the charge and the profile.
* `CountableSkeleton.UnflooredPricingWitness.zeta`,
  `CountableSkeleton.UnflooredPricingWitness.norm7` — `ζ(3/2) = Σ_{k ≥ 1} k^{−3/2}` and
  `Y = Σ_{k ≥ 1} k^{−7/2}` as series in `[0, ∞]`.
* `CountableSkeleton.UnflooredPricingWitness.output` — the pricing output at the least fixed
  point.

## Main results

* `CountableSkeleton.UnflooredPricingWitness.not_hasChargeFloor_charge` — no charge floor.
* `CountableSkeleton.UnflooredPricingWitness.chargedLfp_some`,
  `CountableSkeleton.UnflooredPricingWitness.prodCharge_chargedLfp`,
  `CountableSkeleton.UnflooredPricingWitness.chargedLfp_none` — `Γ̄(S_k) = k^{−3}`,
  `Γ̄(⟨S_k⟩^k) = 2k^{−2}`, `Γ̄(R) = 2Y/ζ(3/2)`.
* `CountableSkeleton.UnflooredPricingWitness.isSolvedCharge_chargedLfp` — it is a solved
  charge.
* `CountableSkeleton.UnflooredPricingWitness.output_none` — `P(⟨S_k⟩^k) = k^{−3/2}/ζ(3/2)`.
* `CountableSkeleton.UnflooredPricingWitness.tsum_meanMatrix_none_eq_top`,
  `CountableSkeleton.UnflooredPricingWitness.expectedSize_none_eq_top` — infinitely many expected
  children at `R`, infinite expected size from `R`.
* `CountableSkeleton.UnflooredPricingWitness.isFinishing_output`,
  `CountableSkeleton.UnflooredPricingWitness.tsum_ite_height_le_two_derivMass` — the output
  finishes; the derivations of height at most two carry mass one.
* `CountableSkeleton.UnflooredPricingWitness.unfloored_output_finishes` — at once: a share profile,
  a positive charge with no floor, a solved charge, infinitely many expected children, infinite
  expected size, and finishing by height two.

## Modeling decisions

* **Indices.** The production `⟨S_k⟩^k` of `R` is indexed by `k − 1 : ℕ`, and the rule `S_k` is
  `some (k − 1)`; `k` in the statements is the natural number plus one.
* **`ζ(3/2)` is a series.** It is `zeta`, the series `Σ_{k ≥ 1} k^{−3/2}` in `[0, ∞]`, proved finite
  and positive; no closed form is used.
* **The least fixed point is computed, not compared.** The rules `S_k` price their one terminal
  production at its charge whatever the vector, so the least fixed point is read off the fixed
  point equation at `S_k` and then at `R`.

## Scope

This module is a witness: one hand-built grammar with infinitely many rules. It shows that without a
floor the row sums of the output's mean matrix can be infinite, at a finite positive least fixed
point, while the output still finishes. That finishing itself can fail without a floor is
`CountableSkeleton.SolvedChargeContinuumWitness.extinctionVector_pricingOutput_chargedLfp_lt_one`.

## Tags

witness, countable skeleton, no charge floor, infinite mean, expected size, finishing
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace UnflooredPricingWitness

/-- The productions: `R` (the rule `none`) has one production `⟨S_k⟩^k` for every `k ≥ 1`
(indexed by `k − 1 : ℕ`); `S_k` (the rule `some (k − 1)`) has the one terminal production `a_k`. -/
@[reducible] def Prod : Option ℕ → Type
  | none => ℕ
  | some _ => Unit

/-- Every rule has countably many productions. -/
instance (v : Option ℕ) : Countable (Prod v) := by cases v <;> dsimp [Prod] <;> infer_instance

/-- Every rule has a production. -/
instance (v : Option ℕ) : Nonempty (Prod v) := by cases v <;> dsimp [Prod] <;> infer_instance

/-- The reference multisets: `⟨S_k⟩^k` references `S_k` exactly `k` times; `a_k` is terminal. -/
def mult : ∀ v : Option ℕ, Prod v → Option ℕ →₀ ℕ
  | none, (k : ℕ) => Finsupp.single (some k) (k + 1)
  | some _, _ => 0

/-- **The skeleton** `S_k → a_k`, `R → ⟨S_k⟩^k` (`k ≥ 1`) of the unfloored pricing witness. -/
abbrev skel : CountableSkeleton (Option ℕ) where
  Production := Prod
  countable := inferInstance
  nonempty := inferInstance
  mult := mult

/-- **The charge**: `γ(⟨S_k⟩^k) = k^{−2}`, `γ(a_k) = k^{−3}`. -/
def charge : ∀ v, skel.Production v → ℝ≥0
  | none, (k : ℕ) => ((k + 1 : ℝ≥0) ^ 2)⁻¹
  | some k, _ => ((k + 1 : ℝ≥0) ^ 3)⁻¹

/-- `u_k = k^{−3/2}` for `k ≥ 1`, held at the index `k − 1`. -/
def u (k : ℕ) : ℝ≥0 := ((k + 1 : ℝ≥0) ^ (3 / 2 : ℝ))⁻¹

/-- The normalisation `Z = Σ_{k ≥ 1} k^{−3/2} = ζ(3/2)`. -/
def zeta : ℝ≥0∞ := ∑' k, (u k : ℝ≥0∞)

/-- The normalisation `Y = Σ_{k ≥ 1} k^{−7/2}`. -/
def norm7 : ℝ≥0∞ := ∑' k, ((u k * ((k + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞)

/-- **The profile**: `sp(⟨S_k⟩^k) = k^{−7/2}/Y`, `sp(a_k) = 1`, where `Y = Σ_{k ≥ 1} k^{−7/2}`. -/
def profile : ∀ v, skel.Production v → ℝ≥0∞
  | none, (k : ℕ) => ((u k * ((k + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) / norm7
  | some _, _ => 1

theorem summable_u : Summable u := by
  have h := (NNReal.summable_nat_add_iff 1).mpr
    (NNReal.summable_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  convert h using 2 with k'
  simp [u]

theorem zeta_ne_top : zeta ≠ ⊤ := by
  rw [zeta, ← ENNReal.coe_tsum summable_u]
  exact ENNReal.coe_ne_top

theorem u_pos (k : ℕ) : 0 < u k := by
  rw [u]
  positivity

theorem zeta_pos : 0 < zeta :=
  (ENNReal.coe_pos.mpr (u_pos 0)).trans_le (ENNReal.le_tsum (f := fun k => (u k : ℝ≥0∞)) 0)

theorem norm7_ne_top : norm7 ≠ ⊤ :=
  ne_top_of_le_ne_top zeta_ne_top (ENNReal.tsum_le_tsum fun _ => ENNReal.coe_le_coe.mpr
    (mul_le_of_le_one_right zero_le (inv_le_one_of_one_le₀ (one_le_pow₀ le_add_self))))

theorem norm7_pos : 0 < norm7 :=
  (ENNReal.coe_pos.mpr (mul_pos (u_pos 0) (by positivity))).trans_le
    (ENNReal.le_tsum (f := fun k => ((u k * ((k + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞)) 0)

/-- `b_k = k^{−2}` for `k ≥ 1`, held at the index `k − 1`. -/
def b (k : ℕ) : ℝ≥0 := ((k + 1 : ℝ≥0) ^ 2)⁻¹

theorem b_pos (k : ℕ) : 0 < b k := by
  rw [b]
  positivity

/-- **The profile is a share profile.** Here the grammar and the profile are those of the unfloored
pricing witness. -/
theorem isShareProfile_profile : skel.IsShareProfile profile := by
  refine ⟨fun v p => ?_, fun v => ?_⟩
  · cases v with
    | none =>
      exact ⟨ENNReal.div_pos (ENNReal.coe_ne_zero.mpr (mul_pos (u_pos p) (b_pos p)).ne')
        norm7_ne_top, ENNReal.div_ne_top ENNReal.coe_ne_top norm7_pos.ne'⟩
    | some k => exact ⟨one_pos, ENNReal.one_ne_top⟩
  · cases v with
    | none =>
      change ∑' k : ℕ, ((u k * ((k + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) / norm7 = 1
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, ← norm7, ENNReal.mul_inv_cancel norm7_pos.ne' norm7_ne_top]
    | some k =>
      change ∑' _ : Unit, (1 : ℝ≥0∞) = 1
      simp

/-- **The charge is positive on every production.** Here the grammar and the charge are those of the
unfloored pricing witness. -/
theorem isPositiveCharge_charge : skel.IsPositiveCharge charge := by
  intro v p
  cases v with
  | none => exact inv_pos.mpr (by positivity)
  | some k => exact inv_pos.mpr (by positivity)

/-- **The charge has no floor**: `γ(a_k) = k^{−3} → 0`. Here the grammar and the charge are those of
the unfloored pricing witness. -/
theorem not_hasChargeFloor_charge : ¬ skel.HasChargeFloor charge := by
  rintro ⟨c, hc, hle⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (c⁻¹ : ℝ≥0)
  have h : c ≤ ((k + 1 : ℝ≥0) ^ 3)⁻¹ := hle (some k) ()
  have h1 : (1 : ℝ≥0) ≤ (k + 1 : ℝ≥0) := le_add_self
  have h2 : (k + 1 : ℝ≥0) ≤ (k + 1 : ℝ≥0) ^ 3 := le_self_pow₀ h1 (by norm_num)
  have h3 : c * (k + 1 : ℝ≥0) ≤ 1 := by
    calc c * (k + 1 : ℝ≥0) ≤ ((k + 1 : ℝ≥0) ^ 3)⁻¹ * (k + 1 : ℝ≥0) ^ 3 := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h4 : c⁻¹ < (k + 1 : ℝ≥0) := hk.trans_le le_self_add
  rw [inv_lt_iff_one_lt_mul₀' hc] at h4
  exact absurd h4 (not_lt.mpr h3)

/-! ### The least fixed point -/

/-- The production charge of `a_k` at any vector is its charge `k^{−3}`. Here the grammar and the
charge are those of the unfloored pricing witness. -/
theorem prodCharge_some (x : Option ℕ → ℝ≥0∞) (k : ℕ) (p : skel.Production (some k)) :
    skel.prodCharge charge x p = ((((k : ℝ≥0) + 1) ^ 3)⁻¹ : ℝ≥0) := by
  simp [prodCharge, mult, charge]

/-- The production charge of `⟨S_k⟩^k` at a vector `x` is `k^{−2} + k·x(S_k)`. Here the grammar and
the charge are those of the unfloored pricing witness. -/
theorem prodCharge_none (x : Option ℕ → ℝ≥0∞) (k : ℕ) :
    skel.prodCharge charge x (R := none) k = (b k : ℝ≥0∞) + ((k : ℝ≥0∞) + 1) * x (some k) := by
  change ((b k : ℝ≥0) : ℝ≥0∞) + ∑ S ∈ (Finsupp.single (some k) (k + 1)).support,
    ((Finsupp.single (some k) (k + 1) S : ℕ) : ℝ≥0∞) * x S = _
  rw [Finsupp.support_single _ k.succ_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same]
  push_cast
  rfl

/-- **The least fixed point at `S_k` is `Γ̄(S_k) = k^{−3}`.** Here the grammar, the charge and the
profile are those of the unfloored pricing witness. -/
theorem chargedLfp_some (k : ℕ) :
    skel.chargedLfp charge profile (some k) = ((((k : ℝ≥0) + 1) ^ 3)⁻¹ : ℝ≥0) := by
  rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_apply]
  change (∑' p : Unit, (1 : ℝ≥0∞) / skel.prodCharge charge _ (R := some k) p)⁻¹ = _
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, one_div, inv_inv]
  exact prodCharge_some _ k _

/-- **The production charge of `⟨S_k⟩^k` at the least fixed point is `Γ̄(⟨S_k⟩^k) = 2k^{−2}`.** Here
the grammar, the charge and the profile are those of the unfloored pricing witness. -/
theorem prodCharge_chargedLfp (k : ℕ) :
    skel.prodCharge charge (skel.chargedLfp charge profile) (R := none) k =
      ((2 * b k : ℝ≥0) : ℝ≥0∞) := by
  have key : ((k : ℝ≥0) + 1) * (((k : ℝ≥0) + 1) ^ 3)⁻¹ = b k := by
    rw [b]
    field_simp
  rw [prodCharge_none, chargedLfp_some,
    show ((k : ℝ≥0∞) + 1) = (((k : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
    ← ENNReal.coe_mul, key, ← ENNReal.coe_add, two_mul]

/-- **The least fixed point at `R` is `Γ̄(R) = 2Y/ζ(3/2)`**, with `Y = Σ_{k ≥ 1} k^{−7/2}`. Here the
grammar, the charge and the profile are those of the unfloored pricing witness. -/
theorem chargedLfp_none :
    skel.chargedLfp charge profile none = 2 * norm7 / zeta := by
  have hterm : ∀ k : ℕ, profile none k /
      skel.prodCharge charge (skel.chargedLfp charge profile) (R := none) k =
      (u k : ℝ≥0∞) * (2 * norm7)⁻¹ := fun k => by
    rw [prodCharge_chargedLfp]
    change ((u k * b k : ℝ≥0) : ℝ≥0∞) / norm7 / ((2 * b k : ℝ≥0) : ℝ≥0∞) = _
    have hb0 : (b k : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (b_pos k).ne'
    have hbt : (b k : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    calc (u k : ℝ≥0∞) * b k * norm7⁻¹ * (2⁻¹ * (b k : ℝ≥0∞)⁻¹)
        = u k * (2⁻¹ * norm7⁻¹) * ((b k : ℝ≥0∞) * (b k : ℝ≥0∞)⁻¹) := by ring
      _ = u k * (2⁻¹ * norm7⁻¹) := by rw [ENNReal.mul_inv_cancel hb0 hbt, mul_one]
  rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_apply]
  change (∑' k : ℕ, profile none k /
    skel.prodCharge charge (skel.chargedLfp charge profile) (R := none) k)⁻¹ = _
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← zeta, ENNReal.mul_inv (Or.inl zeta_pos.ne') (Or.inl zeta_ne_top),
    inv_inv, div_eq_mul_inv, mul_comm]

theorem two_mul_norm7_div_zeta_pos : 0 < 2 * norm7 / zeta :=
  ENNReal.div_pos (mul_ne_zero two_ne_zero norm7_pos.ne') zeta_ne_top

theorem two_mul_norm7_div_zeta_ne_top : 2 * norm7 / zeta ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top norm7_ne_top) zeta_pos.ne'

/-- **The least fixed point is a solved charge**: `0 < Γ̄ < ∞` at every rule. Here the grammar, the
charge and the profile are those of the unfloored pricing witness. -/
theorem isSolvedCharge_chargedLfp :
    skel.IsSolvedCharge charge profile (skel.chargedLfp charge profile) where
  pos v := by
    cases v with
    | none => rw [chargedLfp_none]; exact two_mul_norm7_div_zeta_pos
    | some k => rw [chargedLfp_some]; exact ENNReal.coe_pos.mpr (by positivity)
  ne_top v := by
    cases v with
    | none => rw [chargedLfp_none]; exact two_mul_norm7_div_zeta_ne_top
    | some k => rw [chargedLfp_some]; exact ENNReal.coe_ne_top
  fixed := chargedPhiAtShares_chargedLfp _ _

/-! ### The output -/

/-- The pricing output at the least fixed point. Here the grammar, the charge and the profile are
those of the unfloored pricing witness. -/
abbrev output : ∀ v, skel.Production v → ℝ≥0∞ :=
  skel.pricingOutput charge profile (skel.chargedLfp charge profile)

/-- **`P(⟨S_k⟩^k) = k^{−3/2}/ζ(3/2)`.** Here `P` is the pricing output at the least fixed point, and
the grammar, the charge and the profile are those of the unfloored pricing witness. -/
theorem output_none (k : ℕ) : output none k = (u k : ℝ≥0∞) / zeta := by
  rw [output, pricingOutput_apply, prodCharge_chargedLfp, chargedLfp_none]
  change ((u k * b k : ℝ≥0) : ℝ≥0∞) / norm7 * (2 * norm7 / zeta) / ((2 * b k : ℝ≥0) : ℝ≥0∞) = _
  have hb0 : (b k : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (b_pos k).ne'
  have hbt : (b k : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  calc (u k : ℝ≥0∞) * b k * norm7⁻¹ * (2 * norm7 * zeta⁻¹) * (2⁻¹ * (b k : ℝ≥0∞)⁻¹)
      = u k * zeta⁻¹ * ((b k : ℝ≥0∞) * (b k : ℝ≥0∞)⁻¹) * (norm7 * norm7⁻¹) * (2 * 2⁻¹) := by
        ring
    _ = u k * zeta⁻¹ := by
      rw [ENNReal.mul_inv_cancel hb0 hbt, ENNReal.mul_inv_cancel norm7_pos.ne' norm7_ne_top,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one, mul_one, mul_one]

/-- `k·k^{−3/2} = k^{−1/2}`. -/
theorem mul_u (k : ℕ) : ((k : ℝ≥0) + 1) * u k = (((k : ℝ≥0) + 1) ^ (1 / 2 : ℝ))⁻¹ := by
  have h0 : ((k : ℝ≥0) + 1) ≠ 0 := by positivity
  rw [u, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, NNReal.rpow_add h0, NNReal.rpow_one,
    mul_inv, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

/-- `Σ_k k·k^{−3/2} = ∞`. -/
theorem tsum_mul_u_eq_top : ∑' k : ℕ, ((((k : ℝ≥0) + 1) * u k : ℝ≥0) : ℝ≥0∞) = ⊤ := by
  have hns : ¬ Summable fun k : ℕ => ((k : ℝ≥0) + 1) * u k := by
    intro h
    have h2 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ≥0) ^ (1 / 2 : ℝ))⁻¹ :=
      h.congr fun k => by rw [mul_u]; push_cast; rfl
    have h3 := NNReal.summable_rpow_inv.mp ((NNReal.summable_nat_add_iff 1).mp h2)
    norm_num at h3
  by_contra hne
  exact hns (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)

/-- **Infinitely many expected children**: the row at `R` of the mean matrix of the pricing output
at the least fixed point sums to `∞`. Here the grammar, the charge and the profile are those of the
unfloored pricing witness. -/
theorem tsum_meanMatrix_none_eq_top : ∑' S, skel.meanMatrix output none S = ⊤ := by
  have hrow : ∀ k : ℕ, ∑' S, (skel.mult none k S : ℝ≥0∞) = (k : ℝ≥0∞) + 1 := fun k => by
    change ∑' S, ((Finsupp.single (some k) (k + 1) S : ℕ) : ℝ≥0∞) = _
    rw [tsum_eq_single (some k) fun S hS => by simp [hS.symm],
      Finsupp.single_eq_same]
    push_cast
    rfl
  simp only [meanMatrix_apply]
  rw [ENNReal.tsum_comm]
  change ∑' k : ℕ, ∑' S, output none k * (skel.mult none k S : ℝ≥0∞) = ⊤
  simp_rw [ENNReal.tsum_mul_left, hrow, output_none]
  have h : ∀ k : ℕ, (u k : ℝ≥0∞) / zeta * ((k : ℝ≥0∞) + 1) =
      zeta⁻¹ * (((k : ℝ≥0) + 1) * u k : ℝ≥0) := fun k => by
    push_cast
    rw [div_eq_mul_inv]
    ring
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, tsum_mul_u_eq_top]
  exact ENNReal.mul_top (ENNReal.inv_ne_zero.mpr zeta_ne_top)

/-- **Infinite expected size from `R`** under the pricing output at the least fixed point. Here the
grammar, the charge and the profile are those of the unfloored pricing witness. -/
theorem expectedSize_none_eq_top : skel.expectedSize output none = ⊤ := by
  have h := congrFun (NonnegKernel.potential_eq (skel.meanMatrix output) 1) none
  have hge : (skel.meanMatrix output • (1 : Option ℕ → ℝ≥0∞)) none ≤
      skel.expectedSize output none := by
    rw [expectedSize, h, Pi.add_apply]
    refine le_add_left (NonnegKernel.smul_mono_right _ (fun v => ?_) none)
    rw [NonnegKernel.potential_eq]
    exact le_self_add
  rw [NonnegKernel.smul_apply] at hge
  simp only [Pi.one_apply, mul_one, tsum_meanMatrix_none_eq_top, top_le_iff] at hge
  exact hge

/-- At every `S_k` and every vector the tree system of the pricing output at the least fixed point
is `1`. Here the grammar, the charge and the profile are those of the unfloored pricing witness. -/
theorem generatingMap_some (s : Option ℕ → ℝ≥0∞) (k : ℕ) :
    skel.generatingMap output s (some k) = 1 := by
  have hx := isSolvedCharge_chargedLfp
  rw [generatingMap_apply]
  have h1 := tsum_pricingOutput (hx.pos (some k)) (hx.ne_top (some k)) (congrFun hx.fixed (some k))
  rw [← h1]
  refine tsum_congr fun p => ?_
  change _ * (0 : Option ℕ →₀ ℕ).prod _ = _
  rw [Finsupp.prod_zero_index, mul_one]

/-- **Every derivation finishes by height two**: the derivations of height at most two from each
rule carry the whole mass under the pricing output at the least fixed point. Here the grammar, the
charge and the profile are those of the unfloored pricing witness. -/
theorem iterate_two_generatingMap_zero : (skel.generatingMap output)^[2] 0 = 1 := by
  have hx := isSolvedCharge_chargedLfp
  funext v
  cases v with
  | some k => exact generatingMap_some _ k
  | none =>
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [generatingMap_apply]
    have h1 := tsum_pricingOutput (hx.pos none) (hx.ne_top none) (congrFun hx.fixed none)
    rw [Pi.one_apply, ← h1]
    refine tsum_congr fun k => ?_
    change _ * (Finsupp.single (some (k : ℕ)) (k + 1)).prod _ = _
    rw [Finsupp.prod_single_index (by simp), generatingMap_some, one_pow, mul_one]

/-- **The pricing output at the least fixed point finishes**, every derivation by height two
(`iterate_two_generatingMap_zero`). Here the grammar, the charge and the profile are those of the
unfloored pricing witness. -/
theorem isFinishing_output : skel.IsFinishing output := by
  have hx := isSolvedCharge_chargedLfp
  refine le_antisymm (extinctionVector_le_one hx.pricedLaw) ?_
  rw [← iterate_two_generatingMap_zero]
  exact iterate_generatingMap_zero_le _ 2

/-- **The derivations from `R` of height at most two have total mass one** under the pricing output
at the least fixed point. Here the grammar, the charge and the profile are those of the unfloored
pricing witness. -/
theorem tsum_ite_height_le_two_derivMass :
    ∑' τ : skel.Derivation none, (if τ.height ≤ 2 then skel.derivMass output τ else 0) = 1 := by
  rw [tsum_ite_height_le_derivMass, iterate_two_generatingMap_zero, Pi.one_apply]

/-- **Pricing without a floor can output infinitely many expected children**: the profile is a share
profile, the charge is positive with no floor, the least fixed point is finite and positive at every
rule, and its output has a row of the mean matrix summing to `∞` and infinite expected size from
`R`, yet finishes, every derivation by height two. Here the grammar, the charge and the profile are
those of the unfloored pricing witness. -/
theorem unfloored_output_finishes :
    skel.IsShareProfile profile ∧ skel.IsPositiveCharge charge ∧ ¬ skel.HasChargeFloor charge ∧
      skel.IsSolvedCharge charge profile (skel.chargedLfp charge profile) ∧
      ∑' S, skel.meanMatrix output none S = ⊤ ∧ skel.expectedSize output none = ⊤ ∧
      skel.IsFinishing output ∧
      ∑' τ : skel.Derivation none, (if τ.height ≤ 2 then skel.derivMass output τ else 0) = 1 :=
  ⟨isShareProfile_profile, isPositiveCharge_charge, not_hasChargeFloor_charge,
    isSolvedCharge_chargedLfp, tsum_meanMatrix_none_eq_top, expectedSize_none_eq_top,
    isFinishing_output, tsum_ite_height_le_two_derivMass⟩

end UnflooredPricingWitness

end CountableSkeleton

end PricedGrammars
