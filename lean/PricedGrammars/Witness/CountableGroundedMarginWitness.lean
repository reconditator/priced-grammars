/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableKerstingChainWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

/-!
# A grounded profile with no charge floor and spectral radius one

On the chain `R_n → a | ⟨R_{n+1}⟩⟨R_{n+1}⟩` with equal shares, charge the stop of `R_n` by `4^{−n}`
and the pass by half of it. The solved charge at `R_n` is `4^{−n}`, both productions have
probability `1/2`, and a node has one reference in the mean. So the mean matrix has spectral radius
one on bounded vectors, although every rule has a terminal production of share `1/2`.

## Main results

* `CountableSkeleton.GroundedMarginWitness.linftySpectralRadius_eq_one` — the facts together.
* `CountableSkeleton.GroundedMarginWitness.chargedLfp_eq`,
  `CountableSkeleton.GroundedMarginWitness.chargedLfp_eq_inv_pow` — the solved charge.

## Modeling decisions

* The chain is `CountableSkeleton.KerstingChainWitness.binaryChain`.
* The production `true` passes and the production `false` stops.

## Scope

* One chain. The profile is exact (`CountableSkeleton.isExactProfile_of_terminal_share`).

## Tags

witness, chain, spectral radius, charge floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology Finset

namespace PricedGrammars

namespace CountableSkeleton

namespace GroundedMarginWitness

open KerstingChainWitness (binaryChain)

/-- **The charge**: `4^{−n}` on the stop of `R_n`, half of it on the pass. -/
def fadingCharge : ∀ n, binaryChain.Production n → ℝ≥0 := fun n b =>
  4⁻¹ ^ n * if b then 2⁻¹ else 1

/-- **The shares** `1/2`, `1/2`. -/
def equalShares : ∀ n, binaryChain.Production n → ℝ≥0∞ := fun _ _ => 2⁻¹

/-- The vector `a·4^{−n}`. -/
def scaled (a : ℝ) : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (a * 4⁻¹ ^ n)

/-- **One pricing step on the vector `a·4^{−n}`** gives the same vector at `2(1 + a)/(3 + a)`. Here
`a ≥ 0`, and the chain `R_n → a | ⟨R_{n+1}⟩⟨R_{n+1}⟩` is at equal shares, with the charge `4^{−n}`
on the stop of `R_n` and half of it on the pass. -/
theorem step_scaled {a : ℝ} (ha : 0 ≤ a) :
    binaryChain.chargedPhiAtShares fadingCharge equalShares (scaled a) =
      scaled (2 * (1 + a) / (3 + a)) := by
  funext n
  have ht : (0 : ℝ) < 4⁻¹ ^ n := by positivity
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hf : ((fadingCharge n false : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (4⁻¹ ^ n) := by
    rw [ENNReal.ofReal, ENNReal.coe_inj]
    ext; simp [fadingCharge]
  have hg : ((fadingCharge n true : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (4⁻¹ ^ n * 2⁻¹) := by
    rw [ENNReal.ofReal, ENNReal.coe_inj]
    ext; rw [Real.coe_toNNReal _ (by positivity)]; simp [fadingCharge]
  rw [chain_chargedPhiAtShares_apply, chainPricingStep, tsum_bool, hf, hg]
  simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, Nat.cast_zero, zero_mul,
    add_zero, equalShares, Nat.cast_ofNat, scaled]
  rw [h2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_div_of_pos ht,
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  rw [pow_succ]
  field_simp
  ring

/-- **The solved charge at `R_n` is `4^{−n}`.** Here the chain `R_n → a | ⟨R_{n+1}⟩⟨R_{n+1}⟩` is at
equal shares, with the charge `4^{−n}` on the stop of `R_n` and half of it on the pass. -/
theorem chargedLfp_eq : binaryChain.chargedLfp fadingCharge equalShares = scaled 1 := by
  have hfix : binaryChain.chargedPhiAtShares fadingCharge equalShares (scaled 1) =
      scaled 1 := by
    rw [step_scaled zero_le_one]; norm_num
  refine le_antisymm (OrderHom.lfp_le _ hfix.le) ?_
  have hlow : ∀ k : ℕ, scaled (1 - 3⁻¹ ^ k) ≤
      binaryChain.chargedLfp fadingCharge equalShares := fun k => by
    induction k with
    | zero => intro n; simp [scaled]
    | succ k ih =>
      have h3 : (0 : ℝ) < 3⁻¹ ^ k := by positivity
      have h31 : (3⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc scaled (1 - 3⁻¹ ^ (k + 1))
          ≤ scaled (2 * (1 + (1 - 3⁻¹ ^ k)) / (3 + (1 - 3⁻¹ ^ k))) := fun n => by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
            rw [le_div_iff₀ (by linarith), pow_succ]
            nlinarith
        _ = binaryChain.chargedPhiAtShares fadingCharge equalShares (scaled (1 - 3⁻¹ ^ k)) :=
            (step_scaled (by linarith)).symm
        _ ≤ _ := ((binaryChain.chargedPhiAtShares _ _).monotone ih).trans_eq
            (chargedPhiAtShares_chargedLfp _ _)
  intro n
  have hlim : Tendsto (fun k : ℕ => scaled (1 - 3⁻¹ ^ k) n) atTop (𝓝 (scaled 1 n)) := by
    refine ENNReal.tendsto_ofReal ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).const_sub 1 |>.mul_const ((4⁻¹ : ℝ) ^ n)
    simpa using this
  exact le_of_tendsto' hlim fun k => hlow k n

/-- **The solved charge at `R_n`, as a number of `[0, ∞]`**: `1/4^n`. Here the chain
`R_n → a | ⟨R_{n+1}⟩⟨R_{n+1}⟩` is at equal shares, with the charge `4^{−n}` on the stop of `R_n` and
half of it on the pass. -/
theorem chargedLfp_eq_inv_pow (n : ℕ) :
    binaryChain.chargedLfp fadingCharge equalShares n = (4 ^ n)⁻¹ := by
  rw [chargedLfp_eq, scaled, one_mul, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos four_pos, ENNReal.ofReal_ofNat, ENNReal.inv_pow]

/-- **Without a charge floor the margin of a grounded profile can vanish**: the charge is positive
and at most one, every rule has a terminal production of share `1/2`, and the mean matrix of the
priced law has spectral radius one on bounded vectors. Here the chain `R_n → a | ⟨R_{n+1}⟩⟨R_{n+1}⟩`
is at equal shares, with the charge `4^{−n}` on the stop of `R_n` and half of it on the pass. -/
theorem linftySpectralRadius_eq_one :
    binaryChain.IsPositiveCharge fadingCharge ∧ (∀ n b, fadingCharge n b ≤ 1) ∧
      binaryChain.IsShareProfile equalShares ∧
      (∀ n, binaryChain.IsTerminal (R := n) false ∧ equalShares n false = 2⁻¹) ∧
      (binaryChain.meanMatrix (binaryChain.pricingOutput fadingCharge equalShares
        (binaryChain.chargedLfp fadingCharge equalShares))).linftySpectralRadius = 1 := by
  refine ⟨fun n b => ?_, fun n b => ?_, ⟨fun n b => ⟨by simp [equalShares], by simp [equalShares]⟩,
    fun n => ?_⟩, fun n => ⟨by simp [IsTerminal], rfl⟩, ?_⟩
  · exact mul_pos (by positivity) (by cases b <;> simp)
  · refine mul_le_one₀ (pow_le_one₀ zero_le (inv_le_one_of_one_le₀ (by norm_num))) zero_le ?_
    cases b
    · simp
    · exact inv_le_one_of_one_le₀ (by norm_num)
  · rw [shareScale_apply, tsum_bool]; exact ENNReal.inv_two_add_inv_two
  · refine chain_linftySpectralRadius_of_chainMean_eq _ fun n => ?_
    rw [chainMean, tsum_bool, chargedLfp_eq, chain_pricingOutput_apply,
      chain_pricingOutput_apply]
    have ht : (0 : ℝ) < 4⁻¹ ^ n := by positivity
    have hg : ((fadingCharge n true : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (4⁻¹ ^ n * 2⁻¹) := by
      rw [ENNReal.ofReal, ENNReal.coe_inj]
      ext; rw [Real.coe_toNNReal _ (by positivity)]; simp [fadingCharge]
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [hg]
    simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, Nat.cast_zero, zero_add,
      equalShares, Nat.cast_ofNat, scaled]
    rw [h2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_one]
    congr 1
    rw [pow_succ]
    field_simp
    ring

end GroundedMarginWitness

end CountableSkeleton

end PricedGrammars
