/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

/-!
# Finite fixed points on a skeleton with no productive rule

The chain `R_n → ⟨R_{n+1}⟩` (`n ≥ 0`), one production per rule, charged `2^{−n}` at `R_n`, at
the share profile `sp ≡ 1`. No rule is productive (no rule has a finite derivation), and the
charge has no floor. Yet for every `C ∈ [0, ∞)` the vector `x_n = 2^{1−n} + C` is a fixed point of
the charged operator, finite and positive at every rule: a solved charge. Its harmonic part is the
constant `C`.

## Main definitions

* `CountableSkeleton.NonProductiveFixedPointWitness.passOnly` — the chain skeleton, one production
  `⟨R_{n+1}⟩` per rule.
* `CountableSkeleton.NonProductiveFixedPointWitness.halvingCharge` — `γ(R_n → ⟨R_{n+1}⟩) = 2^{−n}`.
* `CountableSkeleton.NonProductiveFixedPointWitness.unitShares` — the share profile `sp ≡ 1`.
* `CountableSkeleton.NonProductiveFixedPointWitness.fixedPoint` — `n ↦ 2·2^{−n} + C`.

## Main results

* `CountableSkeleton.NonProductiveFixedPointWitness.not_isProductive` — no rule is productive.
* `CountableSkeleton.NonProductiveFixedPointWitness.not_hasChargeFloor` — the charge has no floor.
* `CountableSkeleton.NonProductiveFixedPointWitness.chargedPhiAtShares_fixedPoint` — every
  `2^{1−n} + C`, `C ∈ [0, ∞]`, is a fixed point.
* `CountableSkeleton.NonProductiveFixedPointWitness.isSolvedCharge_fixedPoint` — for finite `C` it
  is a solved charge; `fixedPoint_injective` — distinct `C` give distinct solved charges.
* `CountableSkeleton.NonProductiveFixedPointWitness.harmonicPart_fixedPoint` — for finite `C` its
  harmonic part is `C` at every rule.

## Modeling decisions

* **The chain builder.** The skeleton is `CountableSkeleton.chain` with one production (`Unit`) per
  level and one reference to the next level; every fact is read through the chain lemmas.

## Scope

This module is a witness: one hand-built skeleton with infinitely many rules; nothing here is a
result about every admissible grammar. It shows that without a charge floor a finite positive
fixed point exists on a skeleton with no productive rule. It does not identify the least fixed
point, nor every fixed point.

## Tags

witness, countable skeleton, chain grammar, productive, fixed point, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace NonProductiveFixedPointWitness

/-- **The pass-only chain** `R_n → ⟨R_{n+1}⟩`: one production per rule, one reference. -/
abbrev passOnly : CountableSkeleton ℕ := chain (fun _ => Unit) fun _ _ => 1

/-- **The halving charge** `γ(R_n → ⟨R_{n+1}⟩) = 2^{−n}`. -/
def halvingCharge : ℕ → Unit → ℝ≥0 := fun n _ => 2⁻¹ ^ n

/-- **The share profile** `sp ≡ 1` (one production per rule). -/
def unitShares : ℕ → Unit → ℝ≥0∞ := fun _ _ => 1

/-- **The fixed point** `x_n = 2·2^{−n} + C`. -/
def fixedPoint (C : ℝ≥0∞) : ℕ → ℝ≥0∞ := fun n => 2 * 2⁻¹ ^ n + C

/-- **No rule of the pass-only chain is productive**: no production is terminal. -/
theorem not_isProductive (n : ℕ) : ¬ passOnly.IsProductive n := by
  rw [chain_isProductive_iff]
  rintro ⟨j, -, p, hp⟩
  exact one_ne_zero hp

/-- The shares one are a share profile of the pass-only chain. -/
theorem isShareProfile_unitShares : passOnly.IsShareProfile unitShares :=
  ⟨fun _ _ => by simp [unitShares], fun _ => by
    change ∑' _ : Unit, (1 : ℝ≥0∞) = 1
    simp⟩

/-- The charge `2^{−n}` at `R_n` of the pass-only chain is positive. -/
theorem isPositiveCharge_halvingCharge : passOnly.IsPositiveCharge halvingCharge :=
  fun _ _ => by simp [halvingCharge]

/-- **The charge `2^{−n}` on the pass-only chain `R_n → ⟨R_{n+1}⟩` has no floor**: `2^{−n} → 0`. -/
theorem not_hasChargeFloor : ¬ passOnly.HasChargeFloor halvingCharge := by
  rintro ⟨c, hc, hle⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (2⁻¹ : ℝ≥0) < 1)
  exact absurd (hle n ()) (not_le.mpr hn)

/-- The pricing step: `R_n` priced at `2^{−n} + x(n+1)`, at every vector `x`. Here, on the pass-only
chain, the charges are `2^{−n}` and the shares one. -/
theorem chargedPhiAtShares_apply' (x : ℕ → ℝ≥0∞) (n : ℕ) :
    passOnly.chargedPhiAtShares halvingCharge unitShares x n = 2⁻¹ ^ n + x (n + 1) := by
  rw [chain_chargedPhiAtShares_apply, chainPricingStep]
  simp [unitShares, halvingCharge, ENNReal.inv_pow]

/-- **Every `2^{1−n} + C` is a fixed point** of the charged operator of the pass-only chain at the
charges `2^{−n}` and shares one, `C ∈ [0, ∞]`. -/
theorem chargedPhiAtShares_fixedPoint (C : ℝ≥0∞) :
    passOnly.chargedPhiAtShares halvingCharge unitShares (fixedPoint C) = fixedPoint C := by
  funext n
  rw [chargedPhiAtShares_apply', fixedPoint, fixedPoint, ← add_assoc, pow_succ]
  congr 1
  rw [mul_comm (2⁻¹ ^ n), ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_mul, two_mul]

/-- **For finite `C` the fixed point `2^{1−n} + C` is a solved charge**: finite and positive at
every rule, on a skeleton with no productive rule (`not_isProductive`). Here, on the pass-only
chain, the charges are `2^{−n}` and the shares one. -/
theorem isSolvedCharge_fixedPoint {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    passOnly.IsSolvedCharge halvingCharge unitShares (fixedPoint C) where
  pos n := by
    simp only [fixedPoint]
    exact (ENNReal.mul_pos two_ne_zero (ENNReal.pow_pos (by norm_num) n).ne').trans_le le_self_add
  ne_top n := by
    simp only [fixedPoint]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num)
      (ENNReal.pow_ne_top (by simp)), hC⟩
  fixed := chargedPhiAtShares_fixedPoint C

/-- Distinct `C` give distinct fixed points. -/
theorem fixedPoint_injective : Function.Injective fixedPoint := by
  intro C D h
  have h0 := congrFun h 0
  simp only [fixedPoint, pow_zero, mul_one] at h0
  exact (ENNReal.add_right_inj (by norm_num)).mp h0

/-- **The harmonic part at `2^{1−n} + C` is `C`** at every rule, for finite `C`. Here, on the
pass-only chain, the charges are `2^{−n}` and the shares one. -/
theorem harmonicPart_fixedPoint {C : ℝ≥0∞} (hC : C ≠ ⊤) (n : ℕ) :
    passOnly.harmonicPart halvingCharge unitShares (fixedPoint C) n = C := by
  have hP : ∀ i, chainMean (fun _ _ => 1)
      (passOnly.pricingOutput halvingCharge unitShares (fixedPoint C)) i = 1 := fun i => by
    have h := tsum_pricingOutput (G := passOnly) ((isSolvedCharge_fixedPoint hC).pos i)
      ((isSolvedCharge_fixedPoint hC).ne_top i) (congrFun (chargedPhiAtShares_fixedPoint C) i)
    rw [chainMean]
    simpa using h
  rw [chain_harmonicPart_apply]
  simp only [hP, prod_const_one, one_mul, fixedPoint]
  rw [← ENNReal.iInf_add]
  have h0 : ⨅ j, 2 * (2⁻¹ : ℝ≥0∞) ^ (n + j) = 0 := by
    refine le_antisymm (ge_of_tendsto (f := fun j => 2 * (2⁻¹ : ℝ≥0∞) ^ (n + j)) (x := atTop) ?_
      (Eventually.of_forall fun j => iInf_le _ j)) bot_le
    simp_rw [pow_add]
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by norm_num)))
      (Or.inr (ENNReal.pow_ne_top (by simp)))) (Or.inr (by norm_num))
  rw [h0, zero_add]

end NonProductiveFixedPointWitness

end CountableSkeleton

end PricedGrammars
