/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.ChargeTilt
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import PricedGrammars.Countable.ChargeTiltClassRates
import PricedGrammars.Countable.Finishing

/-!
# A witness: under a ceiling alone the charge classes depend on the charge

The linear chain `R_n → ⟨R_{n+1}⟩ | ε` (`n ≥ 0`) at the law climbing with probability
`(n + 1)/(n + 2)` and stopping with probability `1/(n + 2)`. From `R_n` the chain climbs past
`R_{n+j}` with probability `(n + 1)/(n + j + 1)`, which tends to `0`: the law finishes from every
rule, with infinite expected size (a harmonic tail). At the charge `1/(n + 1)` on both productions
of `R_n` — positive, with the ceiling `1` and no floor — the expected charge from `R_n` is
`Σ_j (n + 1)/(n + j + 1)²`, finite. So every rule is `FC` at that charge and `IC` at the unit
charge: with a ceiling and no floor the classes depend on the charge, and the floor in
`CountableSkeleton.isInfiniteChargeFinishing_iff_of_isBoundedCharge` cannot be dropped.

## Main definitions

* `CountableSkeleton.ChargeFloorClassWitness.decayChain` — the chain skeleton.
* `CountableSkeleton.ChargeFloorClassWitness.decayLaw` — the law.
* `CountableSkeleton.ChargeFloorClassWitness.decayCharge` — the charge `1/(n + 1)` at `R_n`.

## Main results

All in `PricedGrammars.CountableSkeleton.ChargeFloorClassWitness`.
* `productive_decayChain`, `isPositiveLaw_decayLaw` — a productive skeleton, a strictly positive
  law.
* `isPositiveCharge_decayCharge`, `isBoundedCharge_decayCharge`, `not_hasChargeFloor_decayCharge`
  — the charge is positive, bounded by `1`, and has no floor.
* `extinctionVector_decayLaw`, `expectedSize_decayLaw` — `q ≡ 1`; infinite expected size from
  every rule.
* `isFiniteChargeFinishing_decayCharge`, `isInfiniteChargeFinishing_unitCharge` — every rule is
  `FC` at the charge `1/(n + 1)` and `IC` at the unit charge.

## Modeling decisions

* The skeleton is `CountableSkeleton.chain` with two productions per level, `⟨R_{n+1}⟩` (`0`) and
  `ε` (`1`); the law is written row by row (a read law, nothing installed).

## Scope

A witness at one law. It shows that a ceiling alone does not make the classes independent of the
charge; that a floor alone does not either is a separate witness (an unbounded charge,
`CountableSkeleton.FamilyOfALawWitness.isInfiniteChargeFinishing_doublingCharge_halvingLaw`).

## Tags

witness, charge floor, charge ceiling, charge tilt, finishing, expected charge, chain
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ChargeFloorClassWitness

/-- The references to the next level: `⟨R_{n+1}⟩` has one, `ε` none. -/
def decayRefs (_ : ℕ) : Fin 2 → ℕ := ![1, 0]

/-- **The decaying chain**: `R_n → ⟨R_{n+1}⟩ | ε`. -/
abbrev decayChain : CountableSkeleton ℕ := chain (fun _ => Fin 2) decayRefs

/-- The climbing probability `(n + 1)/(n + 2)` and the stopping probability `1/(n + 2)`. -/
def decayRow (n : ℕ) : Fin 2 → ℝ≥0∞ :=
  ![((n + 1 : ℕ) : ℝ≥0∞) / ((n + 2 : ℕ) : ℝ≥0∞), 1 / ((n + 2 : ℕ) : ℝ≥0∞)]

theorem sum_decayRow (n : ℕ) : ∑ p, decayRow n p = 1 := by
  rw [Fin.sum_univ_two]
  simp only [decayRow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [ENNReal.div_add_div_same,
    show ((n + 1 : ℕ) : ℝ≥0∞) + 1 = ((n + 2 : ℕ) : ℝ≥0∞) by push_cast; ring]
  exact ENNReal.div_self (by simp) (by simp)

/-- **The law**: climb at `(n + 1)/(n + 2)`, stop at `1/(n + 2)`. -/
def decayLaw : decayChain.ProperLaw where
  productionLaw n := PMF.ofFintype (decayRow n) (sum_decayRow n)

theorem decayLaw_rows (n : ℕ) (p : Fin 2) : decayLaw.rows n p = decayRow n p := rfl

/-- **The charge** `1/(n + 1)` on both productions of `R_n`. -/
def decayCharge : ∀ n, decayChain.Production n → ℝ≥0 := fun n _ => ((n + 1 : ℕ) : ℝ≥0)⁻¹

/-- **The law** that climbs with probability `(n + 1)/(n + 2)` and stops with probability
`1/(n + 2)` **is strictly positive.** -/
theorem isPositiveLaw_decayLaw : IsPositiveLaw decayLaw := fun n p => by
  change 0 < decayRow n p
  fin_cases p <;> simp [decayRow, ENNReal.div_pos_iff]

/-- **The chain `R_n → ⟨R_{n+1}⟩ | ε` is productive.** -/
theorem productive_decayChain : decayChain.Productive := fun n =>
  (chain_isProductive_iff decayRefs).2 ⟨n, le_rfl, 1, rfl⟩

/-- **The charge `1/(n + 1)` is positive.** -/
theorem isPositiveCharge_decayCharge : decayChain.IsPositiveCharge decayCharge := fun n _ =>
  inv_pos.2 (by exact_mod_cast Nat.succ_pos n)

/-- **The charge `1/(n + 1)` is bounded.** -/
theorem isBoundedCharge_decayCharge : decayChain.IsBoundedCharge decayCharge :=
  ⟨1, fun n _ => inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)⟩

/-- **The charge has no floor.** -/
theorem not_hasChargeFloor_decayCharge : ¬ decayChain.HasChargeFloor decayCharge := by
  rintro ⟨c, hc, hfl⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < c from hc)
  have h := hfl n 0
  rw [decayCharge, ← NNReal.coe_le_coe] at h
  push_cast at h
  rw [one_div] at hn
  linarith

/-- The chain mean at `R_n` is `(n + 1)/(n + 2)`. -/
theorem chainMean_decayLaw (n : ℕ) :
    chainMean decayRefs decayLaw.rows n = ((n + 1 : ℕ) : ℝ≥0∞) / ((n + 1 + 1 : ℕ) : ℝ≥0∞) := by
  rw [chainMean, tsum_fintype, Fin.sum_univ_two, decayLaw_rows, decayLaw_rows]
  simp [decayRow, decayRefs, add_assoc, one_add_one_eq_two]

theorem div_mul_div_cancel_natCast (a b c : ℕ) (hb : b ≠ 0) :
    (a : ℝ≥0∞) / b * (b / c) = a / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc (b : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel (by exact_mod_cast hb) (by simp), one_mul]

/-- From `R_n` the chain climbs past `R_{n+j}` with probability `(n + 1)/(n + j + 1)`. -/
theorem prod_chainMean_decayLaw (n j : ℕ) :
    ∏ i ∈ range j, chainMean decayRefs decayLaw.rows (n + i) =
      ((n + 1 : ℕ) : ℝ≥0∞) / ((n + j + 1 : ℕ) : ℝ≥0∞) := by
  induction j with
  | zero => simp only [prod_range_zero, add_zero]; exact (ENNReal.div_self (by simp) (by simp)).symm
  | succ j ih =>
    rw [prod_range_succ, ih, chainMean_decayLaw, show n + (j + 1) + 1 = n + j + 1 + 1 by omega]
    exact div_mul_div_cancel_natCast _ _ _ (by omega)

theorem isLinear_decayRefs (n : ℕ) (p : Fin 2) : decayRefs n p ≤ 1 := by
  fin_cases p <;> simp [decayRefs]

/-- **The law finishes from every rule.** -/
theorem extinctionVector_decayLaw (n : ℕ) : decayChain.extinctionVector decayLaw.rows n = 1 := by
  rw [chain_extinctionVector_eq_of_linear decayLaw isLinear_decayRefs]
  simp_rw [prod_chainMean_decayLaw]
  have hlim : Tendsto (fun j : ℕ => ((n + 1 : ℕ) : ℝ≥0∞) / ((n + j + 1 : ℕ) : ℝ≥0∞)) atTop
      (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ => ((n + j + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      refine (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat (n + 1))).congr
        fun j => ?_
      simp only [Function.comp_apply]
      rw [show j + (n + 1) = n + j + 1 by omega]
    simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul hinv (Or.inr (by simp))
  have h0 : ⨅ j : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) / ((n + j + 1 : ℕ) : ℝ≥0∞) = 0 :=
    le_antisymm (ge_of_tendsto' hlim fun j => iInf_le _ j) bot_le
  rw [h0, tsub_zero]

/-- **Infinite expected size from every rule.** -/
theorem expectedSize_decayLaw (n : ℕ) : decayChain.expectedSize decayLaw.rows n = ⊤ := by
  rw [chain_expectedSize_apply]
  simp_rw [prod_chainMean_decayLaw]
  by_contra hfin
  have hle : ∀ j : ℕ, (((n + j + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)⁻¹ ≤
      ((n + 1 : ℕ) : ℝ≥0∞) / ((n + j + 1 : ℕ) : ℝ≥0∞) := fun j => by
    rw [ENNReal.coe_natCast, div_eq_mul_inv]
    exact le_mul_of_one_le_left bot_le (by exact_mod_cast Nat.succ_pos n)
  have hcoe : ∀ j : ℕ, (((n + j + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)⁻¹ = (((n + j + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) :=
    fun j => (ENNReal.coe_inv (by exact_mod_cast (show n + j + 1 ≠ 0 by omega))).symm
  have hs : (∑' j : ℕ, ((((n + j + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun j => (hcoe j).symm.trans_le (hle j))
  have hsum := ENNReal.tsum_coe_ne_top_iff_summable.1 hs
  have hreal : Summable fun j : ℕ => ((j + (n + 1) : ℕ) : ℝ)⁻¹ := by
    have := NNReal.summable_coe.2 hsum
    refine this.congr fun j => ?_
    push_cast
    ring
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (n + 1)).1 (by
    simpa only [Nat.cast_add] using hreal))

/-- The charge per node at the charge `1/(n + 1)`: `d(n) = 1/(n + 1)`. -/
theorem chargePerNode_decayCharge (n : ℕ) :
    decayChain.chargePerNode decayCharge decayLaw.rows n = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [chargePerNode, decayCharge]
  rw [ENNReal.tsum_mul_right, decayLaw.tsum_rows n, one_mul,
    ENNReal.coe_inv (by exact_mod_cast Nat.succ_ne_zero n), ENNReal.coe_natCast]

/-- **Every rule is `FC` at the charge `1/(n + 1)`**: the law finishes with finite expected
charge. -/
theorem isFiniteChargeFinishing_decayCharge (n : ℕ) :
    decayChain.IsFiniteChargeFinishing decayCharge decayLaw.rows n := by
  refine ⟨extinctionVector_decayLaw n, ?_⟩
  rw [tsum_derivMass_mul_accumulatedCharge_eq _ decayLaw (extinctionVector_decayLaw n),
    chain_expectedCharge_apply]
  simp_rw [prod_chainMean_decayLaw, chargePerNode_decayCharge]
  have hle : ∀ j : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) / ((n + j + 1 : ℕ) : ℝ≥0∞) *
      ((n + j + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * ((((j + 1 : ℕ) : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) := fun j => by
    rw [div_eq_mul_inv, mul_assoc, ENNReal.coe_inv (by positivity), ENNReal.coe_pow,
      ENNReal.coe_natCast, ENNReal.inv_pow, pow_two]
    gcongr <;> omega
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top (by simp) (ENNReal.tsum_coe_ne_top_iff_summable.2 ?_)
  refine NNReal.summable_coe.1 ?_
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  refine h.congr fun j => ?_
  push_cast
  rfl

/-- **Every rule is `IC` at the unit charge**: the law finishes with infinite expected size. -/
theorem isInfiniteChargeFinishing_unitCharge (n : ℕ) :
    decayChain.IsInfiniteChargeFinishing decayChain.unitCharge decayLaw.rows n :=
  (isInfiniteChargeFinishing_iff_expectedSize_eq_top decayLaw hasChargeFloor_unitCharge
    ⟨1, fun _ _ => le_rfl⟩ n).2 ⟨extinctionVector_decayLaw n, expectedSize_decayLaw n⟩

end ChargeFloorClassWitness

end CountableSkeleton

end PricedGrammars
