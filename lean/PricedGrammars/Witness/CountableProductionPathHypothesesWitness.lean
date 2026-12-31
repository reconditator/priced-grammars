/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ProductionPathTwoSolvedCharges
public import PricedGrammars.Witness.CountableUniqueSurvivingOutputWitness
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Witness.CountableBracketTestFailsWitness

/-!
# Witnesses: both series hypotheses of the path theorem are needed

`PricedGrammars.CountableSkeleton.chargedLfp_lt_gfp_of_isProductionPath` asks, along a production
path, for a finite series of pass resistances `ρ_n` and a finite series of side conductances
`g_n`, and concludes that the least fixed point lies strictly below the greatest at the path's
first rule. Two pass/stop chains `R_n → a ∣ ⟨R_{n+1}⟩` at the equal shares `1/2`, read along the
pass path `R_0 → R_1 → ⋯`, each keep every hypothesis but one and have exactly one solved charge,
so the least and the greatest fixed point agree.

* **The side conductances cannot go.** With the stop production of `R_n` charged `2^{-n}` and the
  pass production `4^{-n}` (`UniqueSurvivingOutputWitness.stopPassCharge`):
  `ρ_n = 2·2^{-n}`, so `Σ ρ_n = 4`, while `g_n = 1/2`, so `Σ g_n = ∞`.
* **The pass resistances cannot go.** At the unit charge: `g_n = 2^{-(n+1)}`, so `Σ g_n = 1`,
  while `ρ_n = 2^{n+1}`, so `Σ ρ_n = ∞`.

## Main definitions

* `CountableSkeleton.ProductionPathHypothesesWitness.passPath` — the pass production at every
  level, the production path `R_0 → R_1 → ⋯`.

## Main results

* `CountableSkeleton.ProductionPathHypothesesWitness.witness_sideConductance_needed` — the chain
  at the charge `(2^{-n}, 4^{-n})`: every hypothesis of the path theorem holds but the finite
  series of side conductances (the pass resistances are summable at every vector `b`); the least
  and the greatest fixed point are equal.
* `CountableSkeleton.ProductionPathHypothesesWitness.witness_passResistance_needed` — the chain at
  the unit charge: every hypothesis holds but the finite series of pass resistances (it is
  infinite at every vector `b`); the least and the greatest fixed point are equal.
* `CountableSkeleton.ProductionPathHypothesesWitness.productionPathResistance_passPath`,
  `CountableSkeleton.ProductionPathHypothesesWitness.productionPathSideConductance_passPath` — the
  two quantities along the pass path at any charge, read from their definitions.

## Modeling decisions

* **The skeleton and the shares** are `CountableSkeleton.SolvedChargeContinuumWitness.passChain 1`
  and `CountableSkeleton.SolvedChargeContinuumWitness.halfShares`; the first charge is
  `CountableSkeleton.UniqueSurvivingOutputWitness.stopPassCharge`, the unit charge is
  `CountableSkeleton.SolvedChargeContinuumWitness.passCharge 1`.
* **The path** is the rules `R_n = n` with the pass production at each; the pass production has no
  reference besides `R_{n+1}`, so the pass resistance does not depend on the vector `b` the other
  references are read at, and its series is stated at every `b`.
* **The failing conclusion** is stated as the equality of the least fixed point and the greatest
  fixed point (as vectors), stronger than the failure of the strict inequality at `R_0`.

## Scope

* These are witnesses only: hand-built chains with infinitely many rules; nothing here is a result
  about every admissible grammar.
* Each witness (`witness_sideConductance_needed`, `witness_passResistance_needed`) drops one series
  hypothesis on the one production path of its chain from `R_0`; the path theorem's other
  hypotheses are not restated here.
* That neither series is necessary for two solved charges is not stated here.

## Tags

witness, countable skeleton, chain grammar, production path, pass resistance, side conductance,
uniqueness of the solved charge
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ProductionPathHypothesesWitness

open SolvedChargeContinuumWitness UniqueSurvivingOutputWitness

/-- **The pass path** of the pass/stop chain: the pass production `⟨R_{n+1}⟩` at every level `n`,
read along the rules `R_0 → R_1 → ⋯`. -/
def passPath : ∀ n : ℕ, (passChain 1).Production n := fun _ => true

/-- The pass path of the pass/stop chain is a production path: the pass production of `R_n` refers
to `R_{n+1}`. -/
theorem isProductionPath_passPath : (passChain 1).IsProductionPath (fun n => n) passPath :=
  fun n => by simp [passPath]

/-- Along the pass path of the pass/stop chain the share product at level `n`, at the equal shares
`1/2`, is `2^{-n}`. -/
theorem productionPathShareProduct_passPath (n : ℕ) :
    (passChain 1).productionPathShareProduct halfShares (fun n => n) passPath n = 2⁻¹ ^ n := by
  simp [productionPathShareProduct, passPath, halfShares]

/-- Along the pass path of the pass/stop chain the charge off the path is the pass production's own
charge, at every vector: the pass production has no other reference. -/
theorem productionPathOffCharge_passPath (γ : ℕ → Bool → ℝ≥0) (b : ℕ → ℝ≥0∞) (n : ℕ) :
    (passChain 1).productionPathOffCharge γ b (fun n => n) passPath n = γ n true := by
  rw [productionPathOffCharge]
  convert add_zero (γ n true : ℝ≥0∞)
  · rfl
  refine Finset.sum_eq_zero fun S hS => ?_
  have hS' := ((@Finset.mem_erase _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hS).1
  simp [hS']

/-- **The pass resistance at level `n` along the pass path** of the pass/stop chain, at the equal
shares `1/2`, any charge and every vector: `ρ_n = γ_n(pass)/2^{-(n+1)}`. -/
theorem productionPathResistance_passPath (γ : ℕ → Bool → ℝ≥0) (b : ℕ → ℝ≥0∞) (n : ℕ) :
    (passChain 1).productionPathResistance γ halfShares b (fun n => n) passPath n =
      γ n true / 2⁻¹ ^ (n + 1) := by
  rw [productionPathResistance, productionPathOffCharge_passPath,
    productionPathShareProduct_passPath, pow_succ']
  rfl

/-- **The side conductance at level `n` along the pass path** of the pass/stop chain, at the equal
shares `1/2` and any charge: `g_n = 2^{-n}·(1/2)/γ_n(a)`. -/
theorem productionPathSideConductance_passPath (γ : ℕ → Bool → ℝ≥0) (n : ℕ) :
    (passChain 1).productionPathSideConductance γ halfShares (fun n => n) passPath n =
      2⁻¹ ^ n * (2⁻¹ / γ n false) := by
  rw [productionPathSideConductance, productionPathShareProduct_passPath]
  congr 1
  rw [tsum_bool]
  simp [passPath, halfShares]

/-! ### The side conductances cannot go -/

/-- At the charge `(2^{-n}, 4^{-n})` and the equal shares `1/2` the pass resistance at level `n`
along the pass path of the pass/stop chain is `2·2^{-n}`, at every vector. -/
theorem productionPathResistance_stopPassCharge (b : ℕ → ℝ≥0∞) (n : ℕ) :
    (passChain 1).productionPathResistance stopPassCharge halfShares b (fun n => n) passPath n =
      2 * 2⁻¹ ^ n := by
  rw [productionPathResistance_passPath]
  have h4 : ((stopPassCharge n true : ℝ≥0) : ℝ≥0∞) = 2⁻¹ ^ n * 2⁻¹ ^ n := by
    rw [← mul_pow, ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    simp [stopPassCharge, ENNReal.coe_inv, ENNReal.inv_pow]
    norm_num
  rw [h4, pow_succ', ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), inv_inv, mul_assoc,
    ← mul_assoc _ (2⁻¹ ^ n), ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- At the charge `(2^{-n}, 4^{-n})` and the equal shares `1/2` the side conductance at every level
`n` along the pass path of the pass/stop chain is `1/2`. -/
theorem productionPathSideConductance_stopPassCharge (n : ℕ) :
    (passChain 1).productionPathSideConductance stopPassCharge halfShares (fun n => n) passPath n =
      2⁻¹ := by
  rw [productionPathSideConductance_passPath]
  have h : ((stopPassCharge n false : ℝ≥0) : ℝ≥0∞) = 2⁻¹ ^ n := by
    simp [stopPassCharge, ENNReal.coe_inv, ENNReal.inv_pow]
  rw [h, ENNReal.mul_div_cancel (by simp) (by simp)]

/-- **Witness: the side-conductance hypothesis of the path theorem is needed.** On the pass/stop
chain `R_n → a ∣ ⟨R_{n+1}⟩` at the equal shares `1/2`, the stop production charged `2^{-n}` and
the pass production `4^{-n}`, along the pass path: the charge is positive, the shares unnormalised,
the least and the greatest fixed point are solved charges, the pass path is a production path,
and the series of pass resistances is finite at every vector `b`; the series of side conductances
is infinite, and the least fixed point equals the greatest. -/
theorem witness_sideConductance_needed :
    (passChain 1).IsPositiveCharge stopPassCharge ∧
      (passChain 1).IsUnnormalizedShares halfShares ∧
      (passChain 1).IsSolvedCharge stopPassCharge halfShares
        ((passChain 1).chargedLfp stopPassCharge halfShares) ∧
      (passChain 1).IsSolvedCharge stopPassCharge halfShares
        (OrderHom.gfp ((passChain 1).chargedPhiAtShares stopPassCharge halfShares)) ∧
      (passChain 1).IsProductionPath (fun n => n) passPath ∧
      (∀ b : ℕ → ℝ≥0∞, ∑' n, (passChain 1).productionPathResistance stopPassCharge halfShares b
        (fun n => n) passPath n ≠ ⊤) ∧
      ∑' n, (passChain 1).productionPathSideConductance stopPassCharge halfShares (fun n => n)
        passPath n = ⊤ ∧
      (passChain 1).chargedLfp stopPassCharge halfShares =
        OrderHom.gfp ((passChain 1).chargedPhiAtShares stopPassCharge halfShares) := by
  have hgfp := isSolvedCharge_gfp (productive_passChain (bs := 1)) isShareProfile_halfShares.1
    UniqueSurvivingOutputWitness.hasPositiveRuleFloor
  refine ⟨stopPassCharge_pos, isShareProfile_halfShares.1, isSolvedCharge_chargedLfp_stopPassCharge,
    hgfp, isProductionPath_passPath, fun b => ?_, ?_, ((isSolvedCharge_iff_eq_chargedLfp _).mp
    hgfp).symm⟩
  · simp_rw [productionPathResistance_stopPassCharge]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
  · simp_rw [productionPathSideConductance_stopPassCharge]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp)

/-! ### The pass resistances cannot go -/

/-- At the unit charge and the equal shares `1/2` the pass resistance along the pass path of the
pass/stop chain is at least `1`, at every level and every vector. -/
theorem one_le_productionPathResistance_passCharge_one (b : ℕ → ℝ≥0∞) (n : ℕ) :
    1 ≤ (passChain 1).productionPathResistance (passCharge 1) halfShares b (fun n => n)
      passPath n := by
  rw [productionPathResistance_passPath]
  simp only [passCharge, if_true, inv_one, one_pow, ENNReal.coe_one, one_div]
  exact ENNReal.one_le_inv.mpr (pow_le_one₀ bot_le (ENNReal.inv_le_one.mpr one_le_two))

/-- At the unit charge and the equal shares `1/2` the side conductance at level `n` along the pass
path of the pass/stop chain is `2^{-(n+1)}`. -/
theorem productionPathSideConductance_passCharge_one (n : ℕ) :
    (passChain 1).productionPathSideConductance (passCharge 1) halfShares (fun n => n) passPath n =
      2⁻¹ ^ (n + 1) := by
  rw [productionPathSideConductance_passPath, pow_succ]
  simp [passCharge]

/-- **Witness: the pass-resistance hypothesis of the path theorem is needed.** On the pass/stop
chain `R_n → a ∣ ⟨R_{n+1}⟩` at the equal shares `1/2` and the unit charge, along the pass path:
the charge is positive, the shares unnormalised, the least and the greatest fixed point are solved
charges, the pass path is a production path, and the series of side conductances is finite; the
series of pass resistances is infinite at every vector `b`, and the least fixed point equals the
greatest. -/
theorem witness_passResistance_needed :
    (passChain 1).IsPositiveCharge (passCharge 1) ∧
      (passChain 1).IsUnnormalizedShares halfShares ∧
      (passChain 1).IsSolvedCharge (passCharge 1) halfShares
        ((passChain 1).chargedLfp (passCharge 1) halfShares) ∧
      (passChain 1).IsSolvedCharge (passCharge 1) halfShares
        (OrderHom.gfp ((passChain 1).chargedPhiAtShares (passCharge 1) halfShares)) ∧
      (passChain 1).IsProductionPath (fun n => n) passPath ∧
      (∀ b : ℕ → ℝ≥0∞, ∑' n, (passChain 1).productionPathResistance (passCharge 1) halfShares b
        (fun n => n) passPath n = ⊤) ∧
      ∑' n, (passChain 1).productionPathSideConductance (passCharge 1) halfShares (fun n => n)
        passPath n ≠ ⊤ ∧
      (passChain 1).chargedLfp (passCharge 1) halfShares =
        OrderHom.gfp ((passChain 1).chargedPhiAtShares (passCharge 1) halfShares) := by
  have hgfp := isSolvedCharge_greatest (bs := 1) one_ne_zero
  refine ⟨fun n b => passCharge_pos one_ne_zero n b, isShareProfile_halfShares.1,
    isSolvedCharge_least one_ne_zero, hgfp, isProductionPath_passPath, fun b => ?_, ?_,
    (eq_chargedLfp_of_hasChargeFloor BracketTestFailsWitness.hasChargeFloor_passCharge_one
      (fun n => (isShareProfile_halfShares.2 n).le) hgfp).symm⟩
  · exact top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.le.trans
      (ENNReal.tsum_le_tsum (one_le_productionPathResistance_passCharge_one b)))
  · simp_rw [productionPathSideConductance_passCharge_one, pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (by simp)

end ProductionPathHypothesesWitness

end CountableSkeleton

end PricedGrammars
