/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ProductionPathTwoSolvedCharges
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPoint

/-!
# Witness: a cheap infinite path is not necessary for two solved charges

The chain `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n+1}⟩` (`splitPassChain`), at the charge `γ(a) = 1`,
`γ(pass) = 4^{−n}` on both pass productions (`splitPassCharge`) and the shares `1/2` on `a`,
`1/4` on each pass production (`splitPassShares`), has the pricing equation of the pass/stop chain
`R_n → a | ⟨R_{n+1}⟩` at the charge `passCharge 4` and the equal shares `1/2`: the two pass
productions of share `1/4` act as one of share `1/2`. That chain has two solved charges, so this
one has too.

The hypotheses of `CountableSkeleton.exists_isSolvedCharge_lt_of_isProductionPath` on the grammar
hold: the skeleton is productive, the charge positive, the shares unnormalised, the positive rule
floor (RF) holds. Yet along every production path the series of pass resistances is infinite,
whatever vector the other references are read at. Splitting the pass production halves the share
each path is credited with, while the charge per level stays.

## Main definitions

* `splitPassChain`, `splitPassCharge`, `splitPassShares`: the witness grammar.

## Main results

* `ProductionPathNotNecessaryWitness.chargedPhiAtShares_splitPassChain`: its charged operator is
  that of the pass/stop chain at `passCharge 4` and the equal shares.
* `ProductionPathNotNecessaryWitness.exists_isSolvedCharge_lt`: two solved charges differ at
  `R_0`.
* `ProductionPathNotNecessaryWitness.tsum_productionPathResistance_eq_top`: on every production
  path, for every `b`, the series of pass resistances is infinite.

## Modeling decisions

* The skeleton is the library's `chain` on `Option Bool`: `none` is the terminal `a`, `some b` the
  two pass productions, each referencing `R_{n+1}` once.

## Scope

* A witness grammar only: it shows that the path condition of
  `CountableSkeleton.chargedLfp_lt_gfp_of_isProductionPath` is not necessary. It says nothing on
  the side-conductance hypothesis.

## Tags

witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Finset

namespace PricedGrammars

namespace CountableSkeleton

namespace ProductionPathNotNecessaryWitness

open SolvedChargeContinuumWitness

/-- **The chain with a split pass production**: `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n+1}⟩`, production
`none` the terminal `a`, productions `some b` the two pass productions. -/
abbrev splitPassChain : CountableSkeleton ℕ :=
  chain (fun _ => Option Bool) fun _ p => p.elim 0 fun _ => 1

/-- **The charge of the split chain**: `γ(a) = 1`, each pass production of `R_n` charged `4^{−n}`.
-/
def splitPassCharge : ℕ → Option Bool → ℝ≥0 := fun n p => p.elim 1 fun _ => 4⁻¹ ^ n

/-- **The shares of the split chain**: `1/2` on `a`, `1/4` on each pass production. -/
def splitPassShares : ℕ → Option Bool → ℝ≥0∞ := fun _ p => p.elim 2⁻¹ fun _ => 4⁻¹

/-- The charge of the split chain is positive on every production. -/
theorem splitPassCharge_pos (n : ℕ) (p : Option Bool) : 0 < splitPassCharge n p := by
  cases p <;> simp [splitPassCharge]

/-- The shares of the split chain are positive and finite. -/
theorem splitPassShares_pos_ne_top (n : ℕ) (p : Option Bool) :
    0 < splitPassShares n p ∧ splitPassShares n p ≠ ⊤ := by
  cases p <;> simp [splitPassShares]

/-- The split chain is productive: every rule has the terminal production. -/
theorem productive_splitPassChain : splitPassChain.Productive := fun n =>
  (chain_isProductive_iff _).mpr ⟨n, le_rfl, none, rfl⟩

/-- The split chain at its charge and shares satisfies the positive rule floor (RF): each rule has
finitely many productions.
-/
theorem hasPositiveRuleFloor_splitPassChain :
    splitPassChain.HasPositiveRuleFloor splitPassCharge splitPassShares :=
  hasPositiveRuleFloor_of_hasFiniteProductions (G := splitPassChain)
    (fun _ => inferInstanceAs (Finite (Option Bool))) (fun n p => splitPassCharge_pos n p)
    fun n p => (splitPassShares_pos_ne_top n p).2

/-- **The same pricing equation**: the charged operator of the split chain at its charge and shares
is that of the pass/stop chain at `passCharge 4` and the equal shares `1/2`. -/
theorem chargedPhiAtShares_splitPassChain :
    splitPassChain.chargedPhiAtShares splitPassCharge splitPassShares =
      (passChain 1).chargedPhiAtShares (passCharge 4) halfShares := by
  ext x n
  rw [chain_chargedPhiAtShares_apply, chain_chargedPhiAtShares_apply]
  simp only [chainPricingStep]
  congr 1
  rw [tsum_fintype, tsum_fintype, Fintype.sum_option, Fintype.sum_bool, Fintype.sum_bool]
  have h4 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  simp only [splitPassShares, splitPassCharge, passCharge, halfShares, Option.elim]
  rw [← ENNReal.add_div, h4]
  simp [add_comm]

/-- **Two solved charges**: the split chain at its charge and shares has two solved charges, the
first smaller than the second at `R_0`. -/
theorem exists_isSolvedCharge_lt :
    ∃ x y, splitPassChain.IsSolvedCharge splitPassCharge splitPassShares x ∧
      splitPassChain.IsSolvedCharge splitPassCharge splitPassShares y ∧ x 0 < y 0 := by
  refine ⟨_, _, isSolvedCharge_chargedLfp productive_splitPassChain
    (fun n p => splitPassShares_pos_ne_top n p) hasPositiveRuleFloor_splitPassChain,
    isSolvedCharge_gfp productive_splitPassChain (fun n p => splitPassShares_pos_ne_top n p)
      hasPositiveRuleFloor_splitPassChain, ?_⟩
  rw [chargedLfp, chargedPhiAtShares_splitPassChain]
  exact chargedLfp_zero_lt_gfp_zero (by norm_num) one_ne_zero

/-- **Every path is too dear**: along every production path of the split chain at its charge and
shares, for every vector `b` the other references are read at, the series of pass resistances is
infinite. -/
theorem tsum_productionPathResistance_eq_top {R : ℕ → ℕ}
    {p : ∀ n, splitPassChain.Production (R n)} (hp : splitPassChain.IsProductionPath R p)
    (b : ℕ → ℝ≥0∞) :
    ∑' n, splitPassChain.productionPathResistance splitPassCharge splitPassShares b R p n = ⊤ := by
  have hstep : ∀ n, R (n + 1) = R n + 1 ∧ ∃ c, p n = some c := by
    intro n
    have h := hp n
    rw [chain_mult_apply] at h
    split_ifs at h with hS
    · refine ⟨hS, ?_⟩
      cases h' : p n with
      | none => simp [h'] at h
      | some c => exact ⟨c, rfl⟩
    · exact absurd rfl h
  have hR : ∀ n, R n = R 0 + n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [(hstep n).1, ih, add_assoc]
  have hmult : ∀ n, (splitPassChain.mult (R n) (p n) (R (n + 1)) : ℝ≥0∞) = 1 := by
    intro n
    obtain ⟨hS, c, hc⟩ := hstep n
    rw [chain_mult_apply, if_pos hS, hc]
    simp
  have hm : ∀ n, splitPassShares (R n) (p n) = 4⁻¹ := by
    intro n
    obtain ⟨-, c, hc⟩ := hstep n
    rw [hc]; rfl
  have hγ : ∀ n, (splitPassCharge (R n) (p n) : ℝ≥0∞) = 4⁻¹ ^ (R 0) * 4⁻¹ ^ n := by
    intro n
    obtain ⟨-, c, hc⟩ := hstep n
    rw [hc, ← pow_add, ← hR n]
    simp [splitPassCharge, ENNReal.inv_pow]
  have hB : ∀ n, splitPassChain.productionPathShareProduct splitPassShares R p n = 4⁻¹ ^ n := by
    intro n
    rw [productionPathShareProduct, prod_congr rfl fun i _ => by rw [hm i, hmult i, div_one],
      prod_const, card_range]
  have hpos : (4⁻¹ : ℝ≥0∞) ^ (R 0) ≠ 0 :=
    pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero hpos).symm.le.trans
    (ENNReal.tsum_le_tsum fun n => ?_))
  have h4 : (4⁻¹ : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  have h4' : (4⁻¹ : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
  calc (4⁻¹ : ℝ≥0∞) ^ (R 0) = 4⁻¹ ^ (R 0) * 4⁻¹ ^ n / 4⁻¹ ^ n :=
        (ENNReal.mul_div_cancel_right h4 h4').symm
    _ ≤ splitPassCharge (R n) (p n) / (splitPassShares (R n) (p n) * 4⁻¹ ^ n) := by
        rw [hγ n, hm n]
        exact ENNReal.div_le_div_left (mul_le_of_le_one_left' (by norm_num)) _
    _ ≤ splitPassChain.productionPathResistance splitPassCharge splitPassShares b R p n := by
        rw [productionPathResistance, hB n]
        exact ENNReal.div_le_div_right le_self_add _

end ProductionPathNotNecessaryWitness

end CountableSkeleton

end PricedGrammars
