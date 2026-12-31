/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopChainUniqueness
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealProductConvergence
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint

/-!
# One solved charge, exact, whose pricing output does not finish

The pass/stop chain `R_n → a | ⟨R_{n+1}⟩` (one reference in the pass production) at the equal shares
`1/2`, with the terminal production of `R_n` charged `2^{−n}` and the pass production charged
`4^{−n}`. The skeleton is productive, the shares are a share profile and the positive rule floor
(RF) holds; the charge has no floor and is not path divergent (the pass path carries the finite
charge `Σ 4^{−n}`). Yet the solved charge is unique: in the chain's units every stop conductance is
`1/2`, so their sum diverges. It is exact, because the share walk dies (`β_n = 2^{−n}`). Its pricing
output does not finish: the least fixed point is at most `4·4^{−n}` at `R_n`, so the output stops at
`R_n` with probability at most `2·2^{−n}`, a summable series, and the product of the pass
probabilities stays positive. One solved charge does not give finishing: path divergence (or a
charge floor, which gives it at share scale at most one) cannot be dropped from the finishing clause
of uniqueness under path divergence (`CountableSkeleton.IsSolvedCharge.isFinishing_pricingOutput`).

## Main definitions

* `CountableSkeleton.UniqueSurvivingOutputWitness.stopPassCharge` — the charge `(2^{−n}, 4^{−n})`.

## Main results

* `CountableSkeleton.UniqueSurvivingOutputWitness.unique_exact_not_isFinishing` — all at once:
  productive, a share profile, (RF), no path divergence, no charge floor, exactly one solved
  charge (the least fixed point), exact, its pricing output not finishing.
* `CountableSkeleton.UniqueSurvivingOutputWitness.isSolvedCharge_iff_eq_chargedLfp` — a vector is
  a solved charge iff it is the least fixed point, by
  `CountableSkeleton.IsSolvedCharge.eq_of_not_summable_passStopStopConductance` and
  `CountableSkeleton.UniqueSurvivingOutputWitness.passStopStopConductance_eq` (every stop
  conductance is `1/2`).
* `CountableSkeleton.UniqueSurvivingOutputWitness.isExactAt_of_isSolvedCharge` — on this chain at
  the equal shares, every solved charge of EVERY charge is exact.
* `CountableSkeleton.UniqueSurvivingOutputWitness.chargedLfp_le`,
  `CountableSkeleton.UniqueSurvivingOutputWitness.pricingOutput_false_le` — `Γ̄(R_n) ≤ 4·4^{−n}`;
  the stop probability at `R_n` is at most `2·2^{−n}`.
* `CountableSkeleton.UniqueSurvivingOutputWitness.extinctionVector_pricingOutput_lt_one`,
  `CountableSkeleton.UniqueSurvivingOutputWitness.not_isFinishing_pricingOutput` — the output
  finishes from `R_0` with probability strictly below one.
* `CountableSkeleton.UniqueSurvivingOutputWitness.not_isPathDivergent`,
  `CountableSkeleton.UniqueSurvivingOutputWitness.not_hasChargeFloor` — the hypotheses that fail.

## Modeling decisions

* **The skeleton and the shares** are those of
  `PricedGrammars.Witness.CountableSolvedChargeContinuumWitness`: `passChain 1` and
  `halfShares`; the charge `stopPassCharge` is this module's.
* **Uniqueness** is read through the chain bound of
  `PricedGrammars.Countable.PassStopChainUniqueness` (stop conductances
  `g_n = β_n·m(a_n)/γ(a_n)`, share product `β_n`), not through a floor.
* **Finishing** is `IsFinishing` of the pricing-output rows (finishing probability one at every
  rule); the failure is shown at `R_0` through the chain's extinction formula and the product
  criterion `ENNReal.iInf_prod_one_sub_pos`.
* **Exactness** is `IsExactAt` (zero harmonic part), proved at every charge from the bound
  `mn_n·x(n+1) ≤ x(n)/2` of the output's passing probability.

## Scope

This module is a witness: one hand-built chain with infinitely many rules; nothing here is a
result about every admissible grammar. Of the hypotheses of uniqueness under path divergence it
has a productive skeleton, unnormalised shares (a share profile) and share scale at most one, and
fails path divergence (`not_isPathDivergent`); of uniqueness under a charge floor it fails
the floor (`not_hasChargeFloor`). The finishing
probability from `R_0` is not computed (only that it is below one), and the finishing
probabilities from the other rules are not stated.

## Tags

witness, countable skeleton, chain grammar, solved charge, uniqueness, exactness, finishing,
no charge floor, path divergence
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace UniqueSurvivingOutputWitness

open SolvedChargeContinuumWitness

/-- **The charge of the witness**: at `R_n` the terminal production `a` is charged `2^{−n}` and
the pass production `⟨R_{n+1}⟩` is charged `4^{−n}`. -/
def stopPassCharge : ℕ → Bool → ℝ≥0 := fun n b => if b then 4⁻¹ ^ n else 2⁻¹ ^ n

/-- The stop charge and the pass charge are positive at every level. Here they are the charges
`2^{−n}` and `4^{−n}` of the witness at `R_n`. -/
theorem stopPassCharge_pos (n : ℕ) (b : Bool) : 0 < stopPassCharge n b := by
  cases b <;> simp [stopPassCharge]

/-- The positive rule floor (RF) holds: every rule has two productions and the charge is positive.
Here the grammar is the pass/stop chain, the stop and pass charges at `R_n` are `2^{−n}` and
`4^{−n}`, and the shares are equal.
-/
theorem hasPositiveRuleFloor :
    (passChain 1).HasPositiveRuleFloor stopPassCharge halfShares :=
  hasPositiveRuleFloor_of_hasFiniteProductions (G := passChain 1)
    (fun _ => (inferInstance : Finite Bool)) (γ := stopPassCharge)
    (fun n b => stopPassCharge_pos n b) (m := halfShares)
    fun n b => (halfShares_pos_ne_top n b).2

/-- The least fixed point is a solved charge. Here the grammar is the pass/stop chain, the stop and
pass charges at `R_n` are `2^{−n}` and `4^{−n}`, and the shares are equal. -/
theorem isSolvedCharge_chargedLfp_stopPassCharge :
    (passChain 1).IsSolvedCharge stopPassCharge halfShares
      ((passChain 1).chargedLfp stopPassCharge halfShares) :=
  CountableSkeleton.isSolvedCharge_chargedLfp productive_passChain
    isShareProfile_halfShares.1 hasPositiveRuleFloor

/-- **The least fixed point is at most `4·4^{−n}`** at `R_n`: the vector `4·4^{−n}` is a
supersolution. Here the grammar is the pass/stop chain, the stop and pass charges at `R_n` are
`2^{−n}` and `4^{−n}`, and the shares are equal. -/
theorem chargedLfp_le (n : ℕ) :
    (passChain 1).chargedLfp stopPassCharge halfShares n ≤ 4 * 4⁻¹ ^ n := by
  refine OrderHom.lfp_le (a := fun k : ℕ => (4 : ℝ≥0∞) * 4⁻¹ ^ k) _ (fun k => ?_) n
  rw [chain_chargedPhiAtShares_apply, chainPricingStep, tsum_bool, ENNReal.inv_le_iff_inv_le]
  refine le_trans ?_ le_add_self
  simp only [stopPassCharge, halfShares, if_true, Bool.toNat_true, Nat.cast_one, one_mul,
    mul_one]
  have hc : ((4⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) = 4⁻¹ ^ k := by
    push_cast [ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0)]
    rfl
  have hd : (4⁻¹ : ℝ≥0∞) ^ k + 4 * 4⁻¹ ^ (k + 1) = 2 * 4⁻¹ ^ k := by
    rw [pow_succ, mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      mul_one, two_mul]
  rw [hc, hd, div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp),
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ← ENNReal.mul_inv (by simp) (by simp),
    ENNReal.mul_inv (by simp) (by simp)]
  have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  rw [h4]

/-! ### One solved charge -/

/-- The share product of the chain is `β_n = 2^{−n}`. Here the grammar is the pass/stop chain and
the shares are equal. -/
theorem passStopShareProduct_halfShares (n : ℕ) :
    passStopShareProduct (fun _ b => 1 * b.toNat) halfShares n = 2⁻¹ ^ n := by
  simp [passStopShareProduct, halfShares, ENNReal.toReal_inv]

/-- **Every stop conductance is `1/2`**: `g_n = β_n·(1/2)/2^{−n} = 1/2`. Here the grammar is the
pass/stop chain, the stop and pass charges at `R_n` are `2^{−n}` and `4^{−n}`, the shares are equal
and `β_n = 2^{−n}` is their share product. -/
theorem passStopStopConductance_eq (n : ℕ) :
    passStopStopConductance (fun _ b => 1 * b.toNat) stopPassCharge halfShares n = 2⁻¹ := by
  rw [passStopStopConductance, passStopShareProduct_halfShares]
  simp only [stopPassCharge, halfShares, ENNReal.toReal_inv, Bool.false_eq_true, if_false,
    NNReal.coe_pow, NNReal.coe_inv, ENNReal.toReal_ofNat, NNReal.coe_ofNat]
  field_simp

/-- The stop conductances of the chain are constant, so their sum diverges. Here the grammar is the
pass/stop chain, the stop and pass charges at `R_n` are `2^{−n}` and `4^{−n}`, and the shares are
equal. -/
theorem not_summable_passStopStopConductance :
    ¬ Summable (passStopStopConductance (fun _ b => 1 * b.toNat) stopPassCharge halfShares) := by
  rw [funext passStopStopConductance_eq, summable_const_iff]
  norm_num

/-- **Exactly one solved charge**: a vector is a solved charge iff it is the least fixed point. Here
the grammar is the pass/stop chain, the stop and pass charges at `R_n` are `2^{−n}` and `4^{−n}`,
and the shares are equal. -/
theorem isSolvedCharge_iff_eq_chargedLfp (y : ℕ → ℝ≥0∞) :
    (passChain 1).IsSolvedCharge stopPassCharge halfShares y ↔
      y = (passChain 1).chargedLfp stopPassCharge halfShares :=
  ⟨fun hy => IsSolvedCharge.eq_of_not_summable_passStopStopConductance (by simp) (by simp)
      stopPassCharge_pos halfShares_pos_ne_top not_summable_passStopStopConductance hy
      isSolvedCharge_chargedLfp_stopPassCharge,
    fun h => h ▸ isSolvedCharge_chargedLfp_stopPassCharge⟩

/-! ### Exactness at every charge -/

/-- At every charge and every vector, `mn_n·x(n+1) ≤ x(n)/2` for the pricing output at the equal
shares. Here the grammar is the pass/stop chain, and `mn_n` is the mean number of references of the
output at `R_n`. -/
theorem chainMean_pricingOutput_mul_le (γ : ℕ → Bool → ℝ≥0) (x : ℕ → ℝ≥0∞) (n : ℕ) :
    chainMean (fun _ b => 1 * b.toNat) ((passChain 1).pricingOutput γ halfShares x) n *
      x (n + 1) ≤ 2⁻¹ * x n := by
  rw [chainMean, tsum_bool, chain_pricingOutput_apply, chain_pricingOutput_apply]
  simp only [halfShares, Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, Nat.cast_zero,
    Nat.cast_one, zero_add, one_mul]
  rw [ENNReal.mul_comm_div]
  refine mul_le_of_le_one_right' (ENNReal.div_le_of_le_mul ?_)
  rw [one_mul]
  exact le_add_self

/-- **Telescoping**: `(Π_{i<j} mn_{n+i})·x(n+j) ≤ 2^{−j}·x(n)` at every charge and vector. Here
`mn_n` is the mean number of references at `R_n` of the pricing output of the pass/stop chain at the
equal shares. -/
theorem prod_chainMean_pricingOutput_mul_le (γ : ℕ → Bool → ℝ≥0) (x : ℕ → ℝ≥0∞) (n j : ℕ) :
    (∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat)
      ((passChain 1).pricingOutput γ halfShares x) (n + i)) * x (n + j) ≤ 2⁻¹ ^ j * x n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, mul_assoc, ← add_assoc]
    calc (∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat)
          ((passChain 1).pricingOutput γ halfShares x) (n + i)) *
          (chainMean (fun _ b => 1 * b.toNat)
            ((passChain 1).pricingOutput γ halfShares x) (n + j) * x (n + j + 1))
        ≤ (∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat)
          ((passChain 1).pricingOutput γ halfShares x) (n + i)) * (2⁻¹ * x (n + j)) :=
          mul_le_mul' le_rfl (chainMean_pricingOutput_mul_le γ x (n + j))
      _ = 2⁻¹ * ((∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat)
          ((passChain 1).pricingOutput γ halfShares x) (n + i)) * x (n + j)) := by ring
      _ ≤ 2⁻¹ * (2⁻¹ ^ j * x n) := by gcongr
      _ = 2⁻¹ ^ (j + 1) * x n := by ring

/-- **Every solved charge is exact, at every charge**: on the pass/stop chain with one reference
in the pass production at the equal shares, the harmonic part of every solved charge vanishes,
because the share walk dies (`β_n = 2^{−n}`). -/
theorem isExactAt_of_isSolvedCharge {γ : ℕ → Bool → ℝ≥0} {x : ℕ → ℝ≥0∞}
    (hx : (passChain 1).IsSolvedCharge γ halfShares x) :
    (passChain 1).IsExactAt γ halfShares x := by
  rw [isExactAt_iff]
  funext n
  rw [chain_harmonicPart_apply, Pi.zero_apply]
  refine le_antisymm (ge_of_tendsto (tendsto_two_inv_pow_mul (hx.ne_top n))
    (Eventually.of_forall fun j => (iInf_le _ j).trans
      (prod_chainMean_pricingOutput_mul_le γ x n j))) bot_le

/-! ### The pricing output does not finish -/

/-- The stop probability of the pricing output at `R_n` is at most `2·2^{−n}`. Here the grammar is
the pass/stop chain, the stop and pass charges at `R_n` are `2^{−n}` and `4^{−n}`, and the shares
are equal. -/
theorem pricingOutput_false_le (n : ℕ) :
    (passChain 1).pricingOutput stopPassCharge halfShares
      ((passChain 1).chargedLfp stopPassCharge halfShares) n false ≤ 2 * 2⁻¹ ^ n := by
  rw [chain_pricingOutput_apply]
  simp only [halfShares, stopPassCharge, Bool.false_eq_true, if_false, Bool.toNat_false,
    mul_zero, Nat.cast_zero, zero_mul, add_zero]
  have hc : ((2⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) = 2⁻¹ ^ n := by
    push_cast [ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
    rfl
  rw [hc]
  refine ENNReal.div_le_of_le_mul ?_
  have h4 : (4 : ℝ≥0∞)⁻¹ ^ n = 2⁻¹ ^ n * 2⁻¹ ^ n := by
    rw [← mul_pow, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have h2 : (2 : ℝ≥0∞)⁻¹ * 4 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  calc 2⁻¹ * (passChain 1).chargedLfp stopPassCharge halfShares n ≤ 2⁻¹ * (4 * 4⁻¹ ^ n) := by
        gcongr
        exact chargedLfp_le n
    _ = 2 * 2⁻¹ ^ n * 2⁻¹ ^ n := by rw [← mul_assoc, h2, h4, mul_assoc]

/-- **The pricing output does not finish**: from `R_0` it passes forever with positive probability,
since its stop probabilities have a finite sum. Here the grammar is the pass/stop chain, the stop
and pass charges at `R_n` are `2^{−n}` and `4^{−n}`, and the shares are equal. -/
theorem extinctionVector_pricingOutput_lt_one :
    (passChain 1).extinctionVector ((passChain 1).pricingOutput stopPassCharge halfShares
      ((passChain 1).chargedLfp stopPassCharge halfShares)) 0 < 1 := by
  have hx := isSolvedCharge_chargedLfp_stopPassCharge
  set x := (passChain 1).chargedLfp stopPassCharge halfShares with hxdef
  set Q := (passChain 1).pricingOutput stopPassCharge halfShares x with hQ
  set a : ℕ → ℝ≥0∞ := fun i => Q i false with ha
  set mn : ℕ → ℝ≥0∞ := chainMean (fun _ b => 1 * b.toNat) Q with hmn
  have hone : ∀ i, a i + mn i = 1 := fun i => by
    have h := tsum_pricingOutput (G := passChain 1) (hx.pos i) (hx.ne_top i)
      (congrFun hx.fixed i)
    rw [tsum_bool] at h
    rw [hmn, chainMean, tsum_bool]
    simpa using h
  have hmn0 : ∀ i, mn i ≠ 0 := fun i => by
    rw [hmn, chainMean, tsum_bool]
    simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, Nat.cast_zero,
      Nat.cast_one, zero_add]
    exact (pricingOutput_pos (halfShares_pos_ne_top i true).1 (hx.pos i) hx.ne_top).ne'
  have hane : ∀ i, a i ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((hone i) ▸ le_self_add)
  have hmn_eq : ∀ i, mn i = 1 - a i := fun i =>
    ENNReal.eq_sub_of_add_eq (hane i) (by rw [add_comm]; exact hone i)
  have hlt : ∀ i, a i < 1 := fun i => by
    rw [← hone i]
    exact ENNReal.lt_add_right (hane i) (hmn0 i)
  have hsum : ∑' i, a i ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum pricingOutput_false_le)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    norm_num
  have h := chain_extinctionVector_eq_of_linear hx.pricedLaw (by intro n p; cases p <;> simp) 0
  rw [IsSolvedCharge.pricedLaw_rows] at h
  rw [h]
  simp only [zero_add]
  refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_
  have hpos := ENNReal.iInf_prod_one_sub_pos hlt hsum
  simp only [← hmn_eq] at hpos
  exact hpos.ne'

/-- **The pricing output does not finish.** Here the grammar is the pass/stop chain, the stop and
pass charges at `R_n` are `2^{−n}` and `4^{−n}`, and the shares are equal. -/
theorem not_isFinishing_pricingOutput :
    ¬ (passChain 1).IsFinishing ((passChain 1).pricingOutput stopPassCharge halfShares
      ((passChain 1).chargedLfp stopPassCharge halfShares)) := fun h =>
  (extinctionVector_pricingOutput_lt_one).ne (congrFun h 0)

/-! ### The hypotheses that fail -/

/-- **No path divergence**: along the pass path `R_0 → R_1 → ⋯` the charges sum to `Σ 4^{−n} = 4/3`.
Here the grammar is the pass/stop chain, the stop and pass charges at `R_n` are `2^{−n}` and
`4^{−n}`, and the shares are equal. -/
theorem not_isPathDivergent : ¬ (passChain 1).IsPathDivergent stopPassCharge halfShares := by
  rintro ⟨-, h⟩
  have hpath : (passChain 1).IsProductionPath (fun n => n) (fun _ => true) := fun n => by
    simp
  have h1 := h _ _ hpath
  have hc : ∀ n : ℕ, ((stopPassCharge n true : ℝ≥0) : ℝ≥0∞) = 4⁻¹ ^ n := fun n => by
    simp only [stopPassCharge, if_true]
    push_cast [ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0)]
    rfl
  simp only [hc, ENNReal.tsum_geometric, ENNReal.inv_eq_top, tsub_eq_zero_iff_le,
    ENNReal.one_le_inv] at h1
  norm_num at h1

/-- **No charge floor**: a floor would give path divergence at the equal shares. Here the grammar is
the pass/stop chain, and the stop and pass charges at `R_n` are `2^{−n}` and `4^{−n}`. -/
theorem not_hasChargeFloor : ¬ (passChain 1).HasChargeFloor stopPassCharge := fun h =>
  not_isPathDivergent (h.isPathDivergent_of_isShareProfile isShareProfile_halfShares)

/-! ### All at once -/

/-- **One solved charge, exact, whose pricing output does not finish.** On the pass/stop chain `R_n
→ a | ⟨R_{n+1}⟩` with the stop charged `2^{−n}`, the pass charged `4^{−n}` and the equal shares
`1/2`: the skeleton is productive, the shares are a share profile (share scale one at every rule),
the positive rule floor (RF) holds; path divergence fails, and so does a charge floor; the least
fixed point is the only solved charge, it is exact, and its pricing output does not finish. -/
theorem unique_exact_not_isFinishing :
    (passChain 1).Productive ∧ (passChain 1).IsShareProfile halfShares ∧
      (passChain 1).HasPositiveRuleFloor stopPassCharge halfShares ∧
      ¬ (passChain 1).IsPathDivergent stopPassCharge halfShares ∧
      ¬ (passChain 1).HasChargeFloor stopPassCharge ∧
      (∀ y, (passChain 1).IsSolvedCharge stopPassCharge halfShares y ↔
        y = (passChain 1).chargedLfp stopPassCharge halfShares) ∧
      (passChain 1).IsExactAt stopPassCharge halfShares
        ((passChain 1).chargedLfp stopPassCharge halfShares) ∧
      ¬ (passChain 1).IsFinishing ((passChain 1).pricingOutput stopPassCharge halfShares
        ((passChain 1).chargedLfp stopPassCharge halfShares)) :=
  ⟨productive_passChain, isShareProfile_halfShares, hasPositiveRuleFloor, not_isPathDivergent,
    not_hasChargeFloor, isSolvedCharge_iff_eq_chargedLfp,
    isExactAt_of_isSolvedCharge isSolvedCharge_chargedLfp_stopPassCharge,
    not_isFinishing_pricingOutput⟩

end UniqueSurvivingOutputWitness

end CountableSkeleton

end PricedGrammars
