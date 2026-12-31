/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopChainSolvedChargeInterval
public import PricedGrammars.Countable.RuleCutSolvedChargeOrderIso
public import PricedGrammars.Witness.CountableCoupledPassStopChainsWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.SolvedChargeLattice

/-!
# Witness: the solved charges of two coupled pass/stop chains

The coupled skeleton of `PricedGrammars.Witness.CountableCoupledPassStopChainsWitness` holds, on `ℕ
× Bool`, two pass/stop chains, side `false` (`A_n → a | ⟨A_{n+1}⟩ | ⟨B_{n+1}⟩`, pass charge
`4^{-n}`) and side `true` (`B_n → a | ⟨B_{n+1}⟩⟨B_{n+1}⟩ | ⟨A_{n+1}⟩`, pass charge `9^{-n}`),
terminal and cross charge `1`, shares `1/2` at the terminal and the pass production and `e_n =
4^{-n}/100` at the cross production. This module describes every solved charge of this one grammar.

Every solved charge, of the grammar and of its cut (the cross productions cut), is at most `2` at
every rule, by its terminal production. So the pricing output of the cross production at `(n, b)`
is at most `2·e_n = 4^{-n}/50` at every solved charge, and the closed form
`θ(n, b) = 1 + 4^{-n}/25`, which tends to one along the depth, is at the same time an upper
cut-output bound at every solved charge of the grammar and a lower cut-output bound at every
solved charge of the cut grammar. The rule cut then pairs the solved charges of the grammar with
those of the cut grammar, which are the pairs of solved charges of the two chains, and each chain's
solved charges are its interval read at `R_0`. Hence the solved charges of the coupled grammar are
order-isomorphic to the product of the two chains' intervals, each of which is more than one point.

## Main definitions

* `CoupledPassStopChainsWitness.cutOutputBound` — the bound `θ(n, b) = 1 + 4^{-n}/25`.
* `CoupledPassStopChainsWitness.sideInterval` — side `b`'s interval, from its least to its
  greatest fixed point at `R_0`.
* `CoupledPassStopChainsWitness.sideSolvedChargeOrderIso`,
  `CoupledPassStopChainsWitness.sidesSolvedChargeOrderIso` — a chain's solved charges as its
  interval, and the pairs as the product.
* `CoupledPassStopChainsWitness.solvedChargeOrderIso` — the solved charges of the coupled grammar
  as the product of the two intervals.
* `CoupledPassStopChainsWitness.sideEnd`, `CoupledPassStopChainsWitness.extremeSolvedCharge` — the
  ends of each interval and the four extreme solved charges.

## Main results

* `CoupledPassStopChainsWitness.le_two_of_isSolvedCharge`,
  `CoupledPassStopChainsWitness.le_two_of_isSolvedCharge_keptShares` — every solved charge of the
  grammar and of the cut grammar is at most `2` at every rule.
* `CoupledPassStopChainsWitness.isUpperCutOutputBound_cutOutputBound`,
  `CoupledPassStopChainsWitness.isLowerCutOutputBound_cutOutputBound`,
  `CoupledPassStopChainsWitness.tendsto_cutOutputBound` — the cut-output bounds with `θ`, at every
  vector at most `2`, and `θ → 1` along the rules.
* `CoupledPassStopChainsWitness.solvedChargeOrderIso` — the order isomorphism onto the product of
  the two chains' intervals.
* `CoupledPassStopChainsWitness.setOf_isSolvedCharge_eq_fixedPoints_coupled` — the solved charges
  are the fixed points of the charged operator.
* `CoupledPassStopChainsWitness.extremeSolvedCharge_false_false`,
  `CoupledPassStopChainsWitness.extremeSolvedCharge_true_true` — the extreme solved charge at the
  two least ends is the least fixed point of the grammar, the one at the two greatest ends its
  greatest fixed point.
* `CoupledPassStopChainsWitness.not_le_extremeSolvedCharge`,
  `CoupledPassStopChainsWitness.exists_not_le_isSolvedCharge`,
  `CoupledPassStopChainsWitness.not_isChain_isSolvedCharge` — the two mixed extreme solved
  charges are not comparable, so the solved charges are not a chain.
* `CoupledPassStopChainsWitness.reach_of_lt` — every rule `(n, b)` reaches both chains at every
  greater depth: `(k, b')` for every `k > n` and both sides `b'`.

## Modeling decisions

* **The grammar** is `CoupledPassStopChainsWitness.coupledChains` with `coupledCharge` and
  `coupledShares`, the cut `crossCut`; the two chains are `sideRefs`, `sideCharge`, `halfShares`,
  all from `PricedGrammars.Witness.CountableCoupledPassStopChainsWitness`, unchanged (the share
  scale is `1 + e_n > 1`).
* **The pairing** is `CountableSkeleton.keptSharesSolvedChargeOrderIso`: a solved charge of the
  grammar goes to the solved charge of the cut grammar that agrees with it at infinity. Its two
  hypotheses are read at every solved charge, and here they are checked through the bound `2`.
* **The product** is `sideInterval false × sideInterval true` with the componentwise order; the
  interval of a chain is `CountableSkeleton.passStopSolvedChargeOrderIso`'s (the value at `R_0`).
* **The extreme solved charges** are indexed by `tA tB : Bool`, `true` for the greatest end of the
  interval and `false` for the least, side `false` first.

## Scope

* This is a witness: one grammar with explicit data. Its solved charges are the fixed points of
  its charged operator (`setOf_isSolvedCharge_eq_fixedPoints_coupled`), and they are not a chain
  (`CountableSkeleton.CoupledPassStopChainsWitness.not_isChain_isSolvedCharge`). The grammar is
  one connected grammar in a strong sense: every rule reaches both chains at every greater depth
  (`reach_of_lt`); `CountableSkeleton.SolvedChargeNotChainWitness.twoChains` instead places two
  chains side by side under a fresh start.
* For the rule cut: the pairing asks for its bounds at every solved charge, not at every vector, and
  on this grammar they are met at every vector at most `2`
  (`CountableSkeleton.CoupledPassStopChainsWitness.isUpperCutOutputBound_cutOutputBound`,
  `CountableSkeleton.CoupledPassStopChainsWitness.isLowerCutOutputBound_cutOutputBound`), which
  every solved charge of the grammar and of the cut grammar is
  (`CountableSkeleton.CoupledPassStopChainsWitness.le_two_of_isSolvedCharge`,
  `CountableSkeleton.CoupledPassStopChainsWitness.le_two_of_isSolvedCharge_keptShares`). No bound is
  claimed above `2`, and no optimality of the constant `1/25` is claimed.

## Tags

witness, countable skeleton, pass/stop chain, solved charge
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace CoupledPassStopChainsWitness

/-! ### Every solved charge is at most two -/

/-- At shares giving the terminal production of the rule `R` the share `1/2`, the charged operator
of the coupled grammar is at most `2` at `R` at every vector. -/
theorem chargedPhiAtShares_apply_le_two {m : ∀ R, coupledChains.Production R → ℝ≥0∞}
    {R : ℕ × Bool} (hm : m R 0 = 2⁻¹) (x : ℕ × Bool → ℝ≥0∞) :
    coupledChains.chargedPhiAtShares coupledCharge m x R ≤ 2 := by
  have h := chargedPhiAtShares_apply_le_prodCharge_div coupledCharge (m := m) x (R := R) (p := 0)
    (by simp [hm]) (by simp [hm])
  have h1 : coupledChains.prodCharge coupledCharge x (R := R) 0 = 1 := by
    simp [prodCharge, coupledCharge]
  rwa [h1, hm, ENNReal.div_eq_inv_mul, inv_inv, mul_one] at h

/-- **Every solved charge of the coupled grammar is at most `2` at every rule.** -/
theorem le_two_of_isSolvedCharge {x : ℕ × Bool → ℝ≥0∞}
    (hx : coupledChains.IsSolvedCharge coupledCharge coupledShares x) (R : ℕ × Bool) :
    x R ≤ 2 := by
  rw [← hx.fixed]
  exact chargedPhiAtShares_apply_le_two rfl x

/-- **Every solved charge of the cut grammar is at most `2` at every rule.** Here the cut grammar is
the coupled skeleton at its charge and its shares with the cross productions cut. -/
theorem le_two_of_isSolvedCharge_keptShares {y : ℕ × Bool → ℝ≥0∞}
    (hy : coupledChains.IsSolvedCharge coupledCharge
      (coupledChains.keptShares coupledShares crossCut) y) (R : ℕ × Bool) :
    y R ≤ 2 := by
  rw [← hy.fixed]
  exact chargedPhiAtShares_apply_le_two (by simp [keptShares, crossCut, coupledShares]) y

/-! ### The output of the cross productions -/

/-- In the coupled grammar the rules that `(n, b)` refers to lie at level `n + 1`. -/
theorem refs_fst {R S : ℕ × Bool} (h : coupledChains.Refs R S) : S.1 = R.1 + 1 := by
  obtain ⟨p, hp⟩ := h
  fin_cases p
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Finsupp.coe_zero, Pi.zero_apply,
      ne_eq, not_true_eq_false] at hp
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Finsupp.single_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
    rw [← hp.1]
  · simp only [Fin.reduceFinMk, Matrix.cons_val, Finsupp.single_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, Decidable.not_not] at hp
    rw [← hp]

/-- **The pricing output of the cross productions of the coupled grammar** at a vector at most `2`
at `(n, b)` is at most `2·e_n = 4^{-n}/50`. -/
theorem tsum_cutOutput_le {x : ℕ × Bool → ℝ≥0∞} {R : ℕ × Bool} (hx : x R ≤ 2) :
    ∑' p, (crossCut R)ᶜ.indicator (coupledChains.pricingOutput coupledCharge coupledShares x R) p
      ≤ ((4 : ℝ≥0)⁻¹ ^ R.1 / 50 : ℝ≥0) := by
  rw [tsum_fintype (L := .unconditional _), Fin.sum_univ_three]
  simp only [crossCut, Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq]
  simp only [ne_eq, not_true_eq_false, not_false_eq_true, Fin.reduceEq, if_false, if_true,
    zero_add, pricingOutput_apply]
  have h1 : (1 : ℝ≥0∞) ≤ coupledChains.prodCharge coupledCharge x (R := R) 2 := by
    simpa [coupledCharge] using le_prodCharge coupledCharge x (R := R) 2
  have h2 : ((4⁻¹ ^ R.1 / 50 : ℝ≥0) : ℝ≥0∞) = crossShare R.1 * 2 := by
    rw [crossShare, ENNReal.coe_div (by norm_num), ENNReal.coe_pow, ENNReal.coe_inv (by norm_num)]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [show (100 : ℝ≥0∞) = 50 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
    rfl
  calc coupledShares R 2 * x R / coupledChains.prodCharge coupledCharge x 2
      ≤ coupledShares R 2 * x R := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' h1)
    _ ≤ crossShare R.1 * 2 := mul_le_mul' le_rfl hx
    _ = _ := h2.symm

/-! ### The cut-output bounds, uniform over the solved charges -/

/-- **The cut-output bound** `θ(n, b) = 1 + 4^{-n}/25`: finite at every rule, tending to one along
the depth. -/
def cutOutputBound (R : ℕ × Bool) : ℝ≥0∞ := ((1 + (4 : ℝ≥0)⁻¹ ^ R.1 / 25 : ℝ≥0) : ℝ≥0∞)

/-- The cut-output bound is finite at every rule. -/
theorem cutOutputBound_ne_top (R : ℕ × Bool) : cutOutputBound R ≠ ⊤ := ENNReal.coe_ne_top

/-- **The cut-output bound tends to one** along the rules (only finitely many rules lie at each
level). -/
theorem tendsto_cutOutputBound : Tendsto cutOutputBound cofinite (𝓝 1) := by
  have hfst : Tendsto (Prod.fst : ℕ × Bool → ℕ) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    refine Tendsto.cofinite_of_finite_preimage_singleton fun n => ?_
    rw [← Set.prod_univ]
    exact ((Set.finite_singleton n).prod Set.finite_univ).to_subtype
  have h : Tendsto (fun n : ℕ => (1 + (4 : ℝ≥0)⁻¹ ^ n / 25 : ℝ≥0)) atTop (𝓝 1) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one zero_le
      (by norm_num : (4 : ℝ≥0)⁻¹ < 1)).div_const 25).const_add 1
    simpa using h0
  exact (ENNReal.tendsto_coe.2 h).comp hfst

/-- The arithmetic of the upper bound: for `0 ≤ u ≤ 1`,
`1 + (u/4)/25 ≤ (1 + u/25)·(1 − u/50)`. -/
theorem one_add_div_le_mul_one_sub {u : ℝ≥0} (hu : u ≤ 1) :
    1 + u * 4⁻¹ / 25 ≤ (1 + u / 25) * (1 - u / 50) := by
  have h50 : u / 50 ≤ 1 := (div_le_self zero_le (by norm_num)).trans hu
  rw [← NNReal.coe_le_coe]
  push_cast [NNReal.coe_sub h50]
  have hu' : (u : ℝ) ≤ 1 := hu
  nlinarith [u.coe_nonneg]

/-- The arithmetic of the lower bound: for `0 ≤ u ≤ 1`,
`(1 + u/50)·(1 + (u/4)/25) ≤ 1 + u/25`. -/
theorem one_add_div_mul_le_one_add_div {u : ℝ≥0} (hu : u ≤ 1) :
    (1 + u / 50) * (1 + u * 4⁻¹ / 25) ≤ 1 + u / 25 := by
  rw [← NNReal.coe_le_coe]
  push_cast
  have hu' : (u : ℝ) ≤ 1 := hu
  nlinarith [u.coe_nonneg]

/-- The cut-output bound at a rule `S` that `R = (n, b)` refers to is `1 + 4^{-n}·4^{-1}/25`. -/
theorem cutOutputBound_of_refs {R S : ℕ × Bool} (h : coupledChains.Refs R S) :
    cutOutputBound S = ((1 + (4 : ℝ≥0)⁻¹ ^ R.1 * 4⁻¹ / 25 : ℝ≥0) : ℝ≥0∞) := by
  rw [cutOutputBound, refs_fst h, pow_succ]

/-- **The upper cut-output bound** of the coupled grammar holds with `θ(n, b) = 1 + 4^{-n}/25` at
every vector at most `2` at every rule. -/
theorem isUpperCutOutputBound_cutOutputBound {x : ℕ × Bool → ℝ≥0∞} (hx : ∀ R, x R ≤ 2) :
    coupledChains.IsUpperCutOutputBound coupledCharge coupledShares crossCut x
      cutOutputBound := by
  intro R
  set u : ℝ≥0 := (4 : ℝ≥0)⁻¹ ^ R.1
  have hu : u ≤ 1 := pow_le_one₀ zero_le (inv_le_one_of_one_le₀ (by norm_num))
  have hc := tsum_cutOutput_le (hx R)
  have h1c : ((1 - u / 50 : ℝ≥0) : ℝ≥0∞) ≤ 1 - ∑' p, (crossCut R)ᶜ.indicator
      (coupledChains.pricingOutput coupledCharge coupledShares x R) p := by
    rw [ENNReal.coe_sub, ENNReal.coe_one]
    exact tsub_le_tsub_left hc 1
  have key : ((1 + u * 4⁻¹ / 25 : ℝ≥0) : ℝ≥0∞) ≤ cutOutputBound R * (1 - ∑' p,
      (crossCut R)ᶜ.indicator (coupledChains.pricingOutput coupledCharge coupledShares x R) p) :=
    calc ((1 + u * 4⁻¹ / 25 : ℝ≥0) : ℝ≥0∞) ≤ (((1 + u / 25) * (1 - u / 50) : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.coe_le_coe.2 (one_add_div_le_mul_one_sub hu)
      _ ≤ _ := by
          rw [ENNReal.coe_mul]
          exact mul_le_mul' le_rfl h1c
  refine ⟨le_trans ?_ key, fun S hS => (cutOutputBound_of_refs hS).trans_le key⟩
  exact ENNReal.one_le_coe_iff.2 le_self_add

/-- **The lower cut-output bound** of the coupled grammar holds with `θ(n, b) = 1 + 4^{-n}/25` at
every vector at most `2` at every rule. -/
theorem isLowerCutOutputBound_cutOutputBound {y : ℕ × Bool → ℝ≥0∞} (hy : ∀ R, y R ≤ 2) :
    coupledChains.IsLowerCutOutputBound coupledCharge coupledShares crossCut y
      cutOutputBound := by
  intro R
  set u : ℝ≥0 := (4 : ℝ≥0)⁻¹ ^ R.1
  have hu : u ≤ 1 := pow_le_one₀ zero_le (inv_le_one_of_one_le₀ (by norm_num))
  have hc : 1 + ∑' p, (crossCut R)ᶜ.indicator
      (coupledChains.pricingOutput coupledCharge coupledShares y R) p ≤
        ((1 + u / 50 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_one]
    exact add_le_add le_rfl (tsum_cutOutput_le (hy R))
  refine ⟨hc.trans (ENNReal.coe_le_coe.2 ?_), fun S hS => ?_⟩
  · exact add_le_add le_rfl (div_le_div_of_nonneg_left zero_le (by norm_num : (0 : ℝ≥0) < 25)
      (by norm_num : (25 : ℝ≥0) ≤ 50))
  · rw [cutOutputBound_of_refs hS]
    calc _ ≤ ((1 + u / 50 : ℝ≥0) : ℝ≥0∞) * ((1 + u * 4⁻¹ / 25 : ℝ≥0) : ℝ≥0∞) :=
          mul_le_mul' hc le_rfl
      _ ≤ cutOutputBound R := by
          rw [← ENNReal.coe_mul]
          exact ENNReal.coe_le_coe.2 (one_add_div_mul_le_one_add_div hu)

/-! ### The solved charges as the product of the two chains' intervals -/

/-- **The interval of side `b`'s chain**: from its least to its greatest fixed point, read at
`R_0`. -/
abbrev sideInterval (b : Bool) : Set ℝ≥0∞ :=
  Set.Icc ((chain (fun _ => Bool) (sideRefs b)).chargedLfp (sideCharge b) halfShares 0)
    (((chain (fun _ => Bool) (sideRefs b)).chargedPhiAtShares (sideCharge b) halfShares).gfp 0)

/-- **The solved charges of side `b`'s chain as its interval**, read at `R_0`. -/
def sideSolvedChargeOrderIso (b : Bool) :
    {z // (chain (fun _ => Bool) (sideRefs b)).IsSolvedCharge (sideCharge b) halfShares z} ≃o
      sideInterval b :=
  passStopSolvedChargeOrderIso (side_hypotheses b).1 (side_hypotheses b).2.1
    (side_hypotheses b).2.2.1 (side_hypotheses b).2.2.2

/-- **The pairs of solved charges of the two chains as the product of their intervals**, each
read at `R_0`. -/
def sidesSolvedChargeOrderIso :
    ((b : Bool) → {z // (chain (fun _ => Bool) (sideRefs b)).IsSolvedCharge (sideCharge b)
      halfShares z}) ≃o sideInterval false × sideInterval true where
  toFun f := (sideSolvedChargeOrderIso false (f false), sideSolvedChargeOrderIso true (f true))
  invFun q
    | false => (sideSolvedChargeOrderIso false).symm q.1
    | true => (sideSolvedChargeOrderIso true).symm q.2
  left_inv f := funext fun b => by cases b <;> simp
  right_inv q := by simp
  map_rel_iff' := by
    intro f g
    simp only [Equiv.coe_fn_mk, Prod.mk_le_mk, OrderIso.le_iff_le, Pi.le_def, Bool.forall_bool]

/-- **The solved charges of the coupled grammar are the product of the two chains' intervals**:
an order isomorphism from the solved charges of the coupled grammar onto the product of the
interval of side `false` and the interval of side `true`, both read at `R_0`, ordered
componentwise. A solved charge goes to the solved charge of the cut grammar that agrees with it
at infinity, which is read on each side at `R_0`. -/
def solvedChargeOrderIso :
    {x // coupledChains.IsSolvedCharge coupledCharge coupledShares x} ≃o
      sideInterval false × sideInterval true :=
  ((keptSharesSolvedChargeOrderIso isPositiveCharge_coupledCharge
      isUnnormalizedShares_coupledShares cutOutputBound_ne_top cutOutputBound_ne_top
      tendsto_cutOutputBound tendsto_cutOutputBound
      (fun _ hx => isUpperCutOutputBound_cutOutputBound (le_two_of_isSolvedCharge hx))
      (fun _ hy => isLowerCutOutputBound_cutOutputBound
        (le_two_of_isSolvedCharge_keptShares hy))).trans
    cutSolvedChargeOrderIso).trans
    sidesSolvedChargeOrderIso

/-- **An end of side `b`'s interval**: its greatest point where `t` is `true`, its least point
where `t` is `false`. -/
def sideEnd (b t : Bool) : sideInterval b :=
  if t then ⟨_, (chargedLfp_lt_gfp_side b).le, le_rfl⟩
  else ⟨_, le_rfl, (chargedLfp_lt_gfp_side b).le⟩

/-- **The four extreme solved charges** of the coupled grammar: the solved charge whose image
under `solvedChargeOrderIso` is the end `tA` of side `false`'s interval beside the end `tB` of
side `true`'s (`true` the greatest point, `false` the least). -/
def extremeSolvedCharge (tA tB : Bool) :
    {x // coupledChains.IsSolvedCharge coupledCharge coupledShares x} :=
  solvedChargeOrderIso.symm (sideEnd false tA, sideEnd true tB)

/-- The coupled grammar has a positive rule floor: every rule has finitely many productions. -/
theorem hasPositiveRuleFloor_coupled :
    coupledChains.HasPositiveRuleFloor coupledCharge coupledShares :=
  hasPositiveRuleFloor_of_hasFiniteProductions (fun _ => inferInstanceAs (Finite (Fin 3)))
    isPositiveCharge_coupledCharge fun R p => (isUnnormalizedShares_coupledShares R p).2

/-- **The solved charges of the coupled grammar are the fixed points of its charged operator**,
a complete lattice for the pointwise order. -/
theorem setOf_isSolvedCharge_eq_fixedPoints_coupled :
    {x | coupledChains.IsSolvedCharge coupledCharge coupledShares x} =
      Function.fixedPoints (coupledChains.chargedPhiAtShares coupledCharge coupledShares) :=
  setOf_isSolvedCharge_eq_fixedPoints_of_hasPositiveRuleFloor productive_coupledChains
    isUnnormalizedShares_coupledShares hasPositiveRuleFloor_coupled

/-- The least fixed point of the coupled grammar is a solved charge. -/
theorem isSolvedCharge_chargedLfp_coupled :
    coupledChains.IsSolvedCharge coupledCharge coupledShares
      (coupledChains.chargedLfp coupledCharge coupledShares) :=
  isSolvedCharge_chargedLfp productive_coupledChains isUnnormalizedShares_coupledShares
    hasPositiveRuleFloor_coupled

/-- The greatest fixed point of the coupled grammar is a solved charge. -/
theorem isSolvedCharge_gfp_coupled :
    coupledChains.IsSolvedCharge coupledCharge coupledShares
      (coupledChains.chargedPhiAtShares coupledCharge coupledShares).gfp :=
  isSolvedCharge_gfp productive_coupledChains isUnnormalizedShares_coupledShares
    hasPositiveRuleFloor_coupled

/-- **The extreme solved charge at the two least ends is the least fixed point** of the coupled
grammar. -/
theorem extremeSolvedCharge_false_false :
    (extremeSolvedCharge false false).1 = coupledChains.chargedLfp coupledCharge coupledShares := by
  refine le_antisymm ?_ (OrderHom.lfp_le_fixed _ (extremeSolvedCharge false false).2.fixed)
  change extremeSolvedCharge false false ≤ ⟨_, isSolvedCharge_chargedLfp_coupled⟩
  rw [extremeSolvedCharge, OrderIso.symm_apply_le]
  exact ⟨(solvedChargeOrderIso _).1.2.1, (solvedChargeOrderIso _).2.2.1⟩

/-- **The extreme solved charge at the two greatest ends is the greatest fixed point** of the
coupled grammar. -/
theorem extremeSolvedCharge_true_true :
    (extremeSolvedCharge true true).1 =
      (coupledChains.chargedPhiAtShares coupledCharge coupledShares).gfp := by
  refine le_antisymm (OrderHom.le_gfp _ (extremeSolvedCharge true true).2.fixed.ge) ?_
  change (⟨_, isSolvedCharge_gfp_coupled⟩ : {x // _}) ≤ extremeSolvedCharge true true
  rw [extremeSolvedCharge, OrderIso.le_symm_apply]
  exact ⟨(solvedChargeOrderIso _).1.2.2, (solvedChargeOrderIso _).2.2.2⟩

/-- **The two mixed extreme solved charges are not comparable**: the one at the greatest end of
side `false` and the least of side `true` and the one at the least end of side `false` and the
greatest of side `true` lie neither below the other. -/
theorem not_le_extremeSolvedCharge :
    ¬ (extremeSolvedCharge true false).1 ≤ (extremeSolvedCharge false true).1 ∧
      ¬ (extremeSolvedCharge false true).1 ≤ (extremeSolvedCharge true false).1 := by
  constructor <;> intro h <;>
    have h' := solvedChargeOrderIso.le_iff_le.2 (show _ ≤ _ from h) <;>
    simp only [extremeSolvedCharge, OrderIso.apply_symm_apply, Prod.mk_le_mk, sideEnd,
      if_true, Bool.false_eq_true, if_false] at h'
  · exact (chargedLfp_lt_gfp_side false).not_ge h'.1
  · exact (chargedLfp_lt_gfp_side true).not_ge h'.2

/-- **The coupled grammar has two solved charges that are not comparable.** -/
theorem exists_not_le_isSolvedCharge :
    ∃ x x', coupledChains.IsSolvedCharge coupledCharge coupledShares x ∧
      coupledChains.IsSolvedCharge coupledCharge coupledShares x' ∧ ¬ x ≤ x' ∧ ¬ x' ≤ x :=
  ⟨_, _, (extremeSolvedCharge true false).2, (extremeSolvedCharge false true).2,
    not_le_extremeSolvedCharge⟩

/-- **The solved charges of the coupled grammar are not a chain** for the pointwise order. -/
theorem not_isChain_isSolvedCharge :
    ¬ IsChain (· ≤ ·) {x | coupledChains.IsSolvedCharge coupledCharge coupledShares x} := by
  obtain ⟨x, x', hx, hx', h1, h2⟩ := exists_not_le_isSolvedCharge
  intro hc
  rcases hc.total hx hx' with h | h
  exacts [h1 h, h2 h]

/-! ### Every rule reaches both chains at every greater depth -/

/-- Every rule `(n, b)` of the coupled grammar refers to both rules of level `n + 1`. -/
theorem refs_succ (R : ℕ × Bool) (b : Bool) : coupledChains.Refs R (R.1 + 1, b) := by
  obtain ⟨n, c⟩ := R
  cases b <;> cases c
  exacts [⟨1, by simp⟩, ⟨2, by simp⟩, ⟨2, by simp⟩, ⟨1, by simp⟩]

/-- **Every rule reaches both chains at every greater depth**: from `(n, b)` the rules `(k, b')`
of both sides are reachable for every `k > n`. -/
theorem reach_of_lt {n k : ℕ} (h : n < k) (b b' : Bool) : coupledChains.Reach (n, b) (k, b') := by
  induction k, h using Nat.le_induction generalizing b' with
  | base => exact .single (refs_succ (n, b) b')
  | succ k _ ih => exact (ih b).tail (refs_succ (k, b) b')

end CoupledPassStopChainsWitness

end CountableSkeleton

end PricedGrammars
