/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.DepthLimitDerivations
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# A depth limit is not a conditioning: the one-rule witness

The one-rule grammar `s → a | ⟨s⟩` at unit charge and equal shares has the solved charge
`Γ̄(s) = √2` and gives the terminal production the probability `√2/2` (and the recursive one
`1 − √2/2`). Its grow skeleton at the bound `2` has two surviving copies, `(s, 0)` with both
productions and `(s, 1)` with the terminal one only; at the copied unit charge and equal shares
their solved charges are `4/3` and `1`, and the law at `(s, 0)` is `(2/3, 1/3)`. The base law
conditioned on height at most `2` is the renormalisation of the base probabilities of the two
derivations `a` and `⟨s⟩ a`, and its value on `a` is not `2/3`: bounding the depth re-prices the
grammar, it does not condition the base law.

## Main definitions

* `DepthLimitWitness.graph` — the one-rule skeleton `s → a | ⟨s⟩`.
* `DepthLimitWitness.leafDeriv`, `DepthLimitWitness.stepDeriv` — the derivations `a` and `⟨s⟩ a`.

## Main results

* `DepthLimitWitness.chargedLfp_eq`, `DepthLimitWitness.chargedLfp_unit`,
  `DepthLimitWitness.chart_false` — `Γ̄(s) = √2`, `P(a) = √2/2` at the unit charge and equal shares.
* `DepthLimitWitness.chart_true` — `P(⟨s⟩) = 1 − √2/2` at the unit charge and equal shares.
* `DepthLimitWitness.graph_isPreconditioned` — every rule of the witness is reachable from its
  one rule.
* `DepthLimitWitness.not_isGrowRefused`, `DepthLimitWitness.mem_reachSet_zero`,
  `DepthLimitWitness.mem_reachSet_one` — the grow skeleton at the bound `2` is not refused and
  keeps the copies at depths `0` and `1`.
* `DepthLimitWitness.growChargedLfp_one`, `DepthLimitWitness.growChargedLfp_zero` — their solved
  charges `1` and `4/3` at the copied unit charge and equal shares.
* `DepthLimitWitness.growChart_law` — the law `(2/3, 1/3)` at the copy at depth `0`, at the copied
  unit charge and equal shares.
* `DepthLimitWitness.conditioned_ne`, `DepthLimitWitness.renormalized_prob_leafDeriv_ne` — the
  base probability of `a`, divided by the sum of those of `a` and `⟨s⟩ a`, is not `2/3`: as numbers,
  and read on the two derivations. That this quotient is the value of the conditioned law is
  `DepthLimitWitness.exact_depth_limit_two` (module `ExactDepthLimit`).

## Modeling decisions

* **The copied charge.** The grow skeleton is charged by the copied unit charge, written out as the
  unit charge of the witness read through forgetting the depth and restricted to the surviving
  copies (`DepthLimitWitness.growUnit`).
* **Fixed points identify the solve.** Every solved charge is read off a nonnegative fixed point
  of the charged operator at a positive charge and positive shares, which is the from-zero solve.

## Scope

One witness at one bound; nothing general is claimed here.

## Tags

witness, depth limit, grow skeleton, solved charge, conditioning
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace DepthLimitWitness

open Skeleton GrammarCoarsening DerivationLaw

/-- **The witness skeleton** `s → a | ⟨s⟩`: one rule, the terminal production `false` and the
production `true` referencing the rule once; every cost is `0`. -/
def graph : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The multiplicities of the witness. -/
@[simp]
theorem graph_mult (R : Unit) (p : Bool) (S : Unit) : graph.mult R p S = if p then 1 else 0 :=
  rfl

/-- The witness has two productions. -/
theorem graph_n : graph.n () = 2 := Fintype.card_bool

/-- **The derivation `a`** of the witness: the terminal production. -/
def leafDeriv : graph.Derivation () :=
  .node false fun _ i => absurd i.isLt (by simp)

/-- **The derivation `⟨s⟩ a`** of the witness: the recursive production above the derivation `a`. -/
def stepDeriv : graph.Derivation () :=
  .node true fun _ _ => leafDeriv

/-- The derivation `a` of the witness has height at most one. -/
theorem height_leafDeriv_le : height leafDeriv ≤ 0 + 1 :=
  (height_node_le_succ _ _ 0).2 fun c => absurd c.2.isLt (by simp)

/-- The derivation `⟨s⟩ a` of the witness has height at most two. -/
theorem height_stepDeriv_le : height stepDeriv ≤ 1 + 1 :=
  (height_node_le_succ _ _ 1).2 fun _ => height_leafDeriv_le

/-- The derivation `⟨s⟩ a` of the witness fits below the start at depth `0` of the bound `2`. -/
theorem height_stepDeriv_add :
    height (Derivation.node true fun _ _ => leafDeriv : graph.Derivation ()) +
      ((0 : Fin 2) : ℕ) ≤ 2 :=
  height_stepDeriv_le

/-! ### The base pricing -/

/-- The production charges of the witness at the unit charge and a constant vector `w`: `1` for the
terminal production, `1 + w` for the recursive one. -/
theorem prodCharge_const (w : ℝ) (p : Bool) :
    graph.prodCharge graph.unitCharge (fun _ => w) (R := ()) p = 1 + (if p then 1 else 0) * w := by
  simp only [prodCharge, Fintype.univ_punit, Finset.sum_singleton, graph_mult, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  rfl

/-- **`Γ̄(s) = √2`** for the solved charges `Γ̄` of the witness at the unit charge and equal shares.
-/
theorem chargedLfp_eq :
    graph.chargedLfp graph.unitCharge graph.equalShares = fun _ => Real.sqrt 2 := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
      _ => one_pos)
    (fun _ _ => one_pos) ⟨fun _ => Real.sqrt_nonneg 2, fun R => ?_⟩
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  rw [chargedPhiAtShares, graph_n]
  change ((2 : ℕ) : ℝ) / ∑ p : Bool, 1 * (graph.prodCharge graph.unitCharge (fun _ => Real.sqrt 2)
    (R := ()) p)⁻¹ = Real.sqrt 2
  rw [Fintype.sum_bool, prodCharge_const, prodCharge_const]
  push_cast
  simp only [if_true, one_mul, zero_mul, add_zero, inv_one]
  have h1 : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  rw [div_eq_iff (by positivity)]
  field_simp
  nlinarith

/-- **`Γ̄(s) = √2`**, read at the rule, for the solved charges `Γ̄` of the witness at the unit
charge and equal shares. -/
theorem chargedLfp_unit :
    graph.chargedLfp graph.unitCharge graph.equalShares () = Real.sqrt 2 := by
  rw [chargedLfp_eq]

/-- **`P(a) = √2/2`** for the pricing output `P` of the witness at the unit charge and equal shares,
`a` its terminal production. -/
theorem chart_false :
    graph.chart graph.unitCharge graph.equalShares () false = Real.sqrt 2 / 2 := by
  change 1 * graph.chargedLfp graph.unitCharge graph.equalShares () /
    ((graph.n () : ℝ) * graph.prodCharge graph.unitCharge
      (graph.chargedLfp graph.unitCharge graph.equalShares) (R :=
          ()) false) = Real.sqrt 2 / 2
  rw [chargedLfp_eq, graph_n, prodCharge_const]
  simp

/-! ### The grow skeleton at the bound `2` -/

/-- The grow skeleton of the witness at the bound `2` is not refused. -/
theorem not_isGrowRefused : ¬ graph.IsGrowRefused () 2 := fun h =>
  (graph.isGrowRefused_iff ()).1 h ⟨leafDeriv, height_leafDeriv_le.trans (by norm_num)⟩

/-- The copy at depth `0` survives in the grow skeleton of the witness at the bound `2`. -/
theorem mem_reachSet_zero : (⟨(), (0 : Fin 2)⟩ : Σ _ : Unit, Fin 2) ∈
    graph.growReachSet () 2 not_isGrowRefused :=
  ((graph.depthReplicate 2).mem_keptReachSet _ _).2 .refl

/-- The production `(true, 0)` of the grow skeleton of the witness at the bound `2`: the recursive
production at its start, the copy at depth `0`. -/
noncomputable def stepProduction :
    (graph.growGrammar () 2 not_isGrowRefused).Production
      (graph.growStart () 2 not_isGrowRefused) :=
  ⟨graph.depthCopy true 0 (succ_lt_of_height_node_add_le (G := graph) true _
      height_stepDeriv_add),
    depthCopy_mem_keptProductiveMask (G := graph) (K := 2) (R := ()) true _ 0 height_stepDeriv_add⟩

/-- The copy at depth `1` survives in the grow skeleton of the witness at the bound `2`. -/
theorem mem_reachSet_one : (⟨(), (1 : Fin 2)⟩ : Σ _ : Unit, Fin 2) ∈
    graph.growReachSet () 2 not_isGrowRefused := by
  refine ((graph.depthReplicate 2).mem_keptReachSet _ _).2
    (CountFlow.UsedReaches.step CountFlow.UsedReaches.refl stepProduction.1 stepProduction.2 ?_)
  have h := graph.depthReplicate_mult_succ (R := ()) (d := 0) (by norm_num)
    (((graph.depthReplicate 2).mem_keptProductiveMask _).1 stepProduction.2).1 ()
  change (graph.depthReplicate 2).mult ⟨(), 0⟩ stepProduction.1
    ⟨(), ⟨((0 : Fin 2) : ℕ) + 1, by decide⟩⟩ ≠ 0
  rw [h]
  decide

/-- The surviving copy at depth `0` in the grow skeleton of the witness at the bound `2`. -/
def x0 : graph.GrowRule () 2 not_isGrowRefused := ⟨⟨(), 0⟩, mem_reachSet_zero⟩

/-- The surviving copy at depth `1` in the grow skeleton of the witness at the bound `2`. -/
def x1 : graph.GrowRule () 2 not_isGrowRefused := ⟨⟨(), 1⟩, mem_reachSet_one⟩

/-- Every surviving copy in the grow skeleton of the witness at the bound `2` is the one at depth
`0` or the one at depth `1`. -/
theorem growRule_cases (x : graph.GrowRule () 2 not_isGrowRefused) : x = x0 ∨ x = x1 := by
  obtain ⟨⟨u, d⟩, hx⟩ := x
  fin_cases d
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The copied unit charge on the grow skeleton of the witness at the bound `2`: every production is
charged as the production it copies, `1`. -/
noncomputable abbrev growUnit : (graph.growGrammar () 2 not_isGrowRefused).ProdFun :=
  (graph.depthReplicate 2).keptProdFun (graph.depthMask 2) (depthStart () 2)
    (isMaskProductive_of_not_isGrowRefused not_isGrowRefused)
    fun x e => graph.unitCharge x.1 (graph.depthForgetProduction e)

/-- The candidate solved charges of the grow skeleton of the witness at the bound `2`: `4/3` at
depth `0`, `1` at depth `1`. -/
noncomputable def growSolvedCharge (x : graph.GrowRule () 2 not_isGrowRefused) : ℝ :=
  if (x.1.2 : ℕ) = 0 then 4 / 3 else 1

/-- The productions of the copy at depth `0` in the grow skeleton of the witness at the bound `2`
correspond to those of the rule. -/
noncomputable def productionEquiv0 :
    (graph.growGrammar () 2 not_isGrowRefused).Production x0 ≃ Bool :=
  graph.growProductionEquivOfLt () not_isGrowRefused x0 (by decide) fun p S hS => by
    have hp : p = true := by
      cases p
      · simp at hS
      · rfl
    subst hp
    exact isMaskProductive_depthMask_of_height leafDeriv ⟨0 + 1, by norm_num⟩
      (by have := height_leafDeriv_le; simp only; omega)

/-- The candidate solved charge of the grow skeleton of the witness at the bound `2` is `4/3` at
depth `0`. -/
theorem growSolvedCharge_x0 : growSolvedCharge x0 = 4 / 3 := if_pos rfl

/-- The candidate solved charge of the grow skeleton of the witness at the bound `2` is `1` at depth
`1`. -/
theorem growSolvedCharge_x1 : growSolvedCharge x1 = 1 := if_neg (by decide)

/-- The production charges at the copy at depth `0` in the grow skeleton of the witness at the bound
`2`, at the copied unit charge and the candidate solved charges: `1` for the terminal production,
`2` for the recursive one. -/
theorem prodCharge_x0 (e : (graph.growGrammar () 2 not_isGrowRefused).Production x0) :
    (graph.growGrammar () 2 not_isGrowRefused).prodCharge growUnit growSolvedCharge e =
      1 + (if productionEquiv0 e then 1 else 0) := by
  rw [prodCharge, sum_growGrammar_mult_mul () not_isGrowRefused x0 (by decide)
    (fun _ => mem_reachSet_one) e]
  simp only [Fintype.univ_punit, Finset.sum_singleton, growSolvedCharge,
      Nat.add_one_ne_zero, if_false,
    mul_one]
  change (1 : ℝ) + ((if productionEquiv0 e then 1 else 0 : ℕ) : ℝ) = _
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The production charge at the copy at depth `1` in the grow skeleton of the witness at the bound
`2`, at the copied unit charge and the candidate solved charges, is `1`. -/
theorem prodCharge_x1 (e : (graph.growGrammar () 2 not_isGrowRefused).Production x1) :
    (graph.growGrammar () 2 not_isGrowRefused).prodCharge growUnit growSolvedCharge e = 1 := by
  rw [prodCharge]
  have h0 : ∀ S', ((graph.growGrammar () 2 not_isGrowRefused).mult x1 e S' : ℝ) *
      growSolvedCharge S' = 0 := by
    intro S'
    have hm : (graph.growGrammar () 2 not_isGrowRefused).mult x1 e S' = 0 := by
      by_contra hne
      have ht := ((graph.growProductionEquivOfLast () not_isGrowRefused x1 (by decide)) e).2 S'.1.1
      exact (depthReplicate_mult_ne_zero
        (((graph.depthReplicate 2).mem_keptProductiveMask _).1 e.2).1 hne).2 ht
    rw [hm, Nat.cast_zero, zero_mul]
  rw [Finset.sum_eq_zero fun S' _ => h0 S', add_zero]
  rfl

/-- The copy at depth `0` in the grow skeleton of the witness at the bound `2` has two productions.
-/
theorem n_x0 : (graph.growGrammar () 2 not_isGrowRefused).n x0 = 2 :=
  (Fintype.card_congr productionEquiv0).trans Fintype.card_bool

/-- The copy at depth `1` in the grow skeleton of the witness at the bound `2` has one production.
-/
theorem n_x1 : (graph.growGrammar () 2 not_isGrowRefused).n x1 = 1 :=
  (Fintype.card_congr (graph.growProductionEquivOfLast () not_isGrowRefused x1 (by decide))).trans
    (by decide)

/-- **The candidate is a nonnegative fixed point** of the charged operator on the grow skeleton of
the witness at the bound `2`, at the copied unit charge and equal shares. -/
theorem isNonnegFixedPoint_growSolvedCharge :
    (graph.growGrammar () 2 not_isGrowRefused).IsNonnegFixedPoint growUnit
      (graph.growGrammar () 2 not_isGrowRefused).equalShares growSolvedCharge := by
  refine ⟨fun x => by unfold growSolvedCharge; split_ifs <;> norm_num, fun x => ?_⟩
  rcases growRule_cases x with rfl | rfl
  · rw [chargedPhiAtShares, n_x0, growSolvedCharge_x0,
      Fintype.sum_equiv productionEquiv0 _ (fun p : Bool => (1 : ℝ) * (1 + if p then 1 else 0)⁻¹)
        (fun e => by rw [prodCharge_x0]; rfl), Fintype.sum_bool]
    norm_num
  · rw [chargedPhiAtShares, n_x1, growSolvedCharge_x1]
    simp only [prodCharge_x1]
    have hc : Fintype.card ((graph.growGrammar () 2 not_isGrowRefused).Production x1) = 1 := n_x1
    change ((1 : ℕ) : ℝ) / ∑ _e : (graph.growGrammar () 2 not_isGrowRefused).Production x1,
      (1 : ℝ) * (1 : ℝ)⁻¹ = 1
    rw [Finset.sum_const, Finset.card_univ, hc]
    norm_num

/-- **The solved charges of the grow skeleton** of the witness at the bound `2`, at the copied unit
charge and equal shares, are the candidate: `4/3` at depth `0` and `1` at depth `1`. -/
theorem growChargedLfp_eq :
    (graph.growGrammar () 2 not_isGrowRefused).chargedLfp growUnit
      (graph.growGrammar () 2 not_isGrowRefused).equalShares =
      growSolvedCharge :=
  ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
      _ => one_pos)
    (fun _ _ => one_pos) isNonnegFixedPoint_growSolvedCharge

/-- **`Γ̄((s, 1)) = 1`** for the solved charges `Γ̄` of the grow skeleton of the witness at the
bound `2`, at the copied unit charge and equal shares. -/
theorem growChargedLfp_one :
    (graph.growGrammar () 2 not_isGrowRefused).chargedLfp growUnit
      (graph.growGrammar () 2 not_isGrowRefused).equalShares
      ⟨⟨(), 1⟩, mem_reachSet_one⟩ = 1 := by
  rw [growChargedLfp_eq]
  rfl

/-- **`Γ̄((s, 0)) = 4/3`** for the solved charges `Γ̄` of the grow skeleton of the witness at the
bound `2`, at the copied unit charge and equal shares. -/
theorem growChargedLfp_zero :
    (graph.growGrammar () 2 not_isGrowRefused).chargedLfp growUnit
      (graph.growGrammar () 2 not_isGrowRefused).equalShares
      ⟨⟨(), 0⟩, mem_reachSet_zero⟩ = 4 / 3 := by
  rw [growChargedLfp_eq]
  rfl

/-- **The law `(2/3, 1/3)` at the copy at depth `0`**: in the grow skeleton of the witness at the
bound `2`, at the copied unit charge and equal shares, two distinct productions of that copy have
the probabilities `2/3` and `1/3`. In `DepthLimitWitness.growChart_terminal_law` (module
`DiversityGrowWitness`) the one priced `2/3` is the terminal production. -/
theorem growChart_law :
    ∃ p q : (graph.growGrammar () 2 not_isGrowRefused).Production ⟨⟨(), 0⟩, mem_reachSet_zero⟩,
      p ≠ q ∧
      (graph.growGrammar () 2 not_isGrowRefused).chart growUnit
        (graph.growGrammar () 2 not_isGrowRefused).equalShares
        ⟨⟨(), 0⟩, mem_reachSet_zero⟩ p = 2 / 3 ∧
      (graph.growGrammar () 2 not_isGrowRefused).chart growUnit
        (graph.growGrammar () 2 not_isGrowRefused).equalShares
        ⟨⟨(), 0⟩, mem_reachSet_zero⟩ q = 1 / 3 := by
  refine ⟨productionEquiv0.symm false, productionEquiv0.symm true, fun h => ?_, ?_, ?_⟩
  · have := congrArg productionEquiv0 h
    simp at this
  · change (graph.growGrammar () 2 not_isGrowRefused).chart growUnit
      (graph.growGrammar () 2 not_isGrowRefused).equalShares x0
      (productionEquiv0.symm false) = 2 / 3
    rw [chart_eq, pricingOutput_apply, growChargedLfp_eq, n_x0, prodCharge_x0,
      Equiv.apply_symm_apply, growSolvedCharge_x0]
    simp only [equalShares, unitCharge]
    norm_num
  · change (graph.growGrammar () 2 not_isGrowRefused).chart growUnit
      (graph.growGrammar () 2 not_isGrowRefused).equalShares x0
      (productionEquiv0.symm true) = 1 / 3
    rw [chart_eq, pricingOutput_apply, growChargedLfp_eq, n_x0, prodCharge_x0,
      Equiv.apply_symm_apply, growSolvedCharge_x0]
    simp only [equalShares, unitCharge]
    norm_num

/-- **Bounding the depth is not conditioning**: in the witness at the unit charge and equal shares,
the probability `√2/2` of the derivation `a`, divided by the sum of the probabilities `√2/2` and
`(1 − √2/2)·√2/2` of the two derivations of height at most `2`, is not `2/3`. -/
theorem conditioned_ne :
    Real.sqrt 2 / 2 / (Real.sqrt 2 / 2 + (1 - Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) ≠ 2 / 3 := by
  intro h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd : Real.sqrt 2 / 2 + (1 - Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) ≠ 0 := by nlinarith
  rw [div_eq_iff hd] at h
  nlinarith

/-- Every rule of the witness is reachable from its one rule. -/
theorem graph_isPreconditioned :
    PricedGrammars.DepthLimitWitness.graph.IsPreconditioned () :=
  fun R => by cases R; exact CountFlow.UsedReaches.refl

/-- **`P(⟨s⟩) = 1 − √2/2`** for the pricing output `P` of the witness at the unit charge and equal
shares, `⟨s⟩` its recursive production. -/
theorem chart_true : PricedGrammars.DepthLimitWitness.graph.chart
    PricedGrammars.DepthLimitWitness.graph.unitCharge
    PricedGrammars.DepthLimitWitness.graph.equalShares () Bool.true = (1 : ℝ) - √(2 : ℝ) /
    (2 : ℝ) := by
  change 1 * graph.chargedLfp graph.unitCharge graph.equalShares () /
    ((graph.n () : ℝ) * graph.prodCharge graph.unitCharge
      (graph.chargedLfp graph.unitCharge graph.equalShares) (R := ()) true) = _
  rw [chargedLfp_eq, graph_n, prodCharge_const]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h1 : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  simp only [if_true, one_mul]
  rw [div_eq_iff (by positivity)]
  push_cast
  nlinarith

/-- The probability of the derivation `a` of the witness is the entry of the rows at its terminal
production. -/
theorem prob_leafDeriv (P : graph.ProdFun) : leafDeriv.prob P = P () false :=
  Derivation.prob_node_of_mult_eq_zero P (G := graph) (R := ()) false (fun _ => rfl) _

/-- The probability of the derivation `⟨s⟩ a` of the witness is the product of the entries of the
rows at its recursive and at its terminal production. -/
theorem prob_stepDeriv (P : graph.ProdFun) : stepDeriv.prob P = P () true * P () false := by
  refine (Derivation.prob_node_const P (G := graph) (R := ()) true fun _ => leafDeriv).trans ?_
  rw [Fintype.prod_unique]
  exact congrArg (P () true * ·) ((pow_one _).trans (prob_leafDeriv P))

/-- **The renormalised base probability of `a` is not `2/3`**: under the pricing output of the
witness at the unit charge and equal shares, the probability of the derivation `a`, divided by the
sum of the probabilities of `a` and `⟨s⟩ a`, is not `2/3`. -/
theorem renormalized_prob_leafDeriv_ne :
    leafDeriv.prob (graph.chart graph.unitCharge graph.equalShares) /
      (leafDeriv.prob (graph.chart graph.unitCharge graph.equalShares) +
        stepDeriv.prob (graph.chart graph.unitCharge graph.equalShares)) ≠ 2 / 3 := by
  rw [prob_leafDeriv, prob_stepDeriv, chart_false, chart_true]
  exact conditioned_ne

end DepthLimitWitness

end PricedGrammars
