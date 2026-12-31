/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.RecursiveMarkovChain
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.RecursiveMarkovChainNoReturn

/-!
# A recursive Markov chain with two outlets

One routine with the inlet `e`, the outlets `x₁`, `x₂` and the call vertices `c`, `c₂` (the
vertices `0, 3, 4, 1, 2` of `Fin 5`): from `e` the run steps to `c`, `x₁`, `x₂` with probabilities
`2/3`, `1/6`, `1/6`; `c` calls `e` and continues at `c₂` when the call returns by `x₁` and at `x₁`
when it returns by `x₂`; `c₂` calls `e` and continues at the outlet the call returned by. The
outcome table at `(c, x₁)` has the two productions `⟨(e, x₁)⟩⟨(c₂, x₁)⟩` and
`⟨(e, x₂)⟩⟨(x₁, x₁)⟩`, each of weight one: a row summing to two. With `uᵢ := ot(e, xᵢ)` the chain's
equations are `u₁ = 1/6 + (2/3)(u₁² + u₂)` and `u₂ = 1/6 + (2/3)u₁u₂`, whose least solution is
`u₁ = 1/2`, `u₂ = 1/4`; the other root `u₁ = (5 − √5)/4`, `u₂ = (√5 − 1)/4` (with `u₁ + u₂ = 1`) is
another fixed point. The outcome probabilities are `(1/2, 1/4, 1/4)` at `e`, `(1/2, 1/8, 3/8)` at
`c` and `(1/2, 1/4, 1/4)` at `c₂` on `(x₁, x₂, nr)`. Conditioned on its outlet the chain has the
rows `(2/3, 1/3)` at `(e, x₁)`, `(1/2, 1/2)` at `(c, x₁)`, `1` at `(c₂, x₁)`, `(1/3, 2/3)` at
`(e, x₂)` and `1` at `(c, x₂)` and `(c₂, x₂)`. The kernel of the no-return line has
`nk(e, c) = 1`, `nk(c, e) = 2/3`, `nk(c, c₂) = 1/3`, `nk(c₂, e) = 1`: irreducible on
`{e, c, c₂}`, with the invariant law `(3/7, 3/7, 1/7)`.

## Main definitions

* `RecursiveMarkovChain.TwoOutletWitness.chain` — the chain.
* `RecursiveMarkovChain.TwoOutletWitness.outletVector` — the table of the outcome probabilities
  at the outlet outcomes (zero at no return).

## Main results

* `RecursiveMarkovChain.TwoOutletWitness.tsum_outcomeTable_call` — a row of the outcome table
  summing to two.
* `RecursiveMarkovChain.TwoOutletWitness.outcomeTotal_equations`,
  `RecursiveMarkovChain.TwoOutletWitness.outcomeTotal_entry` — the chain's equations and their
  least solution `(1/2, 1/4)` at `e`.
* `RecursiveMarkovChain.TwoOutletWitness.other_fixed_point` — the cubic's roots and the second
  fixed point.
* `RecursiveMarkovChain.TwoOutletWitness.outcomeProb_values` — the outcome probabilities at `e`,
  `c`, `c₂`; no return has probability `1/4` from `e`.
* `RecursiveMarkovChain.TwoOutletWitness.conditioned_rows` — the chain conditioned on its outlet.
* `RecursiveMarkovChain.TwoOutletWitness.noReturnKernel_values`,
  `RecursiveMarkovChain.TwoOutletWitness.noReturnKernel_line` — the kernel of the no-return line,
  its irreducibility on `{e, c, c₂}` and its invariant law.

## Modeling decisions

* The vertices are `Fin 5` (`e = 0`, `c = 1`, `c₂ = 2`, `x₁ = 3`, `x₂ = 4`) in one routine
  (`Unit`); the row of `e` has `ℝ≥0` entries, and the values are stated as `ℝ≥0` numbers read in
  `[0, ∞]`.
* The rows conditioned on the outlet are stated as the rows of the outcome table conditioned by
  its tree total (`CountableSkeleton.fixedPointDualRows` at `RecursiveMarkovChain.outcomeTotal`);
  on the outlet part they are the outcome law's rows
  (`RecursiveMarkovChain.outcomeLaw_rows_of_ne_none`).
* The second fixed point is stated through the chain's two equations at `e` in `ℝ`.

## Scope

* Values of this one chain only: a witness.
* Not stated here: the expected sizes `26` and `17` of the chain conditioned on `x₁`, resp. `x₂`;
  the recurrence of the kernel of the no-return line on `{e, c, c₂}` (only irreducibility and
  the invariant law); that the returned call between a line step from `c` to `c₂` ends at `x₁`.

## Tags

witness, recursive Markov chain, outcome probabilities, conditioned law, no-return line
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace TwoOutletWitness

open CountableSkeleton

/-- The kinds of the two-outlet chain: `e` ordinary, `c` and `c₂` call vertices, `x₁` and `x₂`
outlets. -/
def kindOf : Fin 5 → VertexKind := ![.ordinary, .call, .call, .outlet, .outlet]

/-- The row of `e` in the two-outlet chain: `c`, `x₁`, `x₂` with probabilities `2/3`, `1/6`, `1/6`.
-/
def entryRow : PMF (Fin 5) :=
  PMF.ofFintype (fun v => ((![0, 2 / 3, 0, 1 / 6, 1 / 6] : Fin 5 → ℝ≥0) v : ℝ≥0∞)) (by
    rw [Fin.sum_univ_five]
    change ((0 : ℝ≥0) : ℝ≥0∞) + ((2 / 3 : ℝ≥0) : ℝ≥0∞) + ((0 : ℝ≥0) : ℝ≥0∞) +
      ((1 / 6 : ℝ≥0) : ℝ≥0∞) + ((1 / 6 : ℝ≥0) : ℝ≥0∞) = 1
    norm_cast
    norm_num)

/-- **The two-outlet chain**: one routine with inlet `e = 0`, call vertices `c = 1`, `c₂ = 2` and
outlets `x₁ = 3`, `x₂ = 4`; `e` steps to `c`, `x₁`, `x₂` with probabilities `2/3`, `1/6`, `1/6`; `c`
calls `e` and returns to `c₂` from `x₁` and to `x₁` from `x₂`; `c₂` calls `e` and returns to the
outlet it came back by. -/
def chain : RecursiveMarkovChain (Fin 5) Unit where
  routine _ := ()
  kind := kindOf
  transition _ := entryRow
  inlet _ := 0
  returnVertex c x := if c = 1 then (if x = 3 then 2 else 3) else x
  transition_routine _ _ _ _ := rfl
  returnVertex_routine _ _ _ _ _ := rfl

theorem entryRow_apply (v : Fin 5) :
    entryRow v = ((![0, 2 / 3, 0, 1 / 6, 1 / 6] : Fin 5 → ℝ≥0) v : ℝ≥0∞) := rfl

theorem mem_outlets_iff {r : Unit} {x : Fin 5} : x ∈ chain.outlets r ↔ x = 3 ∨ x = 4 := by
  change kindOf x = .outlet ∧ () = r ↔ _
  fin_cases x <;> simp [kindOf]

/-- A sum over the outlets of the routine of the two-outlet chain is the sum at `x₁` and `x₂`. -/
theorem tsum_outlets (r : Unit) (f : Fin 5 → ℝ≥0∞) :
    ∑' x : chain.outlets r, f x = f 3 + f 4 := by
  rw [tsum_subtype (chain.outlets r) f, tsum_fintype, Fin.sum_univ_five]
  have h0 : ∀ x : Fin 5, ¬(x = 3 ∨ x = 4) → x ∉ chain.outlets r :=
    fun x hx h => hx (mem_outlets_iff.1 h)
  rw [Set.indicator_of_notMem (h0 0 (by decide)), Set.indicator_of_notMem (h0 1 (by decide)),
    Set.indicator_of_notMem (h0 2 (by decide)),
    Set.indicator_of_mem (mem_outlets_iff.2 (Or.inl rfl)),
    Set.indicator_of_mem (mem_outlets_iff.2 (Or.inr rfl)), zero_add, zero_add, zero_add]

/-- Every `x₁`/`x₂`/no-return option is an outcome of every vertex of the two-outlet chain. -/
theorem isOutcome_iff (v : Fin 5) (o : Option (Fin 5)) :
    chain.IsOutcome v o ↔ o = none ∨ o = some 3 ∨ o = some 4 := by
  cases o with
  | none => simp [IsOutcome]
  | some x =>
    simp only [IsOutcome]
    rw [mem_outlets_iff]
    simp

/-! ### The outcome probabilities -/

/-- The outcome probabilities of returning by `x₁` in the two-outlet chain: `1/2` at `e`, `c`, `c₂`;
one at `x₁`. -/
def returnByFirst : Fin 5 → ℝ≥0 := ![1 / 2, 1 / 2, 1 / 2, 1, 0]

/-- The outcome probabilities of returning by `x₂` in the two-outlet chain: `1/4` at `e`, `1/8` at
`c`, `1/4` at `c₂`; one at `x₂`. -/
def returnBySecond : Fin 5 → ℝ≥0 := ![1 / 4, 1 / 8, 1 / 4, 0, 1]

/-- The table of the outcome probabilities of the two-outlet chain at the outlet outcomes, zero at
no return and off the outlets. -/
def outletTable (v : Fin 5) : Option (Fin 5) → ℝ≥0
  | none => 0
  | some x => if x = 3 then returnByFirst v else if x = 4 then returnBySecond v else 0

/-- The table of the outcome probabilities of the two-outlet chain, read on the pairs. -/
def outletVector (R : chain.OutcomePair) : ℝ≥0∞ := outletTable R.1.1 R.1.2

theorem outletVector_pair (w : Fin 5) (o : Option (Fin 5)) :
    outletVector (chain.pair w o) = outletTable w o := by
  unfold pair outletVector
  split_ifs with h
  · rfl
  · cases o with
    | none => rfl
    | some x =>
      rw [isOutcome_iff] at h
      simp only [reduceCtorEq, Option.some.injEq, false_or, not_or] at h
      simp [outletTable, h.1, h.2]

/-- **The two-outlet chain's table of outcome probabilities is a fixed point** of the tree system of
the outcome table. -/
theorem generatingMap_outletVector :
    chain.outcomeSkeleton.generatingMap chain.outcomeTable outletVector = outletVector := by
  funext R
  obtain ⟨⟨v, o⟩, h⟩ := R
  have h' : o = none ∨ o = some 3 ∨ o = some 4 := (isOutcome_iff v o).1 h
  fin_cases v
  · rw [generatingMap_outcomeTable_ordinary rfl, tsum_fintype, Fin.sum_univ_five]
    simp only [outletVector_pair]
    rcases h' with rfl | rfl | rfl
    · simp only [Fin.zero_eta, Fin.isValue, outletTable, ENNReal.coe_zero, mul_zero, add_zero,
        outletVector]
    · simp only [chain, Fin.isValue, Fin.zero_eta, entryRow_apply, Matrix.cons_val_zero,
        outletTable, ↓reduceIte, returnByFirst, Matrix.cons_val_one, Matrix.cons_val, outletVector]
      norm_cast
      norm_num
    · simp only [chain, Fin.isValue, Fin.zero_eta, entryRow_apply, Matrix.cons_val_zero,
        outletTable, Fin.reduceEq, ↓reduceIte, returnBySecond, Matrix.cons_val_one, Matrix.cons_val,
        outletVector]
      norm_cast
      norm_num
  · rw [generatingMap_outcomeTable_call rfl]
    dsimp only
    rw [tsum_outlets _ fun y => outletVector (chain.pair (chain.inlet _) (some y)) *
      outletVector (chain.pair (chain.returnVertex _ y) o)]
    simp only [outletVector_pair]
    rcases h' with rfl | rfl | rfl
    · simp only [↓reduceIte, outletTable, ENNReal.coe_zero, Fin.isValue, chain, Fin.mk_one,
        mul_zero, Fin.reduceEq, add_zero, outletVector]
    · simp only [Fin.isValue, reduceCtorEq, ↓reduceIte, outletTable, returnByFirst, chain,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val, Fin.reduceEq, returnBySecond, zero_add,
        outletVector, Matrix.cons_val_one]
      norm_cast
      norm_num
    · simp only [Fin.isValue, reduceCtorEq, ↓reduceIte, outletTable, returnByFirst, chain,
        Fin.mk_one, Matrix.cons_val_zero, Fin.reduceEq, returnBySecond, Matrix.cons_val, zero_add,
        outletVector, Matrix.cons_val_one]
      norm_cast
      norm_num
  · rw [generatingMap_outcomeTable_call rfl]
    dsimp only
    rw [tsum_outlets _ fun y => outletVector (chain.pair (chain.inlet _) (some y)) *
      outletVector (chain.pair (chain.returnVertex _ y) o)]
    simp only [outletVector_pair]
    rcases h' with rfl | rfl | rfl
    · simp only [↓reduceIte, outletTable, ENNReal.coe_zero, Fin.isValue, chain, Fin.reduceFinMk,
        mul_zero, Fin.reduceEq, add_zero, outletVector]
    · simp only [Fin.isValue, reduceCtorEq, ↓reduceIte, outletTable, returnByFirst, one_div,
        chain, Fin.reduceFinMk, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        ENNReal.coe_inv, ENNReal.coe_ofNat, Fin.reduceEq, Matrix.cons_val, ENNReal.coe_one, mul_one,
        returnBySecond, ENNReal.coe_zero, mul_zero, add_zero, zero_add, outletVector]
    · simp only [Fin.isValue, reduceCtorEq, ↓reduceIte, outletTable, returnByFirst, one_div,
        chain, Fin.reduceFinMk, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        ENNReal.coe_inv, ENNReal.coe_ofNat, Fin.reduceEq, returnBySecond, Matrix.cons_val,
        ENNReal.coe_zero, mul_zero, ENNReal.coe_one, mul_one, zero_add, outletVector]
  · rw [generatingMap_outcomeTable_outlet rfl]
    rcases h' with rfl | rfl | rfl
    · simp only [Fin.reduceFinMk, Fin.isValue, reduceCtorEq, ↓reduceIte, outletVector, outletTable,
        ENNReal.coe_zero]
    · simp only [Fin.isValue, Fin.reduceFinMk, ↓reduceIte, outletVector, outletTable, returnByFirst,
        one_div, Matrix.cons_val, ENNReal.coe_one]
    · simp only [Fin.isValue, Fin.reduceFinMk, Option.some.injEq, Fin.reduceEq, ↓reduceIte,
        outletVector, outletTable, returnBySecond, one_div, Matrix.cons_val, ENNReal.coe_zero]
  · rw [generatingMap_outcomeTable_outlet rfl]
    rcases h' with rfl | rfl | rfl
    · simp only [Fin.reduceFinMk, Fin.isValue, reduceCtorEq, ↓reduceIte, outletVector, outletTable,
        ENNReal.coe_zero]
    · simp only [Fin.isValue, Fin.reduceFinMk, Option.some.injEq, Fin.reduceEq, ↓reduceIte,
        outletVector, outletTable, returnByFirst, one_div, Matrix.cons_val, ENNReal.coe_zero]
    · simp only [Fin.isValue, Fin.reduceFinMk, ↓reduceIte, outletVector, outletTable, Fin.reduceEq,
        returnBySecond, one_div, Matrix.cons_val, ENNReal.coe_one]

theorem mem_outlets_three (r : Unit) : (3 : Fin 5) ∈ chain.outlets r :=
  mem_outlets_iff.2 (Or.inl rfl)

theorem mem_outlets_four (r : Unit) : (4 : Fin 5) ∈ chain.outlets r :=
  mem_outlets_iff.2 (Or.inr rfl)

/-- The tree total of the two-outlet chain lies below the table of its outcome probabilities at the
outlets. -/
theorem outcomeTotal_le_outletVector : chain.outcomeTotal ≤ outletVector :=
  extinctionVector_le_of_generatingMap_le generatingMap_outletVector.le

/-- **The two-outlet chain's equations at `x₁` and `x₂`**: with `u_i := ot(e, x_i)`,
`ot(c₂, x_i) = u_i`, `ot(c, x₁) = u₁² + u₂`, `ot(c, x₂) = u₁u₂`, and `u₁ = (2/3)(u₁² + u₂) + 1/6`,
`u₂ = (2/3)u₁u₂ + 1/6`. -/
theorem outcomeTotal_equations :
    chain.outcomeTotal (chain.pair 2 (some 3)) = chain.outcomeTotal (chain.pair 0 (some 3)) ∧
    chain.outcomeTotal (chain.pair 2 (some 4)) = chain.outcomeTotal (chain.pair 0 (some 4)) ∧
    chain.outcomeTotal (chain.pair 1 (some 3)) = chain.outcomeTotal (chain.pair 0 (some 3)) ^ 2 +
      chain.outcomeTotal (chain.pair 0 (some 4)) ∧
    chain.outcomeTotal (chain.pair 1 (some 4)) = chain.outcomeTotal (chain.pair 0 (some 3)) *
      chain.outcomeTotal (chain.pair 0 (some 4)) ∧
    chain.outcomeTotal (chain.pair 0 (some 3)) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) *
      (chain.outcomeTotal (chain.pair 0 (some 3)) ^ 2 +
        chain.outcomeTotal (chain.pair 0 (some 4))) + ((1 / 6 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 0 (some 4)) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) *
      (chain.outcomeTotal (chain.pair 0 (some 3)) *
        chain.outcomeTotal (chain.pair 0 (some 4))) + ((1 / 6 : ℝ≥0) : ℝ≥0∞) := by
  have h33 : chain.outcomeTotal (chain.pair 3 (some 3)) = 1 := outcomeTotal_pair_self rfl
  have h44 : chain.outcomeTotal (chain.pair 4 (some 4)) = 1 := outcomeTotal_pair_self rfl
  have h34 : chain.outcomeTotal (chain.pair 3 (some 4)) = 0 :=
    outcomeTotal_outlet_of_ne (by rw [pair_fst]; rfl)
      (by rw [pair_fst, pair_snd_some (mem_outlets_four _)]; decide)
  have h43 : chain.outcomeTotal (chain.pair 4 (some 3)) = 0 :=
    outcomeTotal_outlet_of_ne (by rw [pair_fst]; rfl)
      (by rw [pair_fst, pair_snd_some (mem_outlets_three _)]; decide)
  have hc2 : ∀ x, x = 3 ∨ x = 4 → chain.outcomeTotal (chain.pair 2 (some x)) =
      chain.outcomeTotal (chain.pair 0 (some 3)) * chain.outcomeTotal (chain.pair 3 (some x)) +
        chain.outcomeTotal (chain.pair 0 (some 4)) *
          chain.outcomeTotal (chain.pair 4 (some x)) := by
    intro x hx
    rw [outcomeTotal_pair_call rfl (mem_outlets_iff.2 hx), tsum_outlets _ fun y =>
      chain.outcomeTotal (chain.pair (chain.inlet 2) (some y)) *
        chain.outcomeTotal (chain.pair (chain.returnVertex 2 y) (some x))]
    rfl
  have hc : ∀ x, x = 3 ∨ x = 4 → chain.outcomeTotal (chain.pair 1 (some x)) =
      chain.outcomeTotal (chain.pair 0 (some 3)) * chain.outcomeTotal (chain.pair 2 (some x)) +
        chain.outcomeTotal (chain.pair 0 (some 4)) *
          chain.outcomeTotal (chain.pair 3 (some x)) := by
    intro x hx
    rw [outcomeTotal_pair_call rfl (mem_outlets_iff.2 hx), tsum_outlets _ fun y =>
      chain.outcomeTotal (chain.pair (chain.inlet 1) (some y)) *
        chain.outcomeTotal (chain.pair (chain.returnVertex 1 y) (some x))]
    rfl
  have he : ∀ x, x = 3 ∨ x = 4 → chain.outcomeTotal (chain.pair 0 (some x)) =
      ((2 / 3 : ℝ≥0) : ℝ≥0∞) * chain.outcomeTotal (chain.pair 1 (some x)) +
        ((1 / 6 : ℝ≥0) : ℝ≥0∞) * chain.outcomeTotal (chain.pair 3 (some x)) +
        ((1 / 6 : ℝ≥0) : ℝ≥0∞) * chain.outcomeTotal (chain.pair 4 (some x)) := by
    intro x hx
    rw [outcomeTotal_pair_ordinary rfl (mem_outlets_iff.2 hx), tsum_fintype, Fin.sum_univ_five]
    simp only [chain, entryRow_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ENNReal.coe_zero, zero_mul, zero_add, add_zero]
  have e23 : chain.outcomeTotal (chain.pair 2 (some 3)) =
      chain.outcomeTotal (chain.pair 0 (some 3)) := by
    rw [hc2 3 (Or.inl rfl), h33, h43, mul_one, mul_zero, add_zero]
  have e24 : chain.outcomeTotal (chain.pair 2 (some 4)) =
      chain.outcomeTotal (chain.pair 0 (some 4)) := by
    rw [hc2 4 (Or.inr rfl), h34, h44, mul_one, mul_zero, zero_add]
  have e13 : chain.outcomeTotal (chain.pair 1 (some 3)) =
      chain.outcomeTotal (chain.pair 0 (some 3)) ^ 2 +
        chain.outcomeTotal (chain.pair 0 (some 4)) := by
    rw [hc 3 (Or.inl rfl), e23, h33, mul_one, sq]
  have e14 : chain.outcomeTotal (chain.pair 1 (some 4)) =
      chain.outcomeTotal (chain.pair 0 (some 3)) * chain.outcomeTotal (chain.pair 0 (some 4)) := by
    rw [hc 4 (Or.inr rfl), e24, h34, mul_zero, add_zero]
  refine ⟨e23, e24, e13, e14, ?_, ?_⟩
  · conv_lhs => rw [he 3 (Or.inl rfl), e13, h33, h43]
    rw [mul_zero, add_zero, mul_one]
  · conv_lhs => rw [he 4 (Or.inr rfl), e14, h34, h44]
    rw [mul_zero, add_zero, mul_one, add_comm (((2 / 3 : ℝ≥0) : ℝ≥0∞) * _)]

/-- **The least root** for the two-outlet chain: `ot(e, x₁) = 1/2` and `ot(e, x₂) = 1/4` (the cubic
`(2u₁ − 1)(4u₁² − 10u₁ + 5) = 0` has the least root `1/2`). -/
theorem outcomeTotal_entry :
    chain.outcomeTotal (chain.pair 0 (some 3)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 0 (some 4)) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨-, -, -, -, h1, h2⟩ := outcomeTotal_equations
  have ha : chain.outcomeTotal (chain.pair 0 (some 3)) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    refine (outcomeTotal_le_outletVector _).trans (le_of_eq ?_)
    rw [outletVector_pair]
    rfl
  have hb : chain.outcomeTotal (chain.pair 0 (some 4)) ≤ 1 :=
    outcomeTotal_pair_le_one (mem_outlets_four _)
  generalize chain.outcomeTotal (chain.pair 0 (some 3)) = a at h1 h2 ha ⊢
  generalize chain.outcomeTotal (chain.pair 0 (some 4)) = b at h1 h2 hb ⊢
  lift a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top ha
  lift b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hb
  norm_cast at h1 h2 ha ⊢
  have h1' := congrArg NNReal.toReal h1
  have h2' := congrArg NNReal.toReal h2
  have ha' : (a : ℝ) ≤ 1 / 2 := by exact_mod_cast ha
  push_cast at h1' h2'
  have a0 := a.2
  have b0 := b.2
  have hA : (a : ℝ) = 1 / 2 := by nlinarith [sq_nonneg ((a : ℝ) - 1 / 2), mul_nonneg a0 b0]
  have hB : (b : ℝ) = 1 / 4 := by rw [hA] at h2'; linarith
  exact ⟨NNReal.eq (by rw [hA]; norm_num), NNReal.eq (by rw [hB]; norm_num)⟩

/-- The tree total of the two-outlet chain on the outlet part at `e`, `c`, `c₂`. -/
theorem outcomeTotal_values :
    chain.outcomeTotal (chain.pair 0 (some 3)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 0 (some 4)) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 1 (some 3)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 1 (some 4)) = ((1 / 8 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 2 (some 3)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 2 (some 4)) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨e23, e24, e13, e14, -, -⟩ := outcomeTotal_equations
  obtain ⟨ha, hb⟩ := outcomeTotal_entry
  refine ⟨ha, hb, ?_, ?_, by rw [e23, ha], by rw [e24, hb]⟩
  · rw [e13, ha, hb]
    norm_cast
    norm_num
  · rw [e14, ha, hb]
    norm_cast
    norm_num

/-- **The outcome probabilities of the two-outlet chain**: `ot` is `(1/2, 1/4, 1/4)` at `e`,
`(1/2, 1/8, 3/8)` at `c` and `(1/2, 1/4, 1/4)` at `c₂` on `(x₁, x₂, nr)`. -/
theorem outcomeProb_values :
    chain.outcomeProb (chain.pair 0 (some 3)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeProb (chain.pair 0 (some 4)) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeProb (chain.pair 0 none) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeProb (chain.pair 1 (some 3)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeProb (chain.pair 1 (some 4)) = ((1 / 8 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeProb (chain.pair 1 none) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeProb (chain.pair 2 (some 3)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeProb (chain.pair 2 (some 4)) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeProb (chain.pair 2 none) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨h03, h04, h13, h14, h23, h24⟩ := outcomeTotal_values
  have hnone : ∀ v : Fin 5, chain.outcomeProb (chain.pair v none) =
      1 - (chain.outcomeTotal (chain.pair v (some 3)) +
        chain.outcomeTotal (chain.pair v (some 4))) := fun v => by
    rw [outcomeProb_pair_none, tsum_outlets _ fun y => chain.outcomeTotal (chain.pair v (some y))]
  simp only [outcomeProb_pair_some (mem_outlets_three _),
    outcomeProb_pair_some (mem_outlets_four _),
    hnone, h03, h04, h13, h14, h23, h24, true_and]
  refine ⟨ENNReal.sub_eq_of_eq_add (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩)
    ?_, ENNReal.sub_eq_of_eq_add (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) ?_,
    ENNReal.sub_eq_of_eq_add (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) ?_⟩ <;>
  norm_cast <;> norm_num

/-- **The other roots**: `(2u − 1)(4u² − 10u + 5) = 0` exactly at `u = 1/2` and `u = (5 ± √5)/4`;
and `u₁ = (5 − √5)/4`, `u₂ = (√5 − 1)/4` solve the two-outlet chain's equations at `e`,
`u₁ = 1/6 + (2/3)(u₁² + u₂)` and `u₂ = 1/6 + (2/3)u₁u₂`, with `u₁ + u₂ = 1`: a fixed point of the
outlet part other than the outcome probabilities
(`RecursiveMarkovChain.TwoOutletWitness.second_fixed_point`). -/
theorem other_fixed_point :
    (∀ u : ℝ, (2 * u - 1) * (4 * u ^ 2 - 10 * u + 5) = 0 ↔
      u = 1 / 2 ∨ u = (5 - Real.sqrt 5) / 4 ∨ u = (5 + Real.sqrt 5) / 4) ∧
    (5 - Real.sqrt 5) / 4 = 1 / 6 + 2 / 3 * (((5 - Real.sqrt 5) / 4) ^ 2 + (Real.sqrt 5 - 1) / 4) ∧
    (Real.sqrt 5 - 1) / 4 = 1 / 6 + 2 / 3 * ((5 - Real.sqrt 5) / 4 * ((Real.sqrt 5 - 1) / 4)) ∧
    (5 - Real.sqrt 5) / 4 + (Real.sqrt 5 - 1) / 4 = 1 ∧ (5 - Real.sqrt 5) / 4 ≠ 1 / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨fun u => ?_, by nlinarith, by nlinarith, by ring, by nlinarith⟩
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (by linarith)
    · have : (u - (5 - Real.sqrt 5) / 4) * (u - (5 + Real.sqrt 5) / 4) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> nlinarith

/-! ### The kernel of the no-return line -/

/-- A sum over the outlets of the routine of the two-outlet chain, of a function of the outlet. -/
theorem tsum_outlets_subtype (r : Unit) (f : chain.outlets r → ℝ≥0∞) :
    ∑' x, f x = f ⟨3, mem_outlets_three r⟩ + f ⟨4, mem_outlets_four r⟩ := by
  classical
  calc ∑' x, f x = ∑' x : chain.outlets r,
        (fun y => if h : y ∈ chain.outlets r then f ⟨y, h⟩ else 0) x.1 :=
        tsum_congr fun x => by
          change f x = if h : x.1 ∈ chain.outlets r then f ⟨x.1, h⟩ else 0
          rw [dif_pos x.2]
    _ = _ := tsum_outlets r (fun y => if h : y ∈ chain.outlets r then f ⟨y, h⟩ else 0)
    _ = _ := by rw [dif_pos (mem_outlets_three r), dif_pos (mem_outlets_four r)]

/-- **The kernel of the no-return line of the two-outlet chain**: `nk(e, c) = 1`, `nk(c, e) = 2/3`,
`nk(c, c₂) = 1/3`, `nk(c₂, e) = 1`. -/
theorem noReturnKernel_values :
    chain.noReturnKernel 0 1 = 1 ∧ chain.noReturnKernel 1 0 = ((2 / 3 : ℝ≥0) : ℝ≥0∞) ∧
    chain.noReturnKernel 1 2 = ((1 / 3 : ℝ≥0) : ℝ≥0∞) ∧ chain.noReturnKernel 2 0 = 1 := by
  obtain ⟨h03, h04, h0n, h13, h14, h1n, h23, h24, h2n⟩ := outcomeProb_values
  have hn3 : chain.outcomeProb (chain.pair 3 none) = 0 := outcomeProb_noReturn_outlet rfl
  have hil : ∀ c, chain.inlet c = 0 := fun _ => rfl
  have hr13 : chain.returnVertex 1 3 = 2 := rfl
  have hr14 : chain.returnVertex 1 4 = 3 := rfl
  have hr23 : chain.returnVertex 2 3 = 3 := rfl
  have hr24 : chain.returnVertex 2 4 = 4 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [noReturnKernel]
    change (entryRow 1 : ℝ≥0∞) * chain.outcomeProb (chain.pair 1 none) /
      chain.outcomeProb (chain.pair 0 none) = 1
    rw [h1n, h0n, entryRow_apply, eq_comm, ENNReal.eq_div_iff (by simp) ENNReal.coe_ne_top]
    norm_cast
    norm_num
  · have hk : chain.kind 1 = .call := rfl
    simp only [noReturnKernel, hk]
    rw [tsum_outlets_subtype]
    simp only [hil, hr13, hr14, if_true, Fin.isValue, Fin.reduceEq, if_false, add_zero]
    rw [h0n, h1n, eq_comm, ENNReal.eq_div_iff (by simp) ENNReal.coe_ne_top]
    norm_cast
    norm_num
  · have hk : chain.kind 1 = .call := rfl
    simp only [noReturnKernel, hk]
    rw [tsum_outlets_subtype]
    simp only [hil, hr13, hr14, if_true, Fin.isValue, Fin.reduceEq, if_false, add_zero, zero_add]
    rw [h03, h2n, h1n, eq_comm, ENNReal.eq_div_iff (by simp) ENNReal.coe_ne_top]
    norm_cast
    norm_num
  · have hk : chain.kind 2 = .call := rfl
    simp only [noReturnKernel, hk]
    rw [tsum_outlets_subtype]
    simp only [hil, hr23, hr24, if_true, Fin.isValue, Fin.reduceEq, if_false, add_zero]
    rw [h0n, h2n, ENNReal.div_self (by simp) ENNReal.coe_ne_top]

/-- Entries of a row summing to one vanish off a set of entries that already sums to one. -/
theorem eq_zero_of_tsum_eq_one {f : Fin 5 → ℝ≥0∞} (hf : ∑' w, f w = 1) {S : Finset (Fin 5)}
    {w : Fin 5} (hw : w ∉ S) (h : ∑ x ∈ S, f x = 1) : f w = 0 := by
  classical
  have hle : ∑ x ∈ S, f x + f w ≤ 1 := by
    rw [← hf, add_comm, ← Finset.sum_insert hw]
    exact ENNReal.sum_le_tsum _
  rw [h] at hle
  by_contra hw'
  exact absurd hle (not_le.2 (ENNReal.lt_add_right ENNReal.one_ne_top hw'))

/-- **The no-return line of the two-outlet chain on `{e, c, c₂}`**: the kernel is irreducible there
(`e → c → c₂ → e`), its other entries between these vertices vanish, and `(3/7, 3/7, 1/7)` is an
invariant law: `π(e) = π(c)·nk(c, e) + π(c₂)·nk(c₂, e)`, `π(c) = π(e)·nk(e, c)`,
`π(c₂) = π(c)·nk(c, c₂)`. -/
theorem noReturnKernel_line :
    (chain.noReturnKernel.restrict {0, 1, 2}).IsIrreducible ∧
    chain.noReturnKernel 0 0 = 0 ∧ chain.noReturnKernel 0 2 = 0 ∧
    chain.noReturnKernel 1 1 = 0 ∧ chain.noReturnKernel 2 1 = 0 ∧
    chain.noReturnKernel 2 2 = 0 ∧
    ((3 / 7 : ℝ≥0) : ℝ≥0∞) = ((3 / 7 : ℝ≥0) : ℝ≥0∞) * chain.noReturnKernel 1 0 +
      ((1 / 7 : ℝ≥0) : ℝ≥0∞) * chain.noReturnKernel 2 0 ∧
    ((3 / 7 : ℝ≥0) : ℝ≥0∞) = ((3 / 7 : ℝ≥0) : ℝ≥0∞) * chain.noReturnKernel 0 1 ∧
    ((1 / 7 : ℝ≥0) : ℝ≥0∞) = ((3 / 7 : ℝ≥0) : ℝ≥0∞) * chain.noReturnKernel 1 2 ∧
    (3 / 7 + 3 / 7 + 1 / 7 : ℝ≥0) = 1 := by
  obtain ⟨h01, h10, h12, h20⟩ := noReturnKernel_values
  obtain ⟨-, -, h0n, -, -, h1n, -, -, h2n⟩ := outcomeProb_values
  have hpos : ∀ v : Fin 5, chain.outcomeProb (chain.pair v none) ≠ 0 →
      ∑' w, chain.noReturnKernel v w = 1 := fun v hv => tsum_noReturnKernel (pos_iff_ne_zero.2 hv)
  have r0 := hpos 0 (by rw [h0n]; simp)
  have r1 := hpos 1 (by rw [h1n]; simp)
  have r2 := hpos 2 (by rw [h2n]; simp)
  have s0 : ∑ x ∈ ({1} : Finset (Fin 5)), chain.noReturnKernel 0 x = 1 := by simp [h01]
  have s1 : ∑ x ∈ ({0, 2} : Finset (Fin 5)), chain.noReturnKernel 1 x = 1 := by
    rw [Finset.sum_pair (by decide), h10, h12]
    norm_cast
    norm_num
  have s2 : ∑ x ∈ ({0} : Finset (Fin 5)), chain.noReturnKernel 2 x = 1 := by simp [h20]
  have hne : ∀ v w : Fin 5, chain.noReturnKernel v w ≠ 0 →
      chain.noReturnKernel v w ≠ 0 := fun _ _ h => h
  refine ⟨?_, eq_zero_of_tsum_eq_one r0 (by decide) s0, eq_zero_of_tsum_eq_one r0 (by decide) s0,
    eq_zero_of_tsum_eq_one r1 (by decide) s1, eq_zero_of_tsum_eq_one r2 (by decide) s2,
    eq_zero_of_tsum_eq_one r2 (by decide) s2, ?_, by rw [h01, mul_one], ?_, by norm_num⟩
  · have e01 : chain.noReturnKernel 0 1 ≠ 0 := hne 0 1 (by rw [h01]; exact one_ne_zero)
    have e12 : chain.noReturnKernel 1 2 ≠ 0 := hne 1 2 (by rw [h12]; simp)
    have e20 : chain.noReturnKernel 2 0 ≠ 0 := hne 2 0 (by rw [h20]; exact one_ne_zero)
    set a : ({0, 1, 2} : Set (Fin 5)) := ⟨0, by simp⟩
    set b : ({0, 1, 2} : Set (Fin 5)) := ⟨1, by simp⟩
    set c : ({0, 1, 2} : Set (Fin 5)) := ⟨2, by simp⟩
    have ab : chain.noReturnKernel.restrict {0, 1, 2} a b ≠ 0 := e01
    have bc : chain.noReturnKernel.restrict {0, 1, 2} b c ≠ 0 := e12
    have ca : chain.noReturnKernel.restrict {0, 1, 2} c a ≠ 0 := e20
    have hall : ∀ i : ({0, 1, 2} : Set (Fin 5)), i = a ∨ i = b ∨ i = c := by
      rintro ⟨i, hi⟩
      rcases hi with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have sgl : ∀ x y : ({0, 1, 2} : Set (Fin 5)),
        chain.noReturnKernel.restrict {0, 1, 2} x y ≠ 0 →
        Relation.TransGen (fun x y => chain.noReturnKernel.restrict {0, 1, 2} x y ≠ 0) x y :=
      fun _ _ h => Relation.TransGen.single h
    intro i j
    rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl
    · exact ((sgl a b ab).tail bc).tail ca
    · exact sgl a b ab
    · exact (sgl a b ab).tail bc
    · exact (sgl b c bc).tail ca
    · exact ((sgl b c bc).tail ca).tail ab
    · exact sgl b c bc
    · exact sgl c a ca
    · exact (sgl c a ca).tail ab
    · exact ((sgl c a ca).tail ab).tail bc
  · rw [h10, h20]
    norm_cast
    norm_num
  · rw [h12]
    norm_cast
    norm_num

/-! ### The chain conditioned on its outlet -/

/-- The pair `(v, x)` of a vertex `v` and an outlet `x ∈ {x₁, x₂}` of the two-outlet chain. -/
def outletPair (v x : Fin 5) (hx : x = 3 ∨ x = 4) : chain.OutcomePair :=
  ⟨(v, some x), (isOutcome_iff v _).2 (Or.inr (hx.imp (congrArg some) (congrArg some)))⟩

theorem outcomeTotal_outletPair (v x : Fin 5) (hx : x = 3 ∨ x = 4) :
    chain.outcomeTotal (outletPair v x hx) = chain.outcomeTotal (chain.pair v (some x)) := by
  rw [outletPair, pair_of_isOutcome]

theorem isOutcomeStep_entry (o : Option (Fin 5)) {w : Fin 5} (hw : w = 1 ∨ w = 3 ∨ w = 4) :
    chain.IsOutcomeStep 0 o (some w) := by
  change (entryRow w : ℝ≥0∞) ≠ 0
  rcases hw with rfl | rfl | rfl <;> simp [entryRow_apply]

theorem isOutcomeStep_call {c : Fin 5} (hc : chain.kind c = .call) (o : Option (Fin 5))
    {x' : Fin 5} (hx' : x' = 3 ∨ x' = 4) : chain.IsOutcomeStep c o (some x') := by
  simp only [IsOutcomeStep, hc]
  exact mem_outlets_iff.2 hx'

/-- The conditioned row of the two-outlet chain at `(e, x)` on `⟨(w, x)⟩`, for an outlet `x` and `w`
one of `c`, `x₁`, `x₂`. -/
theorem fixedPointDualRows_entry (x : Fin 5) (hx : x = 3 ∨ x = 4) {w : Fin 5}
    (hw : w = 1 ∨ w = 3 ∨ w = 4) :
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 0 x hx) ⟨some w, isOutcomeStep_entry _ hw⟩ =
      (entryRow w : ℝ≥0∞) * chain.outcomeTotal (chain.pair w (some x)) /
        chain.outcomeTotal (chain.pair 0 (some x)) := by
  have hk : chain.kind 0 = .ordinary := rfl
  have htr : chain.transition 0 = entryRow := rfl
  unfold fixedPointDualRows
  rw [outcomeTotal_outletPair]
  simp only [outcomeTable, outcomeSkeleton, outletPair, outcomeWeight, outcomeMult, hk,
    prod_single_one, htr]

/-- The conditioned row of the two-outlet chain at `(c, x)` on `⟨(e, x′)⟩⟨(rv(c, x′), x)⟩`, for a
call vertex `c` and outlets `x`, `x′`. -/
theorem fixedPointDualRows_call {c : Fin 5} (hc : chain.kind c = .call) (x : Fin 5)
    (hx : x = 3 ∨ x = 4) {x' : Fin 5} (hx' : x' = 3 ∨ x' = 4) :
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair c x hx) ⟨some x', isOutcomeStep_call hc _ hx'⟩ =
      chain.outcomeTotal (chain.pair 0 (some x')) *
        chain.outcomeTotal (chain.pair (chain.returnVertex c x') (some x)) /
        chain.outcomeTotal (chain.pair c (some x)) := by
  have hil : chain.inlet c = 0 := rfl
  unfold fixedPointDualRows
  rw [outcomeTotal_outletPair]
  simp only [outcomeTable, outcomeSkeleton, outletPair, outcomeWeight, outcomeMult, hc,
    prod_single_add_single, hil, if_pos (mem_outlets_iff.2 hx'), one_mul]

/-- **Conditioned on its outlet**: the rows of the outcome table conditioned by its tree total (the
two-outlet chain conditioned to return by `x₁`, resp. `x₂`): `(2/3, 1/3)` at `(e, x₁)` on
`(⟨(c, x₁)⟩, ⟨(x₁, x₁)⟩)`, `(1/2, 1/2)` at `(c, x₁)` and `1` at `(c₂, x₁)`; `(1/3, 2/3)` at
`(e, x₂)` on `(⟨(c, x₂)⟩, ⟨(x₂, x₂)⟩)`, and `1` at `(c, x₂)` and `(c₂, x₂)`. -/
theorem conditioned_rows :
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 0 3 (Or.inl rfl)) ⟨some 1, isOutcomeStep_entry _ (Or.inl rfl)⟩ =
      ((2 / 3 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 0 3 (Or.inl rfl)) ⟨some 3, isOutcomeStep_entry _ (Or.inr (Or.inl rfl))⟩ =
      ((1 / 3 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 1 3 (Or.inl rfl)) ⟨some 3, isOutcomeStep_call rfl _ (Or.inl rfl)⟩ =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 1 3 (Or.inl rfl)) ⟨some 4, isOutcomeStep_call rfl _ (Or.inr rfl)⟩ =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 2 3 (Or.inl rfl)) ⟨some 3, isOutcomeStep_call rfl _ (Or.inl rfl)⟩ = 1 ∧
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 0 4 (Or.inr rfl)) ⟨some 1, isOutcomeStep_entry _ (Or.inl rfl)⟩ =
      ((1 / 3 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 0 4 (Or.inr rfl)) ⟨some 4, isOutcomeStep_entry _ (Or.inr (Or.inr rfl))⟩ =
      ((2 / 3 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 1 4 (Or.inr rfl)) ⟨some 3, isOutcomeStep_call rfl _ (Or.inl rfl)⟩ = 1 ∧
    chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal
        (outletPair 2 4 (Or.inr rfl)) ⟨some 4, isOutcomeStep_call rfl _ (Or.inr rfl)⟩ = 1 := by
  obtain ⟨h03, h04, h13, h14, h23, h24⟩ := outcomeTotal_values
  have h33 : chain.outcomeTotal (chain.pair 3 (some 3)) = 1 := outcomeTotal_pair_self rfl
  have h44 : chain.outcomeTotal (chain.pair 4 (some 4)) = 1 := outcomeTotal_pair_self rfl
  have hr13 : chain.returnVertex 1 3 = 2 := rfl
  have hr14 : chain.returnVertex 1 4 = 3 := rfl
  have hr23 : chain.returnVertex 2 3 = 3 := rfl
  have hr24 : chain.returnVertex 2 4 = 4 := rfl
  have e1 : (entryRow 1 : ℝ≥0∞) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := rfl
  have e3 : (entryRow 3 : ℝ≥0∞) = ((1 / 6 : ℝ≥0) : ℝ≥0∞) := rfl
  have e4 : (entryRow 4 : ℝ≥0∞) = ((1 / 6 : ℝ≥0) : ℝ≥0∞) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fixedPointDualRows_entry 3 _ (Or.inl rfl), h13, h03, e1]
    rw [eq_comm, ENNReal.eq_div_iff (by simp) ENNReal.coe_ne_top]
    norm_cast
    norm_num
  · rw [fixedPointDualRows_entry 3 _ (Or.inr (Or.inl rfl)), h33, h03, e3]
    rw [eq_comm, ENNReal.eq_div_iff (by simp) ENNReal.coe_ne_top]
    norm_cast
    norm_num
  · rw [fixedPointDualRows_call rfl 3 _ (Or.inl rfl), hr13, h03, h23, h13]
    rw [eq_comm, ENNReal.eq_div_iff (by simp) ENNReal.coe_ne_top]
  · rw [fixedPointDualRows_call rfl 3 _ (Or.inr rfl), hr14, h04, h33, h13]
    rw [eq_comm, ENNReal.eq_div_iff (by simp) ENNReal.coe_ne_top]
    norm_cast
    norm_num
  · rw [fixedPointDualRows_call rfl 3 _ (Or.inl rfl), hr23, h03, h33, h23]
    rw [eq_comm, ENNReal.eq_div_iff (by simp) ENNReal.coe_ne_top]
  · rw [fixedPointDualRows_entry 4 _ (Or.inl rfl), h14, h04, e1]
    rw [eq_comm, ENNReal.eq_div_iff (by simp) ENNReal.coe_ne_top]
    norm_cast
    norm_num
  · rw [fixedPointDualRows_entry 4 _ (Or.inr (Or.inr rfl)), h44, h04, e4]
    rw [eq_comm, ENNReal.eq_div_iff (by simp) ENNReal.coe_ne_top]
    norm_cast
    norm_num
  · rw [fixedPointDualRows_call rfl 4 _ (Or.inl rfl), hr13, h03, h24, h14]
    rw [eq_comm, ENNReal.eq_div_iff (by simp) ENNReal.coe_ne_top]
    norm_cast
    norm_num
  · rw [fixedPointDualRows_call rfl 4 _ (Or.inr rfl), hr24, h04, h44, h24]
    rw [eq_comm, ENNReal.eq_div_iff (by simp) ENNReal.coe_ne_top]

/-- **A row summing to two**: the outcome table of the two-outlet chain at `(c, x₁)` has the two
productions `⟨(e, x₁)⟩⟨(c₂, x₁)⟩` and `⟨(e, x₂)⟩⟨(x₁, x₁)⟩`, each of weight one
(`RecursiveMarkovChain.TwoOutletWitness.outcomeTable_call_first`). -/
theorem tsum_outcomeTable_call :
    ∑' p, chain.outcomeTable (outletPair 1 3 (Or.inl rfl)) p = 2 := by
  have hk : chain.kind 1 = .call := rfl
  have hil : chain.inlet 1 = 0 := rfl
  rw [show (∑' p, chain.outcomeTable (outletPair 1 3 (Or.inl rfl)) p) =
      ∑' p : chain.outcomeSkeleton.Production (outletPair 1 3 (Or.inl rfl)),
        chain.outcomeWeight 1 (some 3) p.1 from rfl,
    tsum_outcomeProduction (R := outletPair 1 3 (Or.inl rfl)) (chain.outcomeWeight 1 (some 3))
      fun _ hs => outcomeWeight_eq_zero_of_not_isOutcomeStep hs, tsum_fintype, Fin.sum_univ_five]
  simp only [outcomeWeight, hk, hil, reduceCtorEq, if_false, mem_outlets_iff, Fin.isValue,
    Fin.reduceEq, or_self, or_false, false_or, if_true, zero_add, add_zero]
  norm_num

end TwoOutletWitness

end RecursiveMarkovChain

end PricedGrammars
