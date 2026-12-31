/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics

/-!
# The square-roots grammar

For integers `d_1, …, d_n ≥ 2` the square-roots grammar has rules `S, A_1, …, A_n`:

* `S → ⟨A_1⟩⟨A_2⟩…⟨A_n⟩`, the production written twice, at shares `(1, 1)`;
* `A_i → ⟨A_i⟩ | a`, at shares `(2 − 2/d_i, 2/d_i)`;

at the unit charge. Its least fixed point is a solved charge, with

`Γ̄(A_i) = √d_i`, `Γ̄(S) = 1 + √d_1 + ⋯ + √d_n`,

so comparing the solved charge at `S` with a number `1 + k` is comparing the sum of square roots
`√d_1 + ⋯ + √d_n` with `k`. The pricing output reads `P(a | A_i) = 1/√d_i`.

## Main definitions

* `SquareRootsGrammarWitness.graph` — the skeleton on `Fin (n + 1)`, rule `0` the start `S`, rule
  `i ≥ 1` the rule `A_i`; two productions per rule; zero cost field.
* `SquareRootsGrammarWitness.shares` — the share vector `(1, 1)` at `S`, `(2 − 2/d_i, 2/d_i)` at
  `A_i`.
* `SquareRootsGrammarWitness.sol` — the closed form `1 + Σ_i √d_i` at `S`, `√d_i` at `A_i`.

## Main results

* `SquareRootsGrammarWitness.graph_isAdmissibleGrammar` — for every `d` with every `d_i ≥ 2`,
  the grammar is admissible at the start `S` and the unit charge.
* `SquareRootsGrammarWitness.chargedLfp_eq_sol` — the least fixed point at the unit charge and
  `shares` is the closed form. Here and in the four bullets below every `d_i ≥ 2`.
* `SquareRootsGrammarWitness.chargedLfp_start` — `Γ̄(S) = 1 + Σ_{i ≥ 1} √d_i`.
* `SquareRootsGrammarWitness.chargedLfp_succ` — `Γ̄(A_i) = √d_i`.
* `SquareRootsGrammarWitness.chargedLfp_start_le_iff` — `Γ̄(S) ≤ 1 + k` exactly when
  `Σ_{i ≥ 1} √d_i ≤ k`, for every real `k`.
* `SquareRootsGrammarWitness.pricingOutput_exit` — the pricing output gives the production
  `A_i → a` the probability `1/√d_i`.

## Modeling decisions

* Rules are `Fin (n + 1)`; rule `0` is `S`. The productions of every rule are `Bool`. At `S`
  both productions reference every `A_i` (`i ≥ 1`) once and `S` not at all; at `A_i` the
  production `true` references `A_i` once (the loop) and `false` references nothing (the exit).
* The charge is the unit charge (`1` on every production); the skeleton's `cost` field is `0` and
  is never read by the charged objects.
* The family `d : ℕ → ℕ` is read at `1, …, n`; its value at `0` is never used (the shares of `S`
  are `1`). The hypothesis `∀ i, 2 ≤ d i` is taken over every index for brevity; only the
  indices `1, …, n` matter to the statements.
* The sum over `i ≥ 1` is written `∑ j : Fin (n + 1), if (j : ℕ) = 0 then 0 else √(d j)`.

## Scope

One witness family, at the unit charge and one share vector per `d`. The module proves the
identity of the solved charge with a sum of square roots and the equivalence of the two
comparisons. It states no complexity result and no reduction: the comparison of a sum of square
roots of integers with an integer is the sum-of-square-roots problem, named here only.

## Tags

solved charge, square root, sum of square roots, witness
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace SquareRootsGrammarWitness

open Skeleton

variable (n : ℕ) (d : ℕ → ℕ)

/-- **The square-roots skeleton** on `Fin (n + 1)`: at the start `S` (rule `0`) both productions
reference every other rule once; at `A_i` (`i ≥ 1`) production `true` references `A_i` once and
production `false` references nothing. The cost field is zero. -/
def graph : Skeleton (Fin (n + 1)) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult i p j := if (i : ℕ) = 0 then (if (j : ℕ) = 0 then 0 else 1)
    else (if p ∧ j = i then 1 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The shares** of the square-roots grammar: `(1, 1)` at `S`; `(2 − 2/d_i, 2/d_i)` at `A_i` for
the loop and the exit, for a family `d` of natural numbers; at `d_i = 0` that row is `(2, 0)`. -/
def shares : (graph n).ProdFun := fun i p =>
  if (i : ℕ) = 0 then 1 else
    if (show Bool from p) then 2 - 2 / (d i : ℝ) else 2 / (d i : ℝ)

/-- **The closed form of the solved charge**: `1 + Σ_{i ≥ 1} √d_i` at `S`, `√d_i` at `A_i`, for the
square-roots grammar and a family `d` of natural numbers. -/
def sol : Fin (n + 1) → ℝ := fun i =>
  if (i : ℕ) = 0 then 1 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))
  else √(d i : ℝ)

variable {n d}

/-- Every rule of the square-roots skeleton has two productions. -/
theorem graph_n (i : Fin (n + 1)) : (graph n).n i = 2 := Fintype.card_bool

/-- Every rule of the square-roots skeleton is reachable from the start `S`. -/
theorem graph_isPreconditioned : (graph n).IsPreconditioned 0 := by
  intro i
  by_cases hi : (i : ℕ) = 0
  · rw [show i = 0 from Fin.ext hi]
    exact CountFlow.UsedReaches.refl
  · refine CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (show Bool from true) trivial ?_
    simp [graph, hi]

/-- The sum `Σ_{i ≥ 1} √d_i` is nonnegative, for a family `d` of natural numbers. -/
theorem sum_sqrt_nonneg :
    0 ≤ ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then (0 : ℝ) else √(d j : ℝ)) :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

/-- The closed form is positive at every rule. Here the grammar is the square-roots grammar and
every `d_i ≥ 2`. -/
theorem sol_pos (hd : ∀ i, 2 ≤ d i) (i : Fin (n + 1)) : 0 < sol n d i := by
  unfold sol
  split_ifs with h
  · linarith [sum_sqrt_nonneg (n := n) (d := d)]
  · have : (2 : ℝ) ≤ d i := by exact_mod_cast hd i
    exact Real.sqrt_pos.2 (by linarith)

/-- The shares of the square-roots grammar form a share vector when every `d_i ≥ 2`. -/
theorem shares_isShareVector (hd : ∀ i, 2 ≤ d i) : (graph n).IsShareVector (shares n d) := by
  refine ⟨fun i p => ?_, fun i => ?_⟩
  · simp only [shares]
    have hq : (2 : ℝ) ≤ d i := by exact_mod_cast hd i
    split_ifs with h0
    · exact one_pos
    · rw [sub_pos, div_lt_iff₀ (by linarith)]
      linarith
    · positivity
  · rw [graph_n, show (∑ p : (graph n).Production i, shares n d i p)
      = shares n d i true + shares n d i false from Fintype.sum_bool _]
    by_cases h0 : (i : ℕ) = 0
    · norm_num [shares, h0]
    · simp only [shares, h0, if_false, if_true, Bool.false_eq_true]
      push_cast
      ring

/-- At the unit charge, a production of `S` in the square-roots grammar has charge
`1 + Σ_{i ≥ 1} x(A_i)`, at a vector `x`. -/
theorem prodCharge_start (x : Fin (n + 1) → ℝ) (b : Bool) :
    (graph n).prodCharge (graph n).unitCharge x (R := (0 : Fin (n + 1))) b
      = 1 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else x j) := by
  simp only [prodCharge, graph, unitCharge]
  simp only [Fin.val_zero, if_true, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
    zero_mul]

/-- At the unit charge, the loop of `A_i` in the square-roots grammar has charge `1 + x(A_i)` and
the exit has charge `1`, at a vector `x`. -/
theorem prodCharge_succ (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (hi : (i : ℕ) ≠ 0) (b : Bool) :
    (graph n).prodCharge (graph n).unitCharge x (R := i) b
      = 1 + (if b then x i else 0) := by
  simp only [prodCharge, graph, unitCharge, hi, if_false]
  cases b <;> simp

/-- **The closed form is a fixed point**: it is a nonnegative fixed point of the charged operator at
the unit charge and `shares`. Here the grammar is the square-roots grammar and every `d_i ≥ 2`. -/
theorem isNonnegFixedPoint_sol (hd : ∀ i, 2 ≤ d i) :
    (graph n).IsNonnegFixedPoint (graph n).unitCharge (shares n d) (sol n d) := by
  refine ⟨fun i => (sol_pos hd i).le, fun i => ?_⟩
  rw [chargedPhiAtShares, graph_n]
  change ((2 : ℕ) : ℝ) / ∑ p : Bool, shares n d i p *
    ((graph n).prodCharge (graph n).unitCharge (sol n d) (R := i) p)⁻¹ = sol n d i
  rw [Fintype.sum_bool]
  by_cases h0 : (i : ℕ) = 0
  · obtain rfl : i = 0 := Fin.ext h0
    rw [prodCharge_start, prodCharge_start]
    have hsum : ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else sol n d j)
        = ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ)) :=
      Finset.sum_congr rfl fun j _ => by
        by_cases hj : (j : ℕ) = 0
        · simp [hj]
        · simp [hj, sol]
    rw [hsum]
    have hpos : 0 < 1 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then (0 : ℝ) else √(d j : ℝ)) := by
      linarith [sum_sqrt_nonneg (n := n) (d := d)]
    simp only [shares, Fin.val_zero, if_true, one_mul, sol]
    field_simp
    ring
  · rw [prodCharge_succ _ _ h0, prodCharge_succ _ _ h0]
    simp only [shares, h0, if_false, if_true, add_zero, Bool.false_eq_true, sol]
    have hq2 : (2 : ℝ) ≤ d i := by exact_mod_cast hd i
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ d i by positivity)
    have hs0 : 0 < √(d i : ℝ) := Real.sqrt_pos.2 (by positivity)
    field_simp
    have hpos : (0 : ℝ) < (d i : ℝ) - 1 + (1 + √(d i : ℝ)) := by linarith
    rw [div_eq_iff hpos.ne']
    linear_combination (-2 : ℝ) * hs

/-- **The square-roots grammar is admissible** at the start `S` and the unit charge when every
`d_i ≥ 2`. -/
theorem graph_isAdmissibleGrammar (hd : ∀ i, 2 ≤ d i) :
    (graph n).IsAdmissibleGrammar 0 (graph n).unitCharge :=
  ⟨graph_isPreconditioned,
    ChargedSolveDynamics.productive_of_isNonnegFixedPoint (fun _ _ => one_pos)
      (shares_isShareVector hd) (isNonnegFixedPoint_sol hd),
    fun _ _ _ => one_pos⟩

/-- **The least fixed point is the closed form** at the unit charge and `shares`. Here the grammar
is the square-roots grammar and every `d_i ≥ 2`. -/
theorem chargedLfp_eq_sol (hd : ∀ i, 2 ≤ d i) :
    (graph n).chargedLfp (graph n).unitCharge (shares n d) = sol n d :=
  ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos)
    (shares_isShareVector hd).1 (isNonnegFixedPoint_sol hd)

/-- **The solved charge at the start is `1 + Σ_{i ≥ 1} √d_i`.** Here the grammar is the square-roots
grammar at the unit charge and the shares `shares n d`, and every `d_i ≥ 2`. -/
theorem chargedLfp_start (hd : ∀ i, 2 ≤ d i) :
    (graph n).chargedLfp (graph n).unitCharge (shares n d) 0
      = 1 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ)) := by
  rw [chargedLfp_eq_sol hd]
  simp [sol]

/-- **The solved charge at `A_i` is `√d_i`.** Here `i ≥ 1`, the grammar is the square-roots grammar
at the unit charge and the shares `shares n d`, and every `d_i ≥ 2`. -/
theorem chargedLfp_succ (hd : ∀ i, 2 ≤ d i) (i : Fin (n + 1)) (hi : (i : ℕ) ≠ 0) :
    (graph n).chargedLfp (graph n).unitCharge (shares n d) i = √(d i : ℝ) := by
  rw [chargedLfp_eq_sol hd]
  simp [sol, hi]

/-- **Comparing the solved charge is comparing a sum of square roots**: `Γ̄(S) ≤ 1 + k` exactly when
`Σ_{i ≥ 1} √d_i ≤ k`, for every real `k`. Here the grammar is the square-roots grammar at the unit
charge and the shares `shares n d`, and every `d_i ≥ 2`. -/
theorem chargedLfp_start_le_iff (hd : ∀ i, 2 ≤ d i) (k : ℝ) :
    (graph n).chargedLfp (graph n).unitCharge (shares n d) 0 ≤ 1 + k ↔
      ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ)) ≤ k := by
  rw [chargedLfp_start hd]
  constructor <;> intro h <;> linarith

/-- **The exit of `A_i` has output probability `1/√d_i`** under the pricing output at the unit
charge, `shares` and the solved charge. Here `i ≥ 1`, the grammar is the square-roots grammar and
every `d_i ≥ 2`. -/
theorem pricingOutput_exit (hd : ∀ i, 2 ≤ d i) (i : Fin (n + 1)) (hi : (i : ℕ) ≠ 0) :
    (graph n).pricingOutput (graph n).unitCharge (shares n d)
        ((graph n).chargedLfp (graph n).unitCharge (shares n d)) i
        (show (graph n).Production i from false) = 1 / √(d i : ℝ) := by
  rw [pricingOutput_apply, prodCharge_succ _ _ hi, chargedLfp_succ hd i hi, graph_n]
  have hq2 : (2 : ℝ) ≤ d i := by exact_mod_cast hd i
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ d i by positivity)
  have hs0 : 0 < √(d i : ℝ) := Real.sqrt_pos.2 (by positivity)
  simp only [shares, hi, if_false, Bool.false_eq_true, add_zero]
  field_simp
  rw [hs]
  ring

end SquareRootsGrammarWitness

end PricedGrammars
