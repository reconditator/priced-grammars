/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.SquareRootsGrammarWitness
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics

/-!
# The square-roots grammar under a second start: output probabilities and sums of square roots

For integers `d_1, …, d_n ≥ 2` the square-roots grammar (`SquareRootsGrammarWitness`) has rules
`S, A_1, …, A_n` with `S → ⟨A_1⟩⋯⟨A_n⟩` (written twice, shares `(1, 1)`) and
`A_i → ⟨A_i⟩ | a` (shares `(2 − 2/d_i, 2/d_i)`), at the unit charge, and solved charge
`Γ̄(S) = 1 + Σ_i √d_i`. This module puts a second start `T` above it:

* `T → ⟨S⟩ | b`, at shares `(1, 1)`.

With `σ = √d_1 + ⋯ + √d_n`, the solved charge at `T` is `2(2 + σ)/(3 + σ)`, and the pricing output
gives the production `T → b` the probability `(2 + σ)/(3 + σ)` and the production `T → ⟨S⟩` the
probability `1/(3 + σ)`. Both are strictly monotone in `σ`, so comparing the output probabilities
of `T → b` on two such grammars is comparing their two sums of square roots.

## Main definitions

* `SquareRootsOutputWitness.graph` — the skeleton on `Option (Fin (n + 1))`: `none` is the added
  start `T`, `some i` the rule `i` of `SquareRootsGrammarWitness.graph`.
* `SquareRootsOutputWitness.shares` — the share vector `(1, 1)` at `T`, the square-roots shares
  elsewhere.
* `SquareRootsOutputWitness.sol` — the closed form `2(2 + σ)/(3 + σ)` at `T`, the square-roots
  closed form elsewhere.

## Main results

* `SquareRootsOutputWitness.graph_isAdmissibleGrammar` — for every `d` with every `d_i ≥ 2`, the
  grammar is admissible at the start `T` and the unit charge.
* `SquareRootsOutputWitness.chargedLfp_eq_sol` — the least fixed point at the unit charge and
  `shares` is the closed form; `SquareRootsOutputWitness.chargedLfp_start` reads it at `T`. Here and
  in the three bullets below every `d_i ≥ 2`.
* `SquareRootsOutputWitness.pricingOutput_stop` — `P(T → b) = (2 + σ)/(3 + σ)`.
* `SquareRootsOutputWitness.pricingOutput_pass` — `P(T → ⟨S⟩) = 1/(3 + σ)`.
* `SquareRootsOutputWitness.pricingOutput_stop_le_iff` — for two families `(n, d)` and
  `(n', d')`, the output probability of `T → b` on the first is at most that on the second exactly
  when the first sum of square roots is at most the second.

## Modeling decisions

* The rules are `Option (Fin (n + 1))`, `none` the start `T`; the productions of every rule are
  `Bool`. At `T` the production `true` references `S = some 0` once and `false` references
  nothing; at `some i` the references are those of the square-roots skeleton, and nothing
  references `T`.
* The charge is the unit charge; the skeleton's `cost` field is `0` and is never read.
* The family `d : ℕ → ℕ` is read at `1, …, n`; the hypothesis `∀ i, 2 ≤ d i` is taken over every
  index, as in `SquareRootsGrammarWitness`.
* The sum `σ` is written `∑ j : Fin (n + 1), if (j : ℕ) = 0 then 0 else √(d j)`, as there.

## Scope

One witness family, at the unit charge and one share vector per `d`. The module proves the closed
forms and the equivalence of the two comparisons; it states no complexity result and no reduction:
comparing two sums of square roots of integers is the sum-of-square-roots problem, named here
only.

## Tags

solved charge, pricing output, square root, sum of square roots, witness
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace SquareRootsOutputWitness

open Skeleton

variable (n : ℕ) (d : ℕ → ℕ)

/-- **The square-roots skeleton under a second start** on `Option (Fin (n + 1))`: at the start
`T = none` production `true` references `S = some 0` once and production `false` references
nothing; at `some i` the references are those of the square-roots skeleton. The cost field is
zero. -/
def graph : Skeleton (Option (Fin (n + 1))) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult i p j := match i, j with
    | none, none => 0
    | none, some j => if (show Bool from p) ∧ (j : ℕ) = 0 then 1 else 0
    | some _, none => 0
    | some i, some j => (SquareRootsGrammarWitness.graph n).mult i p j
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The shares** of the square-roots grammar under the second start, for a family `d` of natural
numbers: `(1, 1)` at `T`, the square-roots shares at every other rule. -/
def shares : (graph n).ProdFun := fun i p => match i with
  | none => 1
  | some i => SquareRootsGrammarWitness.shares n d i p

/-- **The closed form of the solved charge**: `2(2 + σ)/(3 + σ)` at `T`, the square-roots closed
form at every other rule, with `σ = Σ_{i ≥ 1} √d_i`, for the square-roots grammar under the second
start and a family `d` of natural numbers. -/
def sol : Option (Fin (n + 1)) → ℝ := fun i => match i with
  | none => 2 * (2 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) /
      (3 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ)))
  | some i => SquareRootsGrammarWitness.sol n d i

variable {n d}

/-- Every rule of the square-roots skeleton under the second start has two productions. -/
theorem graph_n (i : Option (Fin (n + 1))) : (graph n).n i = 2 := Fintype.card_bool

/-- Every rule of the square-roots skeleton under the second start is reachable from the start `T`.
-/
theorem graph_isPreconditioned : (graph n).IsPreconditioned none := by
  have hS : (graph n).Reach none (some 0) :=
    CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (show Bool from true) trivial
      (by simp [graph])
  intro i
  rcases i with _ | i
  · exact CountFlow.UsedReaches.refl
  by_cases hi : (i : ℕ) = 0
  · rw [show i = 0 from Fin.ext hi]
    exact hS
  · exact CountFlow.UsedReaches.step hS (show Bool from true) trivial
      (by simp [graph, SquareRootsGrammarWitness.graph, hi])

/-- The shares of the square-roots grammar under the second start form a share vector when every
`d_i ≥ 2`. -/
theorem shares_isShareVector (hd : ∀ i, 2 ≤ d i) : (graph n).IsShareVector (shares n d) := by
  have h := SquareRootsGrammarWitness.shares_isShareVector (n := n) hd
  refine ⟨fun i p => ?_, fun i => ?_⟩
  · rcases i with _ | i
    · exact one_pos
    · exact h.1 i p
  · rw [graph_n]
    rcases i with _ | i
    · change ∑ p : Bool, (1 : ℝ) = _
      norm_num
    · have h2 := h.2 i
      rw [SquareRootsGrammarWitness.graph_n] at h2
      exact h2

/-- At the unit charge, a vector `x` and a rule `some i` of the square-roots skeleton under the
second start, the charge of a production is that of the square-roots skeleton at the unit charge and
`x` read on `some`. -/
theorem prodCharge_some (x : Option (Fin (n + 1)) → ℝ) (i : Fin (n + 1)) (b : Bool) :
    (graph n).prodCharge (graph n).unitCharge x (R := some i) b
      = (SquareRootsGrammarWitness.graph n).prodCharge
          (SquareRootsGrammarWitness.graph n).unitCharge (fun j => x (some j)) (R := i) b := by
  simp only [prodCharge, unitCharge, Fintype.sum_option]
  simp [graph]

/-- At the unit charge and a vector `x`, at the start `T` of the square-roots skeleton under the
second start, the production `true` has charge `1 + x(S)` and `false` has charge `1`. -/
theorem prodCharge_none (x : Option (Fin (n + 1)) → ℝ) (b : Bool) :
    (graph n).prodCharge (graph n).unitCharge x (R := none) b
      = 1 + (if b then x (some 0) else 0) := by
  simp only [prodCharge, unitCharge, Fintype.sum_option]
  cases b <;> simp [graph]

/-- At a rule `some i` and a vector `x`, the charged operator of the square-roots grammar under the
second start, at the unit charge and `shares`, is that of the square-roots grammar at its unit
charge and shares, at `x` read on `some`. -/
theorem chargedPhiAtShares_some (x : Option (Fin (n + 1)) → ℝ) (i : Fin (n + 1)) :
    (graph n).chargedPhiAtShares (graph n).unitCharge (shares n d) x (some i)
      = (SquareRootsGrammarWitness.graph n).chargedPhiAtShares
          (SquareRootsGrammarWitness.graph n).unitCharge (SquareRootsGrammarWitness.shares n d)
          (fun j => x (some j)) i := by
  simp only [chargedPhiAtShares, graph_n, SquareRootsGrammarWitness.graph_n]
  congr 2
  funext b
  exact congrArg₂ (· * ·) rfl (congrArg (·⁻¹) (prodCharge_some x i b))

/-- The sum `σ = Σ_{i ≥ 1} √d_i` makes `3 + σ` positive, for a family `d` of natural numbers. -/
theorem three_add_sum_pos :
    0 < 3 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then (0 : ℝ) else √(d j : ℝ)) := by
  linarith [SquareRootsGrammarWitness.sum_sqrt_nonneg (n := n) (d := d)]

/-- **The closed form is a fixed point**: it is a nonnegative fixed point of the charged operator at
the unit charge and `shares`. Here the grammar is the square-roots grammar under the second start
and every `d_i ≥ 2`. -/
theorem isNonnegFixedPoint_sol (hd : ∀ i, 2 ≤ d i) :
    (graph n).IsNonnegFixedPoint (graph n).unitCharge (shares n d) (sol n d) := by
  have hσ := SquareRootsGrammarWitness.sum_sqrt_nonneg (n := n) (d := d)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rcases i with _ | i
    · exact div_nonneg (by linarith) (by linarith)
    · exact (SquareRootsGrammarWitness.sol_pos hd i).le
  rcases i with _ | i
  · rw [chargedPhiAtShares, graph_n]
    change ((2 : ℕ) : ℝ) / ∑ p : Bool, shares n d none p *
      ((graph n).prodCharge (graph n).unitCharge (sol n d) (R := none) p)⁻¹ = sol n d none
    rw [Fintype.sum_bool, prodCharge_none, prodCharge_none]
    simp only [shares, sol, SquareRootsGrammarWitness.sol, Fin.val_zero, if_true, one_mul,
      if_false, Bool.false_eq_true, add_zero, inv_one]
    have h3 : (0 : ℝ) < 3 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ)) := by
      linarith
    field_simp
    ring
  · rw [chargedPhiAtShares_some]
    exact (SquareRootsGrammarWitness.isNonnegFixedPoint_sol hd).2 i

/-- **The square-roots grammar under the second start is admissible** at the start `T` and the unit
charge when every `d_i ≥ 2`. -/
theorem graph_isAdmissibleGrammar (hd : ∀ i, 2 ≤ d i) :
    (graph n).IsAdmissibleGrammar none (graph n).unitCharge :=
  ⟨graph_isPreconditioned,
    ChargedSolveDynamics.productive_of_isNonnegFixedPoint (fun _ _ => one_pos)
      (shares_isShareVector hd) (isNonnegFixedPoint_sol hd),
    fun _ _ _ => one_pos⟩

/-- **The least fixed point is the closed form** at the unit charge and `shares`. Here the grammar
is the square-roots grammar under the second start and every `d_i ≥ 2`. -/
theorem chargedLfp_eq_sol (hd : ∀ i, 2 ≤ d i) :
    (graph n).chargedLfp (graph n).unitCharge (shares n d) = sol n d :=
  ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos)
    (shares_isShareVector hd).1 (isNonnegFixedPoint_sol hd)

/-- **The solved charge at the start `T` is `2(2 + σ)/(3 + σ)`**, `σ = Σ_{i ≥ 1} √d_i`. Here the
grammar is the square-roots grammar under the second start at the unit charge and `shares`, and
every `d_i ≥ 2`. -/
theorem chargedLfp_start (hd : ∀ i, 2 ≤ d i) :
    (graph n).chargedLfp (graph n).unitCharge (shares n d) none
      = 2 * (2 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) /
        (3 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) := by
  rw [chargedLfp_eq_sol hd]
  rfl

/-- **The production `T → b` has output probability `(2 + σ)/(3 + σ)`** under the pricing output at
the unit charge, `shares` and the solved charge, `σ = Σ_{i ≥ 1} √d_i`. Here the grammar is the
square-roots grammar under the second start and every `d_i ≥ 2`. -/
theorem pricingOutput_stop (hd : ∀ i, 2 ≤ d i) :
    (graph n).pricingOutput (graph n).unitCharge (shares n d)
        ((graph n).chargedLfp (graph n).unitCharge (shares n d)) none
        (show (graph n).Production none from false)
      = (2 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) /
        (3 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) := by
  rw [pricingOutput_apply, prodCharge_none, chargedLfp_start hd, graph_n]
  have h3 := three_add_sum_pos (n := n) (d := d)
  simp only [shares, if_false, Bool.false_eq_true, add_zero]
  field_simp
  norm_num

/-- **The production `T → ⟨S⟩` has output probability `1/(3 + σ)`** under the pricing output at the
unit charge, `shares` and the solved charge, `σ = Σ_{i ≥ 1} √d_i`. Here the grammar is the
square-roots grammar under the second start and every `d_i ≥ 2`. -/
theorem pricingOutput_pass (hd : ∀ i, 2 ≤ d i) :
    (graph n).pricingOutput (graph n).unitCharge (shares n d)
        ((graph n).chargedLfp (graph n).unitCharge (shares n d)) none
        (show (graph n).Production none from true)
      = 1 / (3 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ))) := by
  rw [pricingOutput_apply, prodCharge_none, chargedLfp_start hd, graph_n]
  have h3 := three_add_sum_pos (n := n) (d := d)
  have hσ := SquareRootsGrammarWitness.sum_sqrt_nonneg (n := n) (d := d)
  rw [if_pos rfl, chargedLfp_eq_sol hd]
  simp only [shares, sol, SquareRootsGrammarWitness.sol, Fin.val_zero, if_true]
  have h2 : (0 : ℝ) < 2 + ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ)) := by
    linarith
  field_simp
  ring

/-- **Comparing output probabilities is comparing sums of square roots.** For two families `(n, d)`
and `(n', d')` with every entry at least `2`, the output probability of `T → b` on the first
square-roots grammar under the second start, at the unit charge and `shares`, is at most that on the
second exactly when `Σ_{i ≥ 1} √d_i ≤ Σ_{i ≥ 1} √d'_i`. -/
theorem pricingOutput_stop_le_iff {n' : ℕ} {d' : ℕ → ℕ} (hd : ∀ i, 2 ≤ d i)
    (hd' : ∀ i, 2 ≤ d' i) :
    (graph n).pricingOutput (graph n).unitCharge (shares n d)
        ((graph n).chargedLfp (graph n).unitCharge (shares n d)) none
        (show (graph n).Production none from false) ≤
      (graph n').pricingOutput (graph n').unitCharge (shares n' d')
        ((graph n').chargedLfp (graph n').unitCharge (shares n' d')) none
        (show (graph n').Production none from false) ↔
      ∑ j : Fin (n + 1), (if (j : ℕ) = 0 then 0 else √(d j : ℝ)) ≤
        ∑ j : Fin (n' + 1), (if (j : ℕ) = 0 then 0 else √(d' j : ℝ)) := by
  rw [pricingOutput_stop hd, pricingOutput_stop hd']
  have h3 := three_add_sum_pos (n := n) (d := d)
  have h3' := three_add_sum_pos (n := n') (d := d')
  rw [div_le_div_iff₀ h3 h3']
  constructor <;> intro h <;> nlinarith

end SquareRootsOutputWitness

end PricedGrammars
