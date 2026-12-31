/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.FiniteRuleFloor
public import PricedGrammars.Countable.RecursiveMarkovChainOfVertexLaw
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ChargeTiltClasses
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FiniteRuleChart
import PricedGrammars.Countable.RecursiveMarkovChainConditionedTotals
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
import PricedGrammars.Countable.RecursiveMarkovChainPriced

/-!
# A witness: the priced tree finishes while the run with the priced rows need not return

A recursive Markov chain on nine vertices in two routines. Routine `A` (`true`) holds the
ordinary vertex `a = 0`, which steps to the call vertices `c₁ = 1`, `c₁′ = 2` and to its outlet
`x_A = 5`, and the call vertices `e₁ = 3`, `e₂ = 4`, which call `a`. Routine `B` (`false`) holds
the ordinary vertex `b = 6`, which steps to its outlets `x₁ = 7` and `x₂ = 8`. The calls `c₁`,
`c₁′` call `b`: `c₁` continues at `e₁` after `x₁` and at `x_A` after `x₂`, `c₁′` at `x_A` after
`x₁` and at `e₁` after `x₂`; `e₁` continues at `e₂` and `e₂` at `x_A`.

The vertex skeleton (`RecursiveMarkovChain.vertexSkeleton`) gives each call vertex one production
whose references name one outlet of the called routine, the one chosen by
`RecursiveMarkovChain.callReturnMult`; here it is `chosen`, which is `x₁` or `x₂`, and nothing in
this module fixes which. Through it one of `c₁`, `c₁′` has the production `⟨b⟩⟨e₁⟩` (two further
calls of `a` follow) and the other `⟨b⟩⟨x_A⟩`. In either case, at every charge with a per-rule
floor, some share profile prices the law `law first` (`first` says whether `chosen = x₁`): `a` steps
with `1/20` to the call whose references name `e₁`, `9/10` to the other call and `1/20` to `x_A`;
`b` steps with `1/10` to `chosen` and `9/10` to the other outlet. On the skeleton the tree of this
law has expected size `11/2` from `a`. The chain whose rows are these priced rows
(`RecursiveMarkovChain.ofVertexLaw`) continues each call at the outlet the call reaches, and there
a call of `a` makes two further calls of `a` with probability `163/200`: the return probability
`t` from `a` to `x_A` solves `t = 37/200 + (163/200)·t²`, whose least root is `37/163`.

## Main definitions

* `RecursiveMarkovChain.ChosenOutletWitness.chain` — the chain.
* `RecursiveMarkovChain.ChosenOutletWitness.chosen` — the outlet of `B` named in the references of
  the vertex skeleton.
* `RecursiveMarkovChain.ChosenOutletWitness.lawRow`, `RecursiveMarkovChain.ChosenOutletWitness.law`
  — the law of each case on the vertex skeleton.
* `RecursiveMarkovChain.ChosenOutletWitness.run` — the chain with the rows of that law.

## Main results

* `RecursiveMarkovChain.ChosenOutletWitness.returns_lt_one` — at every charge with a per-rule
  floor, whichever outlet is chosen, some share profile prices a strictly positive law whose tree
  finishes from every vertex with at most `Γ̄_sp(v)/γ_min` expected nodes and has expected size
  `11/2` from `a`, while the chain with the priced rows returns from `a` with probability
  `37/163` and fails to return with probability `126/163`.
* `RecursiveMarkovChain.ChosenOutletWitness.productive` — the vertex skeleton is productive.
* `RecursiveMarkovChain.ChosenOutletWitness.not_atMostOneOutlet` — routine `B` has two outlets.
* `RecursiveMarkovChain.ChosenOutletWitness.exists_pricedLaw_eq_law` — the law of the case of the
  chosen outlet is the priced law of a share profile, at every charge with a per-rule floor.
* `RecursiveMarkovChain.ChosenOutletWitness.expectedSize_law_zero` — its expected size from `a`.
* `RecursiveMarkovChain.ChosenOutletWitness.run_outcomeTotal_equation`,
  `RecursiveMarkovChain.ChosenOutletWitness.run_outcomeTotal_zero`,
  `RecursiveMarkovChain.ChosenOutletWitness.run_outcomeProb_zero_none` — the equation of the
  return probability from `a` and its values `37/163` and `126/163` (each case of `first`).

## Modeling decisions

* The vertices are `Fin 9` and the routines `Bool`. The chain's own rows (`1/3` each at `a`,
  `1/2` each at `b`) enter only through which steps are possible: the vertex skeleton reads
  nothing else, and the rows of the chain `run` are the priced rows read by
  `RecursiveMarkovChain.ofVertexLaw`.
* The chosen outlet is `Set.Nonempty.some` of the outlets of `B`. A statement that needs the chosen
  outlet takes the case as `first : Bool` with the hypothesis `chosen = if first then 7 else 8`; the
  headline splits on `chosen` and so holds for either value.
* The share profile is obtained from the chart onto the laws of finite expected charge
  (`CountableSkeleton.bijOn_chart_lawsOfFiniteExpectedCharge_of_finite`); it is not written out.
* Returning is read as in the outcome skeleton: the return probability from `a` to `x_A` is the
  tree total `RecursiveMarkovChain.outcomeTotal`, no return its complement
  `RecursiveMarkovChain.outcomeProb`. The same value for the run on stack configurations is
  `RecursiveMarkovChain.ChosenOutletWitness.stackRun_run_returnPaths_zero`.

## Scope

* A witness: one chain, beside the statement on the priced tree of a recursive Markov chain,
  `PricedGrammars.RecursiveMarkovChain.pricedLaw_tree_finite_of_hasChargeFloor` (applied in its
  per-rule form,
  `PricedGrammars.RecursiveMarkovChain.pricedLaw_tree_finite_of_hasPerRuleChargeFloor`).
  Every hypothesis of that statement holds here: the vertex skeleton is productive
  (`RecursiveMarkovChain.ChosenOutletWitness.productive`), the charge has a floor (from the
  per-rule floor the headline assumes), and a share profile prices the law
  (`RecursiveMarkovChain.ChosenOutletWitness.exists_pricedLaw_eq_law`). Its conclusion holds too:
  the priced tree finishes (the first clauses of
  `RecursiveMarkovChain.ChosenOutletWitness.returns_lt_one`). That conclusion is about the tree,
  not the run: the chain with the priced rows returns from `a` with probability `37/163` only
  (the last clauses of the same theorem).
* The chain is not `RecursiveMarkovChain.AtMostOneOutlet`
  (`RecursiveMarkovChain.ChosenOutletWitness.not_atMostOneOutlet`): routine `B` has two outlets.
  That is the hypothesis under which the library reads the finishing probabilities of the vertex law
  as the return probabilities
  (`RecursiveMarkovChain.extinctionVector_vertexLaw_eq_tsum_outcomeTotal`).
* Values are stated at `a` only; the expected number of visits of the run is not stated.
* Charges with a per-rule floor only (on these finitely many vertices every strictly positive
  charge has one).

## Tags

witness, recursive Markov chain, vertex skeleton, chosen outlet, share profile, priced law,
outcome probabilities
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace ChosenOutletWitness

open CountableSkeleton

/-- The kinds of the vertices of the two-outlet chain: `a = 0` and `b = 6` ordinary; `c₁ = 1`,
`c₁′ = 2`, `e₁ = 3`, `e₂ = 4` call vertices; `x_A = 5`, `x₁ = 7`, `x₂ = 8` outlets. -/
def kindOf : Fin 9 → VertexKind :=
  ![.ordinary, .call, .call, .call, .call, .outlet, .ordinary, .outlet, .outlet]

/-- The routines of the two-outlet chain: `A` (`true`) for the vertices `0` to `5`, `B` (`false`)
for `6`, `7`, `8`. -/
def routineOf (v : Fin 9) : Bool := decide (v.val < 6)

/-- The chain's own row at `a`: `1/3` to each of `c₁`, `c₁′`, `x_A`. -/
def rowA : PMF (Fin 9) :=
  PMF.ofFintype (fun v => ((![0, 1 / 3, 1 / 3, 0, 0, 1 / 3, 0, 0, 0] : Fin 9 → ℝ≥0) v : ℝ≥0∞))
    (by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_cast
      norm_num)

/-- The chain's own row at `b`: `1/2` to each of `x₁`, `x₂`. -/
def rowB : PMF (Fin 9) :=
  PMF.ofFintype (fun v => ((![0, 0, 0, 0, 0, 0, 0, 1 / 2, 1 / 2] : Fin 9 → ℝ≥0) v : ℝ≥0∞))
    (by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_cast
      norm_num)

/-- The chain's own row at `a` reaches `c₁`, `c₁′` and `x_A`, and no other vertex. -/
theorem rowA_ne_zero_iff (w : Fin 9) : rowA w ≠ 0 ↔ w = 1 ∨ w = 2 ∨ w = 5 := by
  rw [rowA, PMF.ofFintype_apply, ENNReal.coe_ne_zero]
  fin_cases w <;> simp

/-- The chain's own row at `b` reaches `x₁` and `x₂`, and no other vertex. -/
theorem rowB_ne_zero_iff (w : Fin 9) : rowB w ≠ 0 ↔ w = 7 ∨ w = 8 := by
  rw [rowB, PMF.ofFintype_apply, ENNReal.coe_ne_zero]
  fin_cases w <;> simp

/-- **The two-outlet chain**: `a` steps to `c₁`, `c₁′`, `x_A`; `b` to `x₁`, `x₂`; `c₁` and `c₁′`
call `b`, `c₁` continuing at `e₁` after `x₁` and at `x_A` after `x₂`, `c₁′` at `x_A` after `x₁` and
at `e₁` after `x₂`; `e₁` calls `a` and continues at `e₂`; `e₂` calls `a` and continues at `x_A`. -/
def chain : RecursiveMarkovChain (Fin 9) Bool where
  routine := routineOf
  kind := kindOf
  transition v := if v = 6 then rowB else rowA
  inlet v := if v = 1 ∨ v = 2 then 6 else 0
  returnVertex c x :=
    if c = 1 then (if x = 7 then 3 else 5) else if c = 2 then (if x = 8 then 3 else 5)
    else if c = 3 then 4 else 5
  transition_routine v hv v' h := by
    rcases (by decide : ∀ v, kindOf v = .ordinary → v = 0 ∨ v = 6) v hv with rfl | rfl
    · rcases (rowA_ne_zero_iff v').1 h with rfl | rfl | rfl <;> decide
    · rcases (rowB_ne_zero_iff v').1 h with rfl | rfl <;> decide
  returnVertex_routine := by decide

theorem forall_fin_nine {P : Fin 9 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) : ∀ v, P v := by
  intro v
  fin_cases v <;> assumption

theorem mem_outlets_iff {r : Bool} {x : Fin 9} :
    x ∈ chain.outlets r ↔ kindOf x = .outlet ∧ routineOf x = r := Iff.rfl

theorem outlets_true {x : Fin 9} : x ∈ chain.outlets true ↔ x = 5 := by
  rw [mem_outlets_iff]; fin_cases x <;> decide

theorem outlets_false {x : Fin 9} : x ∈ chain.outlets false ↔ x = 7 ∨ x = 8 := by
  rw [mem_outlets_iff]; fin_cases x <;> decide

/-- A sum over the outlets of routine `A` of the two-outlet chain is the value at `x_A`. -/
theorem tsum_outlets_true (f : Fin 9 → ℝ≥0∞) : ∑' x : chain.outlets true, f x = f 5 := by
  rw [tsum_subtype (chain.outlets true) f, tsum_eq_single 5]
  · exact Set.indicator_of_mem (outlets_true.2 rfl) f
  · intro x hx
    exact Set.indicator_of_notMem (fun h => hx (outlets_true.1 h)) f

/-- A sum over the outlets of routine `B` of the two-outlet chain is the sum at `x₁` and `x₂`. -/
theorem tsum_outlets_false (f : Fin 9 → ℝ≥0∞) :
    ∑' x : chain.outlets false, f x = f 7 + f 8 := by
  rw [tsum_subtype (chain.outlets false) f, tsum_fintype, ← Finset.sum_subset
    (Finset.subset_univ {7, 8}), Finset.sum_pair (by decide),
    Set.indicator_of_mem (outlets_false.2 (Or.inl rfl)),
    Set.indicator_of_mem (outlets_false.2 (Or.inr rfl))]
  intro x _ hx
  exact Set.indicator_of_notMem (fun h => hx (by
    rcases outlets_false.1 h with rfl | rfl <;> simp)) f

theorem outlets_false_nonempty : (chain.outlets false).Nonempty := ⟨7, outlets_false.2 (Or.inl rfl)⟩

/-- **Routine `B` of the two-outlet chain has two outlets**: the chain is not
`RecursiveMarkovChain.AtMostOneOutlet`. -/
theorem not_atMostOneOutlet : ¬ chain.AtMostOneOutlet := fun h =>
  absurd (h false (outlets_false.2 (Or.inl rfl)) (outlets_false.2 (Or.inr rfl))) (by decide)

/-- **The chosen outlet** of routine `B`: the outlet that the vertex skeleton names in the
references of a call of `b` (`RecursiveMarkovChain.callReturnMult`); it is `x₁` or `x₂`, and nothing
here says which. -/
def chosen : Fin 9 := outlets_false_nonempty.some

theorem chosen_cases : chosen = 7 ∨ chosen = 8 := outlets_false.1 outlets_false_nonempty.some_mem

theorem callReturnMult_one : chain.callReturnMult 1 =
    Finsupp.single (chain.returnVertex 1 chosen) 1 := by
  rw [callReturnMult, dif_pos (show (chain.outlets (chain.routine (chain.inlet 1))).Nonempty from
    outlets_false_nonempty)]
  rfl

theorem callReturnMult_two : chain.callReturnMult 2 =
    Finsupp.single (chain.returnVertex 2 chosen) 1 := by
  rw [callReturnMult, dif_pos (show (chain.outlets (chain.routine (chain.inlet 2))).Nonempty from
    outlets_false_nonempty)]
  rfl

theorem callReturnMult_three : chain.callReturnMult 3 = Finsupp.single 4 1 := by
  rw [callReturnMult, dif_pos ⟨5, outlets_true.2 rfl⟩]
  rfl

theorem callReturnMult_four : chain.callReturnMult 4 = Finsupp.single 5 1 := by
  rw [callReturnMult, dif_pos ⟨5, outlets_true.2 rfl⟩]
  rfl

/-- The steps of the vertex skeleton of the two-outlet chain: `a` to `c₁`, `c₁′`, `x_A`; `b` to
`x₁`, `x₂`; every other vertex to itself. -/
theorem isVertexStep_iff (v w : Fin 9) : chain.IsVertexStep v w ↔
    (v = 0 ∧ (w = 1 ∨ w = 2 ∨ w = 5)) ∨ (v = 6 ∧ (w = 7 ∨ w = 8)) ∨
      (v ≠ 0 ∧ v ≠ 6 ∧ w = v) := by
  have hk : kindOf v = .ordinary ↔ v = 0 ∨ v = 6 := by decide +revert
  change (kindOf v = .ordinary ∧ (if v = 6 then rowB else rowA) w ≠ 0) ∨
    (kindOf v ≠ .ordinary ∧ w = v) ↔ _
  rw [ne_eq (kindOf v), hk]
  by_cases h6 : v = 6
  · subst h6
    rw [if_pos rfl, rowB_ne_zero_iff]
    simp
  · rw [if_neg h6, rowA_ne_zero_iff]
    simp [h6]

/-! ### The two laws -/

/-- The probability of the step from `v` to `w` under the law of a case: when `first` holds (the
chosen outlet is `x₁`), `a` steps to `c₁`, `c₁′`, `x_A` with `1/20`, `9/10`, `1/20` and `b` to
`x₁`, `x₂` with `1/10`, `9/10`; otherwise `9/10`, `1/20`, `1/20` and `9/10`, `1/10`; probability
one at the single production of every other vertex. -/
def lawRow (first : Bool) (v w : Fin 9) : ℝ≥0 :=
  if v = 0 then
    (if first then ![0, 1 / 20, 9 / 10, 0, 0, 1 / 20, 0, 0, 0]
      else ![0, 9 / 10, 1 / 20, 0, 0, 1 / 20, 0, 0, 0]) w
  else if v = 6 then
    (if first then ![0, 0, 0, 0, 0, 0, 0, 1 / 10, 9 / 10]
      else ![0, 0, 0, 0, 0, 0, 0, 9 / 10, 1 / 10]) w
  else if w = v then 1 else 0

theorem lawRow_zero_one (first : Bool) : lawRow first 0 1 = if first then 1 / 20 else 9 / 10 := by
  cases first <;> rfl

theorem lawRow_zero_two (first : Bool) : lawRow first 0 2 = if first then 9 / 10 else 1 / 20 := by
  cases first <;> rfl

theorem lawRow_zero_five (first : Bool) : lawRow first 0 5 = 1 / 20 := by
  cases first <;> rfl

theorem lawRow_six_seven (first : Bool) :
    lawRow first 6 7 = if first then 1 / 10 else 9 / 10 := by
  cases first <;> rfl

theorem lawRow_six_eight (first : Bool) :
    lawRow first 6 8 = if first then 9 / 10 else 1 / 10 := by
  cases first <;> rfl

theorem lawRow_ne_zero_iff (first : Bool) (v w : Fin 9) :
    lawRow first v w ≠ 0 ↔ chain.IsVertexStep v w := by
  rw [isVertexStep_iff]
  cases first <;> fin_cases v <;> fin_cases w <;> simp [lawRow]

theorem tsum_production (first : Bool) (v : Fin 9) (f : Fin 9 → ℝ≥0∞) :
    ∑' p : chain.vertexSkeleton.Production v, (lawRow first v p.1 : ℝ≥0∞) * f p.1 =
      ∑ w, (lawRow first v w : ℝ≥0∞) * f w := by
  rw [← tsum_fintype (L := .unconditional _)]
  exact tsum_subtype_eq_of_support_subset (s := {w | chain.IsVertexStep v w})
    (f := fun w => (lawRow first v w : ℝ≥0∞) * f w) fun w hw =>
      (lawRow_ne_zero_iff first v w).1 fun h => hw (by simp [h])

theorem sum_lawRow (first : Bool) (v : Fin 9) : ∑ w, (lawRow first v w : ℝ≥0∞) = 1 := by
  rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_eq_one]
  cases first <;> fin_cases v <;> simp [lawRow, Fin.sum_univ_succ] <;> norm_num

/-- **The law of a case** on the vertex skeleton of the two-outlet chain, with the step
probabilities `lawRow`. -/
def law (first : Bool) : chain.vertexSkeleton.ProperLaw where
  productionLaw v := ⟨fun p => (lawRow first v p.1 : ℝ≥0∞), ENNReal.summable.hasSum_iff.mpr (by
    simpa using (tsum_production first v fun _ => 1).trans (by simpa using sum_lawRow first v))⟩

theorem law_rows (first : Bool) (v : Fin 9) (p : chain.vertexSkeleton.Production v) :
    (law first).rows v p = lawRow first v p.1 := rfl

theorem isPositiveLaw_law (first : Bool) : IsPositiveLaw (law first) := fun v p =>
  pos_iff_ne_zero.2 (ENNReal.coe_ne_zero.2 ((lawRow_ne_zero_iff first v p.1).2 p.2))

/-! ### The vertex skeleton: productivity and the mean step -/

theorem eq_or_eq_of_single_add_single {a b S : Fin 9}
    (h : (Finsupp.single a 1 + Finsupp.single b 1 : Fin 9 →₀ ℕ) S ≠ 0) : S = a ∨ S = b := by
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at h
  by_contra hne
  rw [not_or] at hne
  simp [Ne.symm hne.1, Ne.symm hne.2] at h

theorem eq_of_single (a S : Fin 9) (h : (Finsupp.single a 1 : Fin 9 →₀ ℕ) S ≠ 0) : S = a :=
  ((Finsupp.single_apply_ne_zero).1 h).1

/-- On the two-outlet chain, at the chosen outlet the return vertex from every vertex `c` is `e₁`,
`e₂` or `x_A`. -/
theorem returnVertex_chosen (c : Fin 9) : chain.returnVertex c chosen = 3 ∨
    chain.returnVertex c chosen = 4 ∨ chain.returnVertex c chosen = 5 := by
  rcases chosen_cases with h | h <;> rw [h] <;> fin_cases c <;> decide

/-- **The vertex skeleton of the two-outlet chain is productive.** -/
theorem productive : chain.vertexSkeleton.Productive := by
  have hout : ∀ x : Fin 9, kindOf x = .outlet → chain.vertexSkeleton.IsProductive x :=
    fun x hx => .step ⟨x, Or.inr ⟨by rw [show chain.kind x = kindOf x from rfl, hx]; decide, rfl⟩⟩
      fun S hS => by
        change chain.vertexMult x x S ≠ 0 at hS
        simp [vertexMult, show chain.kind x = .outlet from hx] at hS
  have h5 := hout 5 rfl
  have h7 := hout 7 rfl
  have h8 := hout 8 rfl
  have h0 : chain.vertexSkeleton.IsProductive 0 :=
    .step ⟨5, (isVertexStep_iff 0 5).2 (by decide)⟩ fun S hS => by
      change (Finsupp.single (5 : Fin 9) 1 : Fin 9 →₀ ℕ) S ≠ 0 at hS
      rw [eq_of_single _ _ hS]
      exact h5
  have h6 : chain.vertexSkeleton.IsProductive 6 :=
    .step ⟨7, (isVertexStep_iff 6 7).2 (by decide)⟩ fun S hS => by
      change (Finsupp.single (7 : Fin 9) 1 : Fin 9 →₀ ℕ) S ≠ 0 at hS
      rw [eq_of_single _ _ hS]
      exact h7
  have h4 : chain.vertexSkeleton.IsProductive 4 :=
    .step ⟨4, (isVertexStep_iff 4 4).2 (by decide)⟩ fun S hS => by
      change (Finsupp.single (0 : Fin 9) 1 + chain.callReturnMult 4 : Fin 9 →₀ ℕ) S ≠ 0 at hS
      rw [callReturnMult_four] at hS
      rcases eq_or_eq_of_single_add_single hS with rfl | rfl
      · exact h0
      · exact h5
  have h3 : chain.vertexSkeleton.IsProductive 3 :=
    .step ⟨3, (isVertexStep_iff 3 3).2 (by decide)⟩ fun S hS => by
      change (Finsupp.single (0 : Fin 9) 1 + chain.callReturnMult 3 : Fin 9 →₀ ℕ) S ≠ 0 at hS
      rw [callReturnMult_three] at hS
      rcases eq_or_eq_of_single_add_single hS with rfl | rfl
      · exact h0
      · exact h4
  have hr : ∀ c, chain.vertexSkeleton.IsProductive (chain.returnVertex c chosen) := fun c => by
    rcases returnVertex_chosen c with h | h | h <;> rw [h] <;> assumption
  have h1 : chain.vertexSkeleton.IsProductive 1 :=
    .step ⟨1, (isVertexStep_iff 1 1).2 (by decide)⟩ fun S hS => by
      change (Finsupp.single (6 : Fin 9) 1 + chain.callReturnMult 1 : Fin 9 →₀ ℕ) S ≠ 0 at hS
      rw [callReturnMult_one] at hS
      rcases eq_or_eq_of_single_add_single hS with rfl | rfl
      · exact h6
      · exact hr 1
  have h2 : chain.vertexSkeleton.IsProductive 2 :=
    .step ⟨2, (isVertexStep_iff 2 2).2 (by decide)⟩ fun S hS => by
      change (Finsupp.single (6 : Fin 9) 1 + chain.callReturnMult 2 : Fin 9 →₀ ℕ) S ≠ 0 at hS
      rw [callReturnMult_two] at hS
      rcases eq_or_eq_of_single_add_single hS with rfl | rfl
      · exact h6
      · exact hr 2
  intro R
  fin_cases R <;> assumption

/-- The mean step of the law of a case, through the references of the productions of the vertex
skeleton of the two-outlet chain. -/
theorem meanMatrix_smul_law_apply (first : Bool) (y : Fin 9 → ℝ≥0∞) (v : Fin 9) :
    (chain.vertexSkeleton.meanMatrix (law first).rows • y) v =
      ∑ w, (lawRow first v w : ℝ≥0∞) *
        ∑ S ∈ (chain.vertexMult v w).support, ((chain.vertexMult v w S : ℕ) : ℝ≥0∞) * y S := by
  rw [meanMatrix_smul_apply]
  exact tsum_production first v fun w =>
    ∑ S ∈ (chain.vertexMult v w).support, ((chain.vertexMult v w S : ℕ) : ℝ≥0∞) * y S

theorem meanMatrix_smul_law_of_ne (first : Bool) (y : Fin 9 → ℝ≥0∞) {v : Fin 9} (h0 : v ≠ 0)
    (h6 : v ≠ 6) : (chain.vertexSkeleton.meanMatrix (law first).rows • y) v =
      ∑ S ∈ (chain.vertexMult v v).support, ((chain.vertexMult v v S : ℕ) : ℝ≥0∞) * y S := by
  rw [meanMatrix_smul_law_apply, Finset.sum_eq_single v
    (fun w _ hw => by simp [lawRow, h0, h6, hw]) (by simp)]
  simp [lawRow, h0, h6]

/-- **The mean step of the law of a case** on the two-outlet chain, vertex by vertex. -/
theorem meanMatrix_smul_law (first : Bool) (y : Fin 9 → ℝ≥0∞) :
    (chain.vertexSkeleton.meanMatrix (law first).rows • y) 0 =
      lawRow first 0 1 * y 1 + lawRow first 0 2 * y 2 + lawRow first 0 5 * y 5 ∧
    (chain.vertexSkeleton.meanMatrix (law first).rows • y) 1 =
      y 6 + y (chain.returnVertex 1 chosen) ∧
    (chain.vertexSkeleton.meanMatrix (law first).rows • y) 2 =
      y 6 + y (chain.returnVertex 2 chosen) ∧
    (chain.vertexSkeleton.meanMatrix (law first).rows • y) 3 = y 0 + y 4 ∧
    (chain.vertexSkeleton.meanMatrix (law first).rows • y) 4 = y 0 + y 5 ∧
    (chain.vertexSkeleton.meanMatrix (law first).rows • y) 5 = 0 ∧
    (chain.vertexSkeleton.meanMatrix (law first).rows • y) 6 =
      lawRow first 6 7 * y 7 + lawRow first 6 8 * y 8 ∧
    (chain.vertexSkeleton.meanMatrix (law first).rows • y) 7 = 0 ∧
    (chain.vertexSkeleton.meanMatrix (law first).rows • y) 8 = 0 := by
  have hb : ∀ c : Fin 9, c ≠ 0 → c ≠ 6 →
      (chain.vertexSkeleton.meanMatrix (law first).rows • y) c =
        ∑ S ∈ (chain.vertexMult c c).support, ((chain.vertexMult c c S : ℕ) : ℝ≥0∞) * y S :=
    fun c h0 h6 => meanMatrix_smul_law_of_ne first y h0 h6
  have hord : ∀ v : Fin 9, chain.kind v = .ordinary →
      (chain.vertexSkeleton.meanMatrix (law first).rows • y) v = ∑ w, lawRow first v w * y w := by
    intro v hv
    rw [meanMatrix_smul_law_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [show chain.vertexMult v w = Finsupp.single w 1 by simp [vertexMult, hv],
      sum_mult_mul_single]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hord 0 rfl]
    cases first <;> simp [Fin.sum_univ_succ, lawRow, add_assoc]
  · rw [hb 1 (by decide) (by decide), show chain.vertexMult 1 1 =
      Finsupp.single 6 1 + chain.callReturnMult 1 from rfl, callReturnMult_one,
      sum_mult_mul_single_add_single]
  · rw [hb 2 (by decide) (by decide), show chain.vertexMult 2 2 =
      Finsupp.single 6 1 + chain.callReturnMult 2 from rfl, callReturnMult_two,
      sum_mult_mul_single_add_single]
  · rw [hb 3 (by decide) (by decide), show chain.vertexMult 3 3 =
      Finsupp.single 0 1 + chain.callReturnMult 3 from rfl, callReturnMult_three,
      sum_mult_mul_single_add_single]
  · rw [hb 4 (by decide) (by decide), show chain.vertexMult 4 4 =
      Finsupp.single 0 1 + chain.callReturnMult 4 from rfl, callReturnMult_four,
      sum_mult_mul_single_add_single]
  · rw [hb 5 (by decide) (by decide), show chain.vertexMult 5 5 = 0 from rfl]
    simp
  · rw [hord 6 rfl]
    cases first <;> simp [Fin.sum_univ_succ, lawRow]
  · rw [hb 7 (by decide) (by decide), show chain.vertexMult 7 7 = 0 from rfl]
    simp
  · rw [hb 8 (by decide) (by decide), show chain.vertexMult 8 8 = 0 from rfl]
    simp

/-! ### The expected size of the law of a case -/

theorem returnVertex_one_chosen {first : Bool} (hc : chosen = if first then 7 else 8) :
    chain.returnVertex 1 chosen = if first then 3 else 5 := by
  rw [hc]; cases first <;> rfl

theorem returnVertex_two_chosen {first : Bool} (hc : chosen = if first then 7 else 8) :
    chain.returnVertex 2 chosen = if first then 5 else 3 := by
  rw [hc]; cases first <;> rfl

/-- The expected sizes of the law of a case on the vertex skeleton of the two-outlet chain: `11/2`
at `a`, `17` at the call whose references name `e₁` and `4` at the other call, `14` at `e₁`, `15/2`
at `e₂`, `2` at `b`, one at every outlet. -/
def sizeValue (first : Bool) : Fin 9 → ℝ≥0 :=
  ![11 / 2, if first then 17 else 4, if first then 4 else 17, 14, 15 / 2, 1, 2, 1, 1]

theorem one_add_meanMatrix_smul_sizeValue {first : Bool} (hc : chosen = if first then 7 else 8) :
    1 + chain.vertexSkeleton.meanMatrix (law first).rows • (fun v => (sizeValue first v : ℝ≥0∞)) =
      fun v => (sizeValue first v : ℝ≥0∞) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    meanMatrix_smul_law first (fun v => (sizeValue first v : ℝ≥0∞))
  rw [returnVertex_one_chosen hc] at h1
  rw [returnVertex_two_chosen hc] at h2
  funext v
  rw [Pi.add_apply, Pi.one_apply]
  revert v
  refine forall_fin_nine ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [h0]; norm_cast; cases first <;> simp [sizeValue, lawRow] <;> norm_num
  · rw [h1]; norm_cast; cases first <;> simp [sizeValue] <;> norm_num
  · rw [h2]; norm_cast; cases first <;> simp [sizeValue] <;> norm_num
  · rw [h3]; norm_cast; simp [sizeValue]; norm_num
  · rw [h4]; norm_cast; simp [sizeValue]; norm_num
  · rw [h5]; simp [sizeValue]
  · rw [h6]; norm_cast; cases first <;> simp [sizeValue, lawRow] <;> norm_num
  · rw [h7]; simp [sizeValue]
  · rw [h8]; simp [sizeValue]

theorem expectedSize_law_le {first : Bool} (hc : chosen = if first then 7 else 8) (v : Fin 9) :
    chain.vertexSkeleton.expectedSize (law first).rows v ≤ sizeValue first v :=
  NonnegKernel.potential_le_of_le _ (one_add_meanMatrix_smul_sizeValue hc).le v

/-- **On the two-outlet chain, the expected size from `a` of the law of the case of the chosen
outlet is `11/2`.** -/
theorem expectedSize_law_zero {first : Bool} (hc : chosen = if first then 7 else 8) :
    chain.vertexSkeleton.expectedSize (law first).rows 0 = ((11 / 2 : ℝ≥0) : ℝ≥0∞) := by
  set E := chain.vertexSkeleton.expectedSize (law first).rows with hE
  have hfix : ∀ v, E v = 1 + (chain.vertexSkeleton.meanMatrix (law first).rows • E) v :=
    fun v => congrFun (NonnegKernel.potential_eq _ 1) v
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8⟩ := meanMatrix_smul_law first E
  rw [returnVertex_one_chosen hc] at k1
  rw [returnVertex_two_chosen hc] at k2
  have hfin : ∀ v, E v ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top ENNReal.coe_ne_top (expectedSize_law_le hc v)
  have hf : ∀ v, E v = ((E v).toNNReal : ℝ≥0∞) := fun v => (ENNReal.coe_toNNReal (hfin v)).symm
  set f : Fin 9 → ℝ≥0 := fun v => (E v).toNNReal with hfdef
  have hq : ∀ v, E v = (f v : ℝ≥0∞) := hf
  have q0 := hfix 0
  have q1 := hfix 1
  have q2 := hfix 2
  have q3 := hfix 3
  have q4 := hfix 4
  have q5 := hfix 5
  have q6 := hfix 6
  have q7 := hfix 7
  have q8 := hfix 8
  rw [k0] at q0
  rw [k1] at q1
  rw [k2] at q2
  rw [k3] at q3
  rw [k4] at q4
  rw [k5] at q5
  rw [k6] at q6
  rw [k7] at q7
  rw [k8] at q8
  rw [hq]
  simp only [hq] at q0 q1 q2 q3 q4 q5 q6 q7 q8
  norm_cast at q0 q1 q2 q3 q4 q5 q6 q7 q8 ⊢
  apply NNReal.eq
  have r3 := congrArg NNReal.toReal q3
  have r4 := congrArg NNReal.toReal q4
  cases first <;>
  simp only [Fin.isValue, lawRow, ↓reduceIte, Bool.false_eq_true, Nat.succ_eq_add_one,
    Nat.reduceAdd, one_div, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, add_zero,
    Nat.cast_one, Fin.reduceEq] at q0 q1 q2 q5 q6 q7 q8 <;>
  have r0 := congrArg NNReal.toReal q0 <;>
  have r1 := congrArg NNReal.toReal q1 <;>
  have r2 := congrArg NNReal.toReal q2 <;>
  have r5 := congrArg NNReal.toReal q5 <;>
  have r6 := congrArg NNReal.toReal q6 <;>
  have r7 := congrArg NNReal.toReal q7 <;>
  have r8 := congrArg NNReal.toReal q8 <;>
  push_cast at r0 r1 r2 r3 r4 r5 r6 r7 r8 ⊢ <;>
  linarith

/-! ### Every charge with a per-rule floor prices the law of a case -/

theorem finite_production (v : Fin 9) : Finite (chain.vertexSkeleton.Production v) :=
  (inferInstance : Finite {w // chain.IsVertexStep v w})

theorem exists_charge_le (γ : ∀ v, chain.vertexSkeleton.Production v → ℝ≥0) :
    ∃ C : ℝ≥0, ∀ v p, γ v p ≤ C := by
  have := finite_production
  obtain ⟨C, hC⟩ :=
    Finite.exists_le (fun x : Σ v, chain.vertexSkeleton.Production v => γ x.1 x.2)
  exact ⟨C, fun v p => hC ⟨v, p⟩⟩

/-- The law of the case of the chosen outlet on the two-outlet chain has finite expected charge at
every charge. -/
theorem law_mem_lawsOfFiniteExpectedCharge {first : Bool} (hc : chosen = if first then 7 else 8)
    (γ : ∀ v, chain.vertexSkeleton.Production v → ℝ≥0) :
    law first ∈ chain.vertexSkeleton.lawsOfFiniteExpectedCharge γ := by
  obtain ⟨C, hC⟩ := exists_charge_le γ
  refine ⟨isPositiveLaw_law first, fun v => ne_top_of_le_ne_top ?_
    (expectedCharge_le_mul_expectedSize (law first) hC v)⟩
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (expectedSize_law_le hc v))

/-- At every charge with a per-rule floor, some share profile prices the law of the case of the
chosen outlet on the two-outlet chain. -/
theorem exists_pricedLaw_eq_law {first : Bool} (hc : chosen = if first then 7 else 8)
    {γ : ∀ v, chain.vertexSkeleton.Production v → ℝ≥0}
    (hfl : chain.vertexSkeleton.HasPerRuleChargeFloor γ) :
    ∃ sp, ∃ hsp : chain.vertexSkeleton.IsShareProfile sp,
      (isSolvedCharge_chargedLfp_of_hasChargeFloor productive hsp
        hfl.hasChargeFloor_of_finite).pricedLaw = law first := by
  obtain ⟨m, hm, hchart⟩ := (bijOn_chart_lawsOfFiniteExpectedCharge_of_finite productive hfl).surjOn
    ⟨law first, law_mem_lawsOfFiniteExpectedCharge hc γ, rfl⟩
  refine ⟨m, hm, ProperLaw.rows_injective ?_⟩
  rw [IsSolvedCharge.pricedLaw_rows]
  exact hchart

/-! ### The chain with the rows of the law of a case -/

/-- **The two-outlet chain with the rows of the law of a case**: `chain` read from `law first`
(`RecursiveMarkovChain.ofVertexLaw`). -/
def run (first : Bool) : RecursiveMarkovChain (Fin 9) Bool := chain.ofVertexLaw (law first)

theorem run_transition (first : Bool) {v : Fin 9} (hv : chain.kind v = .ordinary) (w : Fin 9) :
    (run first).transition v w = lawRow first v w := by
  by_cases h : chain.IsVertexStep v w
  · exact ofVertexLaw_transition_ordinary (law first) hv ⟨w, h⟩
  · have h0 : lawRow first v w = 0 := not_not.1 fun h' => h ((lawRow_ne_zero_iff first v w).1 h')
    rw [h0, ENNReal.coe_zero]
    by_contra hne
    exact h ((isVertexStep_ofVertexLaw_iff (law first) (isPositiveLaw_law first) v w).1
      (Or.inl ⟨hv, hne⟩))

theorem sum_lawRow_zero (first : Bool) (g : Fin 9 → ℝ≥0∞) :
    ∑ w, (lawRow first 0 w : ℝ≥0∞) * g w =
      lawRow first 0 1 * g 1 + lawRow first 0 2 * g 2 + lawRow first 0 5 * g 5 := by
  cases first <;> simp [Fin.sum_univ_succ, lawRow, add_assoc]

theorem sum_lawRow_six (first : Bool) (g : Fin 9 → ℝ≥0∞) :
    ∑ w, (lawRow first 6 w : ℝ≥0∞) * g w = lawRow first 6 7 * g 7 + lawRow first 6 8 * g 8 := by
  cases first <;> simp [Fin.sum_univ_succ, lawRow]

theorem tsum_run_transition (first : Bool) {v : Fin 9} (hv : chain.kind v = .ordinary)
    (g : Fin 9 → ℝ≥0∞) :
    ∑' w, (run first).transition v w * g w = ∑ w, (lawRow first v w : ℝ≥0∞) * g w := by
  rw [tsum_fintype]
  exact Finset.sum_congr rfl fun w _ => by rw [run_transition first hv]

theorem tsum_run_outlets_true (first : Bool) (f : Fin 9 → ℝ≥0∞) :
    ∑' x : (run first).outlets true, f x = f 5 := tsum_outlets_true f

theorem tsum_run_outlets_false (first : Bool) (f : Fin 9 → ℝ≥0∞) :
    ∑' x : (run first).outlets false, f x = f 7 + f 8 := tsum_outlets_false f

theorem run_mem_outlets_true (first : Bool) : (5 : Fin 9) ∈ (run first).outlets true :=
  outlets_true.2 rfl

theorem run_mem_outlets_false (first : Bool) {x : Fin 9} (hx : x = 7 ∨ x = 8) :
    x ∈ (run first).outlets false :=
  outlets_false.2 hx

/-- **The equation of the two-outlet chain with the rows of the law of a case at `x_A`**: with `t`
the tree total from `a` at `x_A`, `u₁`, `u₂` the row of `b` at `x₁`, `x₂` and `α`, `β`, `1/20` the
row of `a` at `c₁`, `c₁′`, `x_A`, `t = α·(u₁t² + u₂) + β·(u₁ + u₂t²) + 1/20`, in either case. -/
theorem run_outcomeTotal_equation (first : Bool) :
    (run first).outcomeTotal ((run first).pair 0 (some 5)) =
      lawRow first 0 1 * (lawRow first 6 7 *
          (run first).outcomeTotal ((run first).pair 0 (some 5)) ^ 2 + lawRow first 6 8) +
        lawRow first 0 2 * (lawRow first 6 7 + lawRow first 6 8 *
          (run first).outcomeTotal ((run first).pair 0 (some 5)) ^ 2) + lawRow first 0 5 := by
  set 𝔯 := run first with h𝔯
  have p55 : 𝔯.outcomeTotal (𝔯.pair 5 (some 5)) = 1 := outcomeTotal_pair_self rfl
  have p77 : 𝔯.outcomeTotal (𝔯.pair 7 (some 7)) = 1 := outcomeTotal_pair_self rfl
  have p88 : 𝔯.outcomeTotal (𝔯.pair 8 (some 8)) = 1 := outcomeTotal_pair_self rfl
  have p87 : 𝔯.outcomeTotal (𝔯.pair 8 (some 7)) = 0 :=
    outcomeTotal_outlet_of_ne (by rw [pair_fst]; rfl)
      (by rw [pair_fst, pair_snd_some (run_mem_outlets_false first (Or.inl rfl))]; decide)
  have p78 : 𝔯.outcomeTotal (𝔯.pair 7 (some 8)) = 0 :=
    outcomeTotal_outlet_of_ne (by rw [pair_fst]; rfl)
      (by rw [pair_fst, pair_snd_some (run_mem_outlets_false first (Or.inr rfl))]; decide)
  have p67 : 𝔯.outcomeTotal (𝔯.pair 6 (some 7)) = lawRow first 6 7 := by
    rw [outcomeTotal_pair_ordinary rfl (run_mem_outlets_false first (Or.inl rfl)),
      tsum_run_transition first rfl, sum_lawRow_six, p77, p87, mul_one, mul_zero, add_zero]
  have p68 : 𝔯.outcomeTotal (𝔯.pair 6 (some 8)) = lawRow first 6 8 := by
    rw [outcomeTotal_pair_ordinary rfl (run_mem_outlets_false first (Or.inr rfl)),
      tsum_run_transition first rfl, sum_lawRow_six, p78, p88, mul_one, mul_zero, zero_add]
  have p45 : 𝔯.outcomeTotal (𝔯.pair 4 (some 5)) = 𝔯.outcomeTotal (𝔯.pair 0 (some 5)) := by
    rw [outcomeTotal_pair_call rfl (run_mem_outlets_true first)]
    refine (tsum_run_outlets_true first fun y =>
      𝔯.outcomeTotal (𝔯.pair (𝔯.inlet 4) (some y)) *
        𝔯.outcomeTotal (𝔯.pair (𝔯.returnVertex 4 y) (some 5))).trans ?_
    exact (congrArg _ p55).trans (mul_one _)
  have p35 : 𝔯.outcomeTotal (𝔯.pair 3 (some 5)) = 𝔯.outcomeTotal (𝔯.pair 0 (some 5)) ^ 2 := by
    rw [outcomeTotal_pair_call rfl (run_mem_outlets_true first)]
    refine (tsum_run_outlets_true first fun y =>
      𝔯.outcomeTotal (𝔯.pair (𝔯.inlet 3) (some y)) *
        𝔯.outcomeTotal (𝔯.pair (𝔯.returnVertex 3 y) (some 5))).trans ?_
    exact (congrArg _ p45).trans (sq _).symm
  have p15 : 𝔯.outcomeTotal (𝔯.pair 1 (some 5)) = lawRow first 6 7 *
      𝔯.outcomeTotal (𝔯.pair 0 (some 5)) ^ 2 + lawRow first 6 8 := by
    rw [outcomeTotal_pair_call rfl (run_mem_outlets_true first)]
    refine (tsum_run_outlets_false first fun y =>
      𝔯.outcomeTotal (𝔯.pair (𝔯.inlet 1) (some y)) *
        𝔯.outcomeTotal (𝔯.pair (𝔯.returnVertex 1 y) (some 5))).trans ?_
    change 𝔯.outcomeTotal (𝔯.pair 6 (some 7)) * 𝔯.outcomeTotal (𝔯.pair 3 (some 5)) +
      𝔯.outcomeTotal (𝔯.pair 6 (some 8)) * 𝔯.outcomeTotal (𝔯.pair 5 (some 5)) = _
    rw [p67, p68, p35, p55, mul_one]
  have p25 : 𝔯.outcomeTotal (𝔯.pair 2 (some 5)) = lawRow first 6 7 + lawRow first 6 8 *
      𝔯.outcomeTotal (𝔯.pair 0 (some 5)) ^ 2 := by
    rw [outcomeTotal_pair_call rfl (run_mem_outlets_true first)]
    refine (tsum_run_outlets_false first fun y =>
      𝔯.outcomeTotal (𝔯.pair (𝔯.inlet 2) (some y)) *
        𝔯.outcomeTotal (𝔯.pair (𝔯.returnVertex 2 y) (some 5))).trans ?_
    change 𝔯.outcomeTotal (𝔯.pair 6 (some 7)) * 𝔯.outcomeTotal (𝔯.pair 5 (some 5)) +
      𝔯.outcomeTotal (𝔯.pair 6 (some 8)) * 𝔯.outcomeTotal (𝔯.pair 3 (some 5)) = _
    rw [p67, p68, p35, p55, mul_one]
  conv_lhs => rw [outcomeTotal_pair_ordinary rfl (run_mem_outlets_true first),
    tsum_run_transition first rfl, sum_lawRow_zero, p15, p25, p55, mul_one]

/-- The candidate values of returning, a vector on the pairs of a vertex and an outcome: zero at
no return; at `x_A`, `q := 37/163` from `a` and `e₂`, `q²` from `e₁`, `u₁q² + u₂` from `c₁` and
`u₁ + u₂q²` from `c₁′` (`u₁`, `u₂` the row of `b`); `u₁`, `u₂` from `b` at `x₁`, `x₂`; one at an
outlet and itself. -/
def returnVector (first : Bool) (v : Fin 9) : Option (Fin 9) → ℝ≥0∞
  | none => 0
  | some x =>
    if v = 5 then (if x = 5 then 1 else 0)
    else if v = 7 then (if x = 7 then 1 else 0)
    else if v = 8 then (if x = 8 then 1 else 0)
    else if v = 6 then (if x = 7 then lawRow first 6 7 else if x = 8 then lawRow first 6 8 else 0)
    else if v = 0 ∨ v = 4 then ((37 / 163 : ℝ≥0) : ℝ≥0∞)
    else if v = 3 then ((37 / 163 : ℝ≥0) : ℝ≥0∞) ^ 2
    else if v = 1 then lawRow first 6 7 * ((37 / 163 : ℝ≥0) : ℝ≥0∞) ^ 2 + lawRow first 6 8
    else lawRow first 6 7 + lawRow first 6 8 * ((37 / 163 : ℝ≥0) : ℝ≥0∞) ^ 2

theorem returnVector_pair (first : Bool) {w : Fin 9} {o : Option (Fin 9)}
    (h : (run first).IsOutcome w o) :
    returnVector first ((run first).pair w o).1.1 ((run first).pair w o).1.2 =
      returnVector first w o := by
  rw [pair_of_isOutcome h]

theorem tsum_subtype_run_outlets_true (first : Bool) {r : Bool} (hr : r = true)
    (g : (run first).outlets r → ℝ≥0∞) :
    ∑' x, g x = g ⟨5, by subst hr; exact run_mem_outlets_true first⟩ := by
  subst hr
  classical
  calc ∑' x, g x = ∑' x : (run first).outlets true,
        (fun y => if h : y ∈ (run first).outlets true then g ⟨y, h⟩ else 0) x.1 :=
        tsum_congr fun x => by
          change g x = if h : x.1 ∈ (run first).outlets true then g ⟨x.1, h⟩ else 0
          rw [dif_pos x.2]
    _ = (fun y => if h : y ∈ (run first).outlets true then g ⟨y, h⟩ else 0) 5 :=
        tsum_run_outlets_true first
          (fun y => if h : y ∈ (run first).outlets true then g ⟨y, h⟩ else 0)
    _ = _ := by dsimp only; rw [dif_pos (run_mem_outlets_true first)]

theorem tsum_subtype_run_outlets_false (first : Bool) {r : Bool} (hr : r = false)
    (g : (run first).outlets r → ℝ≥0∞) :
    ∑' x, g x = g ⟨7, by subst hr; exact run_mem_outlets_false first (Or.inl rfl)⟩ +
      g ⟨8, by subst hr; exact run_mem_outlets_false first (Or.inr rfl)⟩ := by
  subst hr
  classical
  calc ∑' x, g x = ∑' x : (run first).outlets false,
        (fun y => if h : y ∈ (run first).outlets false then g ⟨y, h⟩ else 0) x.1 :=
        tsum_congr fun x => by
          change g x = if h : x.1 ∈ (run first).outlets false then g ⟨x.1, h⟩ else 0
          rw [dif_pos x.2]
    _ = (fun y => if h : y ∈ (run first).outlets false then g ⟨y, h⟩ else 0) 7 +
        (fun y => if h : y ∈ (run first).outlets false then g ⟨y, h⟩ else 0) 8 :=
        tsum_run_outlets_false first
          (fun y => if h : y ∈ (run first).outlets false then g ⟨y, h⟩ else 0)
    _ = _ := by
      dsimp only
      rw [dif_pos (run_mem_outlets_false first (Or.inl rfl)),
        dif_pos (run_mem_outlets_false first (Or.inr rfl))]

theorem generatingMap_returnVector_none (first : Bool) (v : Fin 9)
    (h : (run first).IsOutcome v none) :
    (run first).outcomeSkeleton.generatingMap (run first).outcomeTable
      (fun R => returnVector first R.1.1 R.1.2) ⟨(v, none), h⟩ = 0 := by
  rcases hk : (run first).kind v
  · rw [generatingMap_outcomeTable_outlet hk]
    simp
  · rw [generatingMap_outcomeTable_ordinary hk]
    simp [returnVector]
  · rw [generatingMap_outcomeTable_call hk]
    simp [returnVector]

theorem generatingMap_returnVector_some (first : Bool) (v x : Fin 9)
    (h : (run first).IsOutcome v (some x)) :
    (run first).outcomeSkeleton.generatingMap (run first).outcomeTable
      (fun R => returnVector first R.1.1 R.1.2) ⟨(v, some x), h⟩ ≤
        returnVector first v (some x) := by
  have hA : ∀ w : Fin 9, routineOf w = true → (run first).IsOutcome w (some 5) := fun w hw =>
    show (5 : Fin 9) ∈ chain.outlets (routineOf w) by rw [hw]; exact outlets_true.2 rfl
  have hB : ∀ w y : Fin 9, routineOf w = false → (y = 7 ∨ y = 8) →
      (run first).IsOutcome w (some y) := fun w y hw hy =>
    show y ∈ chain.outlets (routineOf w) by rw [hw]; exact outlets_false.2 hy
  revert x
  revert v
  refine forall_fin_nine ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x h
    obtain rfl : x = 5 := outlets_true.1 h
    rw [generatingMap_outcomeTable_ordinary rfl]
    dsimp only
    rw [tsum_run_transition first rfl, sum_lawRow_zero, returnVector_pair first (hA 1 rfl),
      returnVector_pair first (hA 2 rfl), returnVector_pair first (hA 5 rfl)]
    simp only [returnVector, Fin.isValue, Fin.reduceEq, ↓reduceIte, true_or, or_self, mul_one]
    norm_cast
    rw [lawRow_zero_one, lawRow_zero_two, lawRow_zero_five, lawRow_six_seven, lawRow_six_eight]
    rw [← NNReal.coe_le_coe]
    cases first <;> norm_num
  · intro x h
    obtain rfl : x = 5 := outlets_true.1 h
    rw [generatingMap_outcomeTable_call rfl]
    dsimp only
    rw [tsum_subtype_run_outlets_false first (r := (run first).routine ((run first).inlet 1)) rfl]
    dsimp only
    rw [show (run first).inlet 1 = 6 from rfl, show (run first).returnVertex 1 7 = 3 from rfl,
      show (run first).returnVertex 1 8 = 5 from rfl,
      returnVector_pair first (hB 6 7 rfl (Or.inl rfl)),
      returnVector_pair first (hB 6 8 rfl (Or.inr rfl)), returnVector_pair first (hA 3 rfl),
      returnVector_pair first (hA 5 rfl)]
    simp [returnVector]
  · intro x h
    obtain rfl : x = 5 := outlets_true.1 h
    rw [generatingMap_outcomeTable_call rfl]
    dsimp only
    rw [tsum_subtype_run_outlets_false first (r := (run first).routine ((run first).inlet 2)) rfl]
    dsimp only
    rw [show (run first).inlet 2 = 6 from rfl, show (run first).returnVertex 2 7 = 5 from rfl,
      show (run first).returnVertex 2 8 = 3 from rfl,
      returnVector_pair first (hB 6 7 rfl (Or.inl rfl)),
      returnVector_pair first (hB 6 8 rfl (Or.inr rfl)), returnVector_pair first (hA 3 rfl),
      returnVector_pair first (hA 5 rfl)]
    simp [returnVector]
  · intro x h
    obtain rfl : x = 5 := outlets_true.1 h
    rw [generatingMap_outcomeTable_call rfl]
    dsimp only
    rw [tsum_subtype_run_outlets_true first (r := (run first).routine ((run first).inlet 3)) rfl]
    dsimp only
    rw [show (run first).inlet 3 = 0 from rfl, show (run first).returnVertex 3 5 = 4 from rfl,
      returnVector_pair first (hA 0 rfl), returnVector_pair first (hA 4 rfl)]
    simp [returnVector, sq]
  · intro x h
    obtain rfl : x = 5 := outlets_true.1 h
    rw [generatingMap_outcomeTable_call rfl]
    dsimp only
    rw [tsum_subtype_run_outlets_true first (r := (run first).routine ((run first).inlet 4)) rfl]
    dsimp only
    rw [show (run first).inlet 4 = 0 from rfl, show (run first).returnVertex 4 5 = 5 from rfl,
      returnVector_pair first (hA 0 rfl), returnVector_pair first (hA 5 rfl)]
    simp [returnVector]
  · intro x h
    obtain rfl : x = 5 := outlets_true.1 h
    rw [generatingMap_outcomeTable_outlet rfl]
    simp [returnVector]
  · intro x h
    have hx : x = 7 ∨ x = 8 := outlets_false.1 h
    rw [generatingMap_outcomeTable_ordinary rfl]
    dsimp only
    rw [tsum_run_transition first rfl, sum_lawRow_six, returnVector_pair first (hB 7 x rfl hx),
      returnVector_pair first (hB 8 x rfl hx)]
    rcases hx with rfl | rfl <;> simp [returnVector]
  · intro x h
    have hx : x = 7 ∨ x = 8 := outlets_false.1 h
    rw [generatingMap_outcomeTable_outlet rfl]
    rcases hx with rfl | rfl <;> simp [returnVector]
  · intro x h
    have hx : x = 7 ∨ x = 8 := outlets_false.1 h
    rw [generatingMap_outcomeTable_outlet rfl]
    rcases hx with rfl | rfl <;> simp [returnVector]

/-- The tree total of the two-outlet chain with the rows of the law of a case lies below the
candidate values of returning. -/
theorem outcomeTotal_le_returnVector (first : Bool) :
    (run first).outcomeTotal ≤ fun R => returnVector first R.1.1 R.1.2 := by
  refine extinctionVector_le_of_generatingMap_le fun R => ?_
  obtain ⟨⟨v, o⟩, h⟩ := R
  cases o with
  | none => exact (generatingMap_returnVector_none first v h).le.trans zero_le
  | some x => exact generatingMap_returnVector_some first v x h

/-- **The two-outlet chain with the rows of the law of a case returns from `a` with probability
`37/163`.** -/
theorem run_outcomeTotal_zero (first : Bool) :
    (run first).outcomeTotal ((run first).pair 0 (some 5)) = ((37 / 163 : ℝ≥0) : ℝ≥0∞) := by
  have hle : (run first).outcomeTotal ((run first).pair 0 (some 5)) ≤
      ((37 / 163 : ℝ≥0) : ℝ≥0∞) := by
    refine (outcomeTotal_le_returnVector first _).trans (le_of_eq ?_)
    dsimp only
    rw [returnVector_pair first (show (run first).IsOutcome 0 (some 5) from
      run_mem_outlets_true first)]
    simp [returnVector]
  have heq := run_outcomeTotal_equation first
  generalize (run first).outcomeTotal ((run first).pair 0 (some 5)) = t at hle heq ⊢
  lift t to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  rw [lawRow_zero_one, lawRow_zero_two, lawRow_zero_five, lawRow_six_seven,
    lawRow_six_eight] at heq
  norm_cast at hle heq ⊢
  apply NNReal.eq
  have h2 : (t : ℝ) ≤ 37 / 163 := by exact_mod_cast hle
  have h0 := t.2
  cases first <;> simp only [↓reduceIte, Bool.false_eq_true] at heq <;>
    have h1 := congrArg NNReal.toReal heq <;> push_cast at h1 ⊢ <;> nlinarith

/-- **The two-outlet chain with the rows of the law of a case fails to return from `a` with
probability `126/163`.** -/
theorem run_outcomeProb_zero_none (first : Bool) :
    (run first).outcomeProb ((run first).pair 0 none) = ((126 / 163 : ℝ≥0) : ℝ≥0∞) := by
  rw [outcomeProb_pair_none]
  refine (congrArg (1 - ·) ((tsum_run_outlets_true first fun y =>
    (run first).outcomeTotal ((run first).pair 0 (some y))).trans
      (run_outcomeTotal_zero first))).trans ?_
  refine ENNReal.sub_eq_of_eq_add ENNReal.coe_ne_top ?_
  norm_cast
  norm_num

/-! ### The witness -/

theorem exists_chosen_eq : ∃ first : Bool, chosen = if first then 7 else 8 := by
  rcases chosen_cases with h | h
  · exact ⟨true, by rw [h]; rfl⟩
  · exact ⟨false, by rw [h]; rfl⟩

/-- **The priced tree finishes while the run with the priced rows need not return.** At every charge
with a per-rule floor on the vertex skeleton of the two-outlet chain, whichever outlet of `b` the
skeleton names in the references of `c₁` and `c₁′`, some share profile `sp` gives: the priced law is
strictly positive, its tree from every vertex finishes with probability one with at most
`Γ̄_sp(v)/γ_min` expected nodes, and its expected size from `a` is `11/2`; yet the chain with the
priced rows, returning from each call by the outlet the call reaches, returns from `a` to `x_A` with
probability `37/163` and fails to return with probability `126/163`. -/
theorem returns_lt_one {γ : ∀ v, chain.vertexSkeleton.Production v → ℝ≥0}
    (hfl : chain.vertexSkeleton.HasPerRuleChargeFloor γ) :
    ∃ sp, ∃ hsp : chain.vertexSkeleton.IsShareProfile sp,
      let h := isSolvedCharge_chargedLfp_of_hasChargeFloor productive hsp
        hfl.hasChargeFloor_of_finite
      (IsPositiveLaw h.pricedLaw ∧
        ∀ v, h.pricedLaw.productionArrayLaw (Extinct chain.vertexSkeleton.mult v) = 1 ∧
          ∫⁻ ω, ∑' n : ℕ, ((generation chain.vertexSkeleton.mult n v ω).card : ℝ≥0∞)
              ∂h.pricedLaw.productionArrayLaw ≤
            chain.vertexSkeleton.chargedLfp γ sp v /
              chain.vertexSkeleton.leastCharge γ) ∧
      chain.vertexSkeleton.expectedSize h.pricedLaw.rows 0 = ((11 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      (chain.ofVertexLaw h.pricedLaw).outcomeTotal
          ((chain.ofVertexLaw h.pricedLaw).pair 0 (some 5)) = ((37 / 163 : ℝ≥0) : ℝ≥0∞) ∧
      (chain.ofVertexLaw h.pricedLaw).outcomeProb
          ((chain.ofVertexLaw h.pricedLaw).pair 0 none) = ((126 / 163 : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨first, hc⟩ := exists_chosen_eq
  obtain ⟨sp, hsp, heq⟩ := exists_pricedLaw_eq_law hc hfl
  refine ⟨sp, hsp, chain.pricedLaw_tree_finite_of_hasPerRuleChargeFloor productive hfl hsp, ?_⟩
  rw [heq]
  exact ⟨expectedSize_law_zero hc, run_outcomeTotal_zero first, run_outcomeProb_zero_none first⟩

end ChosenOutletWitness

end RecursiveMarkovChain

end PricedGrammars
