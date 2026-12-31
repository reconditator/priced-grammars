/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.YieldWeighting
public import PricedGrammars.Witness.SpanFormWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.NamedLawInstancesConditional
import PricedGrammars.Witness.CatalanParseCountWitness

/-!
# Witness: every letter weighed the same on `S → ⟨S⟩⟨S⟩ | a`

On `S → ⟨S⟩⟨S⟩ | a`, with `P` the pricing output at any admissible charge and share vector, take the
one-state weighted automaton that weighs every letter `x`, so that a word weighs `x` to its length.
With `p = P(⟨S⟩⟨S⟩)` and `q = P(a)`, the total `Z = Σ_τ P(τ)·x^{|yield τ|}` solves
`Z = p·Z² + q·x`, and everything is read off the number `4·p·q·x`:

* below `1` (and `x > 0`) the product has a door share vector;
* at `1` the total is `1/(2p)`, positive and finite, so the probability measure with masses
  `P(τ)·x^{|yield τ|}/Z` exists; its size-weighted total is infinite, there is no door share vector,
  and that measure is the image of no subcritical law on any grammar with finitely many rules, under
  any map;
* above `1` the total is infinite and no probability measure has masses proportional to
  `P(τ)·x^{|yield τ|}`.

Below `1` lie parameters `x > 1`, whose weights are unbounded on the language. When `p·q·x ≥ 1` the
masses `P(τ)·x^{|yield τ|}` do not decay exponentially in the size of `τ`.

## Main definitions

* `LetterWeightWitness.letterAutomaton` — the one-state automaton weighing every letter `x`.
* `LetterWeightWitness.letterTable` — the table `(p, q·x)` on the grammar.
* `LetterWeightWitness.leftComb` — the derivation that uses `⟨S⟩⟨S⟩` `n` times, always at the first
  child.

## Main results

* `LetterWeightWitness.letterAutomaton_iff` — a door share vector, equivalently an image of a
  subcritical law with masses proportional to `P(τ)·x^{|yield τ|}`, exactly when `0 < x` and
  `4·p·q·x < 1`.
* `LetterWeightWitness.letterAutomaton_at_wall` — `4·p·q·x = 1`: total `1/(2p)`, a probability
  measure, an infinite size-weighted total, no door share vector and no image of a subcritical law.
* `LetterWeightWitness.letterAutomaton_beyond_wall` — `4·p·q·x > 1`: infinite total, no probability
  measure.
* `LetterWeightWitness.exists_letterAutomaton_unbounded` — some `x > 1` has a door share vector, and
  its weights are unbounded on the language.
* `LetterWeightWitness.letterAutomaton_not_decay` — `P` strictly positive and `p·q·x ≥ 1`: no bound
  `C·ρ^{|τ|}` with `ρ < 1` holds for the masses.
* `LetterWeightWitness.total_ne_top_iff`, `LetterWeightWitness.sizeTotal_ne_top_iff` — for `P`
  strictly positive: the total is finite exactly when `4·p·q·x ≤ 1`, and for `x > 0` the
  size-weighted total exactly when `4·p·q·x < 1`.

## Modeling decisions

* The grammar and its bodies are `SpanFormWitness.grammar` and `SpanFormWitness.body`: production
  `0` is `⟨S⟩⟨S⟩`, production `1` is `a`.
* The sums over derivations are read as the tree total and the size total of `letterTable`; the size
  total is finite exactly when the named law of the table is subcritical, read off its one-by-one
  mean matrix.

## Scope

A witness on one grammar with one family of automata. It shows that a positive finite total does not
suffice for a door share vector, that bounded weights are not necessary, and that the exponential
decay of the masses can fail at an infinite total; it proves nothing about other grammars.

## Tags

witness, weighted automaton, critical law, size-weighted total, door share vector
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace LetterWeightWitness

open Skeleton SpanFormWitness

/-- **The automaton that weighs every letter `x`**: one state, start and final weight `1`. -/
def letterAutomaton (x : ℝ) (hx : 0 ≤ x) : WeightedAutomaton Char Unit where
  start _ := 1
  final _ := 1
  Step _ _ _ := x
  start_nonneg _ := zero_le_one
  final_nonneg _ := zero_le_one
  Step_nonneg _ _ _ := hx

/-- Under the automaton that weighs every letter `x ≥ 0`, the weight of a word is `x` to its length.
-/
theorem wordWeight_letterAutomaton (x : ℝ) (hx : 0 ≤ x) (u : List Char) :
    (letterAutomaton x hx).wordWeight u = x ^ u.length := by
  have h : ∀ u : List Char, (letterAutomaton x hx).wordMatrix u () () = x ^ u.length := by
    intro u
    induction u with
    | nil => rfl
    | cons a u ih =>
      rw [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply, Fintype.sum_unique]
      change x * (letterAutomaton x hx).wordMatrix u () () = _
      rw [ih, List.length_cons, pow_succ, mul_comm]
  rw [WeightedAutomaton.wordWeight, Fintype.sum_unique, Fintype.sum_unique]
  change 1 * 1 * (letterAutomaton x hx).wordMatrix u () () = _
  rw [h, one_mul, one_mul]

/-- The table with `P(⟨S⟩⟨S⟩)` at the first production and `P(a)·x` at the second, on
`S → ⟨S⟩⟨S⟩ | a`. -/
noncomputable def letterTable (P : grammar.ProdFun) (x : ℝ) : grammar.ProdFun :=
  fun _ p => if (p : Fin 2).val = 0 then P 0 (0 : Fin 2) else P 0 (1 : Fin 2) * x

/-- Every derivation's likelihood under the table `(P(⟨S⟩⟨S⟩), P(a)·x)` on `S → ⟨S⟩⟨S⟩ | a` is its
likelihood under `P` times the weight of its yield. -/
theorem prob_letterTable (P : grammar.ProdFun) (x : ℝ) {R : Fin 1}
    (τ : grammar.Derivation R) :
    τ.prob (letterTable P x) = τ.prob P * x ^ (body.yield τ).length := by
  induction τ with
  | @node R p ch ih =>
    obtain rfl : R = 0 := Subsingleton.elim _ _
    rw [Derivation.prob_node, Derivation.prob_node]
    simp only [ih]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rcases p with ⟨_ | _ | n, hp⟩
    · have hy : (body.yield (.node (0 : Fin 2) ch)).length =
          ∑ o : (Σ S, Fin (grammar.mult 0 (0 : Fin 2) S)), (body.yield (ch o.1 o.2)).length := by
        rw [yield_node_zero, List.length_append, Fintype.sum_sigma, Fin.sum_univ_one]
        exact (Fin.sum_univ_two (fun i : Fin 2 => (body.yield (ch 0 i)).length)).symm
      change letterTable P x 0 (0 : Fin 2) * _ =
        P 0 (0 : Fin 2) * _ * x ^ (body.yield (.node (0 : Fin 2) ch)).length
      rw [hy, show letterTable P x 0 (0 : Fin 2) = P 0 (0 : Fin 2) from rfl, mul_assoc]
      rfl
    · have hy : (body.yield (.node (1 : Fin 2) ch)).length = 1 := by
        simp [BodyAssignment.yield, body, Body.fill, BodyItem.fill]
      have hem : IsEmpty (Σ S, Fin (grammar.mult 0 (1 : Fin 2) S)) :=
        ⟨fun c => Nat.not_lt_zero _ c.2.isLt⟩
      have hem' : IsEmpty (Σ S, Fin (grammar.mult 0 (⟨0 + 1, hp⟩ : Fin 2) S)) := hem
      change letterTable P x 0 (1 : Fin 2) *
          ((∏ o : (Σ S, Fin (grammar.mult 0 (1 : Fin 2) S)), _) * x ^ _) =
        P 0 (1 : Fin 2) * (∏ o : (Σ S, Fin (grammar.mult 0 (1 : Fin 2) S)), _) *
          x ^ (body.yield (.node (1 : Fin 2) ch)).length
      rw [hy, Fintype.prod_empty, Fintype.sum_empty,
        show letterTable P x 0 (1 : Fin 2) = P 0 (1 : Fin 2) * x from rfl]
      ring
    · exact absurd hp (by omega)

variable {P : grammar.ProdFun}

theorem letterTable_pos (hP : grammar.IsPositiveLaw P) {x : ℝ} (hx : 0 < x) (R : Fin 1)
    (p : grammar.Production R) : 0 < letterTable P x R p := by
  unfold letterTable; split_ifs; exacts [hP _ _, mul_pos (hP _ _) hx]

theorem treeStep_letterTable (x : ℝ) (Y : Fin 1 → ℝ≥0∞) (R : Fin 1) :
    TreeSystem.treeStep (G := grammar) (fun T p => ENNReal.ofReal (letterTable P x T p)) Y R =
      ENNReal.ofReal (P 0 (0 : Fin 2)) * Y 0 ^ 2 + ENNReal.ofReal (P 0 (1 : Fin 2) * x) := by
  rw [TreeSystem.treeStep_apply]
  refine (Fin.sum_univ_two _).trans ?_
  simp [letterTable, grammar]

/-- On `S → ⟨S⟩⟨S⟩ | a`, a finite total of the table `(P(⟨S⟩⟨S⟩), P(a)·x)` solves
`z = P(⟨S⟩⟨S⟩)·z² + P(a)·x`. Here `P` is strictly positive and `0 ≤ x`. -/
theorem treeTotal_letterTable_eq (hP : grammar.IsPositiveLaw P) {x : ℝ} (hx : 0 ≤ x)
    (ht : NamedLaw.treeTotal (letterTable P x) 0 ≠ ⊤) :
    (NamedLaw.treeTotal (letterTable P x) 0).toReal =
      P 0 (0 : Fin 2) * (NamedLaw.treeTotal (letterTable P x) 0).toReal ^ 2 +
        P 0 (1 : Fin 2) * x := by
  have hfix : NamedLaw.treeTotal (letterTable P x) 0 = ENNReal.ofReal (P 0 (0 : Fin 2)) *
      NamedLaw.treeTotal (letterTable P x) 0 ^ 2 + ENNReal.ofReal (P 0 (1 : Fin 2) * x) := by
    have := congrFun (TreeSystem.treeStep_treeTotal (G := grammar)
      fun T p => ENNReal.ofReal (letterTable P x T p)) 0
    rw [treeStep_letterTable] at this
    exact this.symm
  have hp := (hP 0 (0 : Fin 2)).le
  have hq := mul_nonneg (hP 0 (1 : Fin 2)).le hx
  conv_lhs => rw [hfix]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ht))
    ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal hq]

/-- On `S → ⟨S⟩⟨S⟩ | a`, up to the wall `4·P(⟨S⟩⟨S⟩)·P(a)·x = 1` the total of the table
`(P(⟨S⟩⟨S⟩), P(a)·x)` is at most `1 / (2·P(⟨S⟩⟨S⟩))`. Here `P` is strictly positive and `0 ≤ x`. -/
theorem treeTotal_letterTable_le (hP : grammar.IsPositiveLaw P) {x : ℝ} (hx : 0 ≤ x)
    (h : 4 * P 0 (0 : Fin 2) * P 0 (1 : Fin 2) * x ≤ 1) :
    NamedLaw.treeTotal (letterTable P x) 0 ≤ ENNReal.ofReal (1 / (2 * P 0 (0 : Fin 2))) := by
  have hp := hP 0 (0 : Fin 2)
  have hq := mul_nonneg (hP 0 (1 : Fin 2)).le hx
  refine TreeSystem.treeTotal_le_of_treeStep_le (G := grammar) _
    (Y := fun _ => ENNReal.ofReal (1 / (2 * P 0 (0 : Fin 2)))) (fun R => ?_) 0
  rw [treeStep_letterTable, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hp.le,
    ← ENNReal.ofReal_add (by positivity) hq]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sub_nonneg]
  have : 1 / (2 * P 0 (0 : Fin 2)) - (P 0 (0 : Fin 2) * (1 / (2 * P 0 (0 : Fin 2))) ^ 2 +
      P 0 (1 : Fin 2) * x) =
      (1 - 4 * P 0 (0 : Fin 2) * P 0 (1 : Fin 2) * x) / (4 * P 0 (0 : Fin 2)) := by
    field_simp; ring
  rw [this]
  exact div_nonneg (by linarith) (by linarith)

/-- On `S → ⟨S⟩⟨S⟩ | a`, the total of the table `(P(⟨S⟩⟨S⟩), P(a)·x)` is finite exactly up to the
wall `4·P(⟨S⟩⟨S⟩)·P(a)·x = 1`, the wall included. Here `P` is strictly positive and `0 ≤ x`. -/
theorem treeTotal_letterTable_ne_top_iff (hP : grammar.IsPositiveLaw P) {x : ℝ} (hx : 0 ≤ x) :
    NamedLaw.treeTotal (letterTable P x) 0 ≠ ⊤ ↔
      4 * P 0 (0 : Fin 2) * P 0 (1 : Fin 2) * x ≤ 1 := by
  refine ⟨fun ht => ?_, fun h =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (treeTotal_letterTable_le hP hx h)⟩
  have h := treeTotal_letterTable_eq hP hx ht
  have hp := hP 0 (0 : Fin 2)
  nlinarith [sq_nonneg (2 * P 0 (0 : Fin 2) * (NamedLaw.treeTotal (letterTable P x) 0).toReal - 1)]

/-- On `S → ⟨S⟩⟨S⟩ | a`, a finite total `Z` of the table `(P(⟨S⟩⟨S⟩), P(a)·x)` satisfies
`(1 - 2·P(⟨S⟩⟨S⟩)·Z)² = 1 - 4·P(⟨S⟩⟨S⟩)·P(a)·x`. Here `P` is strictly positive and `0 ≤ x`. -/
theorem sq_one_sub_treeTotal_letterTable (hP : grammar.IsPositiveLaw P) {x : ℝ} (hx : 0 ≤ x)
    (ht : NamedLaw.treeTotal (letterTable P x) 0 ≠ ⊤) :
    (1 - 2 * (P 0 (0 : Fin 2) * (NamedLaw.treeTotal (letterTable P x) 0).toReal)) ^ 2 =
      1 - 4 * P 0 (0 : Fin 2) * P 0 (1 : Fin 2) * x := by
  have h := treeTotal_letterTable_eq hP hx ht
  linear_combination (-4) * P 0 (0 : Fin 2) * h

/-- On `S → ⟨S⟩⟨S⟩ | a`, the size-weighted total of the table `(P(⟨S⟩⟨S⟩), P(a)·x)` is finite
exactly strictly inside the wall `4·P(⟨S⟩⟨S⟩)·P(a)·x = 1`. Here `P` is strictly positive and
`0 < x`. -/
theorem sizeTotal_letterTable_ne_top_iff (hP : grammar.IsPositiveLaw P) {x : ℝ} (hx : 0 < x) :
    NamedLaw.sizeTotal (letterTable P x) 0 ≠ ⊤ ↔
      4 * P 0 (0 : Fin 2) * P 0 (1 : Fin 2) * x < 1 := by
  have hp := hP 0 (0 : Fin 2)
  have hq := mul_pos (hP 0 (1 : Fin 2)) hx
  by_cases ht : NamedLaw.treeTotal (letterTable P x) 0 = ⊤
  · have h1 : ¬ 4 * P 0 (0 : Fin 2) * P 0 (1 : Fin 2) * x ≤ 1 := fun h =>
      (treeTotal_letterTable_ne_top_iff hP hx.le).2 h ht
    refine ⟨fun h => absurd (ne_top_of_le_ne_top h ?_) (not_not.2 ht), fun h => absurd h.le h1⟩
    rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ fun R p =>
      (letterTable_pos hP hx R p).le]
    exact ENNReal.tsum_le_tsum fun τ => le_mul_of_one_le_left zero_le
      (by exact_mod_cast one_le_nodeCount τ)
  have hroot := treeTotal_letterTable_eq hP hx.le ht
  have key := sq_one_sub_treeTotal_letterTable hP hx.le ht
  have hwall := (treeTotal_letterTable_ne_top_iff hP hx.le).1 ht
  have hzle := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (treeTotal_letterTable_le hP hx.le hwall)
  set z := (NamedLaw.treeTotal (letterTable P x) 0).toReal with hz
  have hz0 : 0 < z := by
    have : 0 ≤ z := ENNReal.toReal_nonneg
    nlinarith [mul_nonneg hp.le (sq_nonneg z)]
  rw [le_div_iff₀ (by positivity)] at hzle
  have hpos := letterTable_pos hP hx
  have hall : ∀ R : Fin 1, NamedLaw.treeTotal (letterTable P x) R ≠ ⊤ := fun R => by
    rwa [Subsingleton.elim R 0]
  have hiff := NamedLaw.sizeTotal_ne_top_iff_isSubcriticalLaw
    CatalanParseCountWitness.isAdmissibleGrammar.productive hpos hall
  have hall' : (∀ R : Fin 1, NamedLaw.sizeTotal (letterTable P x) R ≠ ⊤) ↔
      NamedLaw.sizeTotal (letterTable P x) 0 ≠ ⊤ :=
    ⟨fun h => h 0, fun h R => by rwa [Subsingleton.elim R 0]⟩
  have hrow : grammar.namedRows (letterTable P x) 0 (0 : Fin 2) = P 0 (0 : Fin 2) * z := by
    refine (NamedLaw.namedRows_apply_treeTotal _ (fun R p => (hpos R p).le) 0
      (0 : Fin 2)).trans ?_
    rw [Fin.prod_univ_one]
    have h2 : grammar.mult 0 (0 : Fin 2) 0 = 2 := rfl
    have h3 : letterTable P x 0 (0 : Fin 2) = P 0 (0 : Fin 2) := rfl
    rw [h2, h3, ENNReal.toReal_pow, ← hz]
    field_simp
  have hM : ∀ R S, grammar.meanMatrix (grammar.namedRows (letterTable P x)) R S =
      2 * (P 0 (0 : Fin 2) * z) := by
    intro R S
    rw [Subsingleton.elim R 0, Subsingleton.elim S 0, ← hrow]
    refine (Fin.sum_univ_two fun p : Fin 2 => (grammar.namedRows (letterTable P x) 0 p : ℝ) *
      (grammar.mult 0 p 0 : ℝ)).trans ?_
    simp [grammar]
    ring
  rw [← hall', hiff, IsSubcriticalLaw, ← Matrix.realRadius_lt_one_iff,
    Matrix.realRadius_eq_of_mulVec_eq (v := fun _ => 1) (c := 2 * (P 0 (0 : Fin 2) * z))
      (fun R S => by rw [hM]; positivity) (fun _ => one_pos) (by positivity) fun i => by
        simp [Matrix.mulVec, dotProduct, hM]]
  constructor
  · intro h
    have : 0 < (1 - 2 * (P 0 (0 : Fin 2) * z)) ^ 2 := by
      have : 0 < 1 - 2 * (P 0 (0 : Fin 2) * z) := by linarith
      positivity
    linarith
  · intro h
    refine lt_of_le_of_ne (by linarith) fun he => ?_
    rw [he] at key
    norm_num at key
    linarith

/-! ### The totals over the derivations -/

theorem tsum_eq_treeTotal (hP : grammar.IsPositiveLaw P) {x : ℝ} (hx : 0 ≤ x) :
    ∑' τ : grammar.Derivation 0,
        ENNReal.ofReal (τ.prob P * (letterAutomaton x hx).wordWeight (body.yield τ)) =
      NamedLaw.treeTotal (letterTable P x) 0 := by
  have h0 : ∀ R p, 0 ≤ letterTable P x R p := fun R p => by
    unfold letterTable; split_ifs; exacts [(hP _ _).le, mul_nonneg (hP _ _).le hx]
  rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ h0]
  exact tsum_congr fun τ => by rw [wordWeight_letterAutomaton, ← prob_letterTable]

theorem tsum_nodeCount_eq_sizeTotal {x : ℝ} (hx : 0 ≤ x) :
    ∑' τ : grammar.Derivation 0, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
        ENNReal.ofReal (τ.prob P * (letterAutomaton x hx).wordWeight (body.yield τ)) =
      NamedLaw.sizeTotal (letterTable P x) 0 := by
  rw [NamedLaw.sizeTotal]
  exact tsum_congr fun τ => by rw [wordWeight_letterAutomaton, ← prob_letterTable]

/-- On `S → ⟨S⟩⟨S⟩ | a`, the total `Σ_τ P(τ)·x^{|yield τ|}` is finite exactly up to the wall
`4·P(⟨S⟩⟨S⟩)·P(a)·x = 1`, the wall included. Here `P` is strictly positive and `0 ≤ x`. -/
theorem total_ne_top_iff (hP : grammar.IsPositiveLaw P) {x : ℝ} (hx : 0 ≤ x) :
    ∑' τ : grammar.Derivation 0,
        ENNReal.ofReal (τ.prob P * (letterAutomaton x hx).wordWeight (body.yield τ)) ≠ ⊤ ↔
      4 * P 0 (0 : Fin 2) * P 0 (1 : Fin 2) * x ≤ 1 := by
  rw [tsum_eq_treeTotal hP hx, treeTotal_letterTable_ne_top_iff hP hx]

/-- On `S → ⟨S⟩⟨S⟩ | a`, the size-weighted total `Σ_τ |τ|·P(τ)·x^{|yield τ|}` is finite exactly
strictly inside the wall `4·P(⟨S⟩⟨S⟩)·P(a)·x = 1`. Here `P` is strictly positive and `0 < x`. -/
theorem sizeTotal_ne_top_iff (hP : grammar.IsPositiveLaw P) {x : ℝ} (hx : 0 < x) :
    ∑' τ : grammar.Derivation 0, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
        ENNReal.ofReal (τ.prob P * (letterAutomaton x hx.le).wordWeight (body.yield τ)) ≠ ⊤ ↔
      4 * P 0 (0 : Fin 2) * P 0 (1 : Fin 2) * x < 1 := by
  rw [tsum_nodeCount_eq_sizeTotal hx.le, sizeTotal_letterTable_ne_top_iff hP hx]

/-- On `S → ⟨S⟩⟨S⟩ | a`, at the wall `4·P(⟨S⟩⟨S⟩)·P(a)·x = 1` the total `Σ_τ P(τ)·x^{|yield τ|}` is
`1 / (2·P(⟨S⟩⟨S⟩))`. Here `P` is strictly positive and `0 ≤ x`. -/
theorem total_eq_of_wall (hP : grammar.IsPositiveLaw P) {x : ℝ} (hx : 0 ≤ x)
    (h : 4 * P 0 (0 : Fin 2) * P 0 (1 : Fin 2) * x = 1) :
    ∑' τ : grammar.Derivation 0,
        ENNReal.ofReal (τ.prob P * (letterAutomaton x hx).wordWeight (body.yield τ)) =
      ENNReal.ofReal (1 / (2 * P 0 (0 : Fin 2))) := by
  have ht := (treeTotal_letterTable_ne_top_iff hP hx).2 h.le
  have key := sq_one_sub_treeTotal_letterTable hP hx ht
  rw [h, sub_self, sq_eq_zero_iff] at key
  have hp := hP 0 (0 : Fin 2)
  rw [tsum_eq_treeTotal hP hx, ← ENNReal.ofReal_toReal ht]
  congr 1
  rw [eq_div_iff (by positivity)]
  linarith

/-! ### The exact condition, its failure, and unbounded weights -/

/-- **Which letter weights have a door share vector.** On `S → ⟨S⟩⟨S⟩ | a` at every admissible
charge and share vector, with `P` the pricing output and `x ≥ 0`: the product with the automaton
weighing every letter `x` has a door share vector exactly when `0 < x` and `4·P(⟨S⟩⟨S⟩)·P(a)·x < 1`,
and under exactly the same condition some measure with masses proportional to `P(τ)·x^{|yield τ|}`
is the image of a subcritical law. -/
theorem letterAutomaton_iff {γ m : grammar.ProdFun} (hadm : grammar.IsAdmissibleGrammar 0 γ)
    (hm : grammar.IsShareVector m) {x : ℝ} (hx : 0 ≤ x) :
    ((body.yieldWeighting (letterAutomaton x hx)).HasDoorShareVector (grammar.chart γ m) 0 ↔
      0 < x ∧ 4 * grammar.chart γ m 0 (0 : Fin 2) * grammar.chart γ m 0 (1 : Fin 2) * x < 1) ∧
    ((∃ (ν : Measure (grammar.Derivation 0)) (c : ℝ≥0∞), IsSubcriticalImage ν ∧
        ∀ τ, ν {τ} = c * ENNReal.ofReal (τ.prob (grammar.chart γ m) *
          (letterAutomaton x hx).wordWeight (body.yield τ))) ↔
      0 < x ∧ 4 * grammar.chart γ m 0 (0 : Fin 2) * grammar.chart γ m 0 (1 : Fin 2) * x < 1) := by
  have hpos := (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm).2.1
  have ht := body.hasDoorShareVector_yieldWeighting_tfae (letterAutomaton x hx) hadm hm
  have hkey : ((∃ u, body.InLanguage 0 u ∧ (letterAutomaton x hx).wordWeight u ≠ 0) ∧
      ∑' τ : grammar.Derivation 0, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
        ENNReal.ofReal (τ.prob (grammar.chart γ m) *
          (letterAutomaton x hx).wordWeight (body.yield τ)) ≠ ⊤) ↔
      0 < x ∧ 4 * grammar.chart γ m 0 (0 : Fin 2) * grammar.chart γ m 0 (1 : Fin 2) * x < 1 := by
    constructor
    · rintro ⟨⟨u, ⟨τ, rfl⟩, hu⟩, hS⟩
      have hx0 : 0 < x := by
        refine hx.lt_of_ne fun h => hu ?_
        rw [wordWeight_letterAutomaton, ← h, zero_pow (length_yield_pos τ).ne']
      exact ⟨hx0, (sizeTotal_ne_top_iff hpos hx0).1 hS⟩
    · rintro ⟨hx0, h⟩
      exact ⟨⟨_, ⟨leafA, rfl⟩, by rw [wordWeight_letterAutomaton]; exact (pow_pos hx0 _).ne'⟩,
        (sizeTotal_ne_top_iff hpos hx0).2 h⟩
  exact ⟨(ht.out 0 1).symm.trans hkey, (ht.out 0 2).symm.trans hkey⟩

/-- **At `4·P(⟨S⟩⟨S⟩)·P(a)·x = 1` a positive finite total is not enough**: the total is
`1/(2·P(⟨S⟩⟨S⟩))` and a probability measure has masses proportional to `P(τ)·x^{|yield τ|}`, while
the size-weighted total is infinite, there is no door share vector, and no such measure is the image
of a subcritical law. Here the grammar is `S → ⟨S⟩⟨S⟩ | a` and `P` is the pricing output at an
admissible charge and a share vector. -/
theorem letterAutomaton_at_wall {γ m : grammar.ProdFun} (hadm : grammar.IsAdmissibleGrammar 0 γ)
    (hm : grammar.IsShareVector m) {x : ℝ} (hx : 0 ≤ x)
    (h : 4 * grammar.chart γ m 0 (0 : Fin 2) * grammar.chart γ m 0 (1 : Fin 2) * x = 1) :
    ∑' τ : grammar.Derivation 0, ENNReal.ofReal (τ.prob (grammar.chart γ m) *
        (letterAutomaton x hx).wordWeight (body.yield τ)) =
      ENNReal.ofReal (1 / (2 * grammar.chart γ m 0 (0 : Fin 2))) ∧
    (∃ (ν : Measure (grammar.Derivation 0)) (c : ℝ≥0∞), IsProbabilityMeasure ν ∧
      ∀ τ, ν {τ} = c * ENNReal.ofReal (τ.prob (grammar.chart γ m) *
        (letterAutomaton x hx).wordWeight (body.yield τ))) ∧
    ∑' τ : grammar.Derivation 0, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob (grammar.chart γ m) *
        (letterAutomaton x hx).wordWeight (body.yield τ)) = ⊤ ∧
    ¬ (body.yieldWeighting (letterAutomaton x hx)).HasDoorShareVector (grammar.chart γ m) 0 ∧
    ¬ ∃ (ν : Measure (grammar.Derivation 0)) (c : ℝ≥0∞), IsSubcriticalImage ν ∧
      ∀ τ, ν {τ} = c * ENNReal.ofReal (τ.prob (grammar.chart γ m) *
        (letterAutomaton x hx).wordWeight (body.yield τ)) := by
  obtain ⟨hP, hpos, -⟩ := ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hx0 : 0 < x := by
    refine hx.lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero] at h
    exact zero_ne_one h
  have hp := hpos 0 (0 : Fin 2)
  obtain ⟨h1, h2⟩ := letterAutomaton_iff hadm hm hx
  have hZ := total_eq_of_wall hpos hx h
  refine ⟨hZ, ?_, ?_, fun hi => (h1.1 hi).2.ne h, fun hi => (h2.1 hi).2.ne h⟩
  · have hi := (body.yieldWeighting (letterAutomaton x hx)).exists_isProbabilityMeasure_iff hP.1 0
    simp only [body.runWeight_yieldWeighting] at hi
    rw [hi, body.total_yieldWeighting _ hP.1, hZ]
    exact ⟨(ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.ofReal_ne_top⟩
  · by_contra hne
    exact ((sizeTotal_ne_top_iff hpos hx0).1 hne).ne h

/-- **Above `4·P(⟨S⟩⟨S⟩)·P(a)·x = 1` there is no probability measure**: the total is infinite and no
probability measure has masses proportional to `P(τ)·x^{|yield τ|}`. Here the grammar is
`S → ⟨S⟩⟨S⟩ | a` and `P` is the pricing output at an admissible charge and a share vector. -/
theorem letterAutomaton_beyond_wall {γ m : grammar.ProdFun}
    (hadm : grammar.IsAdmissibleGrammar 0 γ) (hm : grammar.IsShareVector m) {x : ℝ} (hx : 0 ≤ x)
    (h : 1 < 4 * grammar.chart γ m 0 (0 : Fin 2) * grammar.chart γ m 0 (1 : Fin 2) * x) :
    ∑' τ : grammar.Derivation 0, ENNReal.ofReal (τ.prob (grammar.chart γ m) *
        (letterAutomaton x hx).wordWeight (body.yield τ)) = ⊤ ∧
    ¬ ∃ (ν : Measure (grammar.Derivation 0)) (c : ℝ≥0∞), IsProbabilityMeasure ν ∧
      ∀ τ, ν {τ} = c * ENNReal.ofReal (τ.prob (grammar.chart γ m) *
        (letterAutomaton x hx).wordWeight (body.yield τ)) := by
  obtain ⟨hP, hpos, -⟩ := ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hZ : ∑' τ : grammar.Derivation 0, ENNReal.ofReal (τ.prob (grammar.chart γ m) *
      (letterAutomaton x hx).wordWeight (body.yield τ)) = ⊤ := by
    by_contra hne
    exact absurd ((total_ne_top_iff hpos hx).1 hne) (not_le.2 h)
  refine ⟨hZ, ?_⟩
  have hi := (body.yieldWeighting (letterAutomaton x hx)).exists_isProbabilityMeasure_iff hP.1 0
  simp only [body.runWeight_yieldWeighting] at hi
  rw [hi, body.total_yieldWeighting _ hP.1, hZ]
  exact fun h => h.2 rfl

/-- **The left combs** on `S → ⟨S⟩⟨S⟩ | a`: `S → a` at `0`, and at `n + 1` the production `⟨S⟩⟨S⟩`
over the comb at `n` and `S → a`. -/
def leftComb : ℕ → grammar.Derivation 0
  | 0 => leafA
  | n + 1 => .node (0 : Fin 2) fun S i => atRule (if (i : ℕ) = 0 then leftComb n else leafA) S

/-- On `S → ⟨S⟩⟨S⟩ | a`, the size of a node `S → ⟨S⟩⟨S⟩` is one plus the sizes of its two children.
-/
theorem nodeCount_node_zero (ch : ∀ S, Fin (grammar.mult 0 (0 : Fin 2) S) → grammar.Derivation S) :
    DerivationLaw.nodeCount (G := grammar) (R := 0) (.node (0 : Fin 2) ch) =
      1 + (DerivationLaw.nodeCount (ch 0 (0 : Fin 2)) +
        DerivationLaw.nodeCount (ch 0 (1 : Fin 2))) := by
  refine (DerivationLaw.nodeCount_node ..).trans (congrArg (1 + ·) ?_)
  rw [Fintype.sum_sigma, Fin.sum_univ_one]
  exact Fin.sum_univ_two fun i : Fin 2 => DerivationLaw.nodeCount (ch 0 i)

/-- On `S → ⟨S⟩⟨S⟩ | a`, the likelihood under `P` of a node `S → ⟨S⟩⟨S⟩` is `P(⟨S⟩⟨S⟩)` times the
likelihoods of its two children. -/
theorem prob_node_zero (P : grammar.ProdFun)
    (ch : ∀ S, Fin (grammar.mult 0 (0 : Fin 2) S) → grammar.Derivation S) :
    Derivation.prob (R := 0) P (.node (0 : Fin 2) ch) =
      P 0 (0 : Fin 2) * ((ch 0 (0 : Fin 2)).prob P * (ch 0 (1 : Fin 2)).prob P) := by
  refine (Derivation.prob_node ..).trans (congrArg (P 0 (0 : Fin 2) * ·) ?_)
  rw [Fintype.prod_sigma, Fin.prod_univ_one]
  exact Fin.prod_univ_two fun i : Fin 2 => (ch 0 i).prob P

theorem prob_leafA (P : grammar.ProdFun) : leafA.prob P = P 0 (1 : Fin 2) := by
  have hem : IsEmpty (Σ S, Fin (grammar.mult 0 (1 : Fin 2) S)) :=
    ⟨fun c => Nat.not_lt_zero _ c.2.isLt⟩
  refine (Derivation.prob_node ..).trans ?_
  rw [Fintype.prod_empty, mul_one]

/-- The left comb at `n` uses `⟨S⟩⟨S⟩` `n` times and `a` `n + 1` times, so under every table `P` on
`S → ⟨S⟩⟨S⟩ | a` its likelihood is `P(⟨S⟩⟨S⟩)^n·P(a)^{n+1}`. -/
theorem prob_leftComb (P : grammar.ProdFun) (n : ℕ) :
    (leftComb n).prob P = P 0 (0 : Fin 2) ^ n * P 0 (1 : Fin 2) ^ (n + 1) := by
  induction n with
  | zero => rw [leftComb, prob_leafA]; ring
  | succ n ih =>
    refine (prob_node_zero P _).trans ?_
    change P 0 (0 : Fin 2) * ((leftComb n).prob P * leafA.prob P) = _
    rw [ih, prob_leafA]; ring

theorem length_yield_leftComb (n : ℕ) : (body.yield (leftComb n)).length = n + 1 := by
  induction n with
  | zero => simp [leftComb, leafA, BodyAssignment.yield, body, Body.fill, BodyItem.fill]
  | succ n ih =>
    rw [leftComb, yield_node_zero, List.length_append]
    change (body.yield (leftComb n)).length + (body.yield (leftComb 0)).length = _
    rw [ih]
    simp [leftComb, leafA, BodyAssignment.yield, body, Body.fill, BodyItem.fill]

theorem le_nodeCount_leftComb (n : ℕ) : n ≤ DerivationLaw.nodeCount (leftComb n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [leftComb]
    refine le_of_le_of_eq ?_ (nodeCount_node_zero _).symm
    change n + 1 ≤ 1 + (DerivationLaw.nodeCount (leftComb n) + DerivationLaw.nodeCount leafA)
    omega

/-- **Without a finite total the masses need not decay**: when `P(⟨S⟩⟨S⟩)·P(a)·x ≥ 1`, no `C` and
`0 ≤ ρ < 1` have `P(τ)·x^{|yield τ|} ≤ C·ρ^{|τ|}` at every derivation. Here the grammar is
`S → ⟨S⟩⟨S⟩ | a`, `P` is strictly positive and `x ≥ 0`. -/
theorem letterAutomaton_not_decay {P : grammar.ProdFun} (hP : grammar.IsPositiveLaw P) {x : ℝ}
    (hx : 0 ≤ x) (h : 1 ≤ P 0 (0 : Fin 2) * P 0 (1 : Fin 2) * x) :
    ¬ ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ τ : grammar.Derivation 0,
      τ.prob P * (letterAutomaton x hx).wordWeight (body.yield τ) ≤
        C * ρ ^ DerivationLaw.nodeCount τ := by
  rintro ⟨C, ρ, hρ0, hρ1, hle⟩
  have hx0 : 0 < x := hx.lt_of_ne fun h0 => by rw [← h0, mul_zero] at h; linarith
  have hq := mul_pos (hP 0 (1 : Fin 2)) hx0
  have hlow : ∀ n, P 0 (1 : Fin 2) * x ≤ (leftComb n).prob P *
      (letterAutomaton x hx).wordWeight (body.yield (leftComb n)) := fun n => by
    rw [prob_leftComb, wordWeight_letterAutomaton, length_yield_leftComb,
      show P 0 (0 : Fin 2) ^ n * P 0 (1 : Fin 2) ^ (n + 1) * x ^ (n + 1) =
        (P 0 (0 : Fin 2) * P 0 (1 : Fin 2) * x) ^ n * (P 0 (1 : Fin 2) * x) by ring]
    exact le_mul_of_one_le_left hq.le (one_le_pow₀ h)
  have hC : 0 < C := by
    by_contra hC
    exact absurd ((hlow 0).trans (hle _)) (not_le.2 (lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (pow_nonneg hρ0 _)) hq))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hq hC) hρ1
  rw [lt_div_iff₀ hC] at hn
  have h1 := (hlow n).trans ((hle _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hρ0 hρ1.le (le_nodeCount_leftComb n)) hC.le))
  linarith

/-- **Bounded weights are not necessary**: on `S → ⟨S⟩⟨S⟩ | a`, at every admissible charge and share
vector some letter weight `x > 1` has a door share vector, and the weights of the words are
unbounded on the language. -/
theorem exists_letterAutomaton_unbounded {γ m : grammar.ProdFun}
    (hadm : grammar.IsAdmissibleGrammar 0 γ) (hm : grammar.IsShareVector m) :
    ∃ (x : ℝ) (hx : 0 ≤ x), 1 < x ∧
      (body.yieldWeighting (letterAutomaton x hx)).HasDoorShareVector (grammar.chart γ m) 0 ∧
      ¬ ∃ C : ℝ, ∀ u, body.InLanguage 0 u → (letterAutomaton x hx).wordWeight u ≤ C := by
  have hpos := (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm).2.1
  have h : 4 * grammar.chart γ m 0 (0 : Fin 2) * grammar.chart γ m 0 (1 : Fin 2) < 1 := by
    have h1 := ((letterAutomaton_iff hadm hm zero_le_one).1).1
      (body.hasDoorShareVector_yieldWeighting_of_le (letterAutomaton 1 zero_le_one) hadm hm (C := 1)
        (fun u _ => by rw [wordWeight_letterAutomaton, one_pow])
        ⟨_, ⟨leafA, rfl⟩, by rw [wordWeight_letterAutomaton, one_pow]; exact one_ne_zero⟩)
    simpa using h1.2
  set a := 4 * grammar.chart γ m 0 (0 : Fin 2) * grammar.chart γ m 0 (1 : Fin 2) with ha
  have ha0 : 0 < a := mul_pos (mul_pos (by norm_num) (hpos _ _)) (hpos _ _)
  obtain ⟨x, hx1, hx2⟩ := exists_between ((one_lt_inv₀ ha0).2 h)
  have hx0 : 0 < x := by linarith
  refine ⟨x, hx0.le, hx1, ((letterAutomaton_iff hadm hm hx0.le).1).2 ⟨hx0, ?_⟩, ?_⟩
  · rw [← ha]
    calc a * x < a * a⁻¹ := mul_lt_mul_of_pos_left hx2 ha0
      _ = 1 := mul_inv_cancel₀ ha0.ne'
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hx1
    have := hC _ ⟨leftComb n, rfl⟩
    rw [wordWeight_letterAutomaton] at this
    rw [length_yield_leftComb] at this
    exact absurd (hn.trans_le (pow_le_pow_right₀ hx1.le n.le_succ)) (not_lt.2 this)

end LetterWeightWitness

end PricedGrammars
