/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Positivity.Basic -- shake: keep (tactic)
import Mathlib.Tactic.Ring

/-!
# Weighted automata with nonnegative weights

A **weighted automaton** on an alphabet `T` with finitely many states `K` has a nonnegative start
weight and a nonnegative final weight at every state, and at every letter a nonnegative matrix of
arc weights. A path reading a word multiplies its start weight, its arc weights and its final
weight, and the weight of the word sums over the paths: it is the start vector times the product of
the letters' matrices times the final vector. The module defines the weight and gives two conditions
under which one bound serves every word.

## Main definitions

* `WeightedAutomaton` — the start weights, the final weights and the matrix of each letter.
* `WeightedAutomaton.wordMatrix` — the product of the letters' matrices along a word.
* `WeightedAutomaton.wordWeight` — the weight of a word.

## Main results

* `WeightedAutomaton.wordMatrix_append` — the matrix of a concatenation is the product of the
  matrices.
* `WeightedAutomaton.wordWeight_eq_sum_paths` — the weight of a word is the sum over its paths: over
  the sequences of `|u| + 1` states, the start weight times the arc weights times the final weight.
* `WeightedAutomaton.wordMatrix_nonneg`, `WeightedAutomaton.wordWeight_nonneg` — nonnegativity.
* `WeightedAutomaton.wordWeight_le_one` — start weights summing to at most one, final weights at
  most one, and rows of every letter's matrix summing to at most one: every word has weight at most
  one.
* `WeightedAutomaton.exists_wordWeight_le_of_acyclic` — a rank of the states that rises strictly
  along every arc of nonzero weight, and one bound on the row sums of the letters' matrices, both
  over a set `A` of letters: the weights of the words over `A` are bounded.
  `WeightedAutomaton.exists_wordWeight_le_of_acyclic_of_finite` — over a finite `A` the bound on the
  row sums comes free.

## Modeling decisions

* The weights are real numbers with nonnegativity fields. The states are finite with decidable
  equality wherever a matrix product is formed; the alphabet is any type, and a bound over all words
  is the case `A = Set.univ`.
* Every arc reads exactly one letter: there are no arcs reading the empty word.
* An automaton without states is allowed, and gives every word the weight `0`.

## Scope

* Equivalence, minimisation and determinisation of weighted automata are not treated, nor are
  weights in a semiring other than the nonnegative reals.
* The two bounds are sufficient conditions; no criterion for the boundedness of the weights is
  given.

## Tags

weighted automaton, transition matrix, word weight, lattice, probabilistic automaton
-/

@[expose] public section

open scoped BigOperators

/-- **A weighted automaton** on the letters `T` with states `K` and nonnegative real weights: a
start weight and a final weight at every state, and at every letter a nonnegative matrix whose entry
at `(k, q)` is the weight of the arc from `k` to `q` reading that letter. -/
structure WeightedAutomaton (T : Type*) (K : Type*) where
  /-- The start weight of a state. -/
  start : K → ℝ
  /-- The final weight of a state. -/
  final : K → ℝ
  /-- The weights of the arcs reading a letter. -/
  Step : T → Matrix K K ℝ
  /-- Start weights are nonnegative. -/
  start_nonneg : ∀ k, 0 ≤ start k
  /-- Final weights are nonnegative. -/
  final_nonneg : ∀ k, 0 ≤ final k
  /-- Arc weights are nonnegative. -/
  Step_nonneg : ∀ a k q, 0 ≤ Step a k q

namespace WeightedAutomaton

variable {T : Type*} {K : Type*} [Fintype K] [DecidableEq K] (W : WeightedAutomaton T K)

/-! ### The weight of a word -/

/-- **The matrix of a word**: the product of its letters' matrices, in reading order. Its entry at
`(k, q)` is the total weight of the paths from `k` to `q` reading the word. -/
def wordMatrix (u : List T) : Matrix K K ℝ := (u.map W.Step).prod

/-- **The weight of a word**: summed over all pairs of states, the start weight of the first state
times the final weight of the second times the entry of the word's matrix between them. -/
def wordWeight (u : List T) : ℝ := ∑ k, ∑ q, W.start k * W.final q * W.wordMatrix u k q

/-- The empty word has the identity matrix. -/
theorem wordMatrix_nil : W.wordMatrix [] = 1 := rfl

/-- The matrix of a word is its first letter's matrix times the matrix of the rest. -/
theorem wordMatrix_cons (a : T) (u : List T) :
    W.wordMatrix (a :: u) = W.Step a * W.wordMatrix u := by simp [wordMatrix]

/-- The matrix of a concatenation is the product of the matrices, in reading order. -/
theorem wordMatrix_append (u v : List T) :
    W.wordMatrix (u ++ v) = W.wordMatrix u * W.wordMatrix v := by simp [wordMatrix]

/-- **The matrix of a word is nonnegative**: every entry of `W.wordMatrix u` is at least `0`. -/
theorem wordMatrix_nonneg (u : List T) (k q : K) : 0 ≤ W.wordMatrix u k q := by
  induction u generalizing k with
  | nil => rw [wordMatrix_nil, Matrix.one_apply]; split_ifs <;> norm_num
  | cons a u ih =>
    rw [wordMatrix_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (W.Step_nonneg _ _ _) (ih j)

/-- **The weight of a word is nonnegative.** -/
theorem wordWeight_nonneg (u : List T) : 0 ≤ W.wordWeight u :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg (W.start_nonneg k) (W.final_nonneg q)) (W.wordMatrix_nonneg u k q)

/-- The entries of a word's matrix, summed against a function of the last state, are the sum over
the state sequences that start at `k` of the product of the arc weights times the function. -/
theorem sum_wordMatrix_mul_eq_sum_paths (u : List T) (f : K → ℝ) (k : K) :
    ∑ q, W.wordMatrix u k q * f q =
      ∑ x : Fin u.length → K,
        (∏ i : Fin u.length, W.Step (u.get i) ((Fin.cons k x : Fin (u.length + 1) → K) i.castSucc)
          ((Fin.cons k x : Fin (u.length + 1) → K) i.succ)) *
        f ((Fin.cons k x : Fin (u.length + 1) → K) (Fin.last _)) := by
  induction u generalizing k with
  | nil => simp [wordMatrix_nil, Matrix.one_apply]
  | cons a u ih =>
    have h1 : ∑ q, W.wordMatrix (a :: u) k q * f q =
        ∑ j, W.Step a k j * ∑ q, W.wordMatrix u j q * f q := by
      simp only [wordMatrix_cons, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [h1]
    simp only [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (u.length + 1) => K) _ _ fun y => ?_
    obtain ⟨j, y⟩ := y
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.length_cons]
    rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc,
      ← Fin.succ_last, List.get_cons_zero, List.get_cons_succ', mul_assoc]

/-- **The weight of a word is the sum over its paths**: over the sequences of `|u| + 1` states, the
start weight of the first state times the weights of the arcs reading the letters of `u` in order
times the final weight of the last state. -/
theorem wordWeight_eq_sum_paths (u : List T) :
    W.wordWeight u = ∑ x : Fin (u.length + 1) → K,
      W.start (x 0) * (∏ i : Fin u.length, W.Step (u.get i) (x i.castSucc) (x i.succ)) *
        W.final (x (Fin.last _)) := by
  have h : W.wordWeight u = ∑ k, W.start k * ∑ q, W.wordMatrix u k q * W.final q := by
    simp only [wordWeight, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => by ring
  rw [h]
  simp only [sum_wordMatrix_mul_eq_sum_paths, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (u.length + 1) => K) _ _ fun y => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, mul_assoc]

/-! ### Bounds on the weight of every word -/

/-- **Substochastic automata weigh every word at most one**: the start weights sum to at most one,
every final weight is at most one, and every row of every letter's matrix sums to at most one. -/
theorem wordWeight_le_one (hstart : ∑ k, W.start k ≤ 1) (hfinal : ∀ k, W.final k ≤ 1)
    (hstep : ∀ a k, ∑ q, W.Step a k q ≤ 1) (u : List T) : W.wordWeight u ≤ 1 := by
  have hrow : ∀ (u : List T) k, ∑ q, W.wordMatrix u k q ≤ 1 := by
    intro u
    induction u with
    | nil => intro k; simp [wordMatrix_nil, Matrix.one_apply]
    | cons a u ih =>
      intro k
      simp only [wordMatrix_cons, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hstep a k)
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (W.Step_nonneg _ _ _) (ih j)
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) hstart
  calc ∑ q, W.start k * W.final q * W.wordMatrix u k q
      ≤ ∑ q, W.start k * W.wordMatrix u k q := Finset.sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (W.start_nonneg k) (hfinal q))
          (W.wordMatrix_nonneg u k q)
    _ = W.start k * ∑ q, W.wordMatrix u k q := (Finset.mul_sum _ _ _).symm
    _ ≤ W.start k := mul_le_of_le_one_right (W.start_nonneg k) (hrow u k)

/-- **An acyclic automaton with bounded rows weighs all words boundedly**, on the words over a set
`A` of letters: a rank `r` of the states rises strictly along every arc of nonzero weight reading a
letter of `A`, and one `B` bounds every row sum of the matrices of the letters of `A`. -/
theorem exists_wordWeight_le_of_acyclic (A : Set T) (r : K → ℕ)
    (hr : ∀ a ∈ A, ∀ k q, W.Step a k q ≠ 0 → r k < r q)
    (hB : ∃ B : ℝ, ∀ a ∈ A, ∀ k, ∑ q, W.Step a k q ≤ B) :
    ∃ C : ℝ, ∀ u, (∀ a ∈ u, a ∈ A) → W.wordWeight u ≤ C := by
  obtain ⟨B₀, hB₀⟩ := hB
  set B := max B₀ 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB : ∀ a ∈ A, ∀ k, ∑ q, W.Step a k q ≤ B := fun a ha k =>
    (hB₀ a ha k).trans (le_max_left _ _)
  set N := Finset.univ.sup r with hN
  have hrN : ∀ k, r k ≤ N := fun k => Finset.le_sup (f := r) (Finset.mem_univ k)
  have hrow : ∀ (u : List T), (∀ a ∈ u, a ∈ A) → ∀ k,
      ∑ q, W.wordMatrix u k q ≤ B ^ (N - r k) := by
    intro u
    induction u with
    | nil => intro _ k; simpa [wordMatrix_nil, Matrix.one_apply] using one_le_pow₀ hB1
    | cons a u ih =>
      intro hu k
      have ha : a ∈ A := hu a List.mem_cons_self
      replace ih := ih fun b hb => hu b (List.mem_cons_of_mem a hb)
      simp only [wordMatrix_cons, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      by_cases hk : ∃ j, W.Step a k j ≠ 0
      · obtain ⟨j₀, hj₀⟩ := hk
        have h1 : N - r k = (N - r k - 1) + 1 := by
          have := hr a ha k j₀ hj₀; have := hrN j₀; omega
        calc ∑ j, W.Step a k j * ∑ q, W.wordMatrix u j q
            ≤ ∑ j, W.Step a k j * B ^ (N - r k - 1) := Finset.sum_le_sum fun j _ => by
              by_cases hj : W.Step a k j = 0
              · rw [hj, zero_mul, zero_mul]
              · refine mul_le_mul_of_nonneg_left ((ih j).trans ?_) (W.Step_nonneg _ _ _)
                exact pow_le_pow_right₀ hB1 (by have := hr a ha k j hj; omega)
          _ = (∑ j, W.Step a k j) * B ^ (N - r k - 1) := (Finset.sum_mul _ _ _).symm
          _ ≤ B * B ^ (N - r k - 1) := mul_le_mul_of_nonneg_right (hB a ha k) (by positivity)
          _ = B ^ (N - r k) := by rw [h1, pow_succ]; simp [mul_comm]
      · push Not at hk
        simp only [hk, zero_mul, Finset.sum_const_zero]
        positivity
  refine ⟨∑ k, W.start k * ((∑ q, W.final q) * B ^ (N - r k)), fun u hu =>
    Finset.sum_le_sum fun k _ => ?_⟩
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (W.start_nonneg k)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (W.final_nonneg q)
  exact (Finset.single_le_sum (f := fun q => W.wordMatrix u k q)
    (fun q _ => W.wordMatrix_nonneg u k q) (Finset.mem_univ q)).trans (hrow u hu k)

/-- **An acyclic automaton over finitely many letters weighs all words boundedly**, whatever its
weights: with `A` finite, no bound on the row sums is asked. -/
theorem exists_wordWeight_le_of_acyclic_of_finite {A : Set T} (hA : A.Finite) (r : K → ℕ)
    (hr : ∀ a ∈ A, ∀ k q, W.Step a k q ≠ 0 → r k < r q) :
    ∃ C : ℝ, ∀ u, (∀ a ∈ u, a ∈ A) → W.wordWeight u ≤ C := by
  obtain ⟨B, hB⟩ := ((hA.prod (Set.finite_univ (α := K))).image
    fun x : T × K => ∑ q, W.Step x.1 x.2 q).bddAbove
  exact W.exists_wordWeight_le_of_acyclic A r hr
    ⟨B, fun a ha k => hB ⟨(a, k), ⟨ha, Set.mem_univ k⟩, rfl⟩⟩

end WeightedAutomaton
