/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Basic
public import PricedGrammars.Pricing.PricingOutput

/-!
# The count matrix and the count system of a count vector

A count vector `N` is a real function on the productions of a skeleton. This file names the
statistics of `N` the count-level pricing is written with, at a general charge: the rule mass
`N(R) = Σ_{p ∈ R} N(p)`, the counted inflow `Σ_q N(q)·c_q(R)`, the count matrix
`M_N(R,S) = Σ_p N(p)·c_p(S)/N(R)`, the per-visit charge `Σ_p N(p)·γ(p)/N(R)`, and the count
system `N(R)·x(R) = Σ_p N(p)·γ_x(p)` with its Neumann solve.

## Main definitions

* `Skeleton.ruleMass`, `Skeleton.countInflow` — `N(R)` and `Σ_q N(q)·c_q(R)`.
* `Skeleton.countMatrix`, `Skeleton.countCharge` — the count matrix and the
  per-visit charge of a count vector.
* `Skeleton.IsCountSystemSolution`, `Skeleton.countSystemSolution` — the count
  system at a charge and its Neumann solve.

## Main results

* `Skeleton.ruleMass_mul_eq_iff` — at a rule of positive mass the count system reads in
  affine form `x(R) = countCharge(R) + (M_N·x)(R)`.
* `Skeleton.isCountSystemSolution_countSystemSolution` — the Neumann solve solves the count
  system when the powers of the count matrix are entrywise summable.
* `Skeleton.eq_countSystemSolution_of_isCountSystemSolution` — under that summability, at
  nonnegative counts whose counted productions reference only rules of positive mass, every
  solution of the count system equals the Neumann solve on the rules of positive mass.
* `Skeleton.countMatrix_nonneg` — the count matrix is nonnegative at nonnegative counts.

## Modeling decisions

* **Counts are data, not rows.** The count matrix and the per-visit charge are statistics of a
  count vector, written directly as quotients by `N(R)`; no probability row is formed from
  counts, and the count system is solved in pricing coordinates (the production charges
  `γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)` of `Skeleton.prodChargeFun`).
* **The charge is a separate argument.** Every charge is a `G.ProdFun`; the skeleton's `cost` field
  is never read.
* **Count system.** `countSystemSolution γ N` is `Matrix.neumannSolve` of the count matrix and the
  per-visit charge. JUNK VALUES: `0` at every coordinate whose series does not converge; `0` at a
  rule with `N(R) = 0` (its row of the count matrix and its per-visit charge are `0`, by Lean's
  `a / 0 = 0`). The count system itself is the predicate `Skeleton.IsCountSystemSolution`,
  read only on the rules with `N(R) > 0`.

## Scope

Objects, definitional lemmas and the count-system statements listed above, at every count
vector, every charge and on every skeleton. The solve and uniqueness statements take the
summability of the powers of the count matrix as a hypothesis, and uniqueness holds only on the
rules of positive mass. Nothing here proves that the powers of the count matrix are summable
(spectral radius below one) or that the solution of the count system is positive. Corpora, flow
conservation and anchoring are in `PricedGrammars.Estimation.CorpusCounts`.

## Tags

count vector, count matrix, count system, Neumann solve
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

/-- **The rule mass** `N(R) := Σ_{p ∈ R} N(p)` of a function `N` on productions. -/
def ruleMass {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    (N : G.ProdFun) : V → ℝ := fun R => ∑ p : G.Production R, N R p

/-- A state `x` **solves the count system** of `N` at a charge `γ`: at every rule with
`N(R) > 0`, `N(R)·x(R) = Σ_{p ∈ R} N(p)·γ_x(p)`, with `γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)` the
production charges `Skeleton.prodChargeFun`. Rules with `N(R) ≤ 0` are not
constrained. -/
def IsCountSystemSolution {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    (γ N : G.ProdFun) (x : V → ℝ) : Prop :=
  ∀ R, 0 < G.ruleMass N R →
    G.ruleMass N R * x R = ∑ p : G.Production R, N R p * G.prodChargeFun γ x R p

/-- **The per-visit charge** of a count vector at a charge `γ`:
`Σ_{p ∈ R} N(p)·γ(p) / N(R)`. JUNK VALUE: `0` at a rule with `N(R) = 0`. -/
noncomputable def countCharge {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (γ N : G.ProdFun) : V → ℝ :=
  fun R => (∑ p : G.Production R, N R p * γ R p) / G.ruleMass N R

/-- Unfolding the per-visit charge. -/
@[simp]
lemma countCharge_apply {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    (γ N : G.ProdFun) (R : V) : G.countCharge γ N R = (∑ p, N R p * γ R p) / G.ruleMass N R := rfl

/-- **The counted inflow** `Σ_q N(q)·c_q(R)` into a rule `R`: every production `q` of every rule
contributes `N(q)` times the number of references of `q` to `R`. -/
def countInflow {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    (N : G.ProdFun) : V → ℝ :=
  fun R => ∑ T : V, ∑ q : G.Production T, N T q * (G.mult T q R : ℝ)

/-- Unfolding the counted inflow. -/
@[simp]
lemma countInflow_apply {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    (N : G.ProdFun) (R : V) : G.countInflow N R = ∑ T, ∑ q, N T q * (↑(G.mult T q R) : ℝ) := rfl

/-- **The count matrix** `M_N(R,S) := Σ_{p ∈ R} N(p)·c_p(S) / N(R)`: a statistic of `N`.
JUNK VALUE: the row of a rule with `N(R) = 0` is `0`. -/
noncomputable def countMatrix {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (N : G.ProdFun) : Matrix V V ℝ :=
  Matrix.of fun R S => (∑ p : G.Production R, N R p * (G.mult R p S : ℝ)) / G.ruleMass N R

/-- The entries of the count matrix. -/
@[simp]
lemma countMatrix_apply {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    (N : G.ProdFun) (R S : V) : G.countMatrix N R S = (∑ p, N R p * (↑(G.mult R p S) : ℝ)) /
    G.ruleMass N R := rfl

/-- The count matrix of a skeleton is entrywise nonnegative at nonnegative counts. -/
theorem countMatrix_nonneg {V : Type*} [Fintype V] (H : PricedGrammars.Skeleton V)
    {N : H.ProdFun} (hN : ∀ (R : V) (p : H.Production R), (0 : ℝ) ≤ N R p) (R S : V) : (0 : ℝ) ≤
    H.countMatrix N R S := by
  rw [countMatrix_apply]
  exact div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hN R p) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun p _ => hN R p)

/-- **The Neumann solve of the count system** `Γ̄_N := Σ_k M_N^k·d_N` at a charge `γ`, with `M_N`
the count matrix and `d_N` the per-visit charge. JUNK VALUES: `0` at every coordinate whose
series does not converge, and `0` at every rule with `N(R) = 0`. -/
noncomputable def countSystemSolution {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) [DecidableEq V] (γ N : G.ProdFun) : V → ℝ :=
  (G.countMatrix N).neumannSolve (G.countCharge γ N)

/-- Unfolding the Neumann solve of the count system. -/
lemma countSystemSolution_apply {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) [DecidableEq V] (γ N : G.ProdFun) (R : V) :
    G.countSystemSolution γ N R = ∑' (k : ℕ), (G.countMatrix N ^ k).mulVec (G.countCharge γ N) R :=
    rfl

/-- The count system in affine form: at a rule of positive mass it is
`x(R) = countCharge(R) + (countMatrix·x)(R)`. -/
theorem ruleMass_mul_eq_iff {V : Type*} [Fintype V] (H : PricedGrammars.Skeleton V)
    (γ N : H.ProdFun) (x : V → ℝ) {R : V} (hR : (0 : ℝ) < H.ruleMass N R) :
    H.ruleMass N R * x R = ∑ p, N R p * H.prodChargeFun γ x R p ↔
      x R = (H.countCharge γ N + (H.countMatrix N).mulVec x) R := by
  have hne : H.ruleMass N R ≠ 0 := hR.ne'
  have hexp : ∑ p : H.Production R, N R p * H.prodChargeFun γ x R p =
      H.ruleMass N R * (H.countCharge γ N + H.countMatrix N *ᵥ x) R := by
    simp only [Pi.add_apply, countCharge_apply, Matrix.mulVec, dotProduct, countMatrix_apply,
      prodChargeFun_apply]
    rw [mul_add, mul_div_cancel₀ _ hne, Finset.mul_sum]
    simp_rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hne, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [hexp]
  exact ⟨fun h => mul_left_cancel₀ hne h, fun h => by rw [h]⟩

/-- **Uniqueness of the count-system solution on the rules of positive mass**, when the powers of
the count matrix are summable and every rule referenced by a counted production has positive
mass. -/
theorem eq_countSystemSolution_of_isCountSystemSolution {V : Type*} [Fintype V]
    (H : PricedGrammars.Skeleton V) [DecidableEq V] {γ N : H.ProdFun}
    (hsum : ∀ (i j : V), Summable fun k ↦ (H.countMatrix N ^ k) i j)
    (hclosed : ∀ (R : V) (p : H.Production R) (S : V), (0 : ℝ) < N R p → H.mult R p S ≠ (0 : ℕ) →
      (0 : ℝ) < H.ruleMass N S)
    (hN : ∀ (R : V) (p : H.Production R), (0 : ℝ) ≤ N R p) {x : V → ℝ}
    (hx : H.IsCountSystemSolution γ N x) (R : V) (hR : (0 : ℝ) < H.ruleMass N R) : x R =
    H.countSystemSolution γ N R := by
  classical
  set y : V → ℝ := fun R => if 0 < H.ruleMass N R then x R else 0 with hy
  have hrow : ∀ R S, ¬ 0 < H.ruleMass N S → H.countMatrix N R S = 0 := by
    intro R S hS
    rw [countMatrix_apply]
    refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun p _ => ?_))
    rcases (hN R p).lt_or_eq with hp | hp
    · by_cases hm : H.mult R p S = 0
      · simp [hm]
      · exact absurd (hclosed R p S hp hm) hS
    · rw [← hp, zero_mul]
  have hmv : ∀ R, (H.countMatrix N *ᵥ y) R = (H.countMatrix N *ᵥ x) R := by
    intro R
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : 0 < H.ruleMass N S
    · rw [hy]
      dsimp only
      rw [if_pos hS]
    · rw [hrow R S hS, zero_mul, zero_mul]
  have hfix : y = H.countCharge γ N + H.countMatrix N *ᵥ y := by
    funext R
    by_cases hR : 0 < H.ruleMass N R
    · rw [Pi.add_apply, hmv R]
      simp only [hy, if_pos hR]
      exact (H.ruleMass_mul_eq_iff γ N x hR).mp (hx R hR)
    · have h0 : H.ruleMass N R = 0 :=
        le_antisymm (not_lt.mp hR) (Finset.sum_nonneg fun p _ => hN R p)
      simp only [hy, if_neg hR, Pi.add_apply, countCharge_apply, h0, div_zero, zero_add,
        Matrix.mulVec, dotProduct, countMatrix_apply, zero_mul, Finset.sum_const_zero]
  have := congrFun (Matrix.eq_neumannSolve hsum hfix) R
  simp only [hy, if_pos hR] at this
  exact this

/-- **The Neumann solve solves the count system** when the powers of the count matrix are
entrywise summable. -/
theorem isCountSystemSolution_countSystemSolution {V : Type*} [Fintype V]
    (H : PricedGrammars.Skeleton V) [DecidableEq V] {γ N : H.ProdFun}
    (hsum : ∀ (i j : V), Summable fun k ↦ (H.countMatrix N ^ k) i j) : H.IsCountSystemSolution γ N
    (H.countSystemSolution γ N) := by
  intro R hR
  rw [H.ruleMass_mul_eq_iff γ N _ hR]
  exact congrFun (Matrix.neumannSolve_eq hsum (H.countCharge γ N)) R

end Skeleton

end PricedGrammars
