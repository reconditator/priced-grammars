/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.PolynomialSystem.Basic
import PricedGrammars.Classical.PolynomialSystem.ClosedVariableSets

/-!
# The system stopped outside a set of variables

For a set `L` of variables, the stopped system keeps the monomials at the variables of `L` and, at
every other variable, keeps the coefficients of the monomials and sets their exponents to zero. This
module defines it and relates its values, iterates, mean matrix, reachability and classes to those
of the system. The mechanism is that on a closed set nothing outside is ever read.

## Main definitions

* `MonotonePolySystem.stopOutside` — the system stopped outside `L`.

## Main results

* `iterate_evalReal_stopOutside` — on a closed set the stopped system iterates as the system.
* `meanMatrix_stopOutside_eq_blockOn` — on a closed `L` the mean matrix of the stopped system is the
  block of the mean matrix on `L`.
* `reachable_stopOutside_iff`, `isClass_stopOutside_iff` — reachability and classes of the stopped
  system on a closed set.

## Modeling decisions

* A set `L` is closed when a nonzero entry of the mean matrix from a variable of `L` ends in `L`.

## Scope

* The results on iterates, on the mean matrix as a block, on its powers on the rows of `L`, on
  reachability and on classes ask the set to be closed.

## Tags

polynomial system, block, closed set
-/

@[expose] public section

open scoped ProbabilityTheory

namespace MonotonePolySystem

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

open scoped Classical in
/-- **The system stopped outside a set `L` of variables**: at a variable of `L` the monomials are
kept; at a variable outside `L` they keep their coefficients and their exponents become zero. -/
noncomputable def stopOutside (F : MonotonePolySystem V) (L : Set V) : MonotonePolySystem V where
  Monomial := F.Monomial
  monomialFintype := F.monomialFintype
  coeff := F.coeff
  coeff_nonneg := F.coeff_nonneg
  exponent R k S := if R ∈ L then F.exponent R k S else 0

end

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]
variable (F)

omit [DecidableEq V] in
open scoped Classical in
/-- At a variable of `L` the stopped system takes the value of the system. -/
theorem evalReal_stopOutside_of_mem (L : Set V) {R : V} (hR : R ∈ L) (y : V → ℝ) :
    (stopOutside F L).evalReal y R = F.evalReal y R := by
  change ∑ k : F.Monomial R, F.coeff R k * ∏ S, y S ^ (if R ∈ L then F.exponent R k S else 0) =
    ∑ k : F.Monomial R, F.coeff R k * ∏ S, y S ^ F.exponent R k S
  simp only [if_pos hR]

omit [DecidableEq V] in
open scoped Classical in
/-- At a variable outside `L` the stopped system takes the sum of the coefficients there. -/
theorem evalReal_stopOutside_of_notMem (L : Set V) {R : V} (hR : R ∉ L) (y : V → ℝ) :
    (stopOutside F L).evalReal y R = ∑ k, F.coeff R k := by
  change ∑ k : F.Monomial R, F.coeff R k * ∏ S, y S ^ (if R ∈ L then F.exponent R k S else 0) = _
  simp only [if_neg hR, pow_zero, Finset.prod_const_one, mul_one]

omit [DecidableEq V] in
/-- Stopping a probabilistic system outside a set leaves it probabilistic. -/
theorem isProbabilistic_stopOutside (L : Set V) (hF : F.IsProbabilistic) :
    (stopOutside F L).IsProbabilistic := by
  classical
  funext R
  by_cases hR : R ∈ L
  · rw [evalReal_stopOutside_of_mem F L hR]; exact congrFun hF R
  · rw [evalReal_stopOutside_of_notMem F L hR]; exact IsProbabilistic.sum_coeff_eq_one hF R

omit [Fintype V] [DecidableEq V] in
open scoped Classical in
/-- The mean matrix of the stopped system has the rows of the mean matrix on `L` and zero rows
outside. -/
theorem meanMatrix_stopOutside_apply (L : Set V) (R S : V) :
    (stopOutside F L).meanMatrix R S = if R ∈ L then F.meanMatrix R S else 0 := by
  change ∑ k : F.Monomial R, F.coeff R k * ((if R ∈ L then F.exponent R k S else 0 : ℕ) : ℝ) = _
  split_ifs with h
  · rfl
  · simp

omit [DecidableEq V] in
/-- On a closed set of variables the stopped system iterates as the system. -/
theorem iterate_evalReal_stopOutside {L : Set V} (hL : ∀ R ∈ L, ∀ S, F.meanMatrix R S ≠ 0 → S ∈ L)
    (y : V → ℝ) (n : ℕ) : ∀ R ∈ L, (stopOutside F L).evalReal^[n] y R = F.evalReal^[n] y R := by
  induction n with
  | zero => intro R _; rfl
  | succ n ih =>
    intro R hR
    rw [Function.iterate_succ_apply' (stopOutside F L).evalReal,
      Function.iterate_succ_apply' F.evalReal, evalReal_stopOutside_of_mem F L hR]
    exact evalReal_congr_of_closed_meanMatrix F hL ih hR

/-- For closed `L`, the powers of the two mean matrices agree on the rows of `L`. -/
theorem meanMatrix_stopOutside_pow_apply {L : Set V}
    (hL : ∀ R ∈ L, ∀ S, F.meanMatrix R S ≠ 0 → S ∈ L) (k : ℕ) :
    ∀ R ∈ L, ∀ S, ((stopOutside F L).meanMatrix ^ k) R S = (F.meanMatrix ^ k) R S := by
  classical
  induction k with
  | zero => intro R _ S; rw [pow_zero, pow_zero]
  | succ k ih =>
    intro R hR S
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [meanMatrix_stopOutside_apply, if_pos hR]
    by_cases hM : F.meanMatrix R T = 0
    · rw [hM, zero_mul, zero_mul]
    · rw [ih T (hL R hR T hM) S]

/-- A positive power of the mean matrix of the stopped system is zero on the rows outside `L`. -/
theorem meanMatrix_stopOutside_pow_succ_of_notMem (L : Set V) (k : ℕ) {R : V} (hR : R ∉ L) (S : V) :
    ((stopOutside F L).meanMatrix ^ (k + 1)) R S = 0 := by
  classical
  rw [pow_succ', Matrix.mul_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  rw [meanMatrix_stopOutside_apply, if_neg hR, zero_mul]

/-- For closed `L`, `R` reaches `S` in the stopped system exactly when `R ∈ L` and `R` reaches
`S` in the system. -/
theorem reachable_stopOutside_iff {L : Set V} (hL : ∀ R ∈ L, ∀ S, F.meanMatrix R S ≠ 0 → S ∈ L)
    {R S : V} :
    (stopOutside F L).meanMatrix.Reachable R S ↔ R ∈ L ∧ F.meanMatrix.Reachable R S := by
  constructor
  · rintro ⟨k, hk, hp⟩
    have hR : R ∈ L := by
      by_contra hR
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hp' : 0 < ((stopOutside F L).meanMatrix ^ (m + 1)) R S := hp
      rw [meanMatrix_stopOutside_pow_succ_of_notMem F L m hR S] at hp'
      exact lt_irrefl _ hp'
    exact ⟨hR, k, hk, by rw [← meanMatrix_stopOutside_pow_apply F hL k R hR S]; exact hp⟩
  · rintro ⟨hR, k, hk, hp⟩
    exact ⟨k, hk, by rw [meanMatrix_stopOutside_pow_apply F hL k R hR S]; exact hp⟩

/-- For closed `L`, the classes of the stopped system are the classes of the system inside `L`. -/
theorem isClass_stopOutside_iff {L : Set V} (hL : ∀ R ∈ L, ∀ S, F.meanMatrix R S ≠ 0 → S ∈ L)
    {C : Set V} :
    (stopOutside F L).meanMatrix.IsClass C ↔ F.meanMatrix.IsClass C ∧ C ⊆ L := by
  constructor
  · intro hC
    have hsub : C ⊆ L := fun c hc => ((reachable_stopOutside_iff F hL).1 (hC.connected c hc c hc)).1
    refine ⟨⟨hC.nonempty, fun a ha b hb =>
      ((reachable_stopOutside_iff F hL).1 (hC.connected a ha b hb)).2,
      fun x ⟨c, hc, hxc⟩ ⟨c', hc', hc'x⟩ => ?_⟩, hsub⟩
    have hxL : x ∈ L := by
      obtain ⟨k, -, hp⟩ := hc'x
      exact mem_of_meanMatrix_pow_pos_of_closed F hL k c' (hsub hc') x hp
    exact hC.maximal x ⟨c, hc, (reachable_stopOutside_iff F hL).2 ⟨hxL, hxc⟩⟩
      ⟨c', hc', (reachable_stopOutside_iff F hL).2 ⟨hsub hc', hc'x⟩⟩
  · rintro ⟨hC, hsub⟩
    exact ⟨hC.nonempty, fun a ha b hb =>
        (reachable_stopOutside_iff F hL).2 ⟨hsub ha, hC.connected a ha b hb⟩,
      fun x ⟨c, hc, hxc⟩ ⟨c', hc', hc'x⟩ => hC.maximal x
        ⟨c, hc, ((reachable_stopOutside_iff F hL).1 hxc).2⟩
          ⟨c', hc', ((reachable_stopOutside_iff F hL).1 hc'x).2⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- On a set `C ⊆ L` the two mean matrices have the same block. -/
theorem blockOn_meanMatrix_stopOutside {L C : Set V} (hsub : C ⊆ L) :
    Matrix.blockOn (stopOutside F L).meanMatrix C = Matrix.blockOn F.meanMatrix C := by
  classical
  ext i j
  by_cases h : i ∈ C ∧ j ∈ C
  · rw [Matrix.blockOn_of_mem h.1 h.2, Matrix.blockOn_of_mem h.1 h.2, meanMatrix_stopOutside_apply,
      if_pos (hsub h.1)]
  · rcases not_and_or.1 h with hi | hj
    · rw [Matrix.blockOn_of_notMem_left hi, Matrix.blockOn_of_notMem_left hi]
    · rw [Matrix.blockOn_of_notMem_right hj, Matrix.blockOn_of_notMem_right hj]

omit [Fintype V] [DecidableEq V] in
/-- For closed `L`, the mean matrix of the stopped system is the block of the mean matrix on
`L`. -/
theorem meanMatrix_stopOutside_eq_blockOn {L : Set V}
    (hL : ∀ R ∈ L, ∀ S, F.meanMatrix R S ≠ 0 → S ∈ L) :
    (stopOutside F L).meanMatrix = Matrix.blockOn F.meanMatrix L := by
  classical
  ext R S
  rw [meanMatrix_stopOutside_apply]
  by_cases hR : R ∈ L
  · rw [if_pos hR]
    by_cases hS : S ∈ L
    · rw [Matrix.blockOn_of_mem hR hS]
    · rw [Matrix.blockOn_of_notMem_right hS]
      by_contra h
      exact hS (hL R hR S h)
  · rw [if_neg hR, Matrix.blockOn_of_notMem_left hR]

end

section

variable {W : Type*} [Fintype W] [DecidableEq W] {F F' : MonotonePolySystem W} {L C : Set W}

omit [Fintype W] [DecidableEq W] in
/-- Two systems whose mean matrices have the same rows on `L` have the same mean matrix when both
are stopped outside `L`. -/
theorem meanMatrix_stopOutside_eq_of_rows
    (h : ∀ R ∈ L, ∀ S, F.meanMatrix R S = F'.meanMatrix R S) :
    (stopOutside F L).meanMatrix = (stopOutside F' L).meanMatrix := by
  classical
  ext R S
  rw [meanMatrix_stopOutside_apply, meanMatrix_stopOutside_apply]
  split_ifs with hR
  · exact h R hR S
  · rfl

end

end MonotonePolySystem
