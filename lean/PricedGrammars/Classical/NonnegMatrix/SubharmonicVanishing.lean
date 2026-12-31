/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# A nonnegative vector below its image under a strictly subcritical matrix is zero

A nonnegative vector dominated entrywise by its own image under a nonnegative matrix of
spectral radius below one is zero. The same holds for a vector supported on a set of coordinates
and dominated there, when the block of the matrix on that set has spectral radius below one.

## Main results

* `eq_zero_of_le_mulVec` — **a nonnegative vector dominated by its own image under a
  nonnegative matrix of spectral radius below one vanishes**: iterating the domination bounds
  it by the entries of the matrix powers, which tend to zero.
* `eq_zero_of_le_mulVec_blockOn` — a nonnegative vector vanishing off a set `D` and dominated on `D`
  by its image under a nonnegative matrix, the block on `D` of spectral radius below one, is zero.

## Modeling decisions

* The matrix is real with nonnegative entries; its spectral radius is taken over `ℂ` after
  `Complex.ofReal`, the convention of the library's spectral-radius statements.
* Domination is entrywise: `x i ≤ (B *ᵥ x) i` for every `i`.

## Scope

* Nonnegativity of the matrix and of the vector, and spectral radius strictly below one, are all
  assumed; nothing is claimed at spectral radius one or above.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, ch. 1.

## Tags

nonnegative matrix, spectral radius, subharmonic vector
-/

@[expose] public section

open scoped Topology Asymptotics

open Filter Matrix

namespace Matrix

variable {V : Type*} [Fintype V]

/-! ### A nonnegative vector below its image under a strictly subcritical matrix is zero -/

/-- **A nonnegative vector dominated by its own image vanishes**, under a
nonnegative matrix of spectral radius below one: the domination iterates to a
bound by the entries of the matrix powers, and those tend to zero. -/
theorem eq_zero_of_le_mulVec [DecidableEq V] {B : Matrix V V ℝ} {x : V → ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hspec : spectralRadius ℂ (B.map Complex.ofReal) < 1)
    (hx0 : ∀ i, 0 ≤ x i) (hx : ∀ i, x i ≤ (B *ᵥ x) i) (i : V) : x i = 0 := by
  have hiter : ∀ (n : ℕ) (j : V), x j ≤ (B ^ n *ᵥ x) j := by
    intro n
    induction n with
    | zero => intro j; simp
    | succ n ih =>
        intro j
        have h1 : (B ^ (n + 1) *ᵥ x) j = (B *ᵥ (B ^ n *ᵥ x)) j := by
          rw [pow_succ', ← Matrix.mulVec_mulVec]
        rw [h1]
        exact (hx j).trans (Matrix.mulVec_mono hB ih j)
  have hlim : Tendsto (fun n => (B ^ n *ᵥ x) i) atTop (𝓝 0) := by
    have h1 : ∀ n : ℕ, (B ^ n *ᵥ x) i = ∑ j, (B ^ n) i j * x j := fun _ => rfl
    simp only [h1]
    have h2 : Tendsto (fun n => ∑ j, (B ^ n) i j * x j) atTop (𝓝 (∑ _j : V, (0 : ℝ))) :=
      tendsto_finsetSum _ fun j _ => by
        simpa using
          (Matrix.tendsto_pow_apply_of_spectralRadius_lt_one hspec i j).mul_const (x j)
    simpa using h2
  exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun n => hiter n i)) (hx0 i)

/-- A nonnegative vector vanishing off `D` and below its image under a nonnegative matrix on `D`,
where the block on `D` has spectral radius below one, is zero. -/
theorem eq_zero_of_le_mulVec_blockOn [DecidableEq V] {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {D : Set V}
    (hD : spectralRadius ℂ ((Matrix.blockOn M D).map Complex.ofReal) < 1) {d : V → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hdD : ∀ i, i ∉ D → d i = 0) (hd : ∀ i ∈ D, d i ≤ (M *ᵥ d) i) :
    d = 0 := by
  refine funext (Matrix.eq_zero_of_le_mulVec
    (Matrix.blockOn_nonneg hM D) hD hd0 fun i => ?_)
  by_cases hi : i ∈ D
  · refine (hd i hi).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    beta_reduce
    by_cases hj : j ∈ D
    · rw [Matrix.blockOn_of_mem hi hj]
    · rw [hdD j hj, mul_zero, mul_zero]
  · rw [hdD i hi]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (Matrix.blockOn_nonneg hM D i j) (hd0 j)

end Matrix
