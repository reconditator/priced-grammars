/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate

/-!
# The Neumann solve at the constant source, and pruning

Two facts on the Neumann solve `neumannSolve M d = Σ_k M^k·d` of the affine system
`y = d + M·y`: a direction that lowers its residual, and the locality of a Neumann solve on a
set closed under the nonzero entries of `M`.

* **A direction that lowers the residual.** For the system `y = d + M·y`, adding `t` times a
  direction `z` moves the residual by `t·(M·z − z)`. The Neumann solve at the constant source,
  `neumannSolve M 1`, satisfies `M·z − z = −1` at a subcritical `M` (by
  `Matrix.neumannSolve_affine`), and at a nonnegative subcritical `M` it is at least
  one everywhere.
* **Pruning.** A Neumann solve at an index of a set closed under the nonzero entries of `M`
  reads only the entries and the source on that set.

## Main results

* `Matrix.one_le_neumannSolve_one` — at an entrywise-nonnegative
  matrix of spectral radius below one, the Neumann solve at the constant source is at least one
  at every index.
* `Matrix.neumannSolve_eq_of_eqOn_of_closed` — if a set of
  indices is closed under the nonzero entries of `M`, and `M'` and `d'` agree with `M` and `d`
  on it, the two Neumann solves agree at every index of the set.

## Modeling decisions

* **Matrices and reals.** The results are stated for a real matrix `M` indexed by a finite type
  and real source vectors.
* **Real layer.** Everything is stated over `ℝ`, with the Neumann solve `Matrix.neumannSolve`.

## Scope

`one_le_neumannSolve_one` needs `M` entrywise nonnegative and of spectral radius below one.
Pruning is the term-by-term identity of the two Neumann series on the closed set: it assumes no
summability and says nothing outside the set, and it is a statement about real values only.

## Tags

Neumann series, supersolution, pruning, nonnegative matrix
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]


/-! ### A direction that lowers the residual

For `y = d + M·y` the residual at a candidate `y` is `d + M·y − y`. Adding a
multiple of a direction `z` moves that residual by the same multiple of
`M·z − z`, so a direction is useful exactly when `M·z − z` is negative. -/

/-- **That direction is strictly positive**, indeed at least one everywhere: it is the constant
source plus a nonnegative continuation. Here `M` is nonnegative with spectral radius below one. -/
theorem one_le_neumannSolve_one {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hrho : spectralRadius ℂ (M.map Complex.ofReal) < 1) (R : V) :
    1 ≤ Matrix.neumannSolve M 1 R := by
  have h := congrFun (Matrix.neumannSolve_affine hrho (1 : V → ℝ)) R
  have hnn : 0 ≤ (M *ᵥ Matrix.neumannSolve M 1) R := by
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_nonneg fun S _ =>
      mul_nonneg (hM R S)
        (Matrix.neumannSolve_nonneg hM (fun _ => zero_le_one) S)
  simp only [Pi.add_apply, Pi.one_apply] at h
  linarith


/-! ### Pruning: a solve reads only what it can reach -/

/-- **A solve reads only what it can reach.** If a set of indices is closed
under the nonzero entries of `M`, and `M'` and the second source agree with `M`
and the first on it, then the two Neumann solves agree there — whatever the two
systems do outside the set. Every term of the series agrees, so no summability
is needed. -/
theorem neumannSolve_eq_of_eqOn_of_closed {M M' : Matrix V V ℝ} {d d' : V → ℝ}
    {L : Finset V} (hclosed : ∀ R ∈ L, ∀ S : V, M R S ≠ 0 → S ∈ L)
    (hM : ∀ R ∈ L, ∀ S : V, M R S = M' R S) (hd : ∀ R ∈ L, d R = d' R) {R : V}
    (hR : R ∈ L) :
    Matrix.neumannSolve M d R = Matrix.neumannSolve M' d' R := by
  have key : ∀ (k : ℕ) (T : V), T ∈ L → ((M ^ k) *ᵥ d) T = ((M' ^ k) *ᵥ d') T := by
    intro k
    induction k with
    | zero =>
        intro T hT
        rw [pow_zero, pow_zero, Matrix.one_mulVec, Matrix.one_mulVec, hd T hT]
    | succ k ih =>
        intro T hT
        rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hMS : M T S = 0
        · rw [hMS, ← hM T hT S, hMS, zero_mul, zero_mul]
        · rw [hM T hT S, ih S (hclosed T hT S hMS)]
  exact tsum_congr fun k => key k R hR

end Matrix
