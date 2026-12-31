/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Basic

/-!
# The exact defect of an arbitrary trial vector

`Matrix.neumannSolve` solves `y = d + M·y` whenever the Neumann series of `M` is entrywise
summable. Take any trial vector `x` whatsoever — not a solution, not a supersolution, not even
nonnegative — and form its **residual** `x − (d + M·x)`. Then

    `neumannSolve M d = x − neumannSolve M (x − (d + M·x))`.

The correction from the trial vector to the Neumann solution is the Neumann solve of the trial
vector's own residual, exactly; it follows from the uniqueness of the solution of the affine
system.

Nothing is assumed about `x`. Two readings follow: a vanishing residual makes `x` the Neumann
solution, and, when `M` is entrywise nonnegative, a nonnegative residual — the supersolution
condition `d + M·x ≤ x` — makes the correction nonnegative, so the Neumann solution lies below
`x`.

## Main results

* `neumannSolve_eq_sub_defect` — **the defect identity**, at any trial vector `x` and any `d`,
  under entrywise summability of the powers of `M` (`hsum`).
* `neumannSolve_eq_of_residual_eq_zero` — under `hsum`, a vector with `x = d + M·x` is the
  Neumann solution.
* `neumannSolve_le_of_residual_nonneg` — under `hsum` and `0 ≤ M` entrywise, a supersolution
  `d + M·x ≤ x` dominates the Neumann solution pointwise.

## Modeling decisions

* The system is real-valued (`V → ℝ`, `Matrix V V ℝ`) over a finite, decidable vertex type; the
  solution object is `neumannSolve`, the entrywise sum `Σ_k M^k d`, and every statement carries
  the summability hypothesis `hsum` that makes it the unique solution.
* The trial vector `x` is arbitrary: no sign, no fixed-point property and no relation to `d` or
  `M` is assumed in the identity itself.

## Scope

* Every result assumes the entrywise summability `hsum`; nothing here proves it for a given
  matrix.
* The comparison `neumannSolve_le_of_residual_nonneg` needs `M` entrywise nonnegative; the
  identity does not. Only the one-sided bound below a supersolution is stated; no matching
  lower bound from a subsolution is stated in this module.
* The correction term is itself a Neumann solve; this module gives no bound on its size.
* The identity is stated for an abstract matrix and vector.

## Tags

Neumann series, affine system, supersolution, residual, defect identity
-/

@[expose] public section

open scoped BigOperators Topology Matrix

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The identity -/

section Defect

variable {M : Matrix V V ℝ}

/-- **The defect identity.** The Neumann solution is any trial vector corrected by the Neumann solve
of that vector's residual. No hypothesis on `x`. Here the powers of `M` are entrywise summable. -/
theorem neumannSolve_eq_sub_defect (hsum : ∀ i j, Summable fun k => (M ^ k) i j)
    (d x : V → ℝ) :
    neumannSolve M d = x - neumannSolve M (x - (d + M *ᵥ x)) := by
  refine (eq_neumannSolve hsum (d := d)
    (y := x - neumannSolve M (x - (d + M *ᵥ x))) ?_).symm
  have he := neumannSolve_eq hsum (x - (d + M *ᵥ x))
  funext i
  have hmv : (M *ᵥ (x - neumannSolve M (x - (d + M *ᵥ x)))) i
      = (M *ᵥ x) i - (M *ᵥ neumannSolve M (x - (d + M *ᵥ x))) i := by
    rw [Matrix.mulVec_sub]; rfl
  have hei := congrFun he i
  simp only [Pi.add_apply, Pi.sub_apply] at hei ⊢
  rw [hmv]
  linarith

/-- A trial vector with vanishing residual **is** the Neumann solution. Here the powers of `M` are
entrywise summable. -/
theorem neumannSolve_eq_of_residual_eq_zero
    (hsum : ∀ i j, Summable fun k => (M ^ k) i j) {d x : V → ℝ}
    (hx : x = d + M *ᵥ x) : neumannSolve M d = x := by
  rw [neumannSolve_eq_sub_defect hsum d x, ← hx, sub_self]
  have hzero : neumannSolve M (0 : V → ℝ) = 0 := by
    funext i
    rw [neumannSolve]
    simp
  rw [hzero, sub_zero]

/-- **A supersolution dominates the Neumann solution**, with the gap named: the correction is the
Neumann solve of the nonnegative residual. Here the powers of `M` are entrywise summable and `M` is
entrywise nonnegative. -/
theorem neumannSolve_le_of_residual_nonneg
    (hsum : ∀ i j, Summable fun k => (M ^ k) i j) (hM : ∀ i j, 0 ≤ M i j)
    {d x : V → ℝ} (hx : ∀ i, (d + M *ᵥ x) i ≤ x i) (i : V) :
    neumannSolve M d i ≤ x i := by
  have hres : ∀ j, 0 ≤ (x - (d + M *ᵥ x)) j := fun j => by
    simp only [Pi.sub_apply]; linarith [hx j]
  have hnn : 0 ≤ neumannSolve M (x - (d + M *ᵥ x)) i := by
    rw [neumannSolve]
    exact tsum_nonneg fun k => Matrix.mulVec_nonneg (Matrix.pow_apply_nonneg hM k) hres i
  have h := congrFun (neumannSolve_eq_sub_defect hsum d x) i
  simp only [Pi.sub_apply] at h
  linarith

end Defect

end Matrix
