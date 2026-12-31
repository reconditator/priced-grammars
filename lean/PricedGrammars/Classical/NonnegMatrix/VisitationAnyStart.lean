/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Basic

/-!
# The affine iteration from an arbitrary start

The fixed-point iteration `v ↦ e + M·v` of a real square matrix `M`, run from an
ARBITRARY initial vector rather than from `0`. Under entrywise summability of the powers
of `M` the iterates converge coordinatewise to the Neumann solve `Σ_k M^k·e`. No contraction
constant, no norm and no choice of start enters the statements: the warm start is free.

The engine is the exact iterate identity
`(v ↦ e + M·v)^[k] v₀ = Σ_{j<k} M^j·e + M^k·v₀` — the Neumann partial sum plus
a start-dependent remainder that the summability hypothesis kills.

## Main results

* `Matrix.iterate_affine_eq_sum_add_pow_mulVec` — the
  exact iterate identity, for every `k` and every start.
* `Matrix.tendsto_iterate_affine_of_summable` — under
  entrywise summability of the powers, the iterates converge to
  `neumannSolve M e` from every start.
* `Matrix.tendsto_iterate_affine_transpose_of_summable` —
  the same for the transposed iteration `v ↦ e + Mᵀ·v`, whose summability
  hypothesis is supplied by `Matrix.summable_transpose_pow_entry`.

## Modeling decisions

* The iteration is written as `Function.iterate` of the plain map
  `fun v => e + M *ᵥ v`, so the statements quantify over the actual iterates of
  the map a solver runs, not over an auxiliary sequence defined by a recurrence.
* The limit is named by `neumannSolve M e` rather than by a `tsum` spelled out in place, so the
  identification results of `PricedGrammars.Classical.NonnegMatrix.Basic` (`neumannSolve_eq`,
  `eq_neumannSolve`) apply verbatim.
* The statements under the summability hypothesis need no sign condition on `M` or `e`.

## Scope

* Every convergence statement is coordinatewise and qualitative: no rate is given.
* Without entrywise summability of the powers nothing is claimed; in particular no statement
  covers a matrix whose Neumann series diverges.
* The statements are for an abstract matrix only: no certificate that supplies the
  summability hypothesis from a supersolution is stated in this module.

## References

* R. S. Varga, *Matrix Iterative Analysis*, Prentice-Hall, 1962.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 7 (iterative methods for linear systems).

## Tags

nonnegative matrix, Neumann series, affine fixed point, iteration, warm start
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {M : Matrix V V ℝ} {e : V → ℝ}

/-! ### The iterate identity -/

/-- **The affine iterate, in closed form.** The `k`-th iterate of `v ↦ e + M·v` is the `k`-th
Neumann partial sum plus the start propagated by `M^k`. -/
theorem iterate_affine_eq_sum_add_pow_mulVec (M : Matrix V V ℝ) (e v₀ : V → ℝ)
    (k : ℕ) :
    (fun v => e + M *ᵥ v)^[k] v₀
      = (∑ j ∈ Finset.range k, (M ^ j) *ᵥ e) + (M ^ k) *ᵥ v₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Matrix.mulVec_add, Matrix.mulVec_sum,
        Finset.sum_range_succ' (fun j => (M ^ j) *ᵥ e) k, Matrix.mulVec_mulVec,
        ← pow_succ', pow_zero, Matrix.one_mulVec]
      have hstep : ∀ j : ℕ, M *ᵥ ((M ^ j) *ᵥ e) = (M ^ (j + 1)) *ᵥ e := fun j => by
        rw [Matrix.mulVec_mulVec, ← pow_succ']
      simp only [hstep]
      abel

/-! ### Convergence from an arbitrary start -/

/-- **The affine iteration converges from every start.** Under entrywise
summability of the powers of `M`, the iterates of `v ↦ e + M·v` converge
coordinatewise to the Neumann solve of `y = e + M·y`, whatever the
initialization. -/
theorem tendsto_iterate_affine_of_summable
    (hsum : ∀ i j, Summable fun k => (M ^ k) i j) (e v₀ : V → ℝ) (i : V) :
    Tendsto (fun k => ((fun v => e + M *ᵥ v)^[k] v₀) i) atTop
      (𝓝 (neumannSolve M e i)) := by
  have hpartial : Tendsto
      (fun k => ∑ j ∈ Finset.range k, ((M ^ j) *ᵥ e) i) atTop
      (𝓝 (neumannSolve M e i)) :=
    (Matrix.summable_pow_mulVec_of_summable_apply hsum e i).hasSum.tendsto_sum_nat
  have hrem := tendsto_pow_mulVec_zero_of_summable hsum v₀ i
  have hadd := hpartial.add hrem
  rw [add_zero] at hadd
  refine hadd.congr fun k => ?_
  rw [iterate_affine_eq_sum_add_pow_mulVec M e v₀ k, Pi.add_apply,
    Finset.sum_apply]

/-- **The transposed affine iteration converges from every start**, to the Neumann solve of
`y = e + Mᵀ·y`. Here the powers of `M` are entrywise summable. -/
theorem tendsto_iterate_affine_transpose_of_summable
    (hsum : ∀ i j, Summable fun k => (M ^ k) i j) (e v₀ : V → ℝ) (i : V) :
    Tendsto (fun k => ((fun v => e + Mᵀ *ᵥ v)^[k] v₀) i) atTop
      (𝓝 (neumannSolve Mᵀ e i)) :=
  tendsto_iterate_affine_of_summable (Matrix.summable_transpose_pow_entry hsum) e v₀ i


end Matrix
