/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import PricedGrammars.Classical.NonnegMatrix.Basic

/-!
# The Neumann series solves its affine system

For a real matrix `M` and a source `u` whose Neumann series
`y(i) = Σ'_k (M^k·u)(i)` is summable at every coordinate, `y` solves the affine system
`y = u + M·y`.

## Main results

* `Matrix.tsum_pow_mulVec_eq_add_mulVec_tsum` — under coordinatewise summability of
  `k ↦ (M^k·u)(j)`, the Neumann series satisfies `y = u + M·y` at every coordinate.

## Modeling decisions

* The matrix is an arbitrary real matrix over a finite index type and the source an arbitrary
  real vector; summability of the series is the only hypothesis, taken coordinatewise.
* The sum is the unconditional `tsum` over `ℕ`; with summability assumed it is the ordinary sum
  of the series.

## Scope

* Summability is assumed, not derived: no spectral-radius or nonnegativity condition is shown to
  give it here.
* Only the identity is stated; minimality or uniqueness of the solution is not claimed.

## Tags

Neumann series, affine system, matrix power
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

section NeumannSeries

/-! ### Matrix helpers

The full Neumann series as a solution of its affine system; the finite-horizon form is
`Matrix.eq_sum_range_add_pow_mulVec`. -/

variable {M : Matrix V V ℝ} {u W : V → ℝ}

/-- The Neumann series solves the affine system: `y = u + M·y` where `y(i) = Σ'_k (M^k·u)(i)`. Here
`k ↦ (M^k·u)(j)` is summable at every `j`. -/
lemma tsum_pow_mulVec_eq_add_mulVec_tsum
    (hsum : ∀ j, Summable fun k => ((M ^ k) *ᵥ u) j) (i : V) :
    ∑' k, ((M ^ k) *ᵥ u) i
      = u i + (M *ᵥ fun j => ∑' k, ((M ^ k) *ᵥ u) j) i := by
  rw [(hsum i).tsum_eq_zero_add]
  simp only [pow_zero, Matrix.one_mulVec]
  congr 1
  have hstep : ∀ k, ((M ^ (k + 1)) *ᵥ u) i
      = ∑ j, M i j * ((M ^ k) *ᵥ u) j := fun k => Matrix.pow_succ_mulVec_apply_eq_sum M u k i
  calc ∑' k, ((M ^ (k + 1)) *ᵥ u) i
      = ∑' k, ∑ j, M i j * ((M ^ k) *ᵥ u) j := by
        exact tsum_congr hstep
    _ = ∑ j, ∑' k, M i j * ((M ^ k) *ᵥ u) j := by
        refine Summable.tsum_finsetSum fun j _ => ?_
        exact (hsum j).mul_left _
    _ = ∑ j, M i j * ∑' k, ((M ^ k) *ᵥ u) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact ((hsum j).tsum_mul_left _).symm ▸ rfl
    _ = (M *ᵥ fun j => ∑' k, ((M ^ k) *ᵥ u) j) i := by
        simp [Matrix.mulVec_apply_eq_sum]

end NeumannSeries


end Matrix
