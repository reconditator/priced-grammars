/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Potential
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Kernels on one state: powers and the potential

On an index type with at most one element a nonnegative kernel is one number `k = K i i`: its
powers are `kⁿ`, its action on a vector multiplies by `kⁿ`, and the potential of `d` is the
geometric series `(1 − k)⁻¹·d i`, in `[0, ∞]` (infinite when `k ≥ 1` and `d i ≠ 0`).

## Main results

* `NonnegKernel.pow_apply_of_subsingleton` — `(K ^ n) i i = (K i i) ^ n`.
* `NonnegKernel.pow_smul_apply_of_subsingleton` — `(K ^ n • d) i = (K i i) ^ n * d i`.
* `NonnegKernel.potential_apply_of_subsingleton` — `potential K d i = (1 − K i i)⁻¹ * d i`.

## Modeling decisions

* Stated for `[Subsingleton ι]`, so it applies to a one-element subtype such as a singleton set.

## Scope

* Nothing beyond one state.

## Tags

nonnegative kernel, potential, geometric series, one state
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*} [Subsingleton ι]

/-- On one state the powers of a kernel are the powers of its entry. -/
theorem pow_apply_of_subsingleton (K : NonnegKernel ι) (i : ι) (n : ℕ) :
    (K ^ n) i i = K i i ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_apply_self]
  | succ n ih =>
    rw [pow_succ, mul_apply, tsum_eq_single i fun j hj => absurd (Subsingleton.elim j i) hj, ih,
      pow_succ]

/-- On one state the action of `K ^ n` multiplies by the `n`-th power of the entry. -/
theorem pow_smul_apply_of_subsingleton (K : NonnegKernel ι) (d : ι → ℝ≥0∞) (i : ι) (n : ℕ) :
    (K ^ n • d) i = K i i ^ n * d i := by
  rw [smul_apply, tsum_eq_single i fun j hj => absurd (Subsingleton.elim j i) hj,
    pow_apply_of_subsingleton]

/-- **The potential on one state** is the geometric series `(1 − K i i)⁻¹ * d i`. -/
theorem potential_apply_of_subsingleton (K : NonnegKernel ι) (d : ι → ℝ≥0∞) (i : ι) :
    potential K d i = (1 - K i i)⁻¹ * d i := by
  rw [potential_apply]
  simp_rw [pow_smul_apply_of_subsingleton]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

end NonnegKernel
