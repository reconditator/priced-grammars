/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import PricedGrammars.Classical.NonnegMatrix.Primitive

/-!
# The entries of the normalised powers of a primitive matrix

For a primitive real matrix `A` with a normalised positive eigenpair `l ᵥ* A = ρ • l`,
`A *ᵥ z = ρ • z`, `l ⬝ᵥ z = 1`, `ρ > 0`, `Matrix.IsPrimitive.tendsto_pow_mulVec` gives the limit
of `ρ^{-k} A^k w` for every vector `w`. This module reads it entry by entry:
`(A ^ k) i j / ρ ^ k → z i * l j`.

## Main results

* `Matrix.IsPrimitive.tendsto_pow_apply_div_pow` — under the hypotheses of
  `Matrix.IsPrimitive.tendsto_pow_mulVec`, `(A ^ k) i j / ρ ^ k → z i * l j` at every `i`, `j`.

## Modeling decisions

* The hypotheses are exactly those of `Matrix.IsPrimitive.tendsto_pow_mulVec`; the entry form is
  that statement at the unit vector `Pi.single j 1`, read at coordinate `i`.
* The entry is written `(A ^ k) i j / ρ ^ k`, the form of `Matrix.tendsto_pow_apply_div_pow`
  (which assumes a spectral gap in place of primitivity), and the limit `z i * l j` is the
  `(i, j)` entry of `Matrix.vecMulVec z l`.

## Scope

* Primitivity, positivity of `l` and `z`, `ρ > 0` and the normalisation `l ⬝ᵥ z = 1` are assumed;
  the periodic (irreducible, not primitive) case is not covered.
* Only the limit is stated; the geometric rate is
  `Matrix.IsPrimitive.exists_abs_inv_pow_smul_pow_sub_vecMulVec_apply_le`.

## Tags

primitive matrix, Perron–Frobenius, power limit, entrywise convergence
-/

@[expose] public section

open Filter Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The entries of the normalised powers of a primitive matrix converge**: for a primitive
real matrix `A` with a normalised positive eigenpair `l ᵥ* A = ρ • l`, `A *ᵥ z = ρ • z`,
`l ⬝ᵥ z = 1`, `ρ > 0`, at every `i`, `j`, `(A ^ k) i j / ρ ^ k → z i * l j`. -/
theorem IsPrimitive.tendsto_pow_apply_div_pow {A : Matrix n n ℝ} (hA : A.IsPrimitive)
    {l z : n → ℝ} {ρ : ℝ} (hl : ∀ i, 0 < l i) (hz : ∀ i, 0 < z i) (hρ : 0 < ρ)
    (hlA : l ᵥ* A = ρ • l) (hAz : A *ᵥ z = ρ • z) (hnorm : l ⬝ᵥ z = 1) (i j : n) :
    Tendsto (fun k : ℕ ↦ (A ^ k) i j / ρ ^ k) atTop (𝓝 (z i * l j)) := by
  have h := tendsto_pi_nhds.1 (hA.tendsto_pow_mulVec hl hz hρ hlA hAz hnorm (Pi.single j 1)) i
  simp only [Pi.smul_apply, smul_eq_mul, mulVec_single_one, dotProduct_single_one] at h
  convert h using 1
  · funext k
    rw [div_eq_inv_mul, col_apply]
  · rw [mul_comm]

end Matrix
