/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Row functionals of a matrix

The continuous linear row functional `rowCLM r : (V → ℝ) →L[ℝ] ℝ`, `v ↦ ∑ S, r S · v S`, on
a finite type `V`, and the identification of each row of the map induced by a matrix with
the row functional of that row — the coordinate form of a Fréchet derivative whose
differential is a matrix.

## Main definitions

* `rowCLM r` — the continuous linear functional `v ↦ ∑ S, r S · v S` on `V → ℝ`.

## Main results

* `rowCLM_apply` — `rowCLM r` evaluates to the pairing `∑ S, r S * v S`.
* `projComp_mulVecLin` — a row of the map induced by a matrix is the row
  functional `rowCLM` of that row.

## Modeling decisions

* Functions are real-valued on `V → ℝ` with the product (sup-norm) topology; `rowCLM` is
  the coordinate form of a continuous linear map to `ℝ`.

## Scope

* The module is linear algebra only: it states no derivative of a power product and no
  curvature or higher-order statement.

## Tags

row functional, continuous linear map, matrix
-/

@[expose] public section

open scoped Topology

open Filter

namespace Matrix

variable {V : Type*} [Fintype V]

/-! ### Row functionals -/

/-- The continuous linear functional `v ↦ ∑ S, r S · v S` on `V → ℝ`. -/
noncomputable def rowCLM (r : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  ∑ S, r S • (ContinuousLinearMap.proj S : (V → ℝ) →L[ℝ] ℝ)

/-- `rowCLM r` evaluates to the pairing `∑ S, r S * v S`. -/
@[simp] lemma rowCLM_apply (r v : V → ℝ) : rowCLM r v = ∑ S, r S * v S := by
  simp [rowCLM]

/-- A row of the linear map induced by a matrix is the row functional of that row. -/
lemma projComp_mulVecLin (J : Matrix V V ℝ) (R : V) :
    (ContinuousLinearMap.proj R).comp
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J)) = rowCLM (J R) := by
  ext v
  simp [Matrix.mulVec, dotProduct]

end Matrix
