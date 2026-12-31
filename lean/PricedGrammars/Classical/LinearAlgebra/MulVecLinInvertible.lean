/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Invertibility of a matrix as a continuous linear map

Two linear-algebra lemmas for a real square matrix on a finite type, in the spelling
`LinearMap.toContinuousLinearMap (Matrix.mulVecLin B)` in which the implicit function theorem
asks for an invertible derivative: the map is invertible when the determinant is a unit, and
the map of `1 − J` is the identity minus the map of `J`.

## Main results

* `isInvertible_mulVecLin` — for `B : Matrix V V ℝ` with `IsUnit B.det`, the continuous linear
  map of `B` is invertible.
* `toCLM_mulVecLin_one_sub` — the continuous linear map of `1 − J` is
  `ContinuousLinearMap.id ℝ (V → ℝ)` minus that of `J`, for every real square `J`.

## Modeling decisions

* **Continuous linear maps.** A matrix acts as `LinearMap.toContinuousLinearMap` of
  `Matrix.mulVecLin` on `V → ℝ`, with `V` finite and with decidable equality.

## Scope

* The invertibility criterion is the determinant only: no spectral-radius condition (such as
  `ρ(J) < 1` for `1 − J`) is stated, and nothing is said about a Jacobian, a fixed-point
  system or the analyticity of a solution.

## Tags

continuous linear map, invertible, determinant, implicit function theorem
-/

@[expose] public section

open scoped Topology

open Filter Matrix

namespace Matrix

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- A matrix-induced continuous linear map is invertible when the determinant
is. -/
lemma isInvertible_mulVecLin [Fintype V] [DecidableEq V] {B : Matrix V V ℝ}
    (hB : IsUnit B.det) :
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin B)).IsInvertible := by
  classical
  have hinv : Invertible B := Matrix.invertibleOfIsUnitDet B hB
  refine ⟨(Matrix.toLinearEquiv' B hinv).toContinuousLinearEquiv, ?_⟩
  ext v i
  have h1 : ((Matrix.toLinearEquiv' B hinv) : (V → ℝ) →ₗ[ℝ] (V → ℝ)) = Matrix.toLin' B :=
    Matrix.toLinearEquiv'_apply B hinv
  have h2 : (Matrix.toLinearEquiv' B hinv) v = Matrix.toLin' B v := by
    rw [← h1]; rfl
  simp [h2, Matrix.toLin'_apply]

omit [Fintype V] in
/-- `I − J` in the `mulVecLin`-continuous-linear-map spelling. -/
lemma toCLM_mulVecLin_one_sub [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) :
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (1 - J))
      = ContinuousLinearMap.id ℝ (V → ℝ)
        - LinearMap.toContinuousLinearMap (Matrix.mulVecLin J) := by
  ext v i
  simp

end Matrix
