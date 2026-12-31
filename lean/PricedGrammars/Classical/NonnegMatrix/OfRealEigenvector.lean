/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Real fixed vectors of a real matrix, read over the complex numbers

A real matrix `A` is read over `ℂ` entrywise, and so is a real vector. A row or column vector
fixed by `A` stays fixed by the complex matrix.

## Main results

* `Matrix.ofReal_vecMul_map_eq_self`, `Matrix.map_mulVec_ofReal_eq_self` — a real fixed row or
  column vector of a real matrix is one of the matrix over `ℂ`.

## Modeling decisions

* The complex matrix is `A.map Complex.ofReal` and the complex vector `fun S => (v S : ℂ)`.

## Scope

* Only fixed vectors, the eigenvalue `1`, are treated; no other eigenvalue and no converse.

## Tags

matrix, eigenvector, fixed vector, complexification
-/

@[expose] public section

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V]

/-- A real fixed row vector of a real matrix `A` is a fixed row vector of `A` over `ℂ`. -/
theorem ofReal_vecMul_map_eq_self {A : Matrix V V ℝ} {ℓ : V → ℝ} (h : ℓ ᵥ* A = ℓ) :
    (fun S => (ℓ S : ℂ)) ᵥ* A.map Complex.ofReal = fun S => (ℓ S : ℂ) := funext fun j => by
  have := RingHom.map_vecMul Complex.ofRealHom A ℓ j
  rw [h] at this
  exact this.symm

/-- A real fixed column vector of a real matrix `A` is a fixed column vector of `A` over `ℂ`. -/
theorem map_mulVec_ofReal_eq_self {A : Matrix V V ℝ} {v : V → ℝ} (h : A *ᵥ v = v) :
    A.map Complex.ofReal *ᵥ (fun S => (v S : ℂ)) = fun S => (v S : ℂ) := funext fun j => by
  have := RingHom.map_mulVec Complex.ofRealHom A v j
  rw [h] at this
  exact this.symm

end Matrix
