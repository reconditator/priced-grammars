/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import PricedGrammars.Classical.NonnegMatrix.Perron

/-!
# The criticality of a conserved strictly positive circulation

A strictly positive count vector conserved by an irreducible nonnegative matrix — flow
conservation with no slack — pins the spectral radius of the matrix at `1` exactly, so no strict
subcriticality can be read off flow conservation alone. This file states that fact for
`Matrix.IsIrreducible`, from the Perron–Frobenius results of
`PricedGrammars.Classical.NonnegMatrix.Perron` (`Matrix.exists_perron_pair`,
`Matrix.spectralRadius_eq_one_of_vecMul_eq`).

## Main results

* `spectralRadius_eq_one_of_isIrreducible_vecMul_eq` — **a conserved
  strictly positive circulation is exactly critical**: a strictly positive left
  fixed vector `x ᵥ* A = x` of an irreducible matrix gives `ρ(A) = 1`.

## Modeling decisions

* Matrices are real; `ρ` is the spectral radius of the complexified matrix,
  `spectralRadius ℂ (A.map Complex.ofReal)`.
* "Irreducible" is `Matrix.IsIrreducible`, which includes entrywise nonnegativity.

## Scope

* The statement needs irreducibility, a nonempty index type and strict positivity of the left
  fixed vector; it says nothing about a merely nonnegative fixed vector or a reducible matrix.
* No Perron eigenpair is constructed or bundled in this module.

## References

The positive eigenpair, its dominance, geometric simplicity and the rank-one
projection are the Perron–Frobenius theorem: O. Perron, *Zur Theorie der
Matrices*, Math. Ann. **64** (1907); G. Frobenius, *Über Matrizen aus nicht
negativen Elementen*, Sitzungsber. Preuss. Akad. Wiss. (1912).

## Tags

Perron–Frobenius, spectral radius, irreducible matrix, circulation, criticality
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### A conserved strictly positive circulation is exactly critical

A strictly positive count vector that is conserved by an irreducible mean
matrix — flow conservation with no slack — pins the spectral radius at `1`
exactly, so no strict subcriticality can be read off flow conservation alone.
The statement pairs the circulation against a strictly positive right
eigenvector. -/

/-- **A conserved strictly positive circulation is exactly critical**, phrased through
`Matrix.IsIrreducible`: a strictly positive left fixed vector `x ᵥ* A = x` of an
irreducible nonnegative matrix forces `ρ(A) = 1` exactly. -/
theorem spectralRadius_eq_one_of_isIrreducible_vecMul_eq [Nonempty V] {A : Matrix V V ℝ}
    (hirr : Matrix.IsIrreducible A) {x : V → ℝ} (hx : ∀ i, 0 < x i) (hflow : x ᵥ* A = x) :
    spectralRadius ℂ (A.map Complex.ofReal) = 1 := by
  classical
  exact Matrix.spectralRadius_eq_one_of_vecMul_eq hirr.nonneg
    (fun i j => ((Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr i j).imp
      fun _ hk => hk.2) hx hflow

end Matrix
