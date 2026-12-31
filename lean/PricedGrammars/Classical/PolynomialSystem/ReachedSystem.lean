/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RowsOn
public import PricedGrammars.Classical.PolynomialSystem.StopOutside
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular

/-!
# The system of the variables reached from a variable

The system that keeps the monomials at `R` and at the variables it reaches, and is stopped at every
other variable, has the same iterates at `R`, the mean matrix cut down to the variables kept, the
same blocks on the critical classes among them, and spectral radius at most one when the system
does.

## Main results

* `MonotonePolySystem.reachedSystem` — the system of the variables reached from `R`.
* `MonotonePolySystem.iterate_evalReal_reachedSystem` — the same iterates at `R`.
* `MonotonePolySystem.spectralRadius_reachedSystem_le` — the radius does not grow past one.

## Modeling decisions

* The variables not reached are stopped, not removed: their monomials keep the coefficients, with
  all exponents zero, and the index set is unchanged.

## Scope

* Finite systems.
-/

@[expose] public section

open Matrix

namespace MonotonePolySystem

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The system of the variables reached from `R`**: the monomials at `R` and at the variables it
reaches are kept, and the system is stopped at every other variable. -/
noncomputable abbrev reachedSystem (F : MonotonePolySystem V) (R : V) : MonotonePolySystem V :=
  stopOutside F (F.meanMatrix.reachFinset R : Set V)

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- No nonzero entry of the mean matrix leaves the set of `R` and the variables it reaches. -/
theorem mem_reachFinset_of_meanMatrix_ne_zero (F : MonotonePolySystem V) (R : V) :
    ∀ S ∈ (F.meanMatrix.reachFinset R : Set V), ∀ T, F.meanMatrix S T ≠ 0 →
      T ∈ (F.meanMatrix.reachFinset R : Set V) := fun S hS T hT => by
  have hST : F.meanMatrix.Reachable S T :=
    Matrix.reachable_of_apply_pos ((F.meanMatrix_nonneg S T).lt_of_ne hT.symm)
  rw [Finset.mem_coe, Matrix.mem_reachFinset] at hS ⊢
  exact Or.inr (hS.elim (fun h => h ▸ hST) fun h => h.trans F.meanMatrix_nonneg hST)

/-- The iterates of the reached system at `R` are those of the system. -/
theorem iterate_evalReal_reachedSystem (y : V → ℝ) (n : ℕ) (R : V) :
    (reachedSystem F R).evalReal^[n] y R = F.evalReal^[n] y R :=
  iterate_evalReal_stopOutside F (mem_reachFinset_of_meanMatrix_ne_zero F R) y n R
    (Finset.mem_coe.2 (Matrix.self_mem_reachFinset _ R))

/-- The reached system has spectral radius at most one when the system has. -/
theorem spectralRadius_reachedSystem_le (hrad : spectralRadius ℂ
    (F.meanMatrix.map Complex.ofReal) ≤ 1) (R : V) :
    spectralRadius ℂ ((reachedSystem F R).meanMatrix.map Complex.ofReal) ≤ 1 := by
  have : Nonempty V := ⟨R⟩
  rw [meanMatrix_stopOutside_eq_blockOn F (mem_reachFinset_of_meanMatrix_ne_zero F R)]
  exact (Matrix.spectralRadius_blockOn_le F.meanMatrix_nonneg _).trans hrad

/-- On a set `C` of variables among `R` and those it reaches, the block of the mean matrix of the
reached system is its block in the system. -/
theorem submatrix_reachedSystem {R : V} {C : Set V}
    (hsub : C ⊆ (F.meanMatrix.reachFinset R : Set V)) :
    (reachedSystem F R).meanMatrix.submatrix (Subtype.val : C → V) (Subtype.val : C → V) =
      F.meanMatrix.submatrix (Subtype.val : C → V) (Subtype.val : C → V) := by
  ext a b
  change (reachedSystem F R).meanMatrix a b = F.meanMatrix a b
  rw [meanMatrix_stopOutside_apply, if_pos (hsub a.2)]

/-- The mean matrix of the system of the variables reached from `R` is the mean matrix cut down to
`R` and them. -/
theorem meanMatrix_reachedSystem (F : MonotonePolySystem V) (R : V) :
    (reachedSystem F R).meanMatrix = reachedMatrix F.meanMatrix R := by
  rw [reachedMatrix_eq_blockOn F.meanMatrix_nonneg]
  exact meanMatrix_stopOutside_eq_blockOn F (mem_reachFinset_of_meanMatrix_ne_zero F R)

end

end MonotonePolySystem
