/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Determinant, adjugate and inverse are differentiable in the entries

Let `A : E → Matrix n n 𝕜` be a matrix-valued map on a normed space over a nontrivially normed
field. If every entry of `A` is differentiable at a point, then so are the determinant, every
entry of the adjugate, Cramer's map, and, where the determinant does not vanish, every entry of
the inverse and of the solution `A⁻¹ b` of a linear system. If every entry is `C^m`, so are the
determinant, the entries of the adjugate and (under a nonvanishing determinant) the entries of
the inverse; no `C^m` form of Cramer's map or of `A⁻¹ b` is stated. These are the differentiable
counterparts of `Continuous.matrix_det`, `Continuous.matrix_adjugate`, `Continuous.matrix_cramer`
and `continuousAt_matrix_inv`.

## Main results

* `DifferentiableWithinAt.matrix_det`, `DifferentiableAt.matrix_det`,
  `DifferentiableOn.matrix_det`, `Differentiable.matrix_det` — the determinant;
* `DifferentiableWithinAt.matrix_adjugate` (and the `At`, `On` and global forms) — the entries of
  the adjugate;
* `DifferentiableWithinAt.matrix_cramer`, `DifferentiableAt.matrix_cramer` — Cramer's map;
* `DifferentiableWithinAt.matrix_inv` (and the `At`, `On` and global forms) — the entries of the
  inverse, under a nonvanishing determinant;
* `DifferentiableWithinAt.matrix_inv_mulVec`, `DifferentiableAt.matrix_inv_mulVec` — the solution
  of a linear system, under a nonvanishing determinant;
* `ContDiffWithinAt.matrix_det`, `ContDiffAt.matrix_det`, `ContDiffWithinAt.matrix_adjugate`,
  `ContDiffAt.matrix_adjugate`, `ContDiffWithinAt.matrix_inv`, `ContDiffAt.matrix_inv` — the same
  for `C^m` maps, for every smoothness order `m` (analytic order included).

## Modeling decisions

* Hypotheses are entrywise: `∀ i j, DifferentiableAt 𝕜 (fun y ↦ A y i j) x`. Mathlib puts no
  default norm on `Matrix n n 𝕜` (the matrix norms are scoped instances), so entrywise hypotheses
  and entrywise conclusions keep the statements independent of a choice of matrix norm.
* Entries live in the scalar field `𝕜` itself; the index type `n` is finite with decidable equality.
  The inverse is Mathlib's `Matrix.inv` (`Ring.inverse` of the determinant times the adjugate), so
  in the pointwise statements the determinant hypothesis is at the point only.

## Scope

* Only differentiability and smoothness are stated; no formula for the derivative (Jacobi's
  formula for the determinant, `-A⁻¹ A' A⁻¹` for the inverse) is proved here.
* Entries in a general normed commutative algebra are not treated.

## References

* J. R. Magnus, H. Neudecker, *Matrix Differential Calculus with Applications in Statistics and
  Econometrics*, Wiley, 3rd ed., 2019, ch. 8.
* R. A. Horn, C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2nd ed., 2013,
  §0.8.10.

## Tags

determinant, adjugate, matrix inverse, Cramer's rule, differentiable, smooth
-/

@[expose] public section

open Matrix

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {n : Type*} [Fintype n] [DecidableEq n]
  {A : E → Matrix n n 𝕜} {b : E → n → 𝕜} {s : Set E} {x : E}

/-! ### Differentiability -/

/-- The determinant of a matrix whose entries are differentiable within a set at a point is
differentiable there. -/
theorem DifferentiableWithinAt.matrix_det
    (hA : ∀ i j, DifferentiableWithinAt 𝕜 (fun y ↦ A y i j) s x) :
    DifferentiableWithinAt 𝕜 (fun y ↦ (A y).det) s x := by
  simp only [det_apply, Units.smul_def, zsmul_eq_mul]
  exact .fun_sum fun σ _ ↦ (HasFDerivWithinAt.finsetProd (u := Finset.univ)
    (g := fun i y ↦ A y (σ i) i) fun i _ ↦ (hA _ _).hasFDerivWithinAt).differentiableWithinAt
    |>.const_mul _

/-- **The determinant of a differentiable matrix**: if every entry of `A` is differentiable at `x`,
so is `y ↦ det (A y)`. -/
theorem DifferentiableAt.matrix_det (hA : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ A y i j) x) :
    DifferentiableAt 𝕜 (fun y ↦ (A y).det) x := by
  simp only [← differentiableWithinAt_univ] at hA ⊢
  exact .matrix_det hA

/-- **The determinant of a differentiable matrix**: if every entry of `A` is differentiable on `s`,
so is `y ↦ det (A y)`. -/
theorem DifferentiableOn.matrix_det (hA : ∀ i j, DifferentiableOn 𝕜 (fun y ↦ A y i j) s) :
    DifferentiableOn 𝕜 (fun y ↦ (A y).det) s :=
  fun y hy ↦ .matrix_det fun i j ↦ hA i j y hy

/-- **The determinant of a differentiable matrix**: if every entry of `A` is differentiable, so is
`y ↦ det (A y)`. -/
theorem Differentiable.matrix_det (hA : ∀ i j, Differentiable 𝕜 (fun y ↦ A y i j)) :
    Differentiable 𝕜 (fun y ↦ (A y).det) :=
  fun y ↦ .matrix_det fun i j ↦ hA i j y

/-- Every entry of the adjugate of a matrix whose entries are differentiable within a set at a
point is differentiable there. -/
theorem DifferentiableWithinAt.matrix_adjugate
    (hA : ∀ i j, DifferentiableWithinAt 𝕜 (fun y ↦ A y i j) s x) (i j : n) :
    DifferentiableWithinAt 𝕜 (fun y ↦ (A y).adjugate i j) s x := by
  simp only [adjugate_apply]
  refine .matrix_det fun k l ↦ ?_
  by_cases hk : k = j
  · simpa only [hk, updateRow_self] using differentiableWithinAt_const _
  · simpa only [updateRow_ne hk] using hA k l

/-- **The adjugate of a differentiable matrix**: if every entry of `A` is differentiable at `x`, so
is every entry of `y ↦ adjugate (A y)`. -/
theorem DifferentiableAt.matrix_adjugate (hA : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ A y i j) x)
    (i j : n) : DifferentiableAt 𝕜 (fun y ↦ (A y).adjugate i j) x := by
  simp only [← differentiableWithinAt_univ] at hA ⊢
  exact .matrix_adjugate hA i j

/-- **The adjugate of a differentiable matrix**: if every entry of `A` is differentiable on `s`, so
is every entry of `y ↦ adjugate (A y)`. -/
theorem DifferentiableOn.matrix_adjugate (hA : ∀ i j, DifferentiableOn 𝕜 (fun y ↦ A y i j) s)
    (i j : n) : DifferentiableOn 𝕜 (fun y ↦ (A y).adjugate i j) s :=
  fun y hy ↦ .matrix_adjugate (fun k l ↦ hA k l y hy) i j

/-- **The adjugate of a differentiable matrix**: if every entry of `A` is differentiable, so is
every entry of `y ↦ adjugate (A y)`. -/
theorem Differentiable.matrix_adjugate (hA : ∀ i j, Differentiable 𝕜 (fun y ↦ A y i j))
    (i j : n) : Differentiable 𝕜 (fun y ↦ (A y).adjugate i j) :=
  fun y ↦ .matrix_adjugate (fun k l ↦ hA k l y) i j

/-- Cramer's map is differentiable in the entries of the matrix and of the vector. -/
theorem DifferentiableWithinAt.matrix_cramer
    (hA : ∀ i j, DifferentiableWithinAt 𝕜 (fun y ↦ A y i j) s x)
    (hb : ∀ i, DifferentiableWithinAt 𝕜 (fun y ↦ b y i) s x) (i : n) :
    DifferentiableWithinAt 𝕜 (fun y ↦ cramer (A y) (b y) i) s x := by
  simp only [cramer_apply]
  refine .matrix_det fun k l ↦ ?_
  by_cases hl : l = i
  · subst hl
    simpa only [updateCol_self] using hb k
  · simpa only [updateCol_ne hl] using hA k l

/-- **Cramer's map is differentiable**: if every entry of `A` and of `b` is differentiable at `x`,
so is every entry of `y ↦ cramer (A y) (b y)`. -/
theorem DifferentiableAt.matrix_cramer (hA : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ A y i j) x)
    (hb : ∀ i, DifferentiableAt 𝕜 (fun y ↦ b y i) x) (i : n) :
    DifferentiableAt 𝕜 (fun y ↦ cramer (A y) (b y) i) x := by
  simp only [← differentiableWithinAt_univ] at hA hb ⊢
  exact .matrix_cramer hA hb i

/-- Every entry of the inverse of a matrix whose entries are differentiable within a set at a
point, and whose determinant does not vanish there, is differentiable there. -/
theorem DifferentiableWithinAt.matrix_inv
    (hA : ∀ i j, DifferentiableWithinAt 𝕜 (fun y ↦ A y i j) s x) (hdet : (A x).det ≠ 0)
    (i j : n) : DifferentiableWithinAt 𝕜 (fun y ↦ (A y)⁻¹ i j) s x := by
  simp only [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((DifferentiableWithinAt.matrix_det hA).inv hdet).mul (.matrix_adjugate hA i j)

/-- **The inverse of a differentiable matrix**: if every entry of `A` is differentiable at `x` and
`det (A x) ≠ 0`, then every entry of `y ↦ (A y)⁻¹` is differentiable at `x`. -/
theorem DifferentiableAt.matrix_inv (hA : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ A y i j) x)
    (hdet : (A x).det ≠ 0) (i j : n) : DifferentiableAt 𝕜 (fun y ↦ (A y)⁻¹ i j) x := by
  simp only [← differentiableWithinAt_univ] at hA ⊢
  exact .matrix_inv hA hdet i j

/-- **The inverse of a differentiable matrix**: if every entry of `A` is differentiable on `s` and
`det (A y) ≠ 0` at every `y ∈ s`, then every entry of `y ↦ (A y)⁻¹` is differentiable on `s`. -/
theorem DifferentiableOn.matrix_inv (hA : ∀ i j, DifferentiableOn 𝕜 (fun y ↦ A y i j) s)
    (hdet : ∀ y ∈ s, (A y).det ≠ 0) (i j : n) :
    DifferentiableOn 𝕜 (fun y ↦ (A y)⁻¹ i j) s :=
  fun y hy ↦ .matrix_inv (fun k l ↦ hA k l y hy) (hdet y hy) i j

/-- **The inverse of a differentiable matrix**: if every entry of `A` is differentiable and
`det (A y) ≠ 0` at every `y`, then every entry of `y ↦ (A y)⁻¹` is differentiable. -/
theorem Differentiable.matrix_inv (hA : ∀ i j, Differentiable 𝕜 (fun y ↦ A y i j))
    (hdet : ∀ y, (A y).det ≠ 0) (i j : n) : Differentiable 𝕜 (fun y ↦ (A y)⁻¹ i j) :=
  fun y ↦ .matrix_inv (fun k l ↦ hA k l y) (hdet y) i j

/-- The solution `A⁻¹ b` of a linear system whose matrix and right-hand side are differentiable
entrywise within a set at a point, with nonvanishing determinant there, is differentiable there
coordinatewise. -/
theorem DifferentiableWithinAt.matrix_inv_mulVec
    (hA : ∀ i j, DifferentiableWithinAt 𝕜 (fun y ↦ A y i j) s x)
    (hb : ∀ i, DifferentiableWithinAt 𝕜 (fun y ↦ b y i) s x) (hdet : (A x).det ≠ 0) (i : n) :
    DifferentiableWithinAt 𝕜 (fun y ↦ ((A y)⁻¹ *ᵥ b y) i) s x := by
  simp only [mulVec, dotProduct]
  exact .fun_sum fun j _ ↦ (DifferentiableWithinAt.matrix_inv hA hdet i j).mul (hb j)

/-- **The solution of a linear system is differentiable**: if every entry of `A` and of `b` is
differentiable at `x` and `det (A x) ≠ 0`, so is every entry of `y ↦ (A y)⁻¹ *ᵥ b y`. -/
theorem DifferentiableAt.matrix_inv_mulVec (hA : ∀ i j, DifferentiableAt 𝕜 (fun y ↦ A y i j) x)
    (hb : ∀ i, DifferentiableAt 𝕜 (fun y ↦ b y i) x) (hdet : (A x).det ≠ 0) (i : n) :
    DifferentiableAt 𝕜 (fun y ↦ ((A y)⁻¹ *ᵥ b y) i) x := by
  simp only [← differentiableWithinAt_univ] at hA hb ⊢
  exact .matrix_inv_mulVec hA hb hdet i

/-! ### Smoothness -/

/-- The determinant of a matrix whose entries are `C^m` within a set at a point is `C^m` there. -/
theorem ContDiffWithinAt.matrix_det {m : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffWithinAt 𝕜 m (fun y ↦ A y i j) s x) :
    ContDiffWithinAt 𝕜 m (fun y ↦ (A y).det) s x := by
  simp only [det_apply, Units.smul_def, zsmul_eq_mul]
  exact .sum fun σ _ ↦ contDiffWithinAt_const.mul (contDiffWithinAt_prod fun i _ ↦ hA _ _)

/-- **The determinant of a `C^m` matrix**: if every entry of `A` is `C^m` at `x`, so is
`y ↦ det (A y)`. -/
theorem ContDiffAt.matrix_det {m : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffAt 𝕜 m (fun y ↦ A y i j) x) :
    ContDiffAt 𝕜 m (fun y ↦ (A y).det) x := by
  simp only [← contDiffWithinAt_univ] at hA ⊢
  exact .matrix_det hA

/-- Every entry of the adjugate of a matrix whose entries are `C^m` within a set at a point is
`C^m` there. -/
theorem ContDiffWithinAt.matrix_adjugate {m : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffWithinAt 𝕜 m (fun y ↦ A y i j) s x) (i j : n) :
    ContDiffWithinAt 𝕜 m (fun y ↦ (A y).adjugate i j) s x := by
  simp only [adjugate_apply]
  refine .matrix_det fun k l ↦ ?_
  by_cases hk : k = j
  · simpa only [hk, updateRow_self] using contDiffWithinAt_const
  · simpa only [updateRow_ne hk] using hA k l

/-- **The adjugate of a `C^m` matrix**: if every entry of `A` is `C^m` at `x`, so is every entry of
`y ↦ adjugate (A y)`. -/
theorem ContDiffAt.matrix_adjugate {m : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffAt 𝕜 m (fun y ↦ A y i j) x) (i j : n) :
    ContDiffAt 𝕜 m (fun y ↦ (A y).adjugate i j) x := by
  simp only [← contDiffWithinAt_univ] at hA ⊢
  exact .matrix_adjugate hA i j

/-- Every entry of the inverse of a matrix whose entries are `C^m` within a set at a point, and
whose determinant does not vanish there, is `C^m` there. -/
theorem ContDiffWithinAt.matrix_inv {m : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffWithinAt 𝕜 m (fun y ↦ A y i j) s x) (hdet : (A x).det ≠ 0)
    (i j : n) : ContDiffWithinAt 𝕜 m (fun y ↦ (A y)⁻¹ i j) s x := by
  simp only [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((ContDiffWithinAt.matrix_det hA).inv hdet).mul (.matrix_adjugate hA i j)

/-- **The inverse of a `C^m` matrix**: if every entry of `A` is `C^m` at `x` and `det (A x) ≠ 0`,
then every entry of `y ↦ (A y)⁻¹` is `C^m` at `x`. -/
theorem ContDiffAt.matrix_inv {m : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffAt 𝕜 m (fun y ↦ A y i j) x) (hdet : (A x).det ≠ 0) (i j : n) :
    ContDiffAt 𝕜 m (fun y ↦ (A y)⁻¹ i j) x := by
  simp only [← contDiffWithinAt_univ] at hA ⊢
  exact .matrix_inv hA hdet i j
