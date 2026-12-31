/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import PricedGrammars.Classical.LinearAlgebra.DotProductNorm
import PricedGrammars.Classical.LinearAlgebra.GaussNewtonCondition

/-!
# The Moore–Penrose pseudo-inverse and the minimum-norm solution

For a linear map `A : E → F` out of a finite-dimensional real inner-product space, the
Moore–Penrose pseudo-inverse `A⁺` sends `b` to the unique vector orthogonal to the kernel of `A`
that `A` maps onto the orthogonal projection of `b` onto the range of `A`. When `b` lies in the
range, `A⁺ b` is the minimum-norm solution of `A x = b`: it solves the system, it is orthogonal
to the kernel, no other solution is shorter, and it is linear in `b`. Off the range it is the
minimum-norm least-squares solution. The matrix form, for the flat dot products of `n → ℝ` and
`m → ℝ`, is characterised by the normal equations: `x = A⁺ b` exactly when `x` is orthogonal to
the kernel of `A` and `Aᵀ A x = Aᵀ b`.

## Main definitions

* `MoorePenrose.coimageEquiv` — the restriction of `A` to the orthogonal complement of its
  kernel, a linear equivalence onto its range.
* `MoorePenrose.pseudoInverse` — the Moore–Penrose pseudo-inverse `A⁺` of a linear map.
* `MoorePenrose.matrixPseudoInverse` — the Moore–Penrose pseudo-inverse of a real matrix,
  for the flat dot products.

## Main results

* `MoorePenrose.pseudoInverse_apply_eq_iff` — `A⁺ b = x` iff `x ⊥ ker A` and `A x` is the
  projection of `b` onto the range; `MoorePenrose.apply_pseudoInverse_of_mem_range`,
  `MoorePenrose.pseudoInverse_apply_mem`, `MoorePenrose.norm_pseudoInverse_apply_le`,
  `MoorePenrose.norm_apply_pseudoInverse_sub_le` — it solves a consistent system, is
  orthogonal to the kernel, has the least norm among the solutions, and minimises the residual
  norm.
* `MoorePenrose.matrixPseudoInverse_mulVec_eq_iff` — the normal-equation characterisation of
  the matrix form; `MoorePenrose.mulVec_matrixPseudoInverse_mulVec`,
  `MoorePenrose.matrixPseudoInverse_mulVec_dotProduct_eq_zero`,
  `MoorePenrose.matrixPseudoInverse_mulVec_dotProduct_self_le`,
  `MoorePenrose.mulVec_matrixPseudoInverse_mulVec_sub_dotProduct_self_le` — the same facts
  in flat coordinates.
* `MoorePenrose.matrixPseudoInverse_dotProduct_le` — a uniform bound for the minimum-norm
  least-squares solution from a uniform bound on some preimage of every value of the matrix;
  `MoorePenrose.dotProduct_self_le_of_forall_exists` — the same bound for a vector orthogonal
  to the kernel.
* `MoorePenrose.dotProduct_mulVec_matrixPseudoInverse_le` — the fitted value `A·A⁺ b` is no
  longer than `b`.
* `MoorePenrose.dampedSolve_le_matrixPseudoInverse` — a solution of the damped normal equations
  `Aᵀ A z + μ z = Aᵀ e`, `μ > 0`, is no longer than `A⁺ e`; and under a uniform bound `c` for
  minimum-norm preimages `|A (A⁺ e − z)|² ≤ μ²·c·(z·z)`.

## Modeling decisions

* **The pseudo-inverse, not a junk-valued solver.** The minimum-norm solution of `A x = b` is
  read as `A⁺ b` with `b` in the range; off the range `A⁺ b` is the minimum-norm least-squares
  solution rather than a junk value, so `A⁺` is linear on the whole space. Every statement about
  the minimum-norm solution carries the hypothesis that `b` is in the range (or that the system
  has a solution).
* **Inner products.** The linear-map form lives on any finite-dimensional real inner-product
  space `E` and any real inner-product space `F` (the range of `A` is finite-dimensional, so the
  projection onto it exists). The matrix form uses the Euclidean structure of `n → ℝ` and
  `m → ℝ` (Mathlib's `EuclideanSpace`), i.e. the flat dot products; its statements are phrased
  with `⬝ᵥ` and `*ᵥ`. The pseudo-inverse depends on these inner products.
* **Decidable equality is internal.** Reading the pseudo-inverse of the Euclidean linear map back
  as a matrix needs decidable equality of the row and column indices; the definition uses the
  classical instance internally, so `matrixPseudoInverse` takes no instance argument.

## Scope

The linear algebra of the pseudo-inverse is proved (the characterisation, the minimum-norm and
least-squares properties); uniqueness of the minimum-norm solution among solutions of the same
norm is not stated, and the four Penrose identities are not stated as such. Only real scalars
are treated.

## References

* R. Penrose, *A generalized inverse for matrices*, Proc. Cambridge Philos. Soc. 51 (1955).

## Tags

pseudo-inverse, Moore–Penrose, minimum-norm solution, least squares, normal equations
-/

@[expose] public section

open scoped Matrix

open Matrix

namespace MoorePenrose

/-! ### The pseudo-inverse of a linear map -/

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A vector minus its projection onto the orthogonal complement of the kernel lies in the
kernel: `A` does not see the difference. -/
theorem apply_starProjection_orthogonal_ker (A : E →ₗ[ℝ] F) (z : E) :
    A ((LinearMap.ker A)ᗮ.starProjection z) = A z := by
  have hk : z - (LinearMap.ker A)ᗮ.starProjection z ∈ LinearMap.ker A := by
    have := Submodule.sub_starProjection_mem_orthogonal (K := (LinearMap.ker A)ᗮ) z
    rwa [Submodule.orthogonal_orthogonal] at this
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hk
  exact hk.symm

/-- **The coimage isomorphism** of a linear map `A`: its restriction to the orthogonal complement
of its kernel, read as a map onto its range, is a linear equivalence. It is injective because the
complement meets the kernel only in `0`, and onto because `A z = A (P z)` for the orthogonal
projection `P` onto the complement. -/
noncomputable def coimageEquiv (A : E →ₗ[ℝ] F) : (LinearMap.ker A)ᗮ ≃ₗ[ℝ] LinearMap.range A :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (LinearMap.range A) (A.domRestrict (LinearMap.ker A)ᗮ)
      fun x => LinearMap.mem_range_self A x) <| by
    constructor
    · intro x y hxy
      have hA : A x = A y := congrArg Subtype.val hxy
      have hmem : (x : E) - y ∈ LinearMap.ker A ⊓ (LinearMap.ker A)ᗮ :=
        Submodule.mem_inf.mpr
          ⟨by rw [LinearMap.mem_ker, map_sub, hA, sub_self], Submodule.sub_mem _ x.2 y.2⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
      exact Subtype.ext hmem
    · rintro ⟨_, z, rfl⟩
      exact ⟨⟨(LinearMap.ker A)ᗮ.starProjection z, Submodule.starProjection_apply_mem _ z⟩,
        Subtype.ext (apply_starProjection_orthogonal_ker A z)⟩

/-- The coimage isomorphism acts as `A`. -/
@[simp]
lemma coimageEquiv_apply (A : E →ₗ[ℝ] F) (x : (LinearMap.ker A)ᗮ) :
    (coimageEquiv A x : F) = A x := rfl

/-- **The Moore–Penrose pseudo-inverse** `A⁺` of a linear map `A : E → F` out of a
finite-dimensional real inner-product space: `A⁺ b` is the unique vector orthogonal to the kernel
of `A` that `A` sends to the orthogonal projection of `b` onto the range of `A`. For `b` in the
range it is the minimum-norm solution of `A x = b`; for other `b` it is the minimum-norm
least-squares solution. There is no junk value: `A⁺` is linear on all of `F`. -/
noncomputable def pseudoInverse (A : E →ₗ[ℝ] F) : F →ₗ[ℝ] E :=
  (LinearMap.ker A)ᗮ.subtype ∘ₗ (coimageEquiv A).symm.toLinearMap ∘ₗ
    (LinearMap.range A).orthogonalProjectionOnto.toLinearMap

/-- Unfolding the pseudo-inverse. -/
lemma pseudoInverse_apply (A : E →ₗ[ℝ] F) (b : F) :
    pseudoInverse A b =
      ((coimageEquiv A).symm ((LinearMap.range A).orthogonalProjectionOnto b) : E) :=
  rfl

/-- The pseudo-inverse lands in the orthogonal complement of the kernel. -/
theorem pseudoInverse_apply_mem (A : E →ₗ[ℝ] F) (b : F) :
    pseudoInverse A b ∈ (LinearMap.ker A)ᗮ :=
  ((coimageEquiv A).symm _).2

/-- `A A⁺` is the orthogonal projection onto the range of `A`. -/
theorem apply_pseudoInverse (A : E →ₗ[ℝ] F) (b : F) :
    A (pseudoInverse A b) = (LinearMap.range A).starProjection b := by
  rw [pseudoInverse_apply, ← coimageEquiv_apply, LinearEquiv.apply_symm_apply,
    Submodule.starProjection_apply]

/-- **Characterisation of the pseudo-inverse**: `A⁺ b = x` exactly when `x` is orthogonal to the
kernel of `A` and `A x` is the orthogonal projection of `b` onto the range of `A`. -/
theorem pseudoInverse_apply_eq_iff (A : E →ₗ[ℝ] F) (b : F) (x : E) :
    pseudoInverse A b = x ↔
      x ∈ (LinearMap.ker A)ᗮ ∧ A x = (LinearMap.range A).starProjection b := by
  constructor
  · rintro rfl
    exact ⟨pseudoInverse_apply_mem A b, apply_pseudoInverse A b⟩
  · rintro ⟨hx, hAx⟩
    have : (coimageEquiv A) ⟨x, hx⟩ = (LinearMap.range A).orthogonalProjectionOnto b := by
      apply Subtype.ext
      rw [coimageEquiv_apply, hAx, Submodule.starProjection_apply]
    rw [pseudoInverse_apply, ← this, LinearEquiv.symm_apply_apply]

/-- **The pseudo-inverse solves a consistent system**: for `b` in the range, `A (A⁺ b) = b`. -/
theorem apply_pseudoInverse_of_mem_range (A : E →ₗ[ℝ] F) {b : F}
    (hb : b ∈ LinearMap.range A) : A (pseudoInverse A b) = b := by
  rw [apply_pseudoInverse, Submodule.starProjection_eq_self_iff.mpr hb]

/-- A solution of `A x = b` orthogonal to the kernel is `A⁺ b`. -/
theorem pseudoInverse_apply_eq_of_mem (A : E →ₗ[ℝ] F) {x : E} {b : F}
    (hx : x ∈ (LinearMap.ker A)ᗮ) (hAx : A x = b) : pseudoInverse A b = x := by
  refine (pseudoInverse_apply_eq_iff A b x).mpr ⟨hx, ?_⟩
  rw [Submodule.starProjection_eq_self_iff.mpr (hAx ▸ LinearMap.mem_range_self A x), hAx]

/-- `A⁺ A` is the orthogonal projection onto the orthogonal complement of the kernel. -/
theorem pseudoInverse_apply_apply (A : E →ₗ[ℝ] F) (x : E) :
    pseudoInverse A (A x) = (LinearMap.ker A)ᗮ.starProjection x :=
  pseudoInverse_apply_eq_of_mem A (Submodule.starProjection_apply_mem _ x)
    (apply_starProjection_orthogonal_ker A x)

/-- **Minimum norm**: every solution of `A x = b` is at least as long as `A⁺ b`. -/
theorem norm_pseudoInverse_apply_le (A : E →ₗ[ℝ] F) {x : E} {b : F} (hAx : A x = b) :
    ‖pseudoInverse A b‖ ≤ ‖x‖ := by
  rw [← hAx, pseudoInverse_apply_apply]
  exact Submodule.norm_starProjection_apply_le _ x

/-- **Least squares**: `A⁺ b` minimises the residual norm `‖A x − b‖`. -/
theorem norm_apply_pseudoInverse_sub_le (A : E →ₗ[ℝ] F) (b : F) (x : E) :
    ‖A (pseudoInverse A b) - b‖ ≤ ‖A x - b‖ := by
  rw [apply_pseudoInverse]
  set R := LinearMap.range A
  have horth : inner ℝ (R.starProjection b - A x) (b - R.starProjection b) = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.sub_mem _ (Submodule.starProjection_apply_mem R b)
        (LinearMap.mem_range_self A x))
      (Submodule.sub_starProjection_mem_orthogonal b)
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [sub_add_sub_cancel'] at hpy
  rw [norm_sub_rev (R.starProjection b), norm_sub_rev (A x)]
  nlinarith [norm_nonneg (b - R.starProjection b), norm_nonneg (b - A x),
    norm_nonneg (R.starProjection b - A x)]

end InnerProduct

/-! ### The pseudo-inverse of a real matrix -/

section Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

open Classical in
/-- **The Moore–Penrose pseudo-inverse of a real matrix** `A⁺`, for the flat dot products on
`n → ℝ` and `m → ℝ`: the matrix of the pseudo-inverse of the Euclidean linear map of `A`. For `b`
with a solution of `A x = b`, `A⁺ *ᵥ b` is the minimum-norm solution; for other `b` it is the
minimum-norm least-squares solution (no junk value). The decidable equality needed to read a
linear map back as a matrix is the classical one, internal to the definition. -/
noncomputable def matrixPseudoInverse (A : Matrix m n ℝ) : Matrix n m ℝ :=
  Matrix.toEuclideanLin.symm (pseudoInverse (Matrix.toEuclideanLin A))

open Classical in
/-- The matrix pseudo-inverse acts as the pseudo-inverse of the Euclidean linear map. -/
theorem toLp_matrixPseudoInverse_mulVec (A : Matrix m n ℝ) (b : m → ℝ) :
    WithLp.toLp 2 (matrixPseudoInverse A *ᵥ b) =
      pseudoInverse (Matrix.toEuclideanLin A) (WithLp.toLp 2 b) := by
  change Matrix.toEuclideanLin (matrixPseudoInverse A) (WithLp.toLp 2 b) = _
  rw [matrixPseudoInverse, LinearEquiv.apply_symm_apply]

omit [Fintype m] in
open Classical in
/-- A flat vector lies in the orthogonal complement of the kernel of the Euclidean linear map of
`A` exactly when it is dot-orthogonal to every vector `A` kills. -/
theorem toLp_mem_orthogonal_ker_iff (A : Matrix m n ℝ) (x : n → ℝ) :
    WithLp.toLp 2 x ∈ (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ ↔
      ∀ v : n → ℝ, A *ᵥ v = 0 → x ⬝ᵥ v = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h v hv
    have := h (WithLp.toLp 2 v) (by
      rw [LinearMap.mem_ker]
      change WithLp.toLp 2 (A *ᵥ v) = 0
      rw [hv]
      rfl)
    rwa [EuclideanSpace.inner_toLp_toLp, star_trivial] at this
  · intro h u hu
    rw [LinearMap.mem_ker] at hu
    have hv : A *ᵥ WithLp.ofLp u = 0 := congrArg WithLp.ofLp hu
    change inner ℝ (WithLp.toLp 2 (WithLp.ofLp u)) (WithLp.toLp 2 x) = 0
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial]
    exact h _ hv

open Classical in
/-- A flat vector lies in the orthogonal complement of the range of the Euclidean linear map of
`A` exactly when `Aᵀ` kills it. -/
theorem toLp_mem_orthogonal_range_iff (A : Matrix m n ℝ) (y : m → ℝ) :
    WithLp.toLp 2 y ∈ (LinearMap.range (Matrix.toEuclideanLin A))ᗮ ↔ Aᵀ *ᵥ y = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    have key : ∀ w : n → ℝ, (Aᵀ *ᵥ y) ⬝ᵥ w = 0 := by
      intro w
      have := h _ (LinearMap.mem_range_self (Matrix.toEuclideanLin A) (WithLp.toLp 2 w))
      change inner ℝ (WithLp.toLp 2 (A *ᵥ w)) (WithLp.toLp 2 y) = 0 at this
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_mulVec,
        ← mulVec_transpose] at this
      exact this
    exact dotProduct_self_eq_zero.mp (key _)
  · intro h u hu
    obtain ⟨w, rfl⟩ := hu
    change inner ℝ (WithLp.toLp 2 (A *ᵥ WithLp.ofLp w)) (WithLp.toLp 2 y) = 0
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_mulVec, ← mulVec_transpose,
      h, zero_dotProduct]

/-- **The normal-equation characterisation** of the matrix pseudo-inverse: `A⁺ *ᵥ b = x` exactly
when `x` is dot-orthogonal to every vector `A` kills and `Aᵀ A x = Aᵀ b`. -/
theorem matrixPseudoInverse_mulVec_eq_iff (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    matrixPseudoInverse A *ᵥ b = x ↔
      (∀ v : n → ℝ, A *ᵥ v = 0 → x ⬝ᵥ v = 0) ∧ Aᵀ *ᵥ (A *ᵥ x) = Aᵀ *ᵥ b := by
  classical
  have hlp : matrixPseudoInverse A *ᵥ b = x ↔
      pseudoInverse (Matrix.toEuclideanLin A) (WithLp.toLp 2 b) = WithLp.toLp 2 x := by
    rw [← toLp_matrixPseudoInverse_mulVec]
    exact ⟨congrArg _, congrArg WithLp.ofLp⟩
  rw [hlp, pseudoInverse_apply_eq_iff, toLp_mem_orthogonal_ker_iff]
  refine and_congr Iff.rfl ?_
  set R := LinearMap.range (Matrix.toEuclideanLin A)
  have hAx : Matrix.toEuclideanLin A (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) := rfl
  rw [hAx]
  constructor
  · intro h
    have hmem := Submodule.sub_starProjection_mem_orthogonal (K := R) (WithLp.toLp 2 b)
    rw [← h, ← WithLp.toLp_sub, toLp_mem_orthogonal_range_iff, mulVec_sub, sub_eq_zero] at hmem
    exact hmem.symm
  · intro h
    refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
    · exact ⟨WithLp.toLp 2 x, hAx⟩
    · rw [← WithLp.toLp_sub, toLp_mem_orthogonal_range_iff, mulVec_sub, h, sub_self]

/-- **The pseudo-inverse solves a consistent system**: if `A x = b` has a solution, then
`A (A⁺ b) = b`. -/
theorem mulVec_matrixPseudoInverse_mulVec (A : Matrix m n ℝ) {b : m → ℝ}
    (hb : ∃ x, A *ᵥ x = b) : A *ᵥ (matrixPseudoInverse A *ᵥ b) = b := by
  classical
  obtain ⟨x, hx⟩ := hb
  have hmem : WithLp.toLp 2 b ∈ LinearMap.range (Matrix.toEuclideanLin A) :=
    ⟨WithLp.toLp 2 x, by rw [← hx]; rfl⟩
  have h := apply_pseudoInverse_of_mem_range (Matrix.toEuclideanLin A) hmem
  rw [← toLp_matrixPseudoInverse_mulVec] at h
  exact congrArg WithLp.ofLp h

/-- **The pseudo-inverse is orthogonal to the kernel**: `A⁺ b` is dot-orthogonal to every vector
`A` kills. -/
theorem matrixPseudoInverse_mulVec_dotProduct_eq_zero (A : Matrix m n ℝ) (b : m → ℝ)
    {v : n → ℝ} (hv : A *ᵥ v = 0) : (matrixPseudoInverse A *ᵥ b) ⬝ᵥ v = 0 :=
  ((matrixPseudoInverse_mulVec_eq_iff A b _).mp rfl).1 v hv

/-- **Minimum norm**: every solution of `A x = b` has a flat squared norm at least that of
`A⁺ b`. -/
theorem matrixPseudoInverse_mulVec_dotProduct_self_le (A : Matrix m n ℝ) {x : n → ℝ}
    {b : m → ℝ} (hx : A *ᵥ x = b) :
    (matrixPseudoInverse A *ᵥ b) ⬝ᵥ (matrixPseudoInverse A *ᵥ b) ≤ x ⬝ᵥ x := by
  classical
  have hAx : Matrix.toEuclideanLin A (WithLp.toLp 2 x) = WithLp.toLp 2 b := by
    rw [← hx]; rfl
  have h := norm_pseudoInverse_apply_le (Matrix.toEuclideanLin A) hAx
  rw [← toLp_matrixPseudoInverse_mulVec] at h
  rw [← EuclideanSpace.norm_toLp_sq, ← EuclideanSpace.norm_toLp_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **Least squares**: `A⁺ b` minimises the flat squared residual `(A x − b)·(A x − b)`. -/
theorem mulVec_matrixPseudoInverse_mulVec_sub_dotProduct_self_le (A : Matrix m n ℝ)
    (b : m → ℝ) (x : n → ℝ) :
    (A *ᵥ (matrixPseudoInverse A *ᵥ b) - b) ⬝ᵥ (A *ᵥ (matrixPseudoInverse A *ᵥ b) - b) ≤
      (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) := by
  classical
  have h := norm_apply_pseudoInverse_sub_le (Matrix.toEuclideanLin A) (WithLp.toLp 2 b)
    (WithLp.toLp 2 x)
  rw [← toLp_matrixPseudoInverse_mulVec] at h
  change ‖WithLp.toLp 2 (A *ᵥ (matrixPseudoInverse A *ᵥ b)) - WithLp.toLp 2 b‖ ≤
    ‖WithLp.toLp 2 (A *ᵥ x) - WithLp.toLp 2 b‖ at h
  rw [← WithLp.toLp_sub, ← WithLp.toLp_sub] at h
  rw [← EuclideanSpace.norm_toLp_sq, ← EuclideanSpace.norm_toLp_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end Matrix

end MoorePenrose

namespace MoorePenrose

/-! ### Uniform bounds for the minimum-norm least-squares solution -/

open Filter Topology in
open scoped BigOperators in
/-- **A vector `w` orthogonal to the kernel is bounded by its image**: `w·w ≤ c·(A w)·(A w)`, when
every value `A x` of the matrix is the image of an `x'` with `x'·x' ≤ c·(A x)·(A x)`. -/
theorem dotProduct_self_le_of_forall_exists {m : Type*} {n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {c : ℝ}
    (hσ : ∀ (x : n → ℝ), ∃ x', A.mulVec x' = A.mulVec x ∧ x' ⬝ᵥ x' ≤ c * A.mulVec x ⬝ᵥ A.mulVec x)
    {w : n → ℝ} (hw : ∀ (v : n → ℝ), A.mulVec v = (0 : m → ℝ) → w ⬝ᵥ v = (0 : ℝ)) : w ⬝ᵥ w ≤ c *
    A.mulVec w ⬝ᵥ A.mulVec w := by
  obtain ⟨x', hx', hle⟩ := hσ w
  have hw' : MoorePenrose.matrixPseudoInverse A *ᵥ (A *ᵥ w) = w :=
    (MoorePenrose.matrixPseudoInverse_mulVec_eq_iff A (A *ᵥ w) w).mpr ⟨hw, rfl⟩
  have h := MoorePenrose.matrixPseudoInverse_mulVec_dotProduct_self_le A hx'
  rw [hw'] at h
  exact h.trans hle

open Filter Topology in
open scoped BigOperators in
/-- The image of the minimum-norm least-squares solution is no longer than the right-hand side. -/
theorem dotProduct_mulVec_matrixPseudoInverse_le {m : Type*} {n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) : A.mulVec
    ((MoorePenrose.matrixPseudoInverse A).mulVec b) ⬝ᵥ A.mulVec
    ((MoorePenrose.matrixPseudoInverse A).mulVec b) ≤ b ⬝ᵥ b := by
  set w := MoorePenrose.matrixPseudoInverse A *ᵥ b with hwdef
  have hn := ((MoorePenrose.matrixPseudoInverse_mulVec_eq_iff A b w).mp rfl).2
  have h1 : (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = (A *ᵥ w) ⬝ᵥ b := by
    have e1 : (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ w)) := by
      rw [Matrix.dotProduct_mulVec w Aᵀ (A *ᵥ w), vecMul_transpose]
    have e2 : (A *ᵥ w) ⬝ᵥ b = w ⬝ᵥ (Aᵀ *ᵥ b) := by
      rw [Matrix.dotProduct_mulVec w Aᵀ b, vecMul_transpose]
    rw [e1, e2, hn]
  have h2 := Matrix.GaussNewton.dotProduct_self_nonneg (A *ᵥ w - b)
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm b (A *ᵥ w)] at h2
  linarith

open Filter Topology in
open scoped BigOperators in
/-- **A uniform bound for the minimum-norm least-squares solution**: if every value of the matrix is
the image of a vector `x'` with `x'·x' ≤ c·(image)·(image)`, then `A⁺ b·A⁺ b ≤ c·b·b`, for `c ≥ 0`.
-/
theorem matrixPseudoInverse_dotProduct_le {m : Type*} {n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {c : ℝ} (hc : (0 : ℝ) ≤ c)
    (hσ : ∀ (x : n → ℝ), ∃ x', A.mulVec x' = A.mulVec x ∧ x' ⬝ᵥ x' ≤ c * A.mulVec x ⬝ᵥ A.mulVec x)
    (b : m → ℝ) : (MoorePenrose.matrixPseudoInverse A).mulVec b ⬝ᵥ
    (MoorePenrose.matrixPseudoInverse A).mulVec b ≤ c * b ⬝ᵥ b :=
  (dotProduct_self_le_of_forall_exists hσ fun _ hv =>
    MoorePenrose.matrixPseudoInverse_mulVec_dotProduct_eq_zero A b hv).trans
      (mul_le_mul_of_nonneg_left (dotProduct_mulVec_matrixPseudoInverse_le A b) hc)

/-- **A damped solve against the minimum-norm solution.** Let `μ > 0`, let
`Jᵀ(J z) + μ·z = Jᵀ e`, and let `v = J⁺ e`. Then `z·z ≤ v·v`; and if `c` bounds the minimum-norm
preimages under `J` (every `J x` is `J x'` with `x'·x' ≤ c·(J x)·(J x)`), then
`|J (v − z)|² ≤ μ²·c·(z·z)`. -/
theorem dampedSolve_le_matrixPseudoInverse {m n : Type*} [Fintype m]
    [Fintype n] (J : Matrix m n ℝ) {μ : ℝ} (hμ : 0 < μ)
    {e : m → ℝ} {z : n → ℝ} (hz : Jᵀ *ᵥ (J *ᵥ z) + μ • z = Jᵀ *ᵥ e) :
    z ⬝ᵥ z ≤ (MoorePenrose.matrixPseudoInverse J *ᵥ e) ⬝ᵥ
        (MoorePenrose.matrixPseudoInverse J *ᵥ e) ∧
      ∀ c : ℝ, (∀ x : n → ℝ, ∃ x', J *ᵥ x' = J *ᵥ x ∧
          x' ⬝ᵥ x' ≤ c * ((J *ᵥ x) ⬝ᵥ (J *ᵥ x))) →
        (J *ᵥ (MoorePenrose.matrixPseudoInverse J *ᵥ e - z)) ⬝ᵥ
          (J *ᵥ (MoorePenrose.matrixPseudoInverse J *ᵥ e - z)) ≤ μ ^ 2 * c * (z ⬝ᵥ z) := by
  set v := MoorePenrose.matrixPseudoInverse J *ᵥ e with hvdef
  have hv := ((MoorePenrose.matrixPseudoInverse_mulVec_eq_iff J e v).mp rfl).2
  have hdotT : ∀ (y : m → ℝ) (k : n → ℝ), (Jᵀ *ᵥ y) ⬝ᵥ k = y ⬝ᵥ (J *ᵥ k) :=
    fun y k => by rw [dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_transpose,
      dotProduct_comm]
  have hz_ker : ∀ k, J *ᵥ k = 0 → z ⬝ᵥ k = 0 := by
    intro k hk
    have h1 : μ • z = Jᵀ *ᵥ e - Jᵀ *ᵥ (J *ᵥ z) := by rw [← hz]; abel
    have h2 : (μ • z) ⬝ᵥ k = 0 := by
      rw [h1, sub_dotProduct, hdotT, hdotT, hk, dotProduct_zero, dotProduct_zero, sub_zero]
    rw [smul_dotProduct, smul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left hμ.ne'
  have hv_ker : ∀ k, J *ᵥ k = 0 → v ⬝ᵥ k = 0 := fun k hk =>
    MoorePenrose.matrixPseudoInverse_mulVec_dotProduct_eq_zero J e hk
  -- `JᵀJ(v − z) = μ z`
  have hvz : Jᵀ *ᵥ (J *ᵥ (v - z)) = μ • z := by
    rw [mulVec_sub, mulVec_sub, hv, ← hz]
    abel
  -- `z` is no longer than `v`
  have hzv : z ⬝ᵥ z ≤ v ⬝ᵥ v := by
    have h1 : (J *ᵥ (v - z)) ⬝ᵥ (J *ᵥ (v - z)) = μ * (z ⬝ᵥ (v - z)) := by
      rw [← hdotT, hvz, smul_dotProduct, smul_eq_mul, dotProduct_comm]
    have h2 := Matrix.GaussNewton.dotProduct_self_nonneg (J *ᵥ (v - z))
    have h3 : 0 ≤ z ⬝ᵥ (v - z) := by
      rw [h1] at h2
      exact nonneg_of_mul_nonneg_right (by linarith) hμ
    rw [dotProduct_sub] at h3
    have h4 := Matrix.GaussNewton.dotProduct_self_nonneg (z - v)
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm v z] at h4
    linarith
  refine ⟨hzv, fun c hσ => ?_⟩
  -- the damping defect `J(v − z)`
  have hw_ker : ∀ k, J *ᵥ k = 0 → (v - z) ⬝ᵥ k = 0 := fun k hk => by
    rw [sub_dotProduct, hv_ker k hk, hz_ker k hk, sub_zero]
  have hw := MoorePenrose.dotProduct_self_le_of_forall_exists hσ hw_ker
  set a := (J *ᵥ (v - z)) ⬝ᵥ (J *ᵥ (v - z)) with hadef
  have h1 : a = μ * ((v - z) ⬝ᵥ z) := by
    rw [hadef, ← hdotT, hvz, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have hcs : ((v - z) ⬝ᵥ z) ^ 2 ≤ ((v - z) ⬝ᵥ (v - z)) * (z ⬝ᵥ z) := by
    simpa only [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v - z) z
  have ha0 : 0 ≤ a := Matrix.GaussNewton.dotProduct_self_nonneg _
  have hzz := Matrix.GaussNewton.dotProduct_self_nonneg z
  have key : a ^ 2 ≤ μ ^ 2 * c * (z ⬝ᵥ z) * a := by
    calc a ^ 2 = μ ^ 2 * ((v - z) ⬝ᵥ z) ^ 2 := by rw [h1]; ring
      _ ≤ μ ^ 2 * (((v - z) ⬝ᵥ (v - z)) * (z ⬝ᵥ z)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ μ ^ 2 * ((c * a) * (z ⬝ᵥ z)) := by gcongr
      _ = μ ^ 2 * c * (z ⬝ᵥ z) * a := by ring
  rcases ha0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right (by rwa [← sq]) hpos
  · rw [← hzero]
    rcases le_or_gt 0 c with hc | hc
    · positivity
    · -- `c < 0` forces `J z = 0`, so `z = 0`
      obtain ⟨x', -, hx'⟩ := hσ z
      have h2 := Matrix.GaussNewton.dotProduct_self_nonneg x'
      have h3 := Matrix.GaussNewton.dotProduct_self_nonneg (J *ᵥ z)
      have h4 : (J *ᵥ z) ⬝ᵥ (J *ᵥ z) = 0 := by nlinarith
      rw [hz_ker z (dotProduct_self_eq_zero.1 h4), mul_zero]

end MoorePenrose
