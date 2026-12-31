/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse

/-!
# The resolvent of a nonnegative matrix above its spectral radius, and the exact gap

For a real square matrix `M` with nonnegative entries and `σ` above its real spectral radius
`ρ(M)`, the matrix `σ • 1 − M` is invertible, its inverse is the Neumann series
`Σ_k σ^{−(k+1)} M^k`, and it is entrywise nonnegative. Paired with a left eigenvector `u` of `M`
at an eigenvalue `ρ`, the resolvent obeys an exact identity: for every source `d`,
`(σ − ρ) · ⟨u, (σ • 1 − M)⁻¹ d⟩ = ⟨u, d⟩`. The identity is algebraic: it holds for every
solution `y` of `(σ • 1 − M) y = d`, at every `σ`, with no sign condition.

## Main results

* `Matrix.sub_mul_dotProduct_eq_of_vecMul_eq` — **the exact gap**: `u ᵥ* M = ρ • u` and
  `(σ • 1 − M) *ᵥ y = d` give `(σ − ρ) * (u ⬝ᵥ y) = u ⬝ᵥ d`, for any real matrix and scalars.
* `Matrix.dotProduct_pos_of_vecMul_eq` — under the same hypotheses, `ρ < σ` and `0 < u ⬝ᵥ d`
  give `0 < u ⬝ᵥ y`.
* `Matrix.realRadius_inv_smul_lt_one` — for a nonnegative `M` and `ρ(M) < σ`, the rescaled
  matrix `σ⁻¹ • M` has real spectral radius below one.
* `Matrix.isUnit_smul_one_sub_of_realRadius_lt` — for a nonnegative `M`, `σ • 1 − M` is a unit
  whenever `ρ(M) < σ`; `Matrix.inv_smul_one_sub_eq` writes its inverse as
  `σ⁻¹ • (1 − σ⁻¹ • M)⁻¹`.
* `Matrix.hasSum_inv_smul_one_sub` — **the Neumann series**: for a nonnegative `M` and
  `ρ(M) < σ`, `Σ_k (σ^(k+1))⁻¹ • M^k` sums to `(σ • 1 − M)⁻¹`.
* `Matrix.inv_smul_one_sub_nonneg` — for a nonnegative `M` and `ρ(M) < σ`, every entry of
  `(σ • 1 − M)⁻¹` is nonnegative.
* `Matrix.sub_mul_dotProduct_inv_smul_one_sub_mulVec` — **the exact gap at the resolvent**:
  for a nonnegative `M`, `ρ(M) < σ`, and `u ᵥ* M = ρ • u`,
  `(σ − ρ) * (u ⬝ᵥ ((σ • 1 − M)⁻¹ *ᵥ d)) = u ⬝ᵥ d` for every `d`.
* `Matrix.dotProduct_pos_of_nonneg_of_ne_zero` — a nonnegative nonzero vector
  pairs positively with a strictly positive one; it supplies `0 < u ⬝ᵥ d` when `u` is
  nonnegative and nonzero and `d` is strictly positive.

## Modeling decisions

* **`σ I` is `σ • (1 : Matrix n n ℝ)`**, and the inverse is the matrix ring's `⁻¹`, which is the
  true inverse once `σ • 1 − M` is shown to be a unit.
* **The spectral radius is `Matrix.realRadius`**, the real reading of the spectral radius of the
  complexified matrix.
* **The eigenvalue of `u` is a parameter `ρ`.** The identity does not need `ρ` to be the spectral
  radius, nor `u` to be nonnegative; at `ρ = ρ(M)` and a nonnegative nonzero `u` it is the
  pairing with a left Perron vector. Such a vector exists for every nonnegative matrix,
  reducible included (`Matrix.exists_mem_stdSimplex_vecMul_eq_realRadius_mul`).
* Left eigen-relations are stated coordinatewise, `(u ᵥ* M) j = ρ * u j`, as in
  `Matrix.exists_perron_pair`.

## Scope

* The invertibility, series and sign statements assume nonnegative entries; for a signed matrix
  `σ • 1 − M` is classically invertible above the spectral radius, but that is not stated here.
* Nothing is said about the behaviour of the resolvent as `σ` decreases to `ρ(M)` (no pole
  order, no residue), and no bound on the size of its entries is given.
* The positivity statement `Matrix.dotProduct_pos_of_vecMul_eq` takes `0 < u ⬝ᵥ d` as a
  hypothesis.

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 2 (the resolvent of a nonnegative matrix).

## Tags

resolvent, Neumann series, spectral radius, left eigenvector, nonnegative matrix
-/

@[expose] public section


namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The exact gap.** A left eigenvector `u` of `M` at `ρ`, paired with any solution `y` of
`(σ • 1 − M) *ᵥ y = d`, gives `(σ − ρ) * (u ⬝ᵥ y) = u ⬝ᵥ d`. -/
theorem sub_mul_dotProduct_eq_of_vecMul_eq {M : Matrix n n ℝ} {u y d : n → ℝ} {ρ σ : ℝ}
    (hu : ∀ j, (u ᵥ* M) j = ρ * u j) (hy : (σ • (1 : Matrix n n ℝ) - M) *ᵥ y = d) :
    (σ - ρ) * (u ⬝ᵥ y) = u ⬝ᵥ d := by
  have hvec : u ᵥ* M = ρ • u := funext fun j ↦ by simpa using hu j
  rw [← hy, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_mulVec, hvec, smul_dotProduct, smul_eq_mul, smul_eq_mul, sub_mul]

/-- For a left eigenvector `u` of `M` at `ρ < σ` and a solution `y` of `(σ • 1 − M) *ᵥ y = d`, a
positive pairing `0 < u ⬝ᵥ d` forces `0 < u ⬝ᵥ y`. -/
theorem dotProduct_pos_of_vecMul_eq {M : Matrix n n ℝ} {u y d : n → ℝ} {ρ σ : ℝ}
    (hu : ∀ j, (u ᵥ* M) j = ρ * u j) (hy : (σ • (1 : Matrix n n ℝ) - M) *ᵥ y = d)
    (hρσ : ρ < σ) (hd : 0 < u ⬝ᵥ d) : 0 < u ⬝ᵥ y := by
  have h := sub_mul_dotProduct_eq_of_vecMul_eq hu hy
  by_contra hle
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hρσ.le) (not_lt.1 hle)]

/-- For a nonnegative `M` and `σ` above its real spectral radius, `σ⁻¹ • M` has real spectral
radius below one. -/
theorem realRadius_inv_smul_lt_one {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {σ : ℝ} (hσ : M.realRadius < σ) : (σ⁻¹ • M).realRadius < 1 := by
  cases isEmpty_or_nonempty n with
  | inl _ => simp [realRadius, spectrum.SpectralRadius.of_subsingleton]
  | inr _ =>
    have hσ0 : 0 < σ := lt_of_le_of_lt (realRadius_nonneg M) hσ
    have h := realRadius_le_mul_of_entrywise_le (A := σ⁻¹ • M) (B := M) (c := σ⁻¹)
      (fun i j ↦ by simpa using mul_nonneg (inv_nonneg.2 hσ0.le) (hM i j))
      hM (fun i j ↦ by simp)
    calc (σ⁻¹ • M).realRadius ≤ σ⁻¹ * M.realRadius := h
      _ < σ⁻¹ * σ := mul_lt_mul_of_pos_left hσ (inv_pos.2 hσ0)
      _ = 1 := inv_mul_cancel₀ hσ0.ne'

/-- For a nonnegative `M` and `σ` above its real spectral radius,
`(σ • 1 − M)⁻¹ = σ⁻¹ • (1 − σ⁻¹ • M)⁻¹`. -/
theorem inv_smul_one_sub_eq {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {σ : ℝ}
    (hσ : M.realRadius < σ) :
    (σ • (1 : Matrix n n ℝ) - M)⁻¹ = σ⁻¹ • (1 - σ⁻¹ • M)⁻¹ := by
  have hσ0 : σ ≠ 0 := (lt_of_le_of_lt (realRadius_nonneg M) hσ).ne'
  have hu := (isUnit_iff_isUnit_det _).1
    (isUnit_one_sub_of_realRadius_lt_one (realRadius_inv_smul_lt_one hM hσ))
  refine inv_eq_right_inv ?_
  have : σ • (1 : Matrix n n ℝ) - M = σ • (1 - σ⁻¹ • M) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hσ0, one_smul]
  rw [this, smul_mul_smul_comm, mul_inv_cancel₀ hσ0, mul_nonsing_inv _ hu, one_smul]

/-- For a nonnegative `M`, `σ • 1 − M` is a unit whenever `σ` exceeds the real spectral
radius. -/
theorem isUnit_smul_one_sub_of_realRadius_lt {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {σ : ℝ} (hσ : M.realRadius < σ) : IsUnit (σ • (1 : Matrix n n ℝ) - M) := by
  have hσ0 : σ ≠ 0 := (lt_of_le_of_lt (realRadius_nonneg M) hσ).ne'
  have h1 := isUnit_one_sub_of_realRadius_lt_one (realRadius_inv_smul_lt_one hM hσ)
  have : σ • (1 : Matrix n n ℝ) - M = algebraMap ℝ (Matrix n n ℝ) σ * (1 - σ⁻¹ • M) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_one_mul, smul_sub, smul_smul,
      mul_inv_cancel₀ hσ0, one_smul]
  rw [this]
  exact ((IsUnit.mk0 σ hσ0).map (algebraMap ℝ (Matrix n n ℝ))).mul h1

/-- **The Neumann series of the resolvent.** For a nonnegative `M` and `σ` above its real
spectral radius, `Σ_k (σ^(k+1))⁻¹ • M^k` sums to `(σ • 1 − M)⁻¹`. -/
theorem hasSum_inv_smul_one_sub {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {σ : ℝ}
    (hσ : M.realRadius < σ) :
    HasSum (fun k : ℕ ↦ (σ ^ (k + 1))⁻¹ • M ^ k) (σ • (1 : Matrix n n ℝ) - M)⁻¹ := by
  have h := (hasSum_pow_inv_one_sub
    (summable_pow_apply_of_realRadius_lt_one (realRadius_inv_smul_lt_one hM hσ))).const_smul σ⁻¹
  rw [← inv_smul_one_sub_eq hM hσ] at h
  refine h.congr_fun fun k ↦ ?_
  rw [smul_pow, smul_smul, inv_pow, ← mul_inv, pow_succ']

/-- **The resolvent is entrywise nonnegative.** For a nonnegative `M` and `σ` above its real
spectral radius, every entry of `(σ • 1 − M)⁻¹` is nonnegative. -/
theorem inv_smul_one_sub_nonneg {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {σ : ℝ}
    (hσ : M.realRadius < σ) (i j : n) : 0 ≤ (σ • (1 : Matrix n n ℝ) - M)⁻¹ i j := by
  have hσ0 : 0 < σ := lt_of_le_of_lt (realRadius_nonneg M) hσ
  rw [inv_smul_one_sub_eq hM hσ, smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 hσ0.le) (inv_one_sub_nonneg
    (fun a b ↦ by simpa using mul_nonneg (inv_nonneg.2 hσ0.le) (hM a b))
    (summable_pow_apply_of_realRadius_lt_one (realRadius_inv_smul_lt_one hM hσ)) i j)

/-- **The exact gap at the resolvent.** For a nonnegative `M`, `σ` above its real spectral
radius and a left eigenvector `u` of `M` at `ρ`,
`(σ − ρ) * (u ⬝ᵥ ((σ • 1 − M)⁻¹ *ᵥ d)) = u ⬝ᵥ d` for every `d`. -/
theorem sub_mul_dotProduct_inv_smul_one_sub_mulVec {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {σ ρ : ℝ} (hσ : M.realRadius < σ) {u : n → ℝ} (hu : ∀ j, (u ᵥ* M) j = ρ * u j)
    (d : n → ℝ) :
    (σ - ρ) * (u ⬝ᵥ ((σ • (1 : Matrix n n ℝ) - M)⁻¹ *ᵥ d)) = u ⬝ᵥ d := by
  refine sub_mul_dotProduct_eq_of_vecMul_eq hu ?_
  rw [mulVec_mulVec, mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).1 (isUnit_smul_one_sub_of_realRadius_lt hM hσ)), one_mulVec]

end Matrix

namespace Matrix

open Filter in
open scoped BigOperators Topology in
/-- A nonnegative nonzero vector pairs positively with a strictly positive one. -/
theorem dotProduct_pos_of_nonneg_of_ne_zero {V : Type*} [Fintype V] {u w : V → ℝ}
    (hu : ∀ (R : V), (0 : ℝ) ≤ u R) (hu0 : u ≠ (0 : V → ℝ)) (hw : ∀ (R : V), (0 : ℝ) < w R) :
    (0 : ℝ) < u ⬝ᵥ w := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hu0
  exact Finset.sum_pos' (fun R _ => mul_nonneg (hu R) (hw R).le)
    ⟨j, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hu j) (Ne.symm hj)) (hw j)⟩

end Matrix
