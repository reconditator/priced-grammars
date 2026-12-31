/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The flat dot product and Euclidean lengths

For real vectors on a finite index type, the flat dot product `x ⬝ᵥ y` is read against the
Euclidean length `‖WithLp.toLp 2 x‖`: the squared length is the dot product of a vector with
itself, and the Cauchy–Schwarz inequality bounds a dot product (and its absolute value) by the
product of the lengths.

## Main results

* `EuclideanSpace.norm_toLp_sq` — `‖toLp 2 x‖² = x ⬝ᵥ x`.
* `EuclideanSpace.dotProduct_le_norm_toLp_mul` — `x ⬝ᵥ y ≤ ‖toLp 2 x‖·‖toLp 2 y‖`.
* `EuclideanSpace.abs_dotProduct_le_norm_toLp_mul` — `|x ⬝ᵥ y| ≤ ‖toLp 2 x‖·‖toLp 2 y‖`.
* `norm_toLp_le_of_dotProduct_le` — `x ⬝ᵥ x ≤ c (y ⬝ᵥ y)` gives `‖toLp 2 x‖ ≤ √c ‖toLp 2 y‖`.
* `norm_toLp_le_of_dotProduct_self_eq_of_tendsto` — a length bound for a vector `k` with
  `k ⬝ᵥ k = k ⬝ᵥ u`, where `u` is a limit of scaled partial sums of steps that are nearly
  orthogonal to `k` and have summable lengths.

## Modeling decisions

* Vectors are plain functions `ι → ℝ` on a finite type, and their lengths are read through
  Mathlib's `EuclideanSpace` (`WithLp.toLp 2`), so the statements connect the flat dot product
  with the `L²` norm.

## Scope

* Only the real field and the `L²` length are treated; no other `p`-norm and no complex vectors.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952.

## Tags

dot product, Euclidean norm, Cauchy–Schwarz
-/

@[expose] public section

namespace EuclideanSpace

open Matrix in
open scoped BigOperators Matrix in
/-- Cauchy–Schwarz for the flat dot product, in Euclidean lengths. -/
theorem dotProduct_le_norm_toLp_mul {ι : Type*} [Fintype ι] (x y : ι → ℝ) : x ⬝ᵥ y ≤ ‖WithLp.toLp (2
    : ENNReal) x‖ * ‖WithLp.toLp (2 : ENNReal) y‖ := by
  have h := real_inner_le_norm (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  rw [EuclideanSpace.inner_toLp_toLp] at h
  simpa [mul_comm] using h

open Matrix Filter Topology in
open scoped BigOperators Matrix Topology in
/-- The absolute value of a dot product is at most the product of the Euclidean lengths. -/
theorem abs_dotProduct_le_norm_toLp_mul {ι : Type*} [Fintype ι] (x y : ι → ℝ) : |x ⬝ᵥ y| ≤
    ‖WithLp.toLp (2 : ENNReal) x‖ * ‖WithLp.toLp (2 : ENNReal) y‖ := by
  have h1 := dotProduct_le_norm_toLp_mul x y
  have h2 := dotProduct_le_norm_toLp_mul (-x) y
  rw [neg_dotProduct, WithLp.toLp_neg, norm_neg] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

open Matrix in
open scoped BigOperators Matrix in
/-- The squared Euclidean length of a flat vector is its dot product with itself. -/
theorem norm_toLp_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ‖WithLp.toLp (2 : ENNReal) x‖ ^ (2 : ℕ) =
    x ⬝ᵥ x := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]
  simp

end EuclideanSpace

open Matrix in
/-- A squared-size bound gives a size bound: `x·x ≤ c·(y·y)` gives `‖x‖₂ ≤ √c·‖y‖₂` for the
Euclidean lengths. -/
theorem norm_toLp_le_of_dotProduct_le {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ] {x : ι → ℝ}
    {y : κ → ℝ} {c : ℝ} (h : x ⬝ᵥ x ≤ c * y ⬝ᵥ y) : ‖WithLp.toLp (2 : ENNReal) x‖
    ≤ √c * ‖WithLp.toLp (2 : ENNReal) y‖ := by
  rcases lt_or_ge c 0 with hc | hc
  · have h1 : ‖WithLp.toLp (2 : ENNReal) x‖ ^ 2 ≤ 0 := by
      rw [EuclideanSpace.norm_toLp_sq]
      refine h.trans (mul_nonpos_of_nonpos_of_nonneg hc.le ?_)
      rw [← EuclideanSpace.norm_toLp_sq]
      positivity
    rw [pow_eq_zero_iff two_ne_zero |>.1 (h1.antisymm (sq_nonneg _))]
    positivity
  have h2 : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt c * ‖WithLp.toLp 2 y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc, EuclideanSpace.norm_toLp_sq, EuclideanSpace.norm_toLp_sq]
    exact h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    two_ne_zero).mp h2

open Matrix Filter Topology in
/-- **A norm bound from near-orthogonality to the steps.** Let `u` be the limit of `α` times the
partial sums of vectors `s_j` with `Σ_{j<N} |s_j| ≤ S` for every `N`, let `|k·s_j| ≤ δ |k| |s_j|`
and `k·k = k·u`. For `α, δ ≥ 0` then `|k| ≤ α δ S`, in Euclidean length. -/
theorem norm_toLp_le_of_dotProduct_self_eq_of_tendsto {n : Type*} [Fintype n]
    {k u : n → ℝ} {s : ℕ → n → ℝ} {α δ S : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hS : ∀ N, ∑ j ∈ Finset.range N, ‖WithLp.toLp 2 (s j)‖ ≤ S)
    (hks : ∀ j, |k ⬝ᵥ s j| ≤ δ * ‖WithLp.toLp 2 k‖ * ‖WithLp.toLp 2 (s j)‖)
    (hu : Tendsto (fun N => ∑ j ∈ Finset.range N, α • s j) atTop (𝓝 u)) (hkk : k ⬝ᵥ k = k ⬝ᵥ u) :
    ‖WithLp.toLp 2 k‖ ≤ α * δ * S := by
  have hS0 : 0 ≤ S := by simpa using hS 0
  have hkN : ∀ N, |k ⬝ᵥ ∑ j ∈ Finset.range N, α • s j| ≤ α * δ * ‖WithLp.toLp 2 k‖ * S := by
    intro N
    rw [dotProduct_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range N, |k ⬝ᵥ (α • s j)|
        ≤ ∑ j ∈ Finset.range N, α * (δ * ‖WithLp.toLp 2 k‖ * ‖WithLp.toLp 2 (s j)‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg hα]
          exact mul_le_mul_of_nonneg_left (hks j) hα
      _ = α * δ * ‖WithLp.toLp 2 k‖ * ∑ j ∈ Finset.range N, ‖WithLp.toLp 2 (s j)‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ α * δ * ‖WithLp.toLp 2 k‖ * S :=
          mul_le_mul_of_nonneg_left (hS N) (mul_nonneg (mul_nonneg hα hδ) (norm_nonneg _))
  have hku : |k ⬝ᵥ u| ≤ α * δ * ‖WithLp.toLp 2 k‖ * S := by
    have h : Continuous fun y : n → ℝ => k ⬝ᵥ y := continuous_const.dotProduct continuous_id
    exact le_of_tendsto ((h.tendsto u).comp hu).abs (Eventually.of_forall hkN)
  have : ‖WithLp.toLp 2 k‖ ^ 2 ≤ (α * δ * S) * ‖WithLp.toLp 2 k‖ := by
    rw [EuclideanSpace.norm_toLp_sq, hkk]
    refine (le_abs_self _).trans (hku.trans (le_of_eq ?_))
    ring
  rcases (norm_nonneg (WithLp.toLp 2 k)).lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right (by rwa [← sq]) hpos
  · rw [← hzero]
    exact mul_nonneg (mul_nonneg hα hδ) hS0
