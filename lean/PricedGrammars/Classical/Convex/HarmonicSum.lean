/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Concavity of the weighted harmonic sum

For positive weights `mw` on a nonempty finite set, the map `u ↦ (Σ_i mw_i·u_i⁻¹)⁻¹` on positive
vectors is concave. The route is a variational lower bound, linear in `u`:
`(Σ mw·u⁻¹)⁻¹ ≤ Σ mw·lam²·u` for every nonnegative `lam` with `Σ mw·lam = 1`.

## Main results

* `Finset.inv_sum_le_sum_sq_mul` — the variational lower bound.
* `Finset.inv_sum_mul_inv_concave` — concavity along a segment: with `H(u) = (Σ_i mw_i·u_i⁻¹)⁻¹` and
  `a ∈ [0, 1]`, `a·H(u) + (1 − a)·H(v) ≤ H(a·u + (1 − a)·v)`.

## Modeling decisions

* Sums run over a `Finset`; positivity of the weights and of the vectors is required on the set
  only.

## Scope

* Concavity is stated along segments between positive vectors, not as `ConcaveOn` of a set.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952.

## Tags

harmonic mean, concavity, Cauchy–Schwarz
-/

@[expose] public section

namespace Finset

open Filter in
open scoped BigOperators Topology in
/-- **The variational lower bound.** For positive weights `mw`, real coefficients `lam` normalized
by `Σ mw·lam = 1`, and positive `u`: `(Σ mw·u⁻¹)⁻¹ ≤ Σ mw·lam²·u`. Root-free Cauchy–Schwarz:
`(mw·lam)² = (mw·lam²·u)·(mw·u⁻¹)` exactly. -/
lemma inv_sum_le_sum_sq_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {mw lam u : ι → ℝ}
    (hm : ∀ i ∈ s, (0 : ℝ) < mw i) (hu : ∀ i ∈ s, (0 : ℝ) < u i)
    (hnorm : ∑ i ∈ s, mw i * lam i = (1 : ℝ)) : (∑ i ∈ s, mw i * (u i)⁻¹)⁻¹ ≤ ∑ i ∈ s, mw i * lam i
    ^ (2 : ℕ) * u i := by
  have hB : 0 < ∑ i ∈ s, mw i * (u i)⁻¹ :=
    Finset.sum_pos (fun i hi => mul_pos (hm i hi) (inv_pos.mpr (hu i hi))) hs
  have hCS : (∑ i ∈ s, mw i * lam i) ^ 2
      ≤ (∑ i ∈ s, mw i * lam i ^ 2 * u i) * ∑ i ∈ s, mw i * (u i)⁻¹ := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
    · exact mul_nonneg (mul_nonneg (hm i hi).le (sq_nonneg _)) (hu i hi).le
    · exact mul_nonneg (hm i hi).le (inv_nonneg.mpr (hu i hi).le)
    · have hui : (u i) ≠ 0 := (hu i hi).ne'
      have : mw i * lam i ^ 2 * u i * (mw i * (u i)⁻¹)
          = (mw i * lam i) ^ 2 := by
        field_simp
      rw [this]
  rw [hnorm, one_pow] at hCS
  rw [inv_eq_one_div, div_le_iff₀ hB]
  linarith

open Filter in
open scoped BigOperators Topology in
/-- **Concavity of the weighted harmonic sum.** For positive weights `mw` and positive vectors
`u`, `v` on a nonempty finite set, and `a ∈ [0,1]`,
`a·(Σ_i mw_i·u_i⁻¹)⁻¹ + (1−a)·(Σ_i mw_i·v_i⁻¹)⁻¹ ≤ (Σ_i mw_i·(a·u_i + (1−a)·v_i)⁻¹)⁻¹`.
Proof: evaluate the variational bound `Finset.inv_sum_le_sum_sq_mul`, which is linear in the vector,
at
the coefficients that make it exact on the combined vector. -/
theorem inv_sum_mul_inv_concave {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {mw u v : ι → ℝ}
    (hmw : ∀ i ∈ s, (0 : ℝ) < mw i) (hu : ∀ i ∈ s, (0 : ℝ) < u i) (hv : ∀ i ∈ s, (0 : ℝ) < v i)
    {a : ℝ} (ha0 : (0 : ℝ) ≤ a) (ha1 : a ≤ (1 : ℝ)) : a * (∑ i ∈ s, mw i * (u i)⁻¹)⁻¹ + ((1 : ℝ) -
    a) * (∑ i ∈ s, mw i * (v i)⁻¹)⁻¹ ≤ (∑ i ∈ s, mw i * (a * u i + ((1 : ℝ) - a) * v i)⁻¹)⁻¹ := by
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hz : ∀ i ∈ s, 0 < a * u i + (1 - a) * v i := by
    intro i hi
    rcases eq_or_lt_of_le ha0 with h0 | h0
    · rw [← h0, zero_mul, zero_add, sub_zero, one_mul]
      exact hv i hi
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 (hu i hi)) (mul_nonneg h1a (hv i hi).le)
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ i ∈ s, mw i * (a * u i + (1 - a) * v i)⁻¹ := ⟨_, rfl⟩
  have hDpos : 0 < D := hD ▸
    Finset.sum_pos (fun i hi => mul_pos (hmw i hi) (inv_pos.mpr (hz i hi))) hs
  have hlam0 : ∀ i ∈ s, 0 ≤ D⁻¹ * (a * u i + (1 - a) * v i)⁻¹ := fun i hi =>
    mul_nonneg (inv_nonneg.mpr hDpos.le) (inv_nonneg.mpr (hz i hi).le)
  have hnorm : ∑ i ∈ s, mw i * (D⁻¹ * (a * u i + (1 - a) * v i)⁻¹) = 1 := by
    have h : ∑ i ∈ s, mw i * (D⁻¹ * (a * u i + (1 - a) * v i)⁻¹) = D⁻¹ * D := by
      rw [hD, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h, inv_mul_cancel₀ hDpos.ne']
  have hexact : ∑ i ∈ s, mw i * (D⁻¹ * (a * u i + (1 - a) * v i)⁻¹) ^ 2
      * (a * u i + (1 - a) * v i) = D⁻¹ := by
    have h : ∑ i ∈ s, mw i * (D⁻¹ * (a * u i + (1 - a) * v i)⁻¹) ^ 2
        * (a * u i + (1 - a) * v i) = D⁻¹ * (D⁻¹ * D) := by
      rw [hD, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hzi : a * u i + (1 - a) * v i ≠ 0 := (hz i hi).ne'
      field_simp
    rw [h, inv_mul_cancel₀ hDpos.ne', mul_one]
  have hsplit : ∑ i ∈ s, mw i * (D⁻¹ * (a * u i + (1 - a) * v i)⁻¹) ^ 2
      * (a * u i + (1 - a) * v i)
      = a * ∑ i ∈ s, mw i * (D⁻¹ * (a * u i + (1 - a) * v i)⁻¹) ^ 2 * u i
        + (1 - a) * ∑ i ∈ s, mw i * (D⁻¹ * (a * u i + (1 - a) * v i)⁻¹) ^ 2 * v i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hAu := inv_sum_le_sum_sq_mul s hs hmw hu hnorm
  have hAv := inv_sum_le_sum_sq_mul s hs hmw hv hnorm
  rw [← hD, ← hexact, hsplit]
  exact add_le_add (mul_le_mul_of_nonneg_left hAu ha0) (mul_le_mul_of_nonneg_left hAv h1a)

end Finset
