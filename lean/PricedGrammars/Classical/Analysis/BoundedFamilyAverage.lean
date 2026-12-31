/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Averages of bounded families, and the inverse of a bounded family near one

On the Banach algebra of bounded real families on an index type, a table of nonnegative weights
with row sums at most one acts by averaging: the family `f` goes to `i ↦ ∑ⱼ wᵢⱼ f(φᵢⱼ)`. This is a
continuous linear map. Near the constant family one, the algebra's inverse is the entrywise inverse.

## Main definitions

* `lp.rowAverage` — the averaging map of a table of weights, a continuous linear map between
  spaces of bounded families.

## Main results

* `lp.rowAverage_apply` — its entries.
* `lp.inverse_one_add_apply` — for a bounded family `z` of norm below one, the inverse of `1 + z`
  has the entries `(1 + zᵢ)⁻¹`.
* `lp.one_add_pos_of_norm_lt_one` — and `1 + zᵢ` is positive at every index.

## Modeling decisions

* The rows may have index types of their own, `α i`, with a map `φ i : α i → κ` to the index of the
  family that is averaged.
* Bounded families are `lp (fun _ : κ => ℝ) ∞`.

## Scope

Only real families, and only weights that are nonnegative with row sums at most one, are treated.

## Tags

bounded family, sup norm, row sum, weighted average, Banach algebra, inverse
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace lp

variable {ι κ : Type*} {α : ι → Type*}

theorem abs_apply_le_norm (f : lp (fun _ : κ => ℝ) ∞) (j : κ) : |f j| ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f j

/-- The products of a nonnegative summable row of weights with the entries of a bounded family are
summable. -/
theorem summable_weight_mul {w : ∀ i, α i → ℝ} (h0 : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i, Summable (w i)) (φ : ∀ i, α i → κ) (f : lp (fun _ : κ => ℝ) ∞) (i : ι) :
    Summable fun j => w i j * f (φ i j) := by
  refine Summable.of_norm_bounded ((hs i).mul_right ‖f‖) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 i j)]
  exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f _) (h0 i j)

theorem abs_tsum_weight_mul_le {w : ∀ i, α i → ℝ} (h0 : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i, Summable (w i)) (h1 : ∀ i, ∑' j, w i j ≤ 1) (φ : ∀ i, α i → κ)
    (f : lp (fun _ : κ => ℝ) ∞) (i : ι) : |∑' j, w i j * f (φ i j)| ≤ ‖f‖ := by
  have h : ∀ j, ‖w i j * f (φ i j)‖ ≤ w i j * ‖f‖ := fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 i j)]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_norm f _) (h0 i j)
  calc |∑' j, w i j * f (φ i j)| ≤ ∑' j, w i j * ‖f‖ :=
        tsum_of_norm_bounded ((hs i).mul_right ‖f‖).hasSum h
    _ = (∑' j, w i j) * ‖f‖ := tsum_mul_right
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (h1 i) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- **The averaging map** of a table of nonnegative weights with row sums at most one: the bounded
family `f` goes to `i ↦ ∑ⱼ wᵢⱼ f(φᵢⱼ)`. -/
def rowAverage (w : ∀ i, α i → ℝ) (h0 : ∀ i j, 0 ≤ w i j) (hs : ∀ i, Summable (w i))
    (h1 : ∀ i, ∑' j, w i j ≤ 1) (φ : ∀ i, α i → κ) :
    lp (fun _ : κ => ℝ) ∞ →L[ℝ] lp (fun _ : ι => ℝ) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => ∑' j, w i j * f (φ i j), memℓp_infty ⟨‖f‖, by
        rintro _ ⟨i, rfl⟩
        exact abs_tsum_weight_mul_le h0 hs h1 φ f i⟩⟩
      map_add' := fun f g => by
        ext i
        change ∑' j, w i j * (f (φ i j) + g (φ i j)) = _
        simp_rw [mul_add]
        exact (summable_weight_mul h0 hs φ f i).tsum_add (summable_weight_mul h0 hs φ g i)
      map_smul' := fun c f => by
        ext i
        change ∑' j, w i j * (c * f (φ i j)) = c * _
        rw [← tsum_mul_left]
        exact tsum_congr fun j => mul_left_comm _ _ _ } 1 fun f => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg f) fun i => abs_tsum_weight_mul_le h0 hs h1 φ f i

/-- **The entries of the averaging map**: at the index `i` it sends a bounded family `f` to
`∑ⱼ wᵢⱼ f(φᵢⱼ)`, for rows of nonnegative weights with sums at most one. -/
@[simp]
theorem rowAverage_apply (w : ∀ i, α i → ℝ) (h0 : ∀ i j, 0 ≤ w i j) (hs : ∀ i, Summable (w i))
    (h1 : ∀ i, ∑' j, w i j ≤ 1) (φ : ∀ i, α i → κ) (f : lp (fun _ : κ => ℝ) ∞) (i : ι) :
    rowAverage w h0 hs h1 φ f i = ∑' j, w i j * f (φ i j) := rfl

/-- **`1 + zⱼ` is positive** at every index `j`, for a bounded family `z` of norm below one. -/
theorem one_add_pos_of_norm_lt_one {z : lp (fun _ : κ => ℝ) ∞} (hz : ‖z‖ < 1) (j : κ) :
    0 < 1 + z j := by
  have := (abs_lt.1 ((abs_apply_le_norm z j).trans_lt hz)).1
  linarith

/-- For a bounded family `z` of norm below one, the inverse of `1 + z` is entrywise. -/
theorem inverse_one_add_apply {z : lp (fun _ : κ => ℝ) ∞} (hz : ‖z‖ < 1) (j : κ) :
    (Ring.inverse (1 + z)) j = (1 + z j)⁻¹ := by
  have hu : IsUnit (1 + z) := by
    have := (Units.oneSub (-z) (by rwa [norm_neg])).isUnit
    rwa [Units.val_oneSub, sub_neg_eq_add] at this
  have h := congrArg (fun f : lp (fun _ : κ => ℝ) ∞ => f j) (Ring.mul_inverse_cancel _ hu)
  exact eq_inv_of_mul_eq_one_right h

end lp
