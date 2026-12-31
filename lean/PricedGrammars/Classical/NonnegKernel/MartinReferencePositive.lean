/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MartinKernel

/-!
# A positive Martin reference above a given one, on any index

A nonnegative kernel with a Martin reference `π` has a Martin reference above `π` that is positive
at every state, on an index of any size: the mass of `π` moved `n` steps along the kernel, weighted
by `2^{-n}` and summed.

## Main definitions

* `NonnegKernel.spreadReference` — `∑ n, 2^{-n} · (π K^n)`.

## Main results

* `NonnegKernel.refGreen_spreadReference_le` — its Green measure is at most twice that of `π`.
* `NonnegKernel.exists_isMartinReference_pos_of_isMartinReference` — a Martin reference positive at
  every state above a given one, whose Green measure is at most twice the given one's.

## Modeling decisions

* The index is not assumed countable; the sums over it are those of `[0, ∞]`.

## Scope

* The Green measure of the new reference is bounded; its total mass may be infinite.

## Tags

nonnegative kernel, Martin reference, Green kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*} {K : NonnegKernel ι} {π : ι → ℝ≥0∞}

/-- The **spread reference** of `π`: the mass `π` moved `n` steps along `K`, with weight `2^{-n}`,
summed over `n`. -/
def spreadReference (K : NonnegKernel ι) (π : ι → ℝ≥0∞) (i : ι) : ℝ≥0∞ :=
  ∑' n : ℕ, 2⁻¹ ^ n * ∑' o, π o * (K ^ n) o i

/-- The spread reference lies above `π`. -/
theorem le_spreadReference (K : NonnegKernel ι) (π : ι → ℝ≥0∞) : π ≤ spreadReference K π :=
  fun i => by
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
    rw [pow_zero, pow_zero, one_mul, tsum_mul_one]

/-- The powers of a kernel times its Green kernel lie below the Green kernel. -/
theorem pow_mul_green_le (K : NonnegKernel ι) (n : ℕ) (i j : ι) :
    (K ^ n * green K) i j ≤ green K i j := by
  induction n generalizing i with
  | zero => rw [pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ', mul_assoc, mul_apply]
    calc ∑' l, K i l * (K ^ n * green K) l j ≤ ∑' l, K i l * green K l j :=
          ENNReal.tsum_le_tsum fun l => mul_le_mul' le_rfl (ih l)
      _ = (K * green K) i j := (mul_apply K (green K) i j).symm
      _ ≤ (1 + K * green K : NonnegKernel ι) i j := le_add_self
      _ = green K i j := by rw [← green_eq_one_add_mul_green]

/-- **The Green measure of the spread reference is at most twice that of `π`.** -/
theorem refGreen_spreadReference_le (K : NonnegKernel ι) (π : ι → ℝ≥0∞) (y : ι) :
    refGreen K (spreadReference K π) y ≤ 2 * refGreen K π y := by
  have h : ∀ n : ℕ, ∑' i, (∑' o, π o * (K ^ n) o i) * green K i y ≤ refGreen K π y := fun n => by
    simp only [← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun o => ?_
    simp only [mul_assoc]
    rw [ENNReal.tsum_mul_left, ← mul_apply]
    exact mul_le_mul' le_rfl (pow_mul_green_le K n o y)
  calc refGreen K (spreadReference K π) y
      = ∑' n : ℕ, 2⁻¹ ^ n * ∑' i, (∑' o, π o * (K ^ n) o i) * green K i y := by
        simp only [refGreen_apply, spreadReference, ← ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun n => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i => by rw [ENNReal.tsum_mul_right, mul_assoc]
    _ ≤ ∑' n : ℕ, 2⁻¹ ^ n * refGreen K π y :=
        ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl (h n)
    _ = 2 * refGreen K π y := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- **A Martin reference positive at every state exists above a given one, on any index**: if `π` is
a Martin reference of `K`, there is a Martin reference `π' ≥ π` of `K` with `π'` positive at every
state and `π' G ≤ 2 · π G`, `G` the Green kernel. -/
theorem exists_isMartinReference_pos_of_isMartinReference (hπ : IsMartinReference K π) :
    ∃ π' : ι → ℝ≥0∞, π ≤ π' ∧ (∀ i, π' i ≠ 0) ∧ IsMartinReference K π' ∧
      ∀ y, refGreen K π' y ≤ 2 * refGreen K π y := by
  refine ⟨spreadReference K π, le_spreadReference K π, fun i h0 => ?_, fun y => ⟨?_, ?_⟩,
    refGreen_spreadReference_le K π⟩
  · refine (hπ i).1 ?_
    rw [refGreen_apply, ENNReal.tsum_eq_zero]
    intro o
    rw [green_apply, ← ENNReal.tsum_mul_left, ENNReal.tsum_eq_zero]
    intro n
    have h1 := (ENNReal.tsum_eq_zero.mp h0) n
    have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (by simp))
    exact (ENNReal.tsum_eq_zero.mp h2) o
  · refine ne_of_gt ((pos_iff_ne_zero.2 (hπ y).1).trans_le ?_)
    exact ENNReal.tsum_le_tsum fun o => mul_le_mul' (le_spreadReference K π o) le_rfl
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hπ y).2)
      (refGreen_spreadReference_le K π y)

end NonnegKernel

end

end
