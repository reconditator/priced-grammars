/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal

/-!
# The Engel form of the Cauchy–Schwarz inequality

Over a finite set, `(Σ u_i)² ≤ (Σ m_i)·Σ u_i²/m_i` for nonnegative `m`, with the convention
`x/0 = 0` handled by requiring `u_i = 0` wherever `m_i = 0`.

## Main results

* `Finset.sq_sum_le_sum_mul_sum_div`.

## Modeling decisions

* Division by zero is Mathlib's `x/0 = 0`; the hypothesis `m_i = 0 → u_i = 0` is what makes the
  inequality true in that convention.

## Scope

* A single real inequality; the equality case is not stated.

## References

* The Engel (Sedrakyan, Titu) form of the Cauchy–Schwarz inequality.

## Tags

Cauchy–Schwarz, Engel form, Titu's lemma
-/

@[expose] public section

namespace Finset

open scoped BigOperators Matrix in
/-- Engel-form (Titu's) Cauchy–Schwarz over a finite sum, stated with the `x/0 = 0` convention: any
term with vanishing denominator must carry a vanishing numerator. Here the denominators are
nonnegative. -/
lemma sq_sum_le_sum_mul_sum_div {ι : Type*} (s : Finset ι) (m u : ι → ℝ)
    (hm : ∀ i ∈ s, (0 : ℝ) ≤ m i) (hu : ∀ i ∈ s, m i = (0 : ℝ) → u i = (0 : ℝ)) : (∑ i ∈ s, u i) ^
    (2 : ℕ) ≤ (∑ i ∈ s, m i) * ∑ i ∈ s, u i ^ (2 : ℕ) / m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hmi : 0 ≤ m i := hm i (Finset.mem_insert_self i s)
    have hm' : ∀ j ∈ s, 0 ≤ m j := fun j hj =>
      hm j (Finset.mem_insert_of_mem hj)
    have hu' : ∀ j ∈ s, m j = 0 → u j = 0 := fun j hj =>
      hu j (Finset.mem_insert_of_mem hj)
    have IH := ih hm' hu'
    have hM : 0 ≤ ∑ j ∈ s, m j := Finset.sum_nonneg hm'
    have hQ : 0 ≤ ∑ j ∈ s, u j ^ 2 / m j :=
      Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _) (hm' j hj)
    rw [Finset.sum_insert his, Finset.sum_insert his, Finset.sum_insert his]
    set A := ∑ j ∈ s, u j with hA
    set M := ∑ j ∈ s, m j with hMdef
    set Q := ∑ j ∈ s, u j ^ 2 / m j with hQdef
    rcases eq_or_lt_of_le hmi with hmi0 | hmipos
    · -- vanishing head denominator forces vanishing head numerator
      have hui : u i = 0 := hu i (Finset.mem_insert_self i s) hmi0.symm
      rw [hui, ← hmi0]
      simpa using IH
    · -- positive head denominator
      have hkey : 2 * u i * A * m i ≤ m i ^ 2 * Q + M * u i ^ 2 := by
        rcases eq_or_lt_of_le hM with hM0 | hMpos
        · have h2 : A ^ 2 = 0 := by
            have h1 : A ^ 2 ≤ 0 := by
              calc A ^ 2 ≤ M * Q := IH
                _ = 0 := by rw [← hM0, zero_mul]
            exact le_antisymm h1 (sq_nonneg A)
          have hA0 : A = 0 := sq_eq_zero_iff.mp h2
          rw [hA0]
          have hQ' : 0 ≤ m i ^ 2 * Q := mul_nonneg (sq_nonneg _) hQ
          have hMu : 0 ≤ M * u i ^ 2 := mul_nonneg hM (sq_nonneg _)
          nlinarith [hQ', hMu]
        · nlinarith [sq_nonneg (m i * A - M * u i),
            mul_le_mul_of_nonneg_left IH (sq_nonneg (m i)), hMpos,
            hmipos, hQ]
      have hcancel : m i * (u i ^ 2 / m i) = u i ^ 2 :=
        mul_div_cancel₀ _ hmipos.ne'
      have h3 : 2 * (u i * A) ≤ m i * Q + M * (u i ^ 2 / m i) := by
        nlinarith [hkey, hcancel, hmipos]
      have hsplit : (m i + M) * (u i ^ 2 / m i + Q)
          = u i ^ 2 + (m i * Q + M * (u i ^ 2 / m i)) + M * Q := by
        calc (m i + M) * (u i ^ 2 / m i + Q)
            = m i * (u i ^ 2 / m i) + (m i * Q + M * (u i ^ 2 / m i))
              + M * Q := by ring
          _ = u i ^ 2 + (m i * Q + M * (u i ^ 2 / m i)) + M * Q := by
              rw [hcancel]
      calc (u i + A) ^ 2 = u i ^ 2 + 2 * (u i * A) + A ^ 2 := by ring
        _ ≤ u i ^ 2 + (m i * Q + M * (u i ^ 2 / m i)) + M * Q :=
            add_le_add (add_le_add le_rfl h3) IH
        _ = (m i + M) * (u i ^ 2 / m i + Q) := hsplit.symm

end Finset
