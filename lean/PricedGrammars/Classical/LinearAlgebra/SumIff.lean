/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Vectors orthogonal to the constants and to a zero-sum vector

On a finite type `E`, for a vector `f` with `Σ f = 0`, the only `x` with `Σ x = 0` and
`Σ f·x = 0` is `0` exactly when `E` has at most two elements and `f ≠ 0` when it has exactly
two.

## Main results

* `Finset.forall_eq_zero_of_sum_iff`.

## Modeling decisions

* Vectors are real functions on a `Fintype`; sums are over the whole type.

## Scope

* A single dimension count.

## Tags

linear algebra, zero-sum vector, orthogonality
-/

@[expose] public section

namespace Finset

open Matrix in
open scoped BigOperators in
/-- **Orthogonal to the constants and to a zero-sum vector.** On a finite type `E`, for a vector
`f` with `Σ f = 0`, the only `x` with `Σ x = 0` and `Σ f·x = 0` is `0` iff `E` has at most two
elements and `f ≠ 0` when it has exactly two. -/
theorem forall_eq_zero_of_sum_iff {E : Type*} [Fintype E] (f : E → ℝ) (hf : ∑ p, f p = (0 : ℝ)) : (∀
    (x : E → ℝ), ∑ p, x p = (0 : ℝ) → ∑ p, f p * x p = (0 : ℝ) → x = (0 : E → ℝ)) ↔ Fintype.card E ≤
    (2 : ℕ) ∧ (Fintype.card E = (2 : ℕ) → f ≠ (0 : E → ℝ)) := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      let Φ : (E → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun x => ![∑ p, x p, ∑ p, f p * x p]
          map_add' := fun x y => by
            ext i
            fin_cases i <;> simp [Finset.sum_add_distrib, mul_add]
          map_smul' := fun c x => by
            ext i
            fin_cases i <;> simp [Finset.mul_sum, mul_left_comm] }
      have hker : LinearMap.ker Φ ≠ ⊥ :=
        LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt)
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hker
      have hΦ : ![∑ p, x p, ∑ p, f p * x p] = 0 := hx
      exact hx0 (h x (congrFun hΦ 0) (congrFun hΦ 1))
    · intro h2 hf0
      rw [← Finset.card_univ] at h2
      obtain ⟨p, q, hpq, -⟩ := Finset.card_eq_two.mp h2
      have hx := h (Pi.single p 1 - Pi.single q 1)
        (by simp [Finset.sum_sub_distrib]) (by simp [hf0])
      have := congrFun hx p
      simp [hpq] at this
  · rintro ⟨h2, hne⟩ x hx hfx
    rcases Nat.lt_or_ge (Fintype.card E) 2 with hlt | hge
    · interval_cases hc : Fintype.card E
      · have := Fintype.card_eq_zero_iff.mp hc
        funext p
        exact isEmptyElim p
      · obtain ⟨p₀, hp₀⟩ := Fintype.card_eq_one_iff.mp hc
        have huniv : (Finset.univ : Finset E) = {p₀} := by
          ext q
          simp [hp₀ q]
        rw [huniv, Finset.sum_singleton] at hx
        funext q
        rw [hp₀ q, hx]
        rfl
    · have hc : Fintype.card E = 2 := le_antisymm h2 hge
      have hc' := hc
      rw [← Finset.card_univ] at hc'
      obtain ⟨p, q, hpq, huniv⟩ := Finset.card_eq_two.mp hc'
      have hmem : ∀ r : E, r = p ∨ r = q := fun r => by
        have := Finset.mem_univ r
        rw [huniv] at this
        simpa using this
      rw [huniv, Finset.sum_pair hpq] at hx hfx hf
      have hfp : f p ≠ 0 := by
        intro hfp
        apply hne hc
        funext r
        rcases hmem r with rfl | rfl
        · exact hfp
        · simp only [Pi.zero_apply]
          linarith
      have hxp : x p = 0 := by
        have hq : x q = -x p := by linarith
        have hfq : f q = -f p := by linarith
        rw [hq, hfq] at hfx
        have : 2 * (f p * x p) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · norm_num at h
        · exact (mul_eq_zero.mp h).resolve_left hfp
      funext r
      rcases hmem r with rfl | rfl
      · exact hxp
      · simp only [Pi.zero_apply]
        linarith

end Finset
