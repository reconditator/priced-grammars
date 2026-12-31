/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableMixingFloorWitness

/-!
# The half-and-half law of the mixing-floor witness: its height masses in closed form

On the skeleton `A → ε | ⟨B⟩`, `B → ε | ⟨A⟩`, `R_k → ⟨A⟩^k | ⟨B⟩^k`
(`CountableSkeleton.MixingFloorWitness.mixSkeleton`) the law `Q½` with every row `(1/2, 1/2)`
(`CountableSkeleton.MixingFloorWitness.halfLaw`) has, from `A` and from `B`, a derivation of height
at most `n` with probability `1 - 2^{-n}`, and from `R_k` one of height at most `n + 1` with
probability `(1 - 2^{-n})^k`. At every height this tends to `0` as `k → ∞`.

## Main results

All in `PricedGrammars.CountableSkeleton.MixingFloorWitness`.
* `iterate_halfLaw_eq` — `Q½_A(height ≤ n) = Q½_B(height ≤ n) = 1 - 2^{-n}` (as the `n`-th
  iterate of the tree system from `0`).
* `heightMass_halfLaw_climb` — `Q½_{R_k}(height ≤ n + 1) = (1 - 2^{-n})^k`.
* `tendsto_heightMass_halfLaw_climb` — at every height `h`, `Q½_{R_k}(height ≤ h) → 0` as
  `k → ∞`.

## Modeling decisions

* Heights are those of `CountableSkeleton.heightMass` (a one-node derivation has height `1`), read
  through `CountableSkeleton.heightMass_eq_iterate`.

## Scope

A witness: one law.

## Tags

witness, finishing floor, height, boundedly many references per production
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace MixingFloorWitness

/-- **From `A` and from `B` the height is at most `n` with probability `1 - 2^{-n}`** under the law
with every row `(1/2, 1/2)`. Here the skeleton is `mixSkeleton`. -/
theorem iterate_halfLaw_eq (n : ℕ) :
    (mixSkeleton.generatingMap halfLaw.rows)^[n] 0 (.inl false) = 1 - 2⁻¹ ^ n ∧
      (mixSkeleton.generatingMap halfLaw.rows)^[n] 0 (.inl true) = 1 - 2⁻¹ ^ n := by
  have key : ∀ n, (mixSkeleton.generatingMap halfLaw.rows)^[n] 0 (.inl false) + 2⁻¹ ^ n = 1 ∧
      (mixSkeleton.generatingMap halfLaw.rows)^[n] 0 (.inl true) + 2⁻¹ ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h0, h1⟩ := ih
      simp only [Function.iterate_succ_apply', generatingMap_apply, tsum_fintype,
        Fintype.sum_bool, halfLaw_apply, if_true, Bool.false_eq_true, if_false,
        Finsupp.prod_zero_index, Finsupp.prod_single_index, pow_zero, pow_one]
      constructor
      · rw [mul_one, add_comm (2⁻¹ * _), add_assoc, pow_succ', ← mul_add, h1,
          mul_one, ENNReal.inv_two_add_inv_two]
      · rw [mul_one, add_comm (2⁻¹ * _), add_assoc, pow_succ', ← mul_add, h0,
          mul_one, ENNReal.inv_two_add_inv_two]
  have hne : ∀ n, (2⁻¹ : ℝ≥0∞) ^ n ≠ ⊤ := fun n => ENNReal.pow_ne_top (by simp)
  exact ⟨ENNReal.eq_sub_of_add_eq (hne n) (key n).1, ENNReal.eq_sub_of_add_eq (hne n) (key n).2⟩

/-- **From `R_k` the height is at most `n + 1` with probability `(1 - 2^{-n})^k`** under the law
with every row `(1/2, 1/2)`. Here the skeleton is `mixSkeleton`. -/
theorem heightMass_halfLaw_climb (n k : ℕ) :
    mixSkeleton.heightMass halfLaw.rows (n + 1) (.inr k) = (1 - 2⁻¹ ^ n) ^ k := by
  obtain ⟨h0, h1⟩ := iterate_halfLaw_eq n
  rw [heightMass_eq_iterate, Function.iterate_succ_apply', generatingMap_apply, tsum_fintype,
    Fintype.sum_bool]
  simp only [halfLaw_apply, if_true, Bool.false_eq_true, if_false]
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), h0, h1,
    ← mul_add, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- **At every height the height mass at `R_k` tends to `0` as `k → ∞`** under the law with every
row `(1/2, 1/2)`. Here the skeleton is `A → ε | ⟨B⟩`, `B → ε | ⟨A⟩`, `R_k → ⟨A⟩^k | ⟨B⟩^k`. -/
theorem tendsto_heightMass_halfLaw_climb (h : ℕ) :
    Tendsto (fun k : ℕ => mixSkeleton.heightMass halfLaw.rows h (.inr k)) atTop (𝓝 0) := by
  rcases h with _ | n
  · simp only [heightMass_eq_iterate, Function.iterate_zero, id, Pi.zero_apply]
    exact tendsto_const_nhds
  · simp only [heightMass_halfLaw_climb]
    refine ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 ?_
    rcases n with _ | n
    · simp
    · exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simp)

end MixingFloorWitness

end CountableSkeleton

end PricedGrammars
