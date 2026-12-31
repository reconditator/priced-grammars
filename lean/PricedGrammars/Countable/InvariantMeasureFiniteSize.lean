/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Visitation
import PricedGrammars.Classical.NonnegKernel.LeftEigenvectorPotential

/-!
# Finite expected size leaves no invariant measure on finitely many rules

A measure on the rules that the mean matrix keeps, and against which the expected size has a finite
sum, is zero. On finitely many rules every finite measure is of that kind once the expected size is
finite, so the cone of invariant measures is zero.

## Main results

* `CountableSkeleton.eq_zero_of_mem_invariantMeasureCone` — an invariant measure with a finite sum
  against the expected size is zero.
* `CountableSkeleton.invariantMeasureCone_eq_zero_of_finite` — on finitely many rules at finite
  expected size the cone is zero.

## Modeling decisions

* The cone is `CountableSkeleton.invariantMeasureCone`: the finite vectors `ϰ` with `Mᵀ ϰ = ϰ`, `M`
  the mean matrix. The rows are any nonnegative function on the productions.

## Scope

* On infinitely many rules the cone can be nonzero at finite expected size
(`CountableSkeleton.WalkInvariantMeasureWitness.twoPow_mem_invariantMeasureCone`, at expected size
`5` from every rule): the sum against the expected size is then infinite.

## Tags

invariant measure, mean matrix, expected size, finitely many rules
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **An invariant measure with a finite sum against the expected size is zero**: the expected size
is one plus its mean over the references, so the sum exceeds itself by the total mass of the
measure. -/
theorem eq_zero_of_mem_invariantMeasureCone {Q : ∀ R, G.Production R → ℝ≥0∞} {ϰ : V → ℝ≥0∞}
    (h : ϰ ∈ G.invariantMeasureCone Q) (hfin : ∑' R, ϰ R * G.expectedSize Q R ≠ ⊤) : ϰ = 0 := by
  have hK : (G.meanMatrix Q).transpose • ϰ = (1 : ℝ≥0∞) • ϰ := by rw [one_smul]; exact h.1
  have hy : G.expectedSize Q = 1 + G.meanMatrix Q • G.expectedSize Q :=
    NonnegKernel.potential_eq _ _
  have hs : ∑' R, ϰ R * G.expectedSize Q R =
      ∑' R, ϰ R + ∑' R, ϰ R * G.expectedSize Q R := by
    conv_lhs => rw [hy]
    simp only [Pi.add_apply, Pi.one_apply, mul_add, mul_one]
    rw [ENNReal.tsum_add, NonnegKernel.tsum_mul_smul_eq_of_transpose_smul_eq hK, one_mul]
  have h0 : ∑' R, ϰ R = 0 := by
    have := (ENNReal.add_left_inj hfin).mp ((zero_add _).trans hs)
    exact this.symm
  funext R
  exact ENNReal.tsum_eq_zero.mp h0 R

/-- **On finitely many rules, finite expected size leaves only the zero invariant measure.** -/
theorem invariantMeasureCone_eq_zero_of_finite [Finite V] {Q : ∀ R, G.Production R → ℝ≥0∞}
    (hQ : G.HasFiniteExpectedSize Q) : G.invariantMeasureCone Q = {0} := by
  have := Fintype.ofFinite V
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨funext fun R => by simp [NonnegKernel.smul_apply], fun _ => ENNReal.zero_ne_top⟩,
      fun ϰ h => eq_zero_of_mem_invariantMeasureCone h ?_⟩
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun R _ => ENNReal.mul_ne_top (h.2 R) (hQ R)

end CountableSkeleton

end PricedGrammars
