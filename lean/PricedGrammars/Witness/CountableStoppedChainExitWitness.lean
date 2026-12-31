/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MartinExitLaw
public import PricedGrammars.Witness.CountableLocalSurvivalByClassWitness
import PricedGrammars.Countable.WalkSkeleton

/-!
# Witness: a chain that stops has no exit in the boundary

The skeleton is `S → ⟨S⟩ | a` (`stayStop`) at the law `(1/2, 1/2)`. Its mean matrix `(1/2)` is the
kernel of a chain on one state that stops with probability `1/2` at each step. The chain survives
forever with probability zero, so its exit lies outside the boundary with probability one: the
convergence to the boundary is a statement about the paths that survive.

## Main definitions

* `CountableSkeleton.StoppedChainExitWitness.evenLaw`: the law `(1/2, 1/2)`.

## Main results

* `CountableSkeleton.StoppedChainExitWitness.martinExitLaw_boundary_eq_zero`: the survival and the
  boundary have probability zero.

## Modeling decisions

* **The reference vector** is `1`, whose Green sum on the one state is `2`.

## Scope

One skeleton and one law. That a surviving path converges to the boundary is
`NonnegKernel.ae_tendsto_martinBoundary`.

## Tags

killed chain, survival, exit law, boundary, harmonic part, witness
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal NNReal NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace StoppedChainExitWitness

open LocalSurvivalByClassWitness

/-- **The law `(1/2, 1/2)`** on `S → ⟨S⟩ | a`. -/
def evenLaw : stayStop.ProperLaw where
  productionLaw _ := ⟨fun _ => 2⁻¹, ENNReal.summable.hasSum_iff.mpr (by
    rw [tsum_bool, ENNReal.inv_two_add_inv_two])⟩

/-- **The kernel** of the chain: the mean matrix of the law `(1/2, 1/2)` on `S → ⟨S⟩ | a`. -/
abbrev kernel : NonnegKernel Unit := stayStop.meanMatrix evenLaw.rows

/-- The mean number of references is `1/2` at the rule of `S → ⟨S⟩ | a` at the law `(1/2, 1/2)`. -/
theorem tsum_mul_refCount (R : Unit) :
    ∑' p : stayStop.Production R, evenLaw.rows R p * (stayStop.refCount p : ℝ≥0∞) = 2⁻¹ := by
  rw [tsum_fintype, Fintype.sum_bool]
  change 2⁻¹ * _ + 2⁻¹ * _ = _
  simp [refCount]

/-- The `n`-th power of the kernel of `S → ⟨S⟩ | a` at the law `(1/2, 1/2)`, applied to `1`, is
`2^{−n}`. -/
theorem kernel_pow_smul_one (n : ℕ) (R : Unit) : (kernel ^ n • (1 : Unit → ℝ≥0∞)) R = 2⁻¹ ^ n := by
  have h := congrFun (meanMatrix_pow_smul_const tsum_mul_refCount n 1) R
  rw [mul_one] at h
  exact h

/-- The kernel of `S → ⟨S⟩ | a` at the law `(1/2, 1/2)` is substochastic. -/
theorem isSubstochastic_kernel : kernel.IsSubstochastic := by
  rw [NonnegKernel.isSubstochastic_iff_smul_one_le]
  intro R
  have h := kernel_pow_smul_one 1 R
  rw [pow_one, pow_one] at h
  rw [h]
  simp

/-- The harmonic part of `1` under the kernel of `S → ⟨S⟩ | a` at the law `(1/2, 1/2)` is zero. -/
theorem harmonicPart_one : kernel.harmonicPart 1 () = 0 := by
  rw [NonnegKernel.harmonicPart_apply]
  simp_rw [kernel_pow_smul_one]
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (2⁻¹ : ℝ≥0∞)) (by norm_num)) fun n => iInf_le _ n) zero_le

/-- The vector `1` is a reference for the kernel of `S → ⟨S⟩ | a` at the law `(1/2, 1/2)`: its Green
sum is `2`. -/
theorem isMartinReference_one : kernel.IsMartinReference 1 := by
  intro y
  have h : kernel.refGreen 1 y = 2 := by
    have h1 : ∀ n, (kernel ^ n) () y = 2⁻¹ ^ n := fun n => by
      rw [← kernel_pow_smul_one n (), NonnegKernel.smul_apply]
      simp
    simp [NonnegKernel.refGreen, NonnegKernel.green, h1, ENNReal.one_sub_inv_two]
  rw [h]
  exact ⟨two_ne_zero, ENNReal.ofNat_ne_top⟩

/-- **The boundary is reached only by the paths that survive.** For `S → ⟨S⟩ | a` at the law
`(1/2, 1/2)`, the chain of the mean matrix from `S` survives with probability zero, its exit law
gives the boundary mass zero, and almost every path has its limit outside the boundary. -/
theorem martinExitLaw_boundary_eq_zero :
    kernel.pathLaw isSubstochastic_kernel (Measure.dirac (some ())) {ω | ∀ n, ω n ≠ none} = 0 ∧
      kernel.martinExitLaw 1 isSubstochastic_kernel (Measure.dirac (some ()))
        (kernel.martinBoundary 1) = 0 ∧
      ∀ᵐ ω ∂kernel.pathLaw isSubstochastic_kernel (Measure.dirac (some ())),
        (∃ n, ω n = none) ∧ kernel.martinLimit 1 ω ∉ kernel.martinBoundary 1 := by
  have h1 := (NonnegKernel.pathLaw_dirac_some_survives isSubstochastic_kernel ()).trans
    harmonicPart_one
  have h2 := (NonnegKernel.martinExitLaw_dirac_martinBoundary isSubstochastic_kernel
    isMartinReference_one ()).trans harmonicPart_one
  refine ⟨h1, h2, ?_⟩
  have h3 : ∀ᵐ ω ∂kernel.pathLaw isSubstochastic_kernel (Measure.dirac (some ())),
      ¬ ∀ n, ω n ≠ none := by
    rw [ae_iff]
    simpa using h1
  have h4 : ∀ᵐ ω ∂kernel.pathLaw isSubstochastic_kernel (Measure.dirac (some ())),
      kernel.martinLimit 1 ω ∉ kernel.martinBoundary 1 := by
    rw [NonnegKernel.martinExitLaw, Measure.map_apply (NonnegKernel.measurable_martinLimit _)
      NonnegKernel.MartinCompactification.measurableSet_martinBoundary] at h2
    exact measure_eq_zero_iff_ae_notMem.1 h2
  filter_upwards [h3, h4] with ω h5 h6
  push Not at h5
  exact ⟨h5, h6⟩

end StoppedChainExitWitness

end CountableSkeleton

end PricedGrammars
