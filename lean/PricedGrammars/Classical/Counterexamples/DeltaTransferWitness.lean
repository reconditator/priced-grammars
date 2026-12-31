/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.DeltaTransfer
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Witnesses for the `O`-transfer

Concrete controls for `PricedGrammars.Classical.SingularityAnalysis.DeltaTransfer`: a
positive control on which the transfer's conclusion is true and not vacuous, and non-vacuity
checks for the Δ-domain.

## Main results

* `Counterexample.seriesCoeff_invOneSub` — the simple pole has all coefficients `1`.
* `Counterexample.norm_seriesCoeff_invOneSub_le` — the slit-disc transfer instantiated at the simple
  pole
  (`C = 1`, `α = 1`, `n ≥ 2`, `1 < R < R₂`): the bound is `slitTransferConst 1 1 R · n ^ 0`, and it
  is true because that constant is at least `1`, which `Counterexample.one_le_slitTransferConst`
  checks.
* `Counterexample.circleMap_two_one_mem_deltaDomain`, `Counterexample.two_notMem_deltaDomain`,
  `Counterexample.three_halves_notMem_deltaDomain` — a Δ-domain is nonempty (`2 e ^ i` lies in
  `deltaDomain 3 (1/4)`), and it misses the slit points `2` (for every `φ ≥ 0`) and `3/2` (at
  `φ = 1/4`).

## Modeling decisions

* The controls are explicit functions and points: the simple pole `(1 − z)⁻¹`, which meets the
  growth hypothesis with equality at `C = 1`, `α = 1`, and specific points tested against
  `Complex.deltaDomain` at fixed radii and half-angles.

## Scope

* Each witness is one instance: the positive control shows non-vacuity at `α = 1`, and the
  membership checks are at the stated parameters only.
* That the exponent cannot be lowered to `0`, and sharpness of the transfer constants, are not
  stated here.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Chapter VI.

## Tags

witness, counterexample, sharpness, singularity analysis
-/

@[expose] public section

open Filter Topology Set Metric

noncomputable section

namespace Counterexample
open Complex

/-! ## The simple pole: a positive control -/

/-- The coefficients of the simple pole `(1 − z)⁻¹` are all `1`. -/
theorem seriesCoeff_invOneSub (n : ℕ) : seriesCoeff (fun z : ℂ => (1 - z)⁻¹) 0 n = 1 := by
  have h := hasFPowerSeriesOnBall_inv_one_sub ℂ ℂ
  rw [seriesCoeff_eq h.hasFPowerSeriesAt n]
  simp only [FormalMultilinearSeries.coeff, formalMultilinearSeries_geometric,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  have hfun : (1 : Fin n → ℂ) = fun _ => (1 : ℂ) := rfl
  rw [hfun, List.ofFn_const, List.prod_replicate, one_pow]

/-- `1` lies on the slit, so the slit disc misses it. -/
theorem one_mem_slitRay : (1 : ℂ) ∈ slitRay := ⟨by simp, by simp⟩

/-- The simple pole is holomorphic on every slit disc. -/
theorem differentiableOn_invOneSub (R₂ : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ => (1 - z)⁻¹) (ball 0 R₂ \ slitRay) := by
  intro z hz
  have hne : (1 : ℂ) - z ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact hz.2 (h ▸ one_mem_slitRay)
  exact (((differentiable_const (1 : ℂ)).sub differentiable_id).differentiableAt.inv
    hne).differentiableWithinAt

/-- The simple pole obeys the growth hypothesis with `C = 1` and `α = 1` at every complex number. At
the pole itself, `z = 1`, both sides are `0`, by the convention `0⁻¹ = 0`. -/
theorem norm_invOneSub_le (z : ℂ) : ‖(1 - z)⁻¹‖ ≤ 1 * ‖1 - z‖ ^ (-(1 : ℝ)) := by
  rw [Real.rpow_neg_one, one_mul, norm_inv]

/-- The transfer constant at the simple pole's data is at least `1`, so the transfer's conclusion
`‖[z ^ n] f‖ ≤ K n ^ 0` is *true* for the simple pole rather than vacuous or contradictory: its
coefficients are all of norm `1`. Here `1 < R`. -/
theorem one_le_slitTransferConst {R : ℝ} (hR : 1 < R) : 1 ≤ slitTransferConst 1 1 R := by
  have h1 : (0 : ℝ) ≤ (R - 1) ^ (-(1 : ℝ) - 1) := Real.rpow_nonneg (by linarith) _
  have h2 : (0 : ℝ) ≤ Real.pi ^ (1 : ℝ) := Real.rpow_nonneg Real.pi_pos.le _
  rw [slitTransferConst]
  nlinarith

/-- **The transfer, instantiated at the simple pole.** Every hypothesis is discharged; since the
coefficients and the scale `n ^ 0` are all `1`, the conclusion amounts to
`1 ≤ slitTransferConst 1 1 R`, which is true. Here `1 < R < R₂` and `n ≥ 2`. -/
theorem norm_seriesCoeff_invOneSub_le {R₂ R : ℝ} (hR : 1 < R) (hRR₂ : R < R₂) {n : ℕ}
    (hn : 2 ≤ n) :
    ‖seriesCoeff (fun z : ℂ => (1 - z)⁻¹) 0 n‖
      ≤ slitTransferConst 1 1 R * (n : ℝ) ^ ((1 : ℝ) - 1) :=
  norm_seriesCoeff_le_of_slitDisc hR hRR₂ zero_le_one hn
    (differentiableOn_invOneSub R₂) fun z _ => norm_invOneSub_le z

/-! ## Non-vacuity of the Δ-domain -/

/-- A Δ-domain is inhabited outside the unit disc: the point `2 e ^ i` (radius `2`, angle `1`)
lies in `deltaDomain 3 (1/4)`. -/
theorem circleMap_two_one_mem_deltaDomain :
    circleMap 0 2 1 ∈ deltaDomain 3 (1 / 4) := by
  have hπ := Real.pi_gt_three
  exact circleMap_mem_deltaDomain (by norm_num) (by norm_num) one_pos (by linarith)
    (by norm_num) le_rfl (by linarith)

/-- The point `2` of the slit is in no Δ-domain of half-angle `φ ≥ 0`: the notch really is removed,
and not only on the range `(0, π/2)` of `Complex.deltaDomain_subset_slitDisc`. -/
theorem two_notMem_deltaDomain {R₂ φ : ℝ} (hφ : 0 ≤ φ) : (2 : ℂ) ∉ deltaDomain R₂ φ := by
  rintro ⟨-, -, harg⟩
  have h : ((2 : ℂ) - 1).arg = 0 := by
    refine arg_eq_zero_iff.2 ⟨?_, ?_⟩ <;> norm_num
  rw [h, abs_zero] at harg
  linarith

/-- The point `3/2`, which lies on the slit `[1, ∞)`, is in no Δ-domain of half-angle `1/4`
(whatever the radius): its Δ-domain condition fails because `arg (3/2 - 1) = 0`. -/
theorem three_halves_notMem_deltaDomain {R₂ : ℝ} : ((3 : ℂ) / 2) ∉ deltaDomain R₂ (1 / 4) := by
  rintro ⟨-, -, harg⟩
  have h : ((3 : ℂ) / 2 - 1).arg = 0 := by
    refine arg_eq_zero_iff.2 ⟨?_, ?_⟩ <;> norm_num
  rw [h, abs_zero] at harg
  linarith

end Counterexample
