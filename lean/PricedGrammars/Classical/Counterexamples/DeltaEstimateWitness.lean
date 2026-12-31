/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.DeltaEstimate
import Mathlib.Analysis.Real.Pi.Bounds
import PricedGrammars.Classical.Counterexamples.DeltaTransferWitness

/-!
# Witnesses for the Δ-domain estimates

Concrete controls for `PricedGrammars.Classical.SingularityAnalysis.DeltaEstimate`: the
junk conventions that decide where the `α = 1` refutation belongs, and a positive control on which
the Δ-domain transfer applies with a true, non-vacuous conclusion.

The refutation at `α = 1` is placed at the **integrability**, not at the inequality: under
mathlib's junk conventions both sides of the incomplete Γ-estimate collapse to `0` at `α = 1`
(`Real.Gamma 0 = 0` and `(0 : ℝ) ^ (-1 : ℝ) = 0`, and the Bochner integral of a non-integrable
function is `0`), so the *inequality* would be true and empty there.  What is genuinely false at
`α = 1` is that the integrand is integrable at the singular endpoint; that refutation is the
`example` after `Real.integral_rpow_neg_mul_exp_le` in
`PricedGrammars.Classical.SingularityAnalysis.DeltaEstimate`, next to the `example`
showing that the damping lemma's `0 < cos φ'` cannot be dropped.

## Main results

* `Counterexample.Gamma_one_sub_one_eq_zero`, `Counterexample.zero_rpow_neg_one` — the junk
  conventions,
  evaluated.
* `Counterexample.seriesCoeff_invTwoSub` — the coefficients of `(2 − z)⁻¹` are `2^(−n−1)`.
* `Counterexample.deltaTransfer_invTwoSub` — the positive control: `(2 − z)⁻¹` on
  `deltaDomain (7/4) (1/4)` meets every hypothesis of
  `Complex.norm_seriesCoeff_le_of_deltaDomain_of_lt_one` at `C = 4`, `α = 0`, `φ' = 1/2`,
  `R = 3/2`, and the conclusion holds for every `n ≥ 3`.

## Modeling decisions

* The control is a single explicit function with a pole at `2`, outside the Δ-domain of radius
  `7/4`; it is bounded there, so it exercises the transfer at exponent `α = 0` only.
* Its coefficients are computed exactly (`Counterexample.seriesCoeff_invTwoSub`), so the transfer's
  bound can be compared with known values; the bound itself is obtained from the transfer theorem,
  not from that computation.

## Scope

* This module is a witness for the Δ-domain transfer: it evaluates the junk conventions that place
  the failure at `α = 1` at the integrability of the incomplete Γ-integrand, and gives one
  function, `(2 − z)⁻¹`, on which the transfer's hypotheses hold and its conclusion is not
  vacuous; nothing here is a theorem about every function analytic on a Δ-domain.
* The positive control is at `α = 0` and one choice of parameters; it shows non-vacuity, not
  sharpness of the constant.
* The junk-value lemmas evaluate two conventions; they are not themselves refutations.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Chapter VI.

## Tags

witness, counterexample, sharpness, incomplete Gamma integral
-/

@[expose] public section

open Filter Topology Set Metric MeasureTheory

noncomputable section

/-! ## The junk conventions at `α = 1` -/

namespace Counterexample
open Real

/-- `Γ(1 - α)` vanishes at `α = 1`, so the right-hand side of the incomplete Γ-estimate
collapses to `0` there. -/
theorem Gamma_one_sub_one_eq_zero : Real.Gamma (1 - 1) = 0 := by
  norm_num [Real.Gamma_zero]

/-- The integrand's value at the singular endpoint is the junk value `0`. -/
theorem zero_rpow_neg_one : (0 : ℝ) ^ (-(1 : ℝ)) = 0 :=
  Real.zero_rpow (by norm_num)

end Counterexample

/-! ## A positive control for the Δ-domain transfer -/

namespace Counterexample
open Complex

/-- The coefficients of `(2 - z)⁻¹` are `2^(-n-1)`, read off the geometric series. -/
theorem seriesCoeff_invTwoSub (n : ℕ) :
    seriesCoeff (fun z : ℂ => (2 - z)⁻¹) 0 n = (1 / 2 : ℂ) ^ (n + 1) := by
  have hA : AnalyticAt ℂ (fun z : ℂ => (1 - z)⁻¹) 0 :=
    ⟨_, (hasFPowerSeriesOnBall_inv_one_sub ℂ ℂ).hasFPowerSeriesAt⟩
  have hA' : AnalyticAt ℂ (fun z : ℂ => (1 - (1 / 2 : ℂ) * z)⁻¹) 0 := hA.comp_mul _
  have hfun : (fun z : ℂ => (2 - z)⁻¹)
      = fun z : ℂ => (1 / 2 : ℂ) * (1 - (1 / 2 : ℂ) * z)⁻¹ := by
    funext z
    rw [show (1 : ℂ) - (1 / 2 : ℂ) * z = (2 - z) / 2 by ring, inv_div]
    ring
  have hcomp : seriesCoeff (fun z : ℂ => (1 - (1 / 2 : ℂ) * z)⁻¹) 0 n = (1 / 2 : ℂ) ^ n := by
    have h := seriesCoeff_comp_mul (f := fun z : ℂ => (1 - z)⁻¹) hA (1 / 2 : ℂ) n
    rw [seriesCoeff_invOneSub] at h
    simpa using h
  rw [hfun, seriesCoeff_const_mul hA' (1 / 2 : ℂ) n, hcomp, pow_succ]
  ring

/-- `(2 - z)⁻¹` is holomorphic on every Δ-domain of outer radius `R₂ ≤ 2`. -/
theorem differentiableOn_invTwoSub {R₂ φ : ℝ} (hR₂ : R₂ ≤ 2) :
    DifferentiableOn ℂ (fun z : ℂ => (2 - z)⁻¹) (deltaDomain R₂ φ) := by
  intro z hz
  have hzn : ‖z‖ < R₂ := hz.1
  have hne : (2 : ℂ) - z ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    rw [← h] at hzn
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this] at hzn
    linarith
  exact (((differentiable_const (2 : ℂ)).sub differentiable_id).differentiableAt.inv
    hne).differentiableWithinAt

/-- On a Δ-domain of outer radius `R₂ < 2` the function `(2 - z)⁻¹` is bounded, i.e. it obeys
the growth hypothesis at exponent `α = 0`. -/
theorem norm_invTwoSub_le {R₂ φ : ℝ} (hR₂ : R₂ < 2) :
    ∀ z ∈ deltaDomain R₂ φ,
      ‖(2 - z)⁻¹‖ ≤ (2 - R₂)⁻¹ * ‖1 - z‖ ^ (-(0 : ℝ)) := by
  intro z hz
  have hzn : ‖z‖ < R₂ := hz.1
  have h2 : (2 : ℝ) - R₂ ≤ ‖(2 : ℂ) - z‖ := by
    have h := norm_sub_norm_le (2 : ℂ) z
    have hc : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hc] at h
    linarith
  have hpos : (0 : ℝ) < 2 - R₂ := by linarith
  rw [neg_zero, Real.rpow_zero, mul_one, norm_inv]
  exact inv_anti₀ hpos h2

/-- **The positive control.** Every hypothesis of the Δ-domain transfer is discharged for
`f z = (2 - z)⁻¹` on `deltaDomain (7/4) (1/4)` at `C = 4`, `α = 0`, edge angle `φ' = 1/2` and outer
radius `R = 3/2`; the conclusion is `‖[z^n] f‖ ≤ K n^(-1)` for `n ≥ 3`, and the coefficients really
are `2^(-n-1)`, so the bound is true and the theorem is not vacuous. -/
theorem deltaTransfer_invTwoSub {n : ℕ} (hn : 3 ≤ n) :
    ‖seriesCoeff (fun z : ℂ => (2 - z)⁻¹) 0 n‖
      ≤ deltaTransferConstGamma 4 0 (1 / 2) (3 / 2) * (n : ℝ) ^ ((0 : ℝ) - 1) := by
  have hπ := Real.pi_gt_three
  have hm : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hεR : 1 + 1 / (n : ℝ) < 3 / 2 := by
    have : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hm0 (by norm_num)]; linarith
    linarith
  have hbd : ∀ z ∈ deltaDomain (7 / 4 : ℝ) (1 / 4 : ℝ),
      ‖(2 - z)⁻¹‖ ≤ (4 : ℝ) * ‖1 - z‖ ^ (-(0 : ℝ)) := by
    intro z hz
    have h := norm_invTwoSub_le (R₂ := (7 / 4 : ℝ)) (φ := (1 / 4 : ℝ)) (by norm_num) z hz
    norm_num at h ⊢
    linarith
  exact norm_seriesCoeff_le_of_deltaDomain_of_lt_one (R₂ := (7 / 4 : ℝ)) (φ := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) le_rfl (by norm_num) hn (by norm_num)
    (by norm_num) (by linarith) hεR
    (differentiableOn_invTwoSub (by norm_num)) hbd

end Counterexample
