/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.DeltaTransferGeneral
import PricedGrammars.Classical.Counterexamples.DeltaTransferWitness

/-!
# Witnesses for the Δ-domain transfer at every exponent

The positive control for
`PricedGrammars.Classical.SingularityAnalysis.DeltaTransferGeneral` is the simple pole
`(1 − z)⁻¹`, whose exponent is `α = 1`: exactly the case the `α < 1` transfer of
`PricedGrammars.Classical.SingularityAnalysis.DeltaEstimate` does not cover.

## Main results

* `Counterexample.differentiableOn_invOneSub_deltaDomain` — the simple pole is holomorphic on every
  Δ-domain of half-angle `0 < φ < π/2`. Its growth bound at `C = 1`, `α = 1` is
  `Counterexample.norm_invOneSub_le`, which holds on every domain.
* `Counterexample.deltaTransfer_invOneSub` — the transfer instantiated there, for `n ≥ 3`,
  `0 < φ < φ' < π/2` and `1 + 1/n < R < R₂`.
* `Counterexample.one_le_deltaTransferConst` — the constant it produces is at least `1`, so the
  conclusion is true for coefficients all equal to `1`.

## Modeling decisions

* The control is the single explicit function `(1 − z)⁻¹`, whose coefficients are all `1`
  (`Counterexample.seriesCoeff_invOneSub`); its growth bound holds with equality, so the hypothesis
  `‖f z‖ ≤ C ‖1 - z‖^(-α)` is met at `C = 1`, `α = 1` with no slack.

## Scope

* One function and one exponent: the control shows that the general transfer is not vacuous at
  `α = 1` and that its constant is at least `1` there (`Counterexample.one_le_deltaTransferConst`).
* That a constant below `1` makes the conclusion fail is not stated here, nor is sharpness of
  the constant at any exponent.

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

/-- The simple pole is holomorphic on every Δ-domain of half-angle `0 < φ < π/2`. -/
theorem differentiableOn_invOneSub_deltaDomain {R₂ φ : ℝ} (hφ0 : 0 < φ)
    (hφ2 : φ < Real.pi / 2) :
    DifferentiableOn ℂ (fun z : ℂ => (1 - z)⁻¹) (deltaDomain R₂ φ) :=
  (differentiableOn_invOneSub R₂).mono (deltaDomain_subset_slitDisc hφ0 hφ2)

/-- The transfer constant at the simple pole's data is at least `1`, so the transfer's conclusion
`‖[z^n] f‖ ≤ K n^0` is *true* for the simple pole, whose coefficients all have norm `1`. Here
`1 < R` and `0 < φ' < π/2`. -/
theorem one_le_deltaTransferConst {R φ' : ℝ} (hR : 1 < R) (hφ'0 : 0 < φ')
    (hφ'2 : φ' < Real.pi / 2) : 1 ≤ deltaTransferConst 1 1 φ' R := by
  have hc : 0 < Real.cos φ' :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'2⟩
  have hT : 0 < deltaRadius R φ' := deltaRadius_pos hR hφ'0 hφ'2
  have hG : (0 : ℝ) ≤ Real.rayConst 1 (Real.cos φ') (deltaRadius R φ') :=
    (Real.rayConst_pos hc hT.le).le
  have hX : (0 : ℝ) ≤ (R - 1) ^ (-(1 : ℝ) - 1) := Real.rpow_nonneg (by linarith) _
  rw [deltaTransferConst]
  nlinarith

/-- **The positive control.** Every hypothesis of the general Δ-domain transfer is discharged for
the simple pole `(1 − z)⁻¹` at `C = 1`, `α = 1`; the conclusion is
`‖[z^n] f‖ ≤ deltaTransferConst 1 1 φ' R · n^0`, and the coefficients are all `1`
(`Counterexample.seriesCoeff_invOneSub`), so the bound is true — `one_le_deltaTransferConst` checks
the constant is at least `1` — and the theorem is not vacuous. This is a case the `α < 1` transfer
`Complex.norm_seriesCoeff_le_of_deltaDomain_of_lt_one` does not cover. Here `n ≥ 3`,
`1 + 1/n < R < R₂` and `0 < φ < φ' < π/2`. -/
theorem deltaTransfer_invOneSub {R₂ R φ φ' : ℝ} {n : ℕ} (hR : 1 < R) (hRR₂ : R < R₂)
    (hn : 3 ≤ n) (hφ0 : 0 < φ) (hφφ' : φ < φ') (hφ'2 : φ' < Real.pi / 2)
    (hεR : 1 + 1 / (n : ℝ) < R) :
    ‖seriesCoeff (fun z : ℂ => (1 - z)⁻¹) 0 n‖
      ≤ deltaTransferConst 1 1 φ' R * (n : ℝ) ^ ((1 : ℝ) - 1) :=
  norm_seriesCoeff_le_of_deltaDomain hR hRR₂ zero_le_one hn hφ0 hφφ'
    hφ'2 hεR (differentiableOn_invOneSub_deltaDomain hφ0 (by linarith))
    fun z _ => norm_invOneSub_le z

end Counterexample
