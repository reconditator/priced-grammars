/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Growth.GrowthLimit
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SingleStart
import PricedGrammars.DerivationLaw.Growth.GrowthLimitMeans
import PricedGrammars.DerivationLaw.Growth.GrowthLimitZeroSet

/-!
# The growth statement at every rule

At a rate `ρ > 1` and a rule `R` of critical height `j + 1` at that rate, the generations from one
`R`, divided by `n ^ j ρ ^ n`, converge along every residue class of a period of the matrix powers.
This module collects the statement in one structure and proves it for probabilistic polynomial
systems. The mechanism is the combination of the limits of the powers, the convergence of the
weighted increments and the criterion for a nonzero limit.

## Main definitions

* `MultitypeGaltonWatson.HasGrowthAt` — the limits of the means and of the counts from one rule at
  the order `n ^ j ρ ^ n`.

## Main results

* `MultitypeGaltonWatson.hasGrowthAt` — the statement holds at every rule of critical height
  `j + 1` of a probabilistic polynomial system, at a rate `ρ > 1` and a period `H` of the powers of
  `ρ⁻¹ M`.
* `PricedGrammars.DepthTail.single_apply_eq_zero_of_add_one_le_ruleHeight` — the start with
  one `R` puts nothing on rules of greater critical height than `R`.

## Modeling decisions

* The critical height at the rate `ρ` is `ruleHeight` of `ρ⁻¹ M`.
* `H` is asked through `HasPowerLimitsMod`.

## Scope

* The rates are greater than one, and the critical height of the start is positive.

## Tags

multitype branching process, reducible, growth order, critical height
-/

@[expose] public section

open Matrix Filter MeasureTheory PricedGrammars.DepthTail
open scoped Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `R` has critical height `k`, the start with one `R` is zero at every rule of critical
height at least `k + 1`. -/
theorem single_apply_eq_zero_of_add_one_le_ruleHeight {A : Matrix V V ℝ} {R : V} {k : ℕ}
    (hR : ruleHeight A R = k) : ∀ R', k + 1 ≤ ruleHeight A R' → (Pi.single R 1 : V → ℕ) R' = 0 := by
  intro R' h
  by_cases hRR : R' = R
  · subst hRR
    omega
  · exact Pi.single_eq_of_ne hRR 1

end PricedGrammars.DepthTail

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The growth statement at one rule `R`** at the order `n ^ j ρ ^ n`, along the residue class
`n = H m + r`, for offspring laws `μ` and a matrix `M`, the process started from one `R`.

* `means`, `means_nonneg`, `means_pos`: the entries `(M ^ n) R S / (n ^ j ρ ^ n)` converge to
  `powerLimit`, to nonnegative limits of positive total.
* `ae`, `l2`, `l2_integrable`: the counts of generation `n` divided by `n ^ j ρ ^ n` converge to the
  limit vector `growthLimit`, almost surely and in mean square; the squared differences are
  integrable.
* `integrable`, `mean`, `nonneg`: the limit vector is integrable, its mean is the limit of the
  means, and it is nonnegative.
* `zero`: almost surely the limit vector is nonzero at some rule exactly when every generation holds
  a rule of critical height at least `j + 1` at the rate `ρ`.
* `tendsto_atTop`: if `0 < j`, almost surely, wherever a coordinate of the limit vector is nonzero,
  the count of that rule divided by `ρ ^ n` tends to infinity. -/
structure HasGrowthAt (μ : V → Measure (V → ℕ)) [∀ R, IsProbabilityMeasure (μ R)]
    (M : Matrix V V ℝ) (ρ : ℝ) (H : ℕ) (R : V) (j r : ℕ) : Prop where
  means : ∀ S, Tendsto (fun m : ℕ => (M ^ (H * m + r)) R S /
      (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop (𝓝 (powerLimit (ρ⁻¹ • M) H j r R S))
  means_nonneg : ∀ S, 0 ≤ powerLimit (ρ⁻¹ • M) H j r R S
  means_pos : 0 < ∑ S, powerLimit (ρ⁻¹ • M) H j r R S
  ae : ∀ᵐ ω ∂offspringArrayLaw μ, ∀ S, Tendsto (fun m : ℕ =>
      (generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
        (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop
      (𝓝 (growthLimit M ρ H j r (Pi.single R 1) ω S))
  l2 : ∀ S, Tendsto (fun m : ℕ => ∫ ω,
      ((generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
        (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)) -
        growthLimit M ρ H j r (Pi.single R 1) ω S) ^ 2 ∂offspringArrayLaw μ) atTop (𝓝 0)
  l2_integrable : ∀ S (m : ℕ), Integrable (fun ω =>
      ((generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
        (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)) -
        growthLimit M ρ H j r (Pi.single R 1) ω S) ^ 2) (offspringArrayLaw μ)
  integrable : ∀ S, Integrable (fun ω => growthLimit M ρ H j r (Pi.single R 1) ω S)
      (offspringArrayLaw μ)
  mean : ∀ S, ∫ ω, growthLimit M ρ H j r (Pi.single R 1) ω S ∂offspringArrayLaw μ =
      powerLimit (ρ⁻¹ • M) H j r R S
  nonneg : ∀ᵐ ω ∂offspringArrayLaw μ, ∀ S, 0 ≤ growthLimit M ρ H j r (Pi.single R 1) ω S
  zero : {ω | ∃ S, growthLimit M ρ H j r (Pi.single R 1) ω S ≠ 0} =ᵐ[offspringArrayLaw μ]
      {ω | ∀ n, ∃ S, j + 1 ≤ ruleHeight (ρ⁻¹ • M) S ∧ generationVector (Pi.single R 1) n ω S ≠ 0}
  tendsto_atTop : 0 < j → ∀ᵐ ω ∂offspringArrayLaw μ, ∀ S,
      growthLimit M ρ H j r (Pi.single R 1) ω S ≠ 0 →
      Tendsto (fun m : ℕ => (generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
        ρ ^ (H * m + r)) atTop atTop

/-- **The growth statement at every rule of a probabilistic polynomial system.** At `ρ > 1`, a
period `H > 0` of the powers of `ρ⁻¹ M`, `M` the mean matrix (`HasPowerLimitsMod`) and a rule `R` of
critical height `j + 1` at the rate `ρ`, `HasGrowthAt` holds at every residue `r`. -/
theorem hasGrowthAt {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {ρ : ℝ} (hρ : 1 < ρ) {H : ℕ} (hH : 0 < H)
    (hOL : HasPowerLimitsMod (ρ⁻¹ • F.meanMatrix) H) {R : V} {j : ℕ}
    (hR : ruleHeight (ρ⁻¹ • F.meanMatrix) R = j + 1) (r : ℕ) :
    HasGrowthAt F.offspringMeasure F.meanMatrix ρ H R j r := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hMnn := F.meanMatrix_nonneg
  have hA := inv_smul_apply_nonneg hMnn hρ0
  have hM := F.hasMeanMatrix_offspringMeasure
  have h2 := F.lintegral_sq_offspringMeasure_ne_top
  have hz := single_apply_eq_zero_of_add_one_le_ruleHeight hR
  have hR2 : ruleHeight (ρ⁻¹ • F.meanMatrix) R ≤ j + 1 := hR.le
  have hR1 : j + 1 ≤ ruleHeight (ρ⁻¹ • F.meanMatrix) R := hR.ge
  obtain ⟨hae, hL2, hmean, hnn⟩ :=
    tendsto_div_pow_growthLimit hM h2 hMnn hρ hH hOL j (Pi.single R 1) hz r
  refine ⟨fun S => tendsto_pow_apply_div_powerLimit hMnn hρ0 hH hOL j r hR2 S,
    fun S => powerLimit_nonneg hA hOL j r R S, (sum_powerLimit_pos_iff hA hOL j r hR2).2 hR1, hae,
    fun S => (hL2 S).2, fun S => (hL2 S).1, fun S => (hmean S).1,
        fun S => ?_, hnn, growthLimit_ne_zero_ae_eq hρ hH hOL j (Pi.single R 1) hz r, fun hj => ?_⟩
  · rw [(hmean S).2, Finset.sum_natCast_single_mul]
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact tendsto_div_pow_atTop_of_growthLimit_ne_zero hM h2 hMnn hρ hH hOL j' (Pi.single R 1) hz r

end MultitypeGaltonWatson
