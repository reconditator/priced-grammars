/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableNonGenericRuleWitness
import PricedGrammars.Countable.ChargeTiltReading
import PricedGrammars.Witness.CountableChartWitness

/-!
# A non-generic row: the size tilts' expected size tends to `1/(1 − ρ)`, not to `∞`

For the one-rule law `R → ε | ⟨R⟩^k` at `Q(⟨R⟩^k) = (k+1)^{−3}`
(`CountableSkeleton.NonGenericRuleWitness.cubeTailLaw`, mean `ρ = π²/6 − ζ(3) < 1/2`), the charge
tilts at the unit charge (the size tilts) `Q^{(x)}`, `x < 1`, have expected size tending, as
`x ↑ 1`, to the expected size `1/(1 − ρ)` of `Q` itself: the law finishes, so the law at the end
of the tilt is `Q`, and the expected size stays finite.

## Main results

* `CountableSkeleton.NonGenericRuleWitness.extinctionDualRows_cubeTailLaw` — the conditioned rows
  of the law are its rows.
* `CountableSkeleton.NonGenericRuleWitness.tendsto_expectedSize_chargeTiltRows_cubeTailLaw` — the
  expected size of `Q^{(x)}` tends to `1/(1 − (π²/6 − ζ(3)))` as `x ↑ 1`.

## Modeling decisions

* The size tilt is the charge tilt `CountableSkeleton.chargeTiltRows` at the unit charge; at
  `0 < x ≤ 1` its rows are probability rows, so its expected charge at the unit charge is its
  expected size.

## Scope

* The value `1/(1 − ρ)` is exact in terms of `π²/6 − ζ(3)`; no decimal is claimed.

## Tags

witness, size tilt, charge tilt, non-generic row, expected size
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace NonGenericRuleWitness

open FamilyOfALawWitness

/-- **The conditioned rows of the cubic-tail law are its rows**: it finishes from its one rule. -/
theorem extinctionDualRows_cubeTailLaw :
    powerSkeleton.extinctionDualRows cubeTailLaw.rows = cubeTailLaw.rows := by
  funext R p
  rw [extinctionDualRows, extinctionVector_cubeTailLaw]
  simp [extinctionVector_cubeTailLaw]

/-- **The size tilts' expected size tends to `1/(1 − ρ)`**, `ρ = π²/6 − ζ(3)` the mean of the
cubic-tail law: as `x ↑ 1` the expected size of the charge tilt at the unit charge of the cubic-tail
law tends to `1/(1 − (π²/6 − ζ(3)))`, the expected size of the law. -/
theorem tendsto_expectedSize_chargeTiltRows_cubeTailLaw (R : Unit) :
    Tendsto (fun x => powerSkeleton.expectedSize
        (powerSkeleton.chargeTiltRows powerSkeleton.unitCharge cubeTailLaw.rows x) R) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (1 / (1 - (Real.pi ^ 2 / 6 - zetaThree))))) := by
  have h := tendsto_expectedCharge_chargeTiltRows powerSkeleton.unitCharge
    ChartWitness.productive_powerSkeleton isPositiveLaw_cubeTailLaw R
  rw [extinctionDualRows_cubeTailLaw, expectedCharge_unitCharge,
    expectedSize_cubeTailLaw] at h
  refine h.congr' ?_
  have hQ0 : ∀ R p, cubeTailLaw.rows R p ≠ 0 := fun R p => (isPositiveLaw_cubeTailLaw R p).ne'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ≥0∞) < 1 by norm_num)] with x hx
  have hc : powerSkeleton.chargePerNode powerSkeleton.unitCharge
      (powerSkeleton.chargeTiltRows powerSkeleton.unitCharge cubeTailLaw.rows x) = 1 := by
    funext S
    rw [chargePerNode_apply]
    simp only [unitCharge, ENNReal.coe_one, mul_one, Pi.one_apply]
    exact tsum_chargeTiltRows _ _
      (chargeTransform_pos _ ChartWitness.productive_powerSkeleton hQ0 hx.1.ne' S).ne'
      (chargeTransform_ne_top_of_le_one _ cubeTailLaw hx.2.le S)
  rw [expectedCharge, hc, expectedSize]

end NonGenericRuleWitness

end CountableSkeleton

end PricedGrammars

end
