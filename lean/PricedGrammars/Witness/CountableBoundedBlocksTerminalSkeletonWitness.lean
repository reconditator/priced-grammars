/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BoundedBlocks
public import PricedGrammars.Countable.Chart
public import PricedGrammars.Witness.CountableFamilyOfALawWitness
import PricedGrammars.Witness.CountableChartWitness

/-!
# One rule with infinitely many terminal productions has bounded blocks, and its chart's region
depends on the charge

The one-rule skeleton `R → a_k` (`k ≥ 1`, every production terminal) has bounded blocks at
`V₀ = {R}` of depth `0` and no references in any production, so it lies in the class whose readings
through generation counts are those of a finite-type branching process. A reading that names
productions need not be among them: at the unit charge and at the doubling charge `γ(a_k) = 2^k`,
both with a per-rule floor, the charts of the share profiles have different images, so the region of
the chart depends on the charge.

## Main results

* `CountableSkeleton.LeastFixedPointWitness.boundedBlocks_refs_readings` — bounded blocks at
  `{R}` of depth `0`, no references in any production, infinitely many productions, all terminal,
  both charges with a per-rule floor, and the two chart images different.

## Modeling decisions

* **The witness of the library**: `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton` (rule
  type `Unit`), its unit charge and `CountableSkeleton.FamilyOfALawWitness.doublingCharge`; the
  chart images are taken over the share profiles.

## Scope

A witness: one skeleton and two charges. It shows that bounded blocks do not make the image of the
chart the same at every charge
(`CountableSkeleton.LeastFixedPointWitness.boundedBlocks_refs_readings`); it says nothing about
which other readings that name productions or rows fail.

## Tags

witness, countable skeleton, bounded blocks, infinitely many productions, chart, image of the chart
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LeastFixedPointWitness

/-- **The terminal rule in the class of bounded blocks, whole**: bounded blocks at `{R}` of depth
`0` and no references in any production, infinitely many productions, all terminal; at the unit
charge and the doubling charge (each with a per-rule floor) the charts of the share profiles have
different images. -/
theorem boundedBlocks_refs_readings :
    terminalSkeleton.HasBoundedBlocks {()} 0 ∧ terminalSkeleton.RefsBoundedBy 0 ∧
      Infinite (terminalSkeleton.Production ()) ∧
      (∀ k : terminalSkeleton.Production (), terminalSkeleton.IsTerminal k) ∧
      terminalSkeleton.HasPerRuleChargeFloor terminalSkeleton.unitCharge ∧
      terminalSkeleton.HasPerRuleChargeFloor FamilyOfALawWitness.doublingCharge ∧
      terminalSkeleton.chart terminalSkeleton.unitCharge '' {sp | terminalSkeleton.IsShareProfile
          sp} ≠
        terminalSkeleton.chart FamilyOfALawWitness.doublingCharge ''
          {sp | terminalSkeleton.IsShareProfile sp} := by
  refine ⟨?_, refsBoundedBy_zero, inferInstanceAs (Infinite ℕ), isTerminal (),
    hasChargeFloor_unitCharge.hasPerRuleChargeFloor,
    ChartWitness.hasChargeFloor_doublingCharge.hasPerRuleChargeFloor,
    ChartWitness.image_chart_unitCharge_ne_doublingCharge⟩
  rw [show ({()} : Set Unit) = Set.univ from Set.eq_univ_of_forall fun _ => rfl]
  exact hasBoundedBlocks_univ 0

end LeastFixedPointWitness

end CountableSkeleton

end PricedGrammars
