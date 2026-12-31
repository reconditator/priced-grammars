/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Witness.CountableFamilyOfALawWitness
import PricedGrammars.Countable.ChargeTiltClasses
import PricedGrammars.Countable.ChargeTiltReading
import PricedGrammars.Witness.CountableChartWitness

/-!
# A witness: the class FC / IC depends on the charge

On the one terminal rule `R → a_1 | a_2 | …` the law `Q(a_k) = 2^{−k}`
(`CountableSkeleton.FamilyOfALawWitness.halvingLaw`) finishes at once. At the unit charge its
expected charge is one, so `R` is `FC`; at the charge `γ(a_k) = 2^k`
(`CountableSkeleton.FamilyOfALawWitness.doublingCharge`), which has a floor but no ceiling, its
expected charge is infinite, so `R` is `IC`. With unbounded charges the class of a rule among `FC`,
`IC`, `SV` can thus depend on the charge.

## Main results

* `CountableSkeleton.FamilyOfALawWitness.isFiniteChargeFinishing_unitCharge_halvingLaw` — `FC` at
  the unit charge.
* `CountableSkeleton.FamilyOfALawWitness.isInfiniteChargeFinishing_doublingCharge_halvingLaw` —
  `IC` at the charge `2^k`.

## Modeling decisions

* The classes are `CountableSkeleton.IsFiniteChargeFinishing` and
  `CountableSkeleton.IsInfiniteChargeFinishing`; both charges have a floor, so `FC` is finite
  expected charge (`CountableSkeleton.isFiniteChargeFinishing_iff_of_hasChargeFloor`).

## Scope

A witness on one rule with countably infinitely many productions, at one law and two charges.

## Tags

witness, countable skeleton, one rule, charge, finite charge, infinite charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FamilyOfALawWitness

open LeastFixedPointWitness ChartWitness

/-- **`FC` at the unit charge**: the law `2^{−k}` finishes at finite expected charge. -/
theorem isFiniteChargeFinishing_unitCharge_halvingLaw :
    terminalSkeleton.IsFiniteChargeFinishing terminalSkeleton.unitCharge halvingLaw.rows () := by
  refine (isFiniteChargeFinishing_iff_of_hasChargeFloor hasChargeFloor_unitCharge halvingLaw
    ()).2 ?_
  rw [expectedCharge_halvingLaw, chargePerNode_unitCharge]
  exact ENNReal.one_ne_top

/-- **`IC` at the charge `2^k`**: the same law finishes at infinite expected charge. -/
theorem isInfiniteChargeFinishing_doublingCharge_halvingLaw :
    terminalSkeleton.IsInfiniteChargeFinishing doublingCharge halvingLaw.rows () := by
  have hq := isFiniteChargeFinishing_unitCharge_halvingLaw.1
  rcases (exactlyOne_finiteChargeFinishing_infiniteChargeFinishing_surviving doublingCharge
    halvingLaw ()).1 with hFC | hIC | hSV
  · have h := (isFiniteChargeFinishing_iff_of_hasChargeFloor hasChargeFloor_doublingCharge
      halvingLaw ()).1 hFC
    rw [expectedCharge_halvingLaw, chargePerNode_halvingLaw] at h
    exact absurd rfl h
  · exact hIC
  · exact absurd hSV (by rw [IsSurviving, hq]; exact lt_irrefl 1)

end FamilyOfALawWitness

end CountableSkeleton

end PricedGrammars
