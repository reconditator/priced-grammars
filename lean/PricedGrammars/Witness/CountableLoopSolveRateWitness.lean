/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolveRate
public import PricedGrammars.Witness.CountableProductiveSkeletonNeededWitness
import PricedGrammars.Countable.PricedMeanMatrixRadius
import PricedGrammars.Witness.CountableLightBlockLoopReadingsWitness
import PricedGrammars.Witness.CountableLoopPricingReadingsWitness

/-!
# Witness: what fails and what holds on a loop with no way out

The skeleton is `S → ⟨S⟩` (`LocalExtinctionCertificateWitness.loop`) at the unit charge and the
share one. It has one rule, one production, and shares meeting the positive rule floor. Its least
fixed point is `∞`, so the modulus of the pricing at the least fixed point is `1/∞ = 0`,
the least fixed point is no solved charge, and the output is the rows of no law. The share profile
is still exact, and its priced mean matrix has spectral radius below one.

## Main results

* `CountableSkeleton.LoopSolveRateWitness.chargedFloorModulus_loop`: the modulus is zero.
* `CountableSkeleton.LoopSolveRateWitness.loop_isExactProfile_not_isSolvedCharge`: on the loop the
  profile is exact and prices no law.

## Modeling decisions

* **The modulus** is read at the least fixed point, where it bounds the closing of the iterates.

## Scope

The loop is one skeleton, which is not productive. On finitely many rules, at a positive charge and
unnormalised shares of share scale at most one under the positive rule floor, the priced mean matrix
has spectral radius below one
(`CountableSkeleton.realRadius_meanMatrix_pricingOutput_chargedLfp_lt_one`). The modulus is positive
on finitely many rules under a positive rule floor where the least fixed point is finite
(`CountableSkeleton.chargedFloorModulus_pos_of_finite`).

## Tags

modulus, positive rule floor, productive, spectral radius, exact profile,
loop, witness
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LoopSolveRateWitness

open LocalExtinctionCertificateWitness ProductiveSkeletonNeededWitness LoopPricingReadingsWitness

/-- **The modulus is zero although the rules are finitely many and the rule floor is positive**, at
the unit charge and the share `1`. The least fixed point is infinite, so finiteness of the solved
charge, as on a productive skeleton, is needed for a positive modulus. -/
theorem chargedFloorModulus_loop :
    loop.HasPositiveRuleFloor loop.unitCharge loopShares ∧
      loop.chargedLfp loop.unitCharge loopShares () = ⊤ ∧
      loop.chargedFloorModulus loop.unitCharge loopShares
        (loop.chargedLfp loop.unitCharge loopShares) = 0 := by
  refine ⟨hasPositiveRuleFloor_loop, congrFun chargedLfp_loop (), ?_⟩
  rw [chargedFloorModulus, chargedLfp_loop]
  simp [chargedPhiAtShares_loop]

/-- **What fails on the loop is the pricing, not the exactness.** On `S → ⟨S⟩` at the unit charge,
the one share profile is exact and its priced mean matrix has spectral radius below one, while the
least fixed point is no solved charge and the output is the rows of no law; the only law has a mean
matrix of spectral radius one. -/
theorem loop_isExactProfile_not_isSolvedCharge :
    loop.IsExactProfile loop.unitCharge loopShares ∧
      (loop.meanMatrix (loop.pricingOutput loop.unitCharge loopShares
        (loop.chargedLfp loop.unitCharge loopShares))).toMatrix.realRadius < 1 ∧
      (∀ y, ¬ loop.IsSolvedCharge loop.unitCharge loopShares y) ∧
      (∀ Q : loop.ProperLaw, loop.chart loop.unitCharge loopShares ≠ Q.rows) ∧
      (loop.meanMatrix loopLaw.rows).toMatrix.realRadius = 1 :=
  ⟨isExactProfile_loop, realRadius_meanMatrix_pricingOutput_chargedLfp_lt_one
      loop.isPositiveCharge_unitCharge hasPositiveRuleFloor_loop isUnnormalizedShares_loopShares
      shareScale_loopShares_le_one,
    not_isSolvedCharge_loop, fun Q => by rw [chart_loop]; exact zero_ne_rows Q,
    realRadius_meanMatrix_loop⟩

end LoopSolveRateWitness

end CountableSkeleton

end PricedGrammars
