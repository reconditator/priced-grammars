/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableTwoFatesCoreClimbWitness
import PricedGrammars.Countable.CoreRuleSetFinishing

/-!
# One mean matrix and one charge per node: the block split at the core rule

On the core rule `C` and the climb of `PricedGrammars.Witness.CountableTwoFatesCoreClimbWitness`,
at the core rule set `{C}`: under both laws the infinite-leaf unfinished mass at `C` is zero (the
core-rule leaves of a block at `C` have finite mean), and under the second law the finite-leaf
unfinished mass at `C` is at least `11/320`.

## Main results

* `CountableSkeleton.TwoFatesCoreClimbWitness.infiniteLeafUnfinishedMass_finishingRowLaw`,
  `CountableSkeleton.TwoFatesCoreClimbWitness.infiniteLeafUnfinishedMass_survivingRowLaw` —
  `em^∞_{{C}}(C) = 0` under both laws.
* `CountableSkeleton.TwoFatesCoreClimbWitness.le_finiteLeafUnfinishedMass_survivingRowLaw` —
  `em^fin_{{C}}(C) ≥ 11/320` under the second law.

## Modeling decisions

* The masses are `CountableSkeleton.finiteLeafUnfinishedMass` and
  `CountableSkeleton.infiniteLeafUnfinishedMass` at the core rule set `{0}` (`0` is `C`).

## Scope

A witness at two laws on one skeleton, read at `C` only. The infinite product `Π(1 − 2e_n)`, the
finishing probabilities and the other decimals of the witness are not proved here.

## Tags

witness, countable skeleton, core rule, open block, block split
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoFatesCoreClimbWitness

/-- **No mass on blocks with infinitely many core-rule leaves, under the first law** on the core
climb, the blocks taken from `C` at the core rule set `{C}`. -/
theorem infiniteLeafUnfinishedMass_finishingRowLaw :
    coreClimb.infiniteLeafUnfinishedMass finishingRowLaw.rows {0} 0 = 0 :=
  infiniteLeafUnfinishedMass_eq_zero finishingRowLaw {0} potential_ne_top

/-- **No mass on blocks with infinitely many core-rule leaves, under the second law** on the core
climb, the blocks taken from `C` at the core rule set `{C}`. -/
theorem infiniteLeafUnfinishedMass_survivingRowLaw :
    coreClimb.infiniteLeafUnfinishedMass survivingRowLaw.rows {0} 0 = 0 := by
  refine infiniteLeafUnfinishedMass_eq_zero survivingRowLaw {0} ?_
  rw [meanMatrix_survivingRowLaw_eq]
  exact potential_ne_top

/-- **The finite-leaf unfinished mass at `C` is at least `11/320` under the second law** on the core
climb, at the core rule set `{C}`. -/
theorem le_finiteLeafUnfinishedMass_survivingRowLaw :
    ENNReal.ofReal (11 / 320) ≤
      coreClimb.finiteLeafUnfinishedMass survivingRowLaw.rows {0} 0 := by
  have hfl : coreClimb.finiteLeafMass survivingRowLaw.rows {0} 0 = 1 :=
    le_antisymm (finiteLeafMass_le_one _ _ _)
      (tsub_eq_zero_iff_le.1 infiniteLeafUnfinishedMass_survivingRowLaw)
  rw [finiteLeafUnfinishedMass, hfl]
  calc ENNReal.ofReal (11 / 320) = 1 - ENNReal.ofReal (309 / 320) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
    _ ≤ 1 - coreClimb.rowMass survivingRowLaw.rows {0} 0 :=
        tsub_le_tsub_left rowMass_survivingRowLaw_le 1

end TwoFatesCoreClimbWitness

end CountableSkeleton

end PricedGrammars
