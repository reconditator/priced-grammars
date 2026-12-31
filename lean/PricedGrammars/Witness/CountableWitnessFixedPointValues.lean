/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GrowGrammarProductiveRestriction
public import PricedGrammars.Witness.CountableProductiveSkeletonNeededWitness
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.FixedPointValueReadings
import PricedGrammars.Countable.RuleTruncationProductiveRestriction
import PricedGrammars.Witness.CountableLoopPricingReadingsWitness
import PricedGrammars.Witness.CountableRuleTruncationPhantomWitness

/-!
# Witness: fixed-point values on three witness grammars

Three values, each read on a witness grammar of the library, that the witnesses' own modules use
without stating them as theorems of their own.

- The phantom production `R → a | ⟨D⟩`, `D → ⟨D⟩` at the unit charge and the shares `(1/2, 1/2)`
  at `R` (`PhantomShareWitness.phantomSkeleton`, `halfShares`): the least fixed point of the
  restriction to the productive part, at its renormalised shares, is `1` at `R`.
- The pass/stop chain at one reference (`SolvedChargeContinuumWitness.passChain 1`) at the charge
  `passCharge 4` (`1` on the stop, `4^{-n}` on the pass of `R_n`) and the shares `1/2`: the least
  fixed point at `R_0` lies strictly below the greatest one.
- The loop `R → ⟨R⟩` at the unit charge and the shares `loopShares`: no solved charge exists,
  yet the greatest fixed point equals the least, so "exactly one solved charge" and "the greatest
  fixed point is the least" are not equivalent on it.

## Main results

- `CountableSkeleton.RuleTruncationPhantomWitness.chargedLfp_productiveRestriction_false`: for
  every proof `hR` that `R` is productive, the least fixed point of `productiveRestriction` at the
  unit charge and `renormalizedRestrictedShares halfShares` is `1` at `⟨false, hR⟩`.
- `CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_zero_lt_gfp_zero_passCharge_four`:
  `(passChain 1).chargedLfp (passCharge 4) halfShares 0` is strictly below the greatest fixed
  point at `0`.
- `CountableSkeleton.LoopPricingReadingsWitness.not_existsUnique_isSolvedCharge_iff_gfp_eq_loop`:
  on the loop, `∃! x, IsSolvedCharge … x` is not equivalent to `OrderHom.gfp Φ = Γ̄`.

## Modeling decisions

- The grammars, charges and shares are those of the witness modules imported; nothing is
  redefined here.
- The phantom value is read as the limit of the renormalised cuts at the productive kept family
  (`tendsto_chargedLfp_rescaled_truncationKept_productiveRestriction`), which is the constant `1`
  at `R` (`RuleTruncationPhantomWitness.chargedLfp_rescaled_truncationKept_false`).
- The loop's greatest fixed point is the top vector because the charged operator fixes the top
  vector (`gfp_chargedPhiAtShares_eq_top_of_apply_top`).

## Scope

- Each statement is about its one witness grammar at the data named; nothing general is claimed
  here.

## Tags

witness, least fixed point, greatest fixed point, productive restriction, loop
-/

@[expose] public section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleTruncationPhantomWitness

open PhantomShareWitness

/-- **On the phantom production, the productive restriction's least fixed point is `1` at `R`**:
at the unit charge read on the restriction and the renormalised restricted shares of
`halfShares`, for every proof `hR` that `R` (`false`) is productive. -/
theorem chargedLfp_productiveRestriction_false (hR : phantomSkeleton.IsProductive false) :
    phantomSkeleton.productiveRestriction.chargedLfp
      (fun R p => phantomSkeleton.unitCharge R.1 p.1)
      (phantomSkeleton.renormalizedRestrictedShares halfShares) ⟨false, hR⟩ = 1 :=
  tendsto_nhds_unique
    (tendsto_chargedLfp_rescaled_truncationKept_productiveRestriction (e := fun _ => 0)
      isShareProfile_halfShares.1
      (fun R => ne_of_eq_of_ne (isShareProfile_halfShares.2 R) ENNReal.one_ne_top)
      witness_phantomSkeleton_not_tendsto_rescaled.2.2.1 hR)
    (tendsto_const_nhds.congr fun N =>
      (chargedLfp_rescaled_truncationKept_false (fun _ => 0) N).symm)

end RuleTruncationPhantomWitness

namespace SolvedChargeContinuumWitness

/-- **On the pass/stop chain at one reference and the charge `1` on the stop and `4^{-n}` on the
pass of `R_n`, the two fixed points differ at `R_0`**: the least fixed point at the shares `1/2` is
strictly below the greatest one there. -/
theorem chargedLfp_zero_lt_gfp_zero_passCharge_four :
    (passChain 1).chargedLfp (passCharge 4) halfShares 0 <
      OrderHom.gfp ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares) 0 :=
  chargedLfp_zero_lt_gfp_zero (by norm_num) one_ne_zero

end SolvedChargeContinuumWitness

namespace LoopPricingReadingsWitness

open LocalExtinctionCertificateWitness ProductiveSkeletonNeededWitness

/-- **On the loop, a unique solved charge is not the same as the two fixed points agreeing**: no
solved charge exists, while the greatest fixed point equals the least (both are the top vector).
Here the grammar is the loop `R → ⟨R⟩`, the charge the unit charge and the shares `loopShares`. -/
theorem not_existsUnique_isSolvedCharge_iff_gfp_eq_loop :
    ¬ ((∃! x, loop.IsSolvedCharge loop.unitCharge loopShares x) ↔
      OrderHom.gfp (loop.chargedPhiAtShares loop.unitCharge loopShares) =
        loop.chargedLfp loop.unitCharge loopShares) :=
  fun h => (h.2 ((gfp_chargedPhiAtShares_eq_top_of_apply_top (iterate_top_loop 1)).trans
    chargedLfp_loop.symm)).exists.elim not_isSolvedCharge_loop

end LoopPricingReadingsWitness

end CountableSkeleton

end PricedGrammars
