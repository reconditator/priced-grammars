/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Period
public import PricedGrammars.Witness.CountableTwoFatesClimbWitness
import PricedGrammars.Witness.CountableTwoFatesClimbRatesWitness

/-!
# One mean matrix, two fates: the mean matrix is aperiodic

On the climb with returns of `PricedGrammars.CountableSkeleton.TwoFatesClimbWitness` (rules `R_n =
n`, the five productions `⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩ | ⟨R_0⟩⟨R_0⟩ | ⟨R_0⟩ | a`), the two laws A
and B share one irreducible mean matrix. Its entry `M(R_0, R_0)` is positive (the return productions
of `R_0` reference `R_0` itself), so `R_0` is aperiodic; aperiodicity is a class property of an
irreducible kernel, so the kernel is aperiodic at every rule.

## Main results

* `CountableSkeleton.TwoFatesClimbWitness.isAperiodicAt_meanMatrix` — under A and under B the
  mean matrix is aperiodic at every rule.

## Modeling decisions

* Aperiodicity is `NonnegKernel.IsAperiodicAt`: `1` is the only common divisor of the return
  lengths at a rule. The two laws are `CountableSkeleton.TwoFatesClimbWitness.finishingLaw` (A)
  and `CountableSkeleton.TwoFatesClimbWitness.survivingLaw` (B).

## Scope

A witness fact on one grammar with infinitely many rules, at its two laws. No period is computed
as a number beyond aperiodicity.

## Tags

witness, countable skeleton, aperiodic, mean matrix, climb with returns
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoFatesClimbWitness

/-- **The shared mean matrix is aperiodic** at every rule, under the finishing law A and under
the surviving law B. -/
theorem isAperiodicAt_meanMatrix (R : ℕ) :
    (climbSkeleton.meanMatrix finishingLaw.rows).IsAperiodicAt R ∧
      (climbSkeleton.meanMatrix survivingLaw.rows).IsAperiodicAt R := by
  have h0 : (climbSkeleton.meanMatrix finishingLaw.rows).IsAperiodicAt 0 := by
    refine NonnegKernel.isAperiodicAt_of_apply_self_ne_zero ?_
    rw [meanMatrix_zero_eq]
    exact (ENNReal.ofReal_pos.2 (returnMass_pos 0)).ne'
  have h := isIrreducible_meanMatrix.isAperiodicAt h0 R
  exact ⟨h, meanMatrix_finishingLaw_eq ▸ h⟩

end TwoFatesClimbWitness

end CountableSkeleton

end PricedGrammars
