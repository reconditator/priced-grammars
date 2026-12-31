/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableBoundaryWalkWitness
import PricedGrammars.Classical.NonnegKernel.SubharmonicPart
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.TruncationLimit

/-!
# The boundary walk: an inexact base with finitely many productions at every rule, and two targets
that differ at the start

The boundary walk `R_0 → a | ⟨R_1⟩ | ⟨R_2⟩`, `R_n → ⟨R_{n−1}⟩ | ⟨R_{n+1}⟩ | ⟨R_{n+2}⟩` has
countably many rules and three productions at every rule, so the equal shares `1/3` are a share
profile; at the unit charge that profile is inexact. Its harmonic part is positive at `R_5` and,
being harmonic for a mean matrix that steps one rule down with positive probability, positive at
`R_0`. So at `R_0` the priced law's expected size (its expected charge at the unit charge) is
strictly below the solved charge: the two candidate targets of a size-matching default differ at
the start.

## Main results

* `CountableSkeleton.BoundaryWalkWitness.harmonicPart_third_zero_ne_zero` — the harmonic part of
  the equal shares at `R_0` is nonzero.
* `CountableSkeleton.BoundaryWalkWitness.expectedSize_lt_chargedLfp_zero` — the priced
  law's expected size at `R_0` is strictly below the solved charge `Γ̄_{γ_u,𝟙}(R_0)`.
* `CountableSkeleton.BoundaryWalkWitness.finiteProductions_inexact_base` — finitely many productions
  at every rule, equal shares a share profile, and the profile inexact: an inexact base on countably
  many rules with finitely many productions at every rule.

## Modeling decisions

* **The witness of the library**: `CountableSkeleton.BoundaryWalkWitness.boundaryWalk`, its equal
  shares `third`, the unit charge, and its subharmonic certificate of inexactness at `R_5`.

## Scope

A witness: one skeleton at the equal shares and the unit charge. The values themselves (the solved
charge and the expected size at `R_0`) are not computed here; only their strict order.

## Tags

witness, countable skeleton, boundary walk, inexact profile, harmonic part, expected size
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BoundaryWalkWitness

/-- On the boundary walk, the mean matrix of the priced law at the equal shares and the unit charge
steps from `R_n` to `R_{n+1}` with positive mass. -/
theorem meanMatrix_succ_ne_zero (n : ℕ) :
    boundaryWalk.meanMatrix (boundaryWalk.pricingOutput boundaryWalk.unitCharge third
      (boundaryWalk.chargedLfp boundaryWalk.unitCharge third)) n (n + 1) ≠ 0 := by
  rw [meanMatrix_apply]
  refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum (1 : Fin 3)))
  have hbody : boundaryWalk.mult n 1 (n + 1) = 1 := by
    simp [dest]
  rw [hbody, Nat.cast_one, mul_one]
  exact pricingOutput_pos (by simp [third]) (isSolvedCharge_third.pos n) isSolvedCharge_third.ne_top

/-- **The harmonic part of the equal shares at `R_0` is nonzero** on the boundary walk at the unit
charge: it is positive at `R_5` (the subharmonic certificate), and a harmonic vector of a kernel
stepping one rule down with positive mass is positive wherever it can step to a positive value. -/
theorem harmonicPart_third_zero_ne_zero :
    boundaryWalk.harmonicPart boundaryWalk.unitCharge third
      (boundaryWalk.chargedLfp boundaryWalk.unitCharge third) 0 ≠ 0 := by
  set x := boundaryWalk.chargedLfp boundaryWalk.unitCharge third
  set M := boundaryWalk.meanMatrix (boundaryWalk.pricingOutput boundaryWalk.unitCharge third x)
  have hH : M.IsHarmonic (boundaryWalk.harmonicPart boundaryWalk.unitCharge third x) :=
    isSolvedCharge_third.isHarmonic_harmonicPart isShareProfile_third.isClosedShareProfile
  have h5 : boundaryWalk.harmonicPart boundaryWalk.unitCharge third x 5 ≠ 0 := by
    have hle := NonnegKernel.le_harmonicPart_of_le_smul subharmonic_le
      subharmonic_le_meanMatrix_smul 5
    refine fun h0 => ?_
    have : subharmonic 5 = 0 := le_antisymm (hle.trans (le_of_eq h0)) bot_le
    revert this
    refine mul_ne_zero (isSolvedCharge_third.pos 5).ne' ?_
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    norm_num [survivalFactor]
  have hstep : ∀ n, boundaryWalk.harmonicPart boundaryWalk.unitCharge third x (n + 1) ≠ 0 →
      boundaryWalk.harmonicPart boundaryWalk.unitCharge third x n ≠ 0 := by
    intro n hn h0
    have := congrFun hH n
    rw [NonnegKernel.smul_apply, h0, ENNReal.tsum_eq_zero] at this
    exact mul_ne_zero (meanMatrix_succ_ne_zero n) hn (this (n + 1))
  exact hstep 0 (hstep 1 (hstep 2 (hstep 3 (hstep 4 h5))))

/-- **The priced law's expected size at `R_0` is below the solved charge** on the boundary walk at
the equal shares and the unit charge: the solved charge and the expected size are two different
targets at the start.
-/
theorem expectedSize_lt_chargedLfp_zero :
    boundaryWalk.expectedSize (boundaryWalk.pricingOutput boundaryWalk.unitCharge third
      (boundaryWalk.chargedLfp boundaryWalk.unitCharge third)) 0 <
      boundaryWalk.chargedLfp boundaryWalk.unitCharge third 0 := by
  have h := expectedCharge_lt_chargedLfp_of_harmonicPart_ne_zero
    isPositiveCharge_unitCharge isShareProfile_third.isClosedShareProfile
    isSolvedCharge_third.ne_top harmonicPart_third_zero_ne_zero
  rwa [← isSolvedCharge_third.pricedLaw_rows, expectedCharge_unitCharge] at h

/-- **An inexact base with finitely many productions at every rule on countably many rules**: every
rule of the boundary walk has finitely many productions, its equal shares are a share profile, and
that profile is inexact at the unit charge.
-/
theorem finiteProductions_inexact_base :
    boundaryWalk.HasFiniteProductions ∧ boundaryWalk.IsShareProfile third ∧
      ¬ boundaryWalk.IsExactProfile boundaryWalk.unitCharge third :=
  ⟨fun _ => inferInstanceAs (Finite (Fin 3)), isShareProfile_third, not_isExactProfile_third⟩

end BoundaryWalkWitness

end CountableSkeleton

end PricedGrammars

end
