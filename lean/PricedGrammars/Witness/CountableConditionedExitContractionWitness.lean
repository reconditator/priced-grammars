/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableConditionedExitWitness
import PricedGrammars.Countable.ConditionedLawContraction

/-!
# The conditioned exit climb: safe, with a geometric sup-norm contraction

The class-D law `ConditionedExitWitness.exitLaw` (finishing probability `1/10` at every rule) has a
conditioned law that leaves class D (`ConditionedExitWitness.classD_not_closed_under_conditioning`).
Read through the class-D contraction
(`CountableSkeleton.exists_linftyNorm_pow_meanMatrix_extinctionDualRows_le`), the conditioned mean
matrix still decays geometrically in the sup norm, and the conditioned law is safe.

## Main results

* `CountableSkeleton.ConditionedExitWitness.one_lt_radius` — the bounded Perron vector has
  eigenvalue above one.
* `CountableSkeleton.ConditionedExitWitness.conditioned_exists_linftyNorm_pow_le` —
  `‖M_fin ^ m‖_∞ ≤ C r ^ m` with `C < ∞`, `r < 1`.
* `CountableSkeleton.ConditionedExitWitness.extinctionVector_pos` — `q > 0`;
  `CountableSkeleton.ConditionedExitWitness.isSafeLaw_conditionedLaw` — the conditioned law is
  safe.

## Modeling decisions

* The facts are instances of the general theorems on the witness of
  `PricedGrammars/Witness/CountableConditionedExitWitness.lean`; no new object is defined.

## Scope

A witness: one law. The decay rate and constant are not computed.

## Tags

witness, conditioned law, class D, sup-norm contraction, safe law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ConditionedExitWitness

/-- **The eigenvalue of the bounded Perron vector exceeds one.** Here the law is `exitLaw` on the
exit climb. -/
theorem one_lt_radius : 1 < boundedPerronVector.radius :=
  lt_trans (ENNReal.one_lt_ofReal.2 (by norm_num)) (radius_mem boundedPerronVector).1

/-- **The conditioned mean matrix contracts in the sup norm**, though the conditioned law leaves
class D. Here the law is `exitLaw` on the exit climb. -/
theorem conditioned_exists_linftyNorm_pow_le :
    ∃ C r : ℝ≥0∞, C ≠ ⊤ ∧ r < 1 ∧ ∀ m, NonnegKernel.linftyNorm
      (exitClimb.meanMatrix (exitClimb.extinctionDualRows exitLaw.rows) ^ m) ≤ C * r ^ m :=
  exists_linftyNorm_pow_meanMatrix_extinctionDualRows_le ⟨2, refsBoundedBy_two⟩ exitLaw
    boundedPerronVector one_lt_radius hasFinishingFloor
    ⟨1, ENNReal.ofReal (1 / 5), PMF.pure 0, isHub⟩

/-- **The finishing probability is positive.** Here the law is `exitLaw` on the exit climb. -/
theorem extinctionVector_pos (n : ℕ) : 0 < exitClimb.extinctionVector exitLaw.rows n := by
  rw [extinctionVector_eq]
  exact ENNReal.ofReal_pos.2 (by norm_num)

/-- **The conditioned law is safe.** Here the law is `exitLaw` on the exit climb. -/
theorem isSafeLaw_conditionedLaw :
    exitClimb.IsSafeLaw (exitLaw.conditionedLaw extinctionVector_pos) :=
  ⟨ProperLaw.isPositiveLaw_conditionedLaw isPositiveLaw_exitLaw extinctionVector_pos,
    hasFiniteExpectedSize_extinctionDualRows ⟨2, refsBoundedBy_two⟩ exitLaw boundedPerronVector
      one_lt_radius hasFinishingFloor ⟨1, ENNReal.ofReal (1 / 5), PMF.pure 0, isHub⟩⟩

end ConditionedExitWitness

end CountableSkeleton

end PricedGrammars
