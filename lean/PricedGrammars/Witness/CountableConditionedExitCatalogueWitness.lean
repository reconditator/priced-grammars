/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableConditionedExitContractionWitness
public import PricedGrammars.Witness.CountableConditionedExitWitness

/-!
# The exit climb: class D is not closed under conditioning, in one statement

The witness law `CountableSkeleton.ConditionedExitWitness.exitLaw` on the exit climb is of class D,
strictly positive, with Perron radius in `(5/4, 2)` and finishing probability `1/10` at every rule;
its law conditioned on finishing has the return-climb mean matrix
`ReturnClimbWitness.returnClimbKernel (1/5) (1/2)` (entries `1/5` back to the root and
`(n+1)/(2(n+3))` up one level), R-transient at every rule, with no bounded Perron vector, safe,
and with geometrically decaying powers in the sup norm.

## Main results

* `CountableSkeleton.ConditionedExitWitness.classD_not_closed_under_conditioning_returnClimb` — all
  the facts above in one conjunction, the kernel entries written out.

## Modeling decisions

* The entries of the conditioned mean matrix are read through
  `CountableSkeleton.ConditionedExitWitness.meanMatrix_extinctionDualRows` and the entries of the
  return-climb kernel.

## Scope

* A witness: one law on one skeleton.

## Tags

witness, countable skeleton, class D, conditioned law, return climb
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ConditionedExitWitness

/-- **Class D is not closed under conditioning, at the exit climb, with the conditioned kernel
written out**: the exit-climb law is of class D and strictly positive, with Perron radius in
`(5/4, 2)` and `q ≡ 1/10`; its conditioned law has the return-climb mean matrix (entries `1/5` to
the root, `(n+1)/(2(n+3))` up one level), R-transient everywhere, without a bounded Perron vector,
safe, with powers decaying geometrically in the sup norm. -/
theorem classD_not_closed_under_conditioning_returnClimb :
    exitClimb.IsClassD exitLaw.rows ∧ IsPositiveLaw exitLaw ∧
      (∀ P : (exitClimb.meanMatrix exitLaw.rows).BoundedPerronVector,
        ENNReal.ofReal (5 / 4) < P.radius ∧ P.radius < 2) ∧
      exitClimb.extinctionVector exitLaw.rows = (fun _ => ENNReal.ofReal (1 / 10)) ∧
      exitClimb.meanMatrix (exitClimb.extinctionDualRows exitLaw.rows) =
        ReturnClimbWitness.returnClimbKernel (1 / 5) (1 / 2) ∧
      (∀ n, exitClimb.meanMatrix (exitClimb.extinctionDualRows exitLaw.rows) n 0 =
        ENNReal.ofReal (1 / 5)) ∧
      (∀ n j, exitClimb.meanMatrix (exitClimb.extinctionDualRows exitLaw.rows) n (j + 1) =
        if j = n then ENNReal.ofReal (1 / 2 * ((n : ℝ) + 1) / ((n : ℝ) + 3)) else 0) ∧
      (∀ R, (exitClimb.meanMatrix (exitClimb.extinctionDualRows exitLaw.rows)).IsRTransient R) ∧
      IsEmpty
        (exitClimb.meanMatrix (exitClimb.extinctionDualRows exitLaw.rows)).BoundedPerronVector ∧
      exitClimb.IsSafeLaw (exitLaw.conditionedLaw extinctionVector_pos) ∧
      ∃ C r, C ≠ ⊤ ∧ r < 1 ∧ ∀ m : ℕ,
        (exitClimb.meanMatrix (exitClimb.extinctionDualRows exitLaw.rows) ^ m).linftyNorm ≤
          C * r ^ m :=
  ⟨classD_not_closed_under_conditioning.1, isPositiveLaw_exitLaw, radius_mem,
    classD_not_closed_under_conditioning.2.1, classD_not_closed_under_conditioning.2.2.1,
    fun n => (congrFun (congrFun meanMatrix_extinctionDualRows n) 0).trans
      (ReturnClimbWitness.returnClimbKernel_zero n),
    fun n j => (congrFun (congrFun meanMatrix_extinctionDualRows n) (j + 1)).trans
      (ReturnClimbWitness.returnClimbKernel_succ n j),
    classD_not_closed_under_conditioning.2.2.2.1, classD_not_closed_under_conditioning.2.2.2.2,
    isSafeLaw_conditionedLaw, conditioned_exists_linftyNorm_pow_le⟩

end ConditionedExitWitness

end CountableSkeleton

end PricedGrammars
