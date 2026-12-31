/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Witness.CountableUnboundedHubWitness
import Mathlib.Algebra.Order.Star.Real

/-!
# The hub with unboundedly many references: a bounded Perron vector, no irreducibility

On the grammar `o → ⟨o⟩ | a`, `R_k → ⟨o⟩^k | a` (`k ≥ 2`) at the rows `(1/2, 1/2)` and
`(1/k, 1 − 1/k)`, whose rule `o` is a hub in mean with no hub floor, the mean matrix has a bounded
Perron vector with eigenvalue `1/2`, the value `1` at `o` and `2` at every `R_k`, and it is not
irreducible.

## Main results

* `CountableSkeleton.UnboundedHubWitness.exists_boundedPerronVector_and_not_isIrreducible` — the
  vector, its eigenvalue, and the failure of irreducibility.

## Modeling decisions

* The rule `0` is `o` and the rule `j + 1` is `R_{j+2}`, as in the witness.

## Scope

* The one law of the witness.

## Tags

witness, countable skeleton, hub, bounded Perron vector, irreducible kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace UnboundedHubWitness

/-- No rule has a reference to a rule other than `o`. -/
theorem meanMatrix_apply_succ (n k : ℕ) :
    unboundedHub.meanMatrix unboundedHubLaw.rows n (k + 1) = 0 := by
  rw [meanMatrix_apply]
  refine ENNReal.tsum_eq_zero.mpr fun p => ?_
  have h : unboundedHub.mult n p (k + 1) = 0 := by
    cases n <;> fin_cases p <;> simp
  rw [h, Nat.cast_zero, mul_zero]

/-- The mean matrix acts through the value at `o`. -/
theorem meanMatrix_smul_apply (z : ℕ → ℝ≥0∞) (n : ℕ) :
    (unboundedHub.meanMatrix unboundedHubLaw.rows • z) n =
      unboundedHub.meanMatrix unboundedHubLaw.rows n 0 * z 0 := by
  rw [NonnegKernel.smul_apply, tsum_eq_single 0 fun k hk => ?_]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [meanMatrix_apply_succ, zero_mul]

/-- **A bounded Perron vector and no irreducibility.** The mean matrix of the hub law has a bounded
Perron vector with eigenvalue `1/2`, the value `1` at `o` and `2` at every `R_k`; and it is not
irreducible, since no rule references `R_k`. -/
theorem exists_boundedPerronVector_and_not_isIrreducible :
    (∃ v : (unboundedHub.meanMatrix unboundedHubLaw.rows).BoundedPerronVector,
      v.radius = 2⁻¹ ∧ v.vec 0 = 1 ∧ ∀ j, v.vec (j + 1) = 2) ∧
      ¬ (unboundedHub.meanMatrix unboundedHubLaw.rows).IsIrreducible := by
  refine ⟨⟨⟨2⁻¹, fun n => if n = 0 then 1 else 2, ?_, ⟨1, one_pos, fun n => ?_⟩,
    ⟨2, fun n => ?_⟩⟩, rfl, rfl, fun j => rfl⟩, fun h => ?_⟩
  · funext n
    rw [meanMatrix_smul_apply, Pi.smul_apply, smul_eq_mul]
    cases n with
    | zero => rw [meanMatrix_zero_zero]
    | succ j =>
      rw [meanMatrix_succ_zero]
      simp [ENNReal.inv_mul_cancel]
  · split_ifs <;> simp
  · split_ifs <;> simp
  · obtain ⟨k, hk⟩ := Relation.TransGen.tail'_iff.mp (h 0 1)
    exact hk.2 (meanMatrix_apply_succ k 0)

end UnboundedHubWitness

end CountableSkeleton

end PricedGrammars

end

end
