/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.LinePathBound
import PricedGrammars.Countable.ComponentLocalExtinction
import PricedGrammars.Countable.LocalSurvivalByClass

/-!
# Witness: a finite part of rate above one, and a rule that cannot reach it

There are two rules. The rule `o` ends in a terminal by both productions; the rule `S` has
`S → ⟨S⟩⟨S⟩ | a` at the row `(3/4, 1/4)`. The mean matrix is not irreducible. The finite set `{S}`
has rate above one, while at `o` the local rate is zero and there is no local survival: whether a
finite set of rules has rate above one decides nothing at a rule that does not reach it.

## Main definitions

* `CountableSkeleton.ReducibleLocalRateWitness.skeleton`: the two rules, `false` for `o` and `true`
  for `S`.
* `CountableSkeleton.ReducibleLocalRateWitness.law`: the row `(3/4, 1/4)` at both rules.

## Main results

* `CountableSkeleton.ReducibleLocalRateWitness.exists_finset_rate_not_hasLocalSurvival`: the finite
  set above one, and the rule with local rate zero and no local survival.

## Modeling decisions

* **Two terminal productions at `o`**, so that both rules have the same production type.

## Scope

One skeleton and one law. At an irreducible mean matrix the local rate at a rule is above one
exactly when some finite set of rules has rate above one
(`CountableSkeleton.one_lt_localRate_iff_exists_finset`).

## Tags

local rate, local survival, irreducible, finite truncation, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ReducibleLocalRateWitness

/-- **The two rules**: `false` ends, and `true` branches into two copies of itself or ends. -/
abbrev skeleton : CountableSkeleton Bool where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R p := if R && p then Finsupp.single true 2 else 0

/-- **The law** with the row `(3/4, 1/4)` at both rules. -/
def law : skeleton.ProperLaw where
  productionLaw _ := ⟨fun p => if p then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4),
    ENNReal.summable.hasSum_iff.mpr (by
      rw [tsum_bool]
      simp only [Bool.false_eq_true, if_false, if_true]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)⟩

/-- The law has the row `(3/4, 1/4)` at both rules. -/
theorem law_rows (R p : Bool) :
    law.rows R p = if p then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4) := rfl

/-- The law with the row `(3/4, 1/4)` at both rules is strictly positive. -/
theorem isPositiveLaw_law : IsPositiveLaw law := fun R p => by
  change 0 < law.rows R p
  rw [law_rows]
  cases p <;> simp

/-- Every rule can finish. Here `false` ends, and `true` branches into two copies of itself or ends.
-/
theorem productive : skeleton.Productive := fun R =>
  .step (R := R) false fun S hS => by simp at hS

/-- The rule `false` references no rule: both its productions are terminal. Here `false` ends, and
`true` branches into two copies of itself or ends. -/
theorem not_refs_false (S : Bool) : ¬ skeleton.Refs false S := fun ⟨_, hp⟩ => hp (by simp)

/-- The rule `true` does not reference `false`. Here `false` ends, and `true` branches into two
copies of itself or ends.
-/
theorem not_refs_true_false : ¬ skeleton.Refs true false := fun ⟨p, hp⟩ => hp (by cases p <;> simp)

/-- The mean number of references of `true` to itself is `3/2`, under the row `(3/4, 1/4)`. Here
`false` ends, and `true` branches into two copies of itself or ends. -/
theorem meanMatrix_true : skeleton.meanMatrix law.rows true true = ENNReal.ofReal (3 / 2) := by
  rw [meanMatrix_apply, tsum_fintype, Fintype.sum_bool, law_rows, law_rows]
  simp only [Bool.and_self, if_true, Finsupp.single_eq_same, Bool.and_false, Bool.false_eq_true,
    if_false, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]
  rw [show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- **Irreducibility is needed for the finite test.** The skeleton is productive and the law is
strictly positive; the finite set `{S}` has rate above one, and so has the rule `S`; at the rule `o`
the local rate is zero and there is no local survival. Here `o` ends, `S → ⟨S⟩⟨S⟩ | a`, and both
rules have the row `(3/4, 1/4)`. -/
theorem exists_finset_rate_not_hasLocalSurvival :
    skeleton.Productive ∧ IsPositiveLaw law ∧ ¬ (skeleton.meanMatrix law.rows).IsIrreducible ∧
      1 < ((skeleton.meanMatrix law.rows).truncation {true}).convergenceNorm true ∧
      1 < skeleton.localRate law.rows true ∧
      skeleton.localRate law.rows false = 0 ∧ ¬ skeleton.HasLocalSurvival law.rows false := by
  have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal (3 / 2) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have htrunc : ((skeleton.meanMatrix law.rows).truncation {true}) true true =
      ENNReal.ofReal (3 / 2) := by
    simp only [NonnegKernel.truncation, Finset.mem_singleton, and_self, if_true]
    exact meanMatrix_true
  have h2 := NonnegKernel.pow_apply_self_le_convergenceNorm_pow
    ((skeleton.meanMatrix law.rows).truncation {true}) true 1
  have h3 := NonnegKernel.pow_apply_self_le_convergenceNorm_pow
    (skeleton.meanMatrix law.rows) true 1
  rw [pow_one, pow_one, htrunc] at h2
  rw [pow_one, pow_one, meanMatrix_true] at h3
  have h4 : skeleton.localRate law.rows false = 0 :=
    localRate_eq_zero_of_not_transGen _ fun h => by
      obtain ⟨S, hS, _⟩ := Relation.TransGen.head'_iff.1 h
      exact not_refs_false S hS
  refine ⟨productive, isPositiveLaw_law, fun hirr => ?_, h1.trans_le h2, h1.trans_le h3, h4, ?_⟩
  · have h5 := hirr.convergenceNorm_eq false true
    change skeleton.localRate law.rows false = _ at h5
    rw [h4] at h5
    exact not_lt_zero ((h1.trans_le h3).trans_eq h5.symm)
  · rintro ⟨R, hR⟩
    cases R
    · refine hR.not_ge ((le_of_eq ?_).trans (extinctionVector_le_localExtinctionProb _ _ _))
      rw [← generatingMap_extinctionVector, generatingMap_apply]
      simpa using (law.tsum_rows false).symm
    · refine hR.ne (localExtinctionProb_singleton_eq_one_of_not_reach law fun h => ?_)
      have h6 : ∀ T, skeleton.Reach true T → T = true := fun T hT => by
        induction hT with
        | refl => rfl
        | @tail S T _ h ih =>
          subst ih
          cases T
          · exact absurd h not_refs_true_false
          · rfl
      exact Bool.false_ne_true (h6 _ h)

end ReducibleLocalRateWitness

end CountableSkeleton

end PricedGrammars
