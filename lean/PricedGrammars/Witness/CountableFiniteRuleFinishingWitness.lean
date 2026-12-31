/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.TreeSystem
public import PricedGrammars.Witness.CountableFamilyOfALawWitness
import PricedGrammars.Countable.FiniteRuleFinishing
import PricedGrammars.Witness.CountableChartWitness

/-!
# Witness: one rule with an infinite mean survives

The one-rule grammar `R → ε | ⟨R⟩^k` (`k ≥ 1`) at the law `Q(ε) = 1/2`, `Q(⟨R⟩^k) = 3/(π²k²)`
(`CountableSkeleton.FamilyOfALawWitness.inverseSquareLaw`) has an infinite mean
(`CountableSkeleton.FamilyOfALawWitness.meanMatrix_inverseSquareLaw`): its radius is read as `∞`, it
does not finish, and at the unit charge the share scale along its family is infinite at every finite
positive vector (`CountableSkeleton.FamilyOfALawWitness.shareScale_lawFamily_inverseSquareLaw`).

## Main results

* `CountableSkeleton.FamilyOfALawWitness.extinctionVector_inverseSquareLaw_lt_one` — the
  finishing probability is below one.
* `CountableSkeleton.FamilyOfALawWitness.localRate_inverseSquareLaw` — the local rate is `∞`.

## Modeling decisions

* The grammar and the law are the existing ones; nothing new is defined.

## Scope

* The value of the finishing probability is not computed.

## Tags

witness, countable skeleton, infinite mean, survival
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FamilyOfALawWitness

/-- **The law with an infinite mean survives**: its finishing probability is below one. Here
`Q(ε) = 1/2` and `Q(⟨R⟩^k) = 3/(π²k²)`. -/
theorem extinctionVector_inverseSquareLaw_lt_one :
    powerSkeleton.extinctionVector inverseSquareLaw.rows () < 1 :=
  extinctionVector_lt_one_of_meanMatrix_eq_top ChartWitness.isPositiveLaw_inverseSquareLaw
    (meanMatrix_inverseSquareLaw () ()) Relation.ReflTransGen.refl Relation.ReflTransGen.refl

/-- **The local rate of the law with an infinite mean is `∞`.** Here `Q(ε) = 1/2` and
`Q(⟨R⟩^k) = 3/(π²k²)`. -/
theorem localRate_inverseSquareLaw : powerSkeleton.localRate inverseSquareLaw.rows () = ⊤ := by
  rw [localRate_eq, NonnegKernel.convergenceNorm]
  have hpow : ∀ n : ℕ, (powerSkeleton.meanMatrix inverseSquareLaw.rows ^ (n + 1)) () () = ⊤ := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one, meanMatrix_inverseSquareLaw]
    | succ n ih =>
      rw [pow_succ, NonnegKernel.mul_apply, tsum_fintype, Finset.univ_unique,
        Finset.sum_singleton]
      simp [ih, meanMatrix_inverseSquareLaw]
  refine (Filter.limsup_congr (v := fun _ => (⊤ : ℝ≥0∞))
    (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)).trans (Filter.limsup_const ⊤)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hpow, ENNReal.top_rpow_of_pos (by positivity)]

end FamilyOfALawWitness

end CountableSkeleton

end PricedGrammars

end
