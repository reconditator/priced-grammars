/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw
public import PricedGrammars.Witness.CountableMomentConditionsWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.Chart
import PricedGrammars.Countable.RowMoments

/-!
# A finishing priced law on a countable skeleton whose size has infinite second moment

On the one rule `R → ε | ⟨R⟩^k` (`k ≥ 1`) at the unit charge, the share profile `1/2` on the empty
production and `3/(π²k²)` on the production with `k` references prices a law that finishes and
has finite expected charge, so a derivation is finite with probability one and its expected size
is finite. Yet the second moment of the size of the derivation is infinite:
`Σ_τ P(τ)·|τ|² = ∞`. On a countable skeleton a priced law of finite expected charge can thus have
a size of infinite second moment.

## Main results

* `CountableSkeleton.MomentConditionsWitness.tsum_derivMass_pricedLaw` — the priced law of the
  witness finishes: the derivation masses sum to one.
* `CountableSkeleton.MomentConditionsWitness.pricedLaw_mem_lawsOfFiniteExpectedCharge` — it has
  finite expected charge at the unit charge.
* `CountableSkeleton.MomentConditionsWitness.tsum_derivMass_mul_nodeCount_sq` — the second
  moment of the size of its derivation is infinite.

## Modeling decisions

* The derivation law is the derivation mass `CountableSkeleton.derivMass` of the rows of the
  priced law, a probability on the derivations because the rows finish; the size of a
  derivation is `CountableSkeleton.Derivation.nodeCount`.
* The witness law is `CountableSkeleton.MomentConditionsWitness.pricedLaw`, the pricing output
  at the least solved charge of the share profile at the unit charge.

## Scope

* One rule; the general lower bound it rests on is
  `PricedGrammars.CountableSkeleton.tsum_rows_mul_refCount_sq_le`.
* The witness sits beside the normal bound for a corpus total,
  `PricedGrammars.Skeleton.IsDataSample.kolmogorovDist_corpusTotal_le`. That bound is posed on a
  finite skeleton (`PricedGrammars.Skeleton`, finitely many productions at every rule), where, at a
  proper subcritical law, every moment of a statistic is finite
  (`PricedGrammars.Skeleton.statistic_moment_system`), and it takes the variance of the statistic as
  a real number `σ² > 0` (its hypothesis `hvar`). The witness's skeleton has a production with `k`
  references for every `k` at its one rule, so it is outside that setting, and the second moment of
  its size is infinite.
* At the unit charge the accumulated charge of a derivation is its size, so the same witness
  gives an accumulated charge with infinite second moment; no separate statement is made.

## Tags

witness, countable skeleton, size, second moment, finishing
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace MomentConditionsWitness

open FamilyOfALawWitness

/-- The priced law of the witness finishes. -/
theorem isFinishing_pricedLaw : powerSkeleton.IsFinishing pricedLaw.rows :=
  isSolvedCharge_inverseSquareShares.isFinishing_pricingOutput_of_finite (fun _ _ => one_pos)
    fun R => (isShareProfile_inverseSquareShares.2 R).le

/-- **The derivation law of the witness is a probability**: the derivation masses of the priced
law sum to one. -/
theorem tsum_derivMass_pricedLaw :
    ∑' τ : powerSkeleton.Derivation (), powerSkeleton.derivMass pricedLaw.rows τ = 1 := by
  rw [tsum_derivMass, isFinishing_pricedLaw]
  rfl

/-- **The priced law of the witness has finite expected charge** at the unit charge, and is
strictly positive. -/
theorem pricedLaw_mem_lawsOfFiniteExpectedCharge :
    pricedLaw ∈ powerSkeleton.lawsOfFiniteExpectedCharge powerSkeleton.unitCharge :=
  isSolvedCharge_inverseSquareShares.pricedLaw_mem_lawsOfFiniteExpectedCharge
    isShareProfile_inverseSquareShares.1 fun R => (isShareProfile_inverseSquareShares.2 R).le

/-- **The size of the witness derivation has infinite second moment**: under the derivation law
of the priced law, `Σ_τ P(τ)·|τ|² = ∞`. -/
theorem tsum_derivMass_mul_nodeCount_sq :
    ∑' τ : powerSkeleton.Derivation (),
      powerSkeleton.derivMass pricedLaw.rows τ * (τ.nodeCount : ℝ≥0∞) ^ 2 = ⊤ :=
  top_unique
    (tsum_pricedLaw_mul_refCount_sq ▸ tsum_rows_mul_refCount_sq_le isFinishing_pricedLaw ())

end MomentConditionsWitness

end CountableSkeleton

end PricedGrammars
