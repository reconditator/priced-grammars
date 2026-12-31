/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.Variance
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.DerivationLaw.Moments.CumulantExactGap
import PricedGrammars.DerivationLaw.Moments.PricedChargeVariance
import PricedGrammars.DerivationLaw.Moments.PricedCumulantSystem

/-!
# The second cumulant of the accumulated charge is its variance

At a priced grammar on a skeleton, the second cumulant vector of the accumulated
charge equals its variance vector: both solve `(I − M)·x = b`, with the same source (the variance
source is the priced covariance of the solved charges through the productions, which is the
second partition source), and `I − M` is invertible. With it the gap identity of
`PricedGrammars.DerivationLaw.Moments.CumulantExactGap` reads with the variance.

## Main results

* `Skeleton.PricedGrammar.cumulantVector_charge_two_eq_variance` — on a skeleton, at
  every priced grammar: `cum_2(R)` of the accumulated charge equals its variance under the
  derivation law from `R`, at every rule.
* `Skeleton.PricedGrammar.dotProduct_variance_charge_mul_chargePerNode` — on a skeleton,
  at every priced grammar and every left Perron vector `u` of `M`:
  `⟨u, σ²⟩·⟨u, d⟩ = ⟨u, b_2⟩·⟨u, Γ̄⟩`, and the same with `b_2(R) = Γ̄(R)·Gap^m_R(Γ̄(·))`; the
  variance form of `Skeleton.PricedGrammar.dotProduct_cumulantVector_charge_two_mul_chargePerNode`
  and `Skeleton.PricedGrammar.dotProduct_cumulantVector_charge_two_mul_chargePerNode_shareGap`.

## Modeling decisions

* **The variance** is Mathlib's `ProbabilityTheory.variance` of the accumulated charge
  `Skeleton.Derivation.pathStat P.charge` under `Skeleton.PricedGrammar.derivationMeasure`; the
  cumulant is the moment-defined `Skeleton.PricedGrammar.cumulantVector`.
* **The identification goes through the linear system**, not through the moments: the variance
  system `Skeleton.PricedGrammar.variance_pathStat_charge_system` and the cumulant system
  `Skeleton.PricedGrammar.one_sub_meanMat_mulVec_cumulantVector` share their source, and
  `Skeleton.PricedGrammar.isUnit_one_sub_meanMat` makes the solution unique.

## Scope

* Priced grammars on skeletons and the accumulated charge only; no identity of the
  second cumulant with the variance is stated for other statistics or other laws here.

## Tags

cumulant, variance, accumulated charge, priced grammar, Perron vector, share gap
-/

@[expose] public section

open scoped BigOperators Matrix

open MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace Skeleton

namespace PricedGrammar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The second cumulant of the accumulated charge is its variance**, at every priced grammar on
a skeleton. -/
theorem cumulantVector_charge_two_eq_variance (P : G.PricedGrammar) :
    P.cumulantVector P.charge 2 = fun R =>
      variance (fun τ : G.Derivation R => τ.pathStat P.charge) (P.derivationMeasure R) := by
  set w : V → ℝ :=
    fun R => variance (fun τ : G.Derivation R => τ.pathStat P.charge) (P.derivationMeasure R)
  have hsrc : G.varSource P.output P.charge (P.statMean P.charge) = P.partitionSource P.charge 2 :=
    funext fun R => by
      rw [P.varSource_charge_eq_pricedCov R, (P.partitionSource_eq_rowCumulants
        P.charge R).1, P.condStat_charge_eq_prodSolvedCharge]
  have hw : (1 - P.meanMat) *ᵥ w = P.partitionSource P.charge 2 := by
    have h := P.variance_pathStat_charge_system
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hsrc]
    exact sub_eq_of_eq_add h
  exact Matrix.mulVec_injective_iff_isUnit.2 (P.isUnit_one_sub_meanMat)
    ((P.one_sub_meanMat_mulVec_cumulantVector P.charge le_rfl).trans hw.symm)

/-- **The gap drops out for the variance of the accumulated charge.** On a skeleton, at
every priced grammar and every left Perron vector `u` of `M`:
`⟨u, σ²⟩·⟨u, d⟩ = ⟨u, b_2⟩·⟨u, Γ̄⟩`, with `σ²` the variance of the accumulated charge, `d` the
charge per node and `b_2(R) = Γ̄(R)·Gap^m_R(Γ̄(·))`. -/
theorem dotProduct_variance_charge_mul_chargePerNode {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (P : G.PricedGrammar) (u : V → ℝ)
    (hu : G.IsLeftPerronVector P.output u) :
    (u ⬝ᵥ fun R => variance (fun τ : G.Derivation R => τ.pathStat P.charge)
        (P.derivationMeasure R)) * (u ⬝ᵥ G.chargePerNode P.charge P.output) =
      (u ⬝ᵥ P.partitionSource P.charge 2) * (u ⬝ᵥ P.solvedCharge) ∧
    (u ⬝ᵥ fun R => variance (fun τ : G.Derivation R => τ.pathStat P.charge)
        (P.derivationMeasure R)) * (u ⬝ᵥ G.chargePerNode P.charge P.output) =
      (u ⬝ᵥ fun R => P.solvedCharge R *
          G.shareGap P.charge P.shares P.solvedCharge R (P.prodSolvedCharge R)) *
        (u ⬝ᵥ P.solvedCharge) := by
  rw [← cumulantVector_charge_two_eq_variance P]
  exact ⟨dotProduct_cumulantVector_charge_two_mul_chargePerNode P hu,
    dotProduct_cumulantVector_charge_two_mul_chargePerNode_shareGap P hu⟩

end PricedGrammar

end Skeleton

end PricedGrammars
