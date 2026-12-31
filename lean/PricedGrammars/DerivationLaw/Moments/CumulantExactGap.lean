/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.Variance
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.Classical.NonnegMatrix.ResolventGap
import PricedGrammars.DerivationLaw.Moments.CumulantRecursion
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.PricedCumulantSystem
import PricedGrammars.DerivationLaw.Moments.StatisticVarianceSystem
import PricedGrammars.Pricing.ShareScalePath

/-!
# The exact gap at every order

At proper subcritical rows `Q` on a finite skeleton, with `ρ` the real spectral radius of the mean
matrix `M` and `u` a left Perron vector of `M` (nonnegative, nonzero, `uᵀM = ρ·uᵀ`; reducible
mean matrices included), every linear system `(I − M)·x = y` of the moment theory pairs with `u`
into one scalar identity `(1 − ρ)·⟨u, x⟩ = ⟨u, y⟩`. Read on the mean, the variance and the
cumulants of a real statistic of a derivation, this is the gap `1 − ρ` at every order: the
Perron-averaged moment is the Perron-averaged source over the gap. For the accumulated charge of a
priced grammar, the gap is also the charge per node over the solved charge, and the two readings
combine into an identity free of `ρ`.

## Main results

* `Skeleton.one_sub_realRadius_mul_dotProduct_statMean` — `(1 − ρ)·⟨u, φ^f⟩ = ⟨u, f̄⟩`, the mean
  of a statistic against the priced average of its value; proper subcritical rows.
* `Skeleton.one_sub_realRadius_mul_dotProduct_variance` — `(1 − ρ)·⟨u, σ²_f⟩ = ⟨u, d_V⟩`, the
  variance against its source; proper subcritical rows.
* `Skeleton.one_sub_realRadius_mul_dotProduct_cumulantVector` — `(1 − ρ)·⟨u, cum_k⟩ = ⟨u, b_k⟩`
  at every order `k ≥ 2`; proper subcritical rows on a skeleton.
* `Skeleton.PricedGrammar.one_sub_realRadius_mul_dotProduct_cumulantVector` — the same at a
  priced grammar, on a skeleton.
* `Skeleton.PricedGrammar.dotProduct_cumulantVector_charge_two_mul_chargePerNode` — for the
  accumulated charge, `⟨u, σ²⟩·⟨u, d^γ⟩ = ⟨u, b₂⟩·⟨u, Γ̄⟩`: the Perron-averaged variance times the
  Perron-averaged charge per node is the Perron-averaged source times the Perron-averaged solved
  charge; skeleton.
* `Skeleton.PricedGrammar.dotProduct_cumulantVector_charge_two_mul_chargePerNode_shareGap` — the
  same with the source in share-gap form `b₂(R) = Γ̄(R)·Gap_R(Γ̄(·))`.

## Modeling decisions

* **Rows.** The law-level statements take any proper subcritical rows (the pricing output of a
  share vector at a positive charge, or any proper subcritical law read by the chart); the priced
  statements take a priced grammar, whose output is subcritical on a skeleton.
* **The Perron vector.** `u` is any vector with `Skeleton.IsLeftPerronVector`; it need not be
  strictly positive, so reducible mean matrices are covered; the identities are read through it
  and say nothing at rules where `u` vanishes.
* **Moments.** The mean is `Skeleton.statMean`, the variance the variance of the statistic under
  the derivation measure, the cumulants the moment-defined `Skeleton.cumulantVector`; the sources
  are `Skeleton.varSource` and `Skeleton.partitionSource`.

## Scope

* Finite skeletons only; nothing is claimed on countable skeletons.
* The identities are scalar: they determine the Perron average of a moment, not the moment at
  each rule.

## Tags

cumulant, variance, spectral gap, left Perron vector, accumulated charge, share gap
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- A left Perron vector pairs every solution of `(I − M)·x = y` into
`(1 − ρ)·⟨u, x⟩ = ⟨u, y⟩`. -/
theorem one_sub_realRadius_mul_dotProduct_of_mulVec_eq {Q : G.ProdFun} {u : V → ℝ}
    (hu : G.IsLeftPerronVector Q u) {x y : V → ℝ} (hxy : (1 - G.meanMatrix Q) *ᵥ x = y) :
    (1 - (G.meanMatrix Q).realRadius) * (u ⬝ᵥ x) = u ⬝ᵥ y :=
  Matrix.sub_mul_dotProduct_eq_of_vecMul_eq (fun j => by rw [hu.2.2]; rfl)
    (by rwa [one_smul])

/-- **The exact gap on the mean.** At proper subcritical rows, the Perron average of the mean of
a statistic times the gap `1 − ρ` is the Perron average of the priced average of its value. -/
theorem one_sub_realRadius_mul_dotProduct_statMean {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {u : V → ℝ} (hu : G.IsLeftPerronVector Q u) (f : G.ProdFun) :
    (1 - (G.meanMatrix Q).realRadius) * (u ⬝ᵥ G.statMean Q hQ f) =
      u ⬝ᵥ fun R => G.pricedAvg Q R (f R) := by
  refine one_sub_realRadius_mul_dotProduct_of_mulVec_eq hu ?_
  obtain ⟨-, ⟨hφ, -⟩, -⟩ := statistic_moment_system hQ hsub f f
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  nth_rewrite 1 [hφ]
  abel

/-- **The exact gap on the variance.** At proper subcritical rows, the Perron average of the
variance of a statistic times the gap `1 − ρ` is the Perron average of its variance source. -/
theorem one_sub_realRadius_mul_dotProduct_variance {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {u : V → ℝ} (hu : G.IsLeftPerronVector Q u) (f : G.ProdFun) :
    (1 - (G.meanMatrix Q).realRadius) *
        (u ⬝ᵥ fun R => variance (fun τ : G.Derivation R => τ.pathStat f)
          (G.derivationMeasure Q hQ R)) =
      u ⬝ᵥ G.varSource Q f (G.statMean Q hQ f) := by
  refine one_sub_realRadius_mul_dotProduct_of_mulVec_eq hu ?_
  obtain ⟨-, -, hU, hvar, -⟩ := statistic_moment_system hQ hsub f f
  rw [hvar, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU), Matrix.one_mulVec]

/-- **The exact gap at every order.** At proper subcritical rows on a skeleton,
the Perron average of the cumulant of order `k ≥ 2` of a statistic times the gap `1 − ρ` is the
Perron average of its partition source. -/
theorem one_sub_realRadius_mul_dotProduct_cumulantVector {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {u : V → ℝ} (hu : G.IsLeftPerronVector Q u)
    (f : G.ProdFun) {k : ℕ} (hk : 2 ≤ k) :
    (1 - (G.meanMatrix Q).realRadius) * (u ⬝ᵥ G.cumulantVector Q hQ f k) =
      u ⬝ᵥ G.partitionSource Q hQ f k :=
  one_sub_realRadius_mul_dotProduct_of_mulVec_eq hu
    (one_sub_meanMatrix_mulVec_cumulantVector hQ hsub f hk)

namespace PricedGrammar

/-- **The exact gap at every order, at a priced grammar.** On a skeleton, the
Perron average of the cumulant of order `k ≥ 2` of a statistic times the gap `1 − ρ` is the
Perron average of its partition source. -/
theorem one_sub_realRadius_mul_dotProduct_cumulantVector (P : G.PricedGrammar)
    {u : V → ℝ} (hu : G.IsLeftPerronVector P.output u) (f : G.ProdFun) {k : ℕ} (hk : 2 ≤ k) :
    (1 - (G.meanMatrix P.output).realRadius) * (u ⬝ᵥ P.cumulantVector f k) =
      u ⬝ᵥ P.partitionSource f k := by
  rw [P.cumulantVector_eq, P.partitionSource_eq]
  exact Skeleton.one_sub_realRadius_mul_dotProduct_cumulantVector P.output_isProperLaw
    (P.isSubcriticalLaw_output) hu f hk

/-- **The variance of the accumulated charge through the gap.** On a skeleton, at a
priced grammar: the Perron average of the variance of the accumulated charge times the Perron
average of the charge per node equals the Perron average of the second source times the Perron
average of the solved charge. -/
theorem dotProduct_cumulantVector_charge_two_mul_chargePerNode (P :
    G.PricedGrammar)
    {u : V → ℝ} (hu : G.IsLeftPerronVector P.output u) :
    (u ⬝ᵥ P.cumulantVector P.charge 2) * (u ⬝ᵥ G.chargePerNode P.charge P.output) =
      (u ⬝ᵥ P.partitionSource P.charge 2) * (u ⬝ᵥ P.solvedCharge) := by
  have hsub := P.isSubcriticalLaw_output
  have h1 := one_sub_realRadius_mul_dotProduct_cumulantVector P hu P.charge (k := 2) le_rfl
  have hr : (G.meanMatrix P.output).realRadius < 1 := (Matrix.realRadius_lt_one_iff _).2 hsub
  have h2 := (Skeleton.shareScale_exact_gap G P.charge P.charge_pos P.output
    P.output_isProperLaw u hu).2 hr
  rw [P.solvedCharge_eq_expectedCharge, ← h1]
  set E := u ⬝ᵥ G.expectedCharge P.charge P.output
  set D := u ⬝ᵥ G.chargePerNode P.charge P.output
  have hE : E ≠ 0 := by intro h0; rw [h0, div_zero] at h2; linarith
  rw [h2]
  field_simp

/-- **The variance of the accumulated charge through the share gap.** At a priced
grammar: the Perron average of the variance of the accumulated charge times the
Perron average of the charge per node equals the Perron average of `Γ̄(R)·Gap_R(Γ̄(·))` times the
Perron average of the solved charge. -/
theorem dotProduct_cumulantVector_charge_two_mul_chargePerNode_shareGap
    (P : G.PricedGrammar) {u : V → ℝ} (hu : G.IsLeftPerronVector P.output u) :
    (u ⬝ᵥ P.cumulantVector P.charge 2) * (u ⬝ᵥ G.chargePerNode P.charge P.output) =
      (u ⬝ᵥ fun R => P.solvedCharge R *
          G.shareGap P.charge P.shares P.solvedCharge R (P.prodSolvedCharge R)) *
        (u ⬝ᵥ P.solvedCharge) := by
  rw [dotProduct_cumulantVector_charge_two_mul_chargePerNode P hu]
  congr 2
  funext R
  exact (P.partitionSource_charge_shareGap R).1

end PricedGrammar

end Skeleton

end PricedGrammars
