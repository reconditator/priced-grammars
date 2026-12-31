/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareScore
import PricedGrammars.Classical.Probability.CovarianceMatrix
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The information bound for regular asymptotically linear share estimators

An influence function that is centred, square integrable and regular in derivative form
(`𝔼[ψ ℓ̇ᵀ] = Id`) has covariance at least the inverse Fisher information, with equality exactly
when it is the efficient influence `I⁻¹ℓ̇` almost surely. The bound is the information
inequality `ProbabilityTheory.posSemidef_covMatrix_sub_inv` (matrix Cauchy–Schwarz, in
`PricedGrammars.Classical.Probability.CovarianceMatrix`), read at the shares of an
admissible grammar, on either arm, where the score is centred and square integrable.

## Main results

* `Skeleton.limitCovariance_information_bound` — every regular asymptotically linear
  estimator of the shares has `Cov(ψ) ⪰ I(m*)⁻¹`, with equality iff `ψ = I(m*)⁻¹ℓ̇` almost surely;
  a corollary of `ProbabilityTheory.posSemidef_covMatrix_sub_inv` and
  `ProbabilityTheory.covMatrix_eq_inv_iff`.

## Modeling decisions

* **The bound is a statement about influence functions.** Only the fields of `IsRAL` that concern
  the influence function (square integrability, centring, regularity) are used; the expansion
  along the sample and the sample itself play no role.
* Centring turns the second-moment matrix `𝔼[ℓ̇ ℓ̇ᵀ]` into the covariance matrix of the score and
  the regularity condition into `Cov(ψ, ℓ̇) = Id`, which is the hypothesis of the information
  inequality.

## Scope

* No superefficiency or local asymptotic minimax statement is made.
* The information identity `ProbabilityTheory.covMatrix_sub_inv_eq` it reads is in
  `PricedGrammars.Classical.Probability.CovarianceMatrix`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The information bound for the shares.** At a share vector `m*` of an admissible grammar, on
either arm, every regular asymptotically linear estimator of the shares, along any sequence of
derivations, has `Cov(ψ) − I(m*)⁻¹` positive semidefinite, with `Cov(ψ) = I(m*)⁻¹` exactly when
`ψ = I(m*)⁻¹ℓ̇` almost surely under the law at `m*`. -/
theorem limitCovariance_information_bound {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {mstar : G.ProdFun}
    (hmstar : G.IsShareVector mstar) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → G.Derivation s} {est : ∀ n : ℕ, (Fin n → G.Derivation s) → G.ProdFun}
    {ψ : G.Derivation s → G.CoordIdx → ℝ} (h : G.IsRAL P τ cut γ mstar est ψ) :
    (G.limitCovariance cut γ mstar s ψ - (G.fisherInfo cut γ mstar s)⁻¹).PosSemidef ∧
      (G.limitCovariance cut γ mstar s ψ = (G.fisherInfo cut γ mstar s)⁻¹ ↔
        ψ =ᵐ[G.shareLaw cut γ mstar s] G.efficientInfluence cut γ mstar s) := by
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  have hℓ := memLp_score hadm cut hmstar
  have hℓ0 := integral_score hadm cut hmstar
  have hB : crossCovMatrix (fun a t => ψ t a) (fun a t => G.score cut γ mstar t a)
      (G.shareLaw cut γ mstar s) = 1 := by
    ext a b
    rw [crossCovMatrix_apply, covariance_eq_sub (h.memLp a) (hℓ b), h.integral_eq_zero a,
      zero_mul, sub_zero, Matrix.one_apply]
    exact h.regular a b
  have hC : covMatrix (fun a t => G.score cut γ mstar t a) (G.shareLaw cut γ mstar s) =
      G.fisherInfo cut γ mstar s := by
    ext a b
    rw [covMatrix_apply, covariance_eq_sub (hℓ a) (hℓ b), hℓ0 a, zero_mul, sub_zero]
    rfl
  have hL : G.limitCovariance cut γ mstar s ψ =
      covMatrix (fun a t => ψ t a) (G.shareLaw cut γ mstar s) := rfl
  refine ⟨hL ▸ hC ▸ posSemidef_covMatrix_sub_inv h.memLp hℓ hB, ?_⟩
  rw [hL, ← hC, covMatrix_eq_inv_iff h.memLp hℓ hB]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [h.integral_eq_zero, hℓ0, sub_zero, efficientInfluence_eq, hC]

end Skeleton

end PricedGrammars
