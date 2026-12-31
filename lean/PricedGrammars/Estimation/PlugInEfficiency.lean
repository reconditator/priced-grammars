/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CountShareDifferentiability
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.Classical.Probability.CovarianceMatrix
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.ShareEstimatorNormality
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The plug-in estimate is efficient

At an admissible charge and share vectors `m_true` (the truth) and `m⁰` (the base shares), on either
arm, the plug-in estimate `m̂^pl` (the shares of the corpus counts: count system solve, then share
map at counts) of independent draws from the law at `m_true` is regular asymptotically linear with
the efficient influence function `I(m_true)⁻¹ℓ̇`, and the limit covariance of the delta method,
`D𝔣_pl·Cov(cnt)·D𝔣_plᵀ` read in local coordinates, is `I(m_true)⁻¹`.

The key identity is `D𝔣_pl·(cnt_τ − 𝔼[cnt]) = I(m_true)⁻¹ℓ̇(τ)` in local coordinates, for every
derivation `τ`: near the mean counts the drawn rows at the shares of a count vector are the row
normalisation of the counts (the share map at counts inverts the chart), so the chart differential
applied to the derivative of the share map is the derivative of the row normalisation, and
`Dχᵀ·F_out` applied to the normalised count deviations is the score.

## Main definitions

* `Skeleton.simplexCoordsL` — the local coordinates of a production function as a continuous linear
  map.

## Main results

* `Skeleton.eventually_drawnChart_countShareMap` — near the mean counts, the drawn rows at
  the count shares are the normalised counts.
* `Skeleton.chartCoordJacobian_mulVec_countShareMap` — the chart differential applied to the
  derivative of the count shares is the derivative of the row normalisation.
* `Skeleton.countShareMap_influence_eq` — `D𝔣_pl·(cnt_τ − 𝔼[cnt]) = I(m_true)⁻¹ℓ̇(τ)` in local
  coordinates.
* `Skeleton.efficientInfluence_moments`, `Skeleton.limitCovariance_efficientInfluence`
  — the efficient influence is centred, square integrable and regular, with covariance
  `I(m_true)⁻¹`.
* `Skeleton.deltaMethod_covariance_coords` — for square-integrable statistics `X` of a derivation
  and a continuous linear map `L` into the production functions, `L·Cov(X)·Lᵀ` read in local
  coordinates is the limit covariance of the local coordinates of `L·(X_τ − z)`.
* `Skeleton.plugIn_covariance_coords` — the delta-method covariance of the plug-in estimate,
  read in local coordinates, is `I(m_true)⁻¹`.
* `Skeleton.tendstoInMeasure_sqrt_smul_remainder` — the scaled remainder of a linearisation vanishes
  in probability along a sequence whose scaled deviations have a Chebyshev tail bound.
* `Skeleton.tendstoInMeasure_expansion_of_sampleMean` — the expansion of an estimator that is a map
  of sample means, differentiable at the mean.
* `Skeleton.plugIn_isRAL` — the plug-in estimate is regular asymptotically linear with
  influence `I(m_true)⁻¹ℓ̇`.

## Modeling decisions

* **Shares only.** The estimate is the count system solve and share map at counts of the
  priced skeleton; the drawn rows enter only through the law and the chart. No row is formed from
  counts other than as the row normalisation that the chart of the estimate reproduces.

## Scope

* The statements on the plug-in estimate are at a share vector of an admissible grammar, under
  independent draws from the law at that share vector; nothing is claimed off the model.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {G : Skeleton V}

/-! ### The non-pivot coordinates, and derivatives along a line -/

/-- The local coordinates of a production function (its values at the non-pivot productions) as a
continuous linear map; it is `Skeleton.simplexCoords` as a function. -/
noncomputable def simplexCoordsL : G.ProdFun →L[ℝ] (G.CoordIdx → ℝ) :=
  ContinuousLinearMap.pi fun a : G.CoordIdx =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Production a.1.1 => ℝ) a.1.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun R => G.Production R → ℝ) a.1.1)

omit [DecidableEq V] in
/-- The local coordinates of a differentiable map into the production functions are differentiable,
with derivative the local coordinates of its derivative. -/
theorem hasFDerivAt_simplexCoords_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → G.ProdFun} {f' : F →L[ℝ] G.ProdFun} {x : F} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => G.simplexCoords (f y)) ((simplexCoordsL (G := G)).comp f') x :=
  ((simplexCoordsL (G := G)).hasFDerivAt (x := f x)).comp x hf

omit [Fintype V] [DecidableEq V] in
/-- **The derivative of a ratio to a sum along a line**: if `Σ_q w(q) ≠ 0`, the ratio
`(a + t·a')/Σ_q (w(q) + t·w'(q))` has derivative `(a'·Σw − a·Σw')/(Σw)²` at `t = 0`. -/
theorem hasDerivAt_div_sum_line {κ : Type*} [Fintype κ] (a a' : ℝ) (w w' : κ → ℝ)
    (hw : ∑ q, w q ≠ 0) :
    HasDerivAt (fun t : ℝ => (a + t * a') / ∑ q, (w q + t * w' q))
      ((a' * ∑ q, w q - a * ∑ q, w' q) / (∑ q, w q) ^ 2) 0 := by
  have hline : ∀ c c' : ℝ, HasDerivAt (fun t : ℝ => c + t * c') c' 0 := fun c c' => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c').const_add c
  have h := (hline a a').fun_div (HasDerivAt.fun_sum fun q _ => hline (w q) (w' q))
    (by simpa using hw)
  simpa only [zero_mul, add_zero] using h

/-! ### The linearisation of the count shares -/

/-- **Near the mean counts, the drawn rows at the count shares are the normalised counts.** At a
share vector `m_true` of an admissible grammar, on either arm, for counts near their mean under the
law at `m_true`, the drawn rows at the shares of the counts (read through their local coordinates)
are the counts normalised on every rule. -/
theorem eventually_drawnChart_countShareMap {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {mstar : G.ProdFun}
    (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    ∀ᶠ N in 𝓝 (fun a => meanPerTreeStats cut γ mstar s (Sum.inl a)),
      G.drawnChart cut γ (G.coordShares (G.simplexCoords (countShareMap cut γ m0 N))) =
        G.normalizeRows fun R p => N ⟨R, p⟩ := by
  set H := G.cutIf cut with hHdef
  have hprod : H.Productive := G.cutIf_productive cut hadm.productive
  set z : (Σ R : V, G.Production R) → ℝ := fun a => meanPerTreeStats cut γ mstar s (Sum.inl a) with
      hzdef
  set Q := G.drawnChart cut γ mstar with hQdef
  obtain ⟨-, hQpos, hQsub⟩ := ChargedChartBijection.chart_mem (G := H) hprod hadm.charge_pos
    hmstar
  have hz : ∀ a, z a = G.drawnTreeLawVisitation cut γ mstar s a.1 * Q a.1 a.2 := fun a =>
    meanPerTreeStats_inl_eq hadm cut hmstar a
  have hzpos : ∀ a, 0 < z a := fun a => by
    rw [hz]
    exact mul_pos (drawnTreeLawVisitation_pos hadm cut hmstar a.1) ((drawnChart_safe hadm cut
        hmstar).2.1
      a.1 a.2)
  have hrow : ∀ R, ∑ q, z ⟨R, q⟩ = G.drawnTreeLawVisitation cut γ mstar s R := fun R => by
    simp only [hz]
    rw [← Finset.mul_sum, (drawnChart_safe hadm cut hmstar).1.2 R, mul_one]
  have hnz : G.normalizeRows (fun R p => z ⟨R, p⟩) = Q := by
    funext R p
    rw [normalizeRows_apply, hrow, hz]
    exact mul_div_cancel_left₀ _ (drawnTreeLawVisitation_pos hadm cut hmstar R).ne'
  have hpos_ev : ∀ᶠ N in 𝓝 z, ∀ a, 0 < N a :=
    eventually_all.2 fun a => (continuous_apply a).continuousAt.eventually (lt_mem_nhds (hzpos a))
  -- the normalised counts stay subcritical near the mean counts
  have hsub_ev : ∀ᶠ N in 𝓝 z, H.IsSubcriticalLaw (G.normalizeRows fun R p => N ⟨R, p⟩) := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exact Eventually.of_forall fun N => isSubcriticalLaw_of_isEmpty H _
    have hden : ∀ R, (∑ q, z ⟨R, q⟩) ≠ 0 := fun R => by
      rw [hrow]; exact (drawnTreeLawVisitation_pos hadm cut hmstar R).ne'
    have hnf : ContinuousAt (fun N : (Σ R : V, G.Production R) → ℝ =>
        G.normalizeRows fun R p => N ⟨R, p⟩) z := by
      refine continuousAt_pi.2 fun R => continuousAt_pi.2 fun p => ?_
      change ContinuousAt (fun N : (Σ R : V, G.Production R) → ℝ => N ⟨R, p⟩ / ∑ q, N ⟨R, q⟩) z
      have hsum : Continuous fun N : (Σ R : V, G.Production R) → ℝ => ∑ q, N ⟨R, q⟩ := by fun_prop
      exact (continuous_apply _).continuousAt.div hsum.continuousAt (hden R)
    have hA : Continuous fun P : G.ProdFun => (H.meanMatrix P).map Complex.ofReal := by
      refine continuous_pi fun R => continuous_pi fun S => ?_
      change Continuous fun P : G.ProdFun =>
        (((∑ p : G.Production R, P R p * (H.mult R p S : ℝ)) : ℝ) : ℂ)
      fun_prop
    have hcont := hA.continuousAt.comp hnf
    have hz0 : spectralRadius ℂ ((H.meanMatrix (G.normalizeRows fun R p => z ⟨R, p⟩)).map
        Complex.ofReal) < 1 := by
      rw [hnz]
      exact hQsub
    exact hcont.eventually
      ((Matrix.isOpen_setOf_spectralRadius_lt (V := V) 1).mem_nhds hz0)
  filter_upwards [hpos_ev, hsub_ev] with N hN hNsub
  set QN := G.normalizeRows fun R p => N ⟨R, p⟩ with hQN
  have hmass : ∀ R, 0 < H.ruleMass (fun R p => N ⟨R, p⟩) R := fun R => by
    rw [ruleMass_apply]
    obtain p := Classical.choice (inferInstance : Nonempty (G.Production R))
    exact Finset.sum_pos (fun q _ => hN _) ⟨p, Finset.mem_univ _⟩
  have hmassG : ∀ R, 0 < ∑ q : G.Production R, N ⟨R, q⟩ := hmass
  have hQNposG : G.IsPositiveLaw QN := fun R p => by
    rw [hQN, normalizeRows_apply]
    exact div_pos (hN _) (hmassG R)
  have hQNpropG : G.IsProperLaw QN := by
    refine ⟨fun R p => (hQNposG R p).le, fun R => ?_⟩
    simp only [hQN, normalizeRows_apply]
    rw [← Finset.sum_div]
    exact div_self (hmassG R).ne'
  have hcntG : ∀ R (p : G.Production R), N ⟨R, p⟩ = (∑ q : G.Production R, N ⟨R, q⟩) * QN R p := by
    intro R p
    rw [hQN, normalizeRows_apply]
    exact (mul_div_cancel₀ _ (hmassG R).ne').symm
  set m' := H.chartInv γ QN with hm'
  have hm'sv : H.IsShareVector m' :=
    ChargedChartBijection.isShareVector_chartInv hadm.charge_pos hQNpropG hQNposG hNsub
  have hchart : H.chart γ m' = QN :=
    ChargedChartBijection.chart_chartInv hadm.charge_pos hQNpropG hQNposG hNsub
  have hcntH : ∀ R (p : G.Production R), N ⟨R, p⟩ =
      (∑ q : G.Production R, N ⟨R, q⟩) * H.chart γ m' R p := fun R p =>
    (hcntG R p).trans (congrArg _ (congrFun (congrFun hchart.symm R) p))
  have hf : countShareMap cut γ m0 N = m' :=
    (countSystemShares_eq_of_mean (H := H) hprod hadm.charge_pos hm'sv m0
      (N := N) hmass hcntH).1
  rw [hf, coordShares_simplexCoords (G := G) hm'sv.2]
  exact hchart

/-- The count of a production in the one-tree corpus of a derivation is its number of
applications. -/
theorem count_unweighted_single {s : V} (τ : G.Derivation s) (R : V) (p : G.Production R) :
    (Corpus.unweighted ![τ]).count R p = (Derivation.useCount ⟨R, p⟩ τ : ℝ) := by
  rw [Corpus.count_apply]
  change ∑ i : Fin 1, (1 : ℝ) * (DerivationLaw.derivProductionCount G p (![τ] i)).toReal = _
  rw [Fin.sum_univ_one, one_mul, Matrix.cons_val_zero, ← VisitationNeumann.useCount_cast,
    ENNReal.toReal_natCast]

omit [DecidableEq V] in
/-- **The derivative of the row normalisation along a line**: at counts whose row `R` has nonzero
mass, the normalised count at `⟨R, p⟩` along `z + t·δ` has derivative
`(δ(p)·Σz − z(p)·Σδ)/(Σz)²` at `t = 0`. -/
theorem hasDerivAt_normalizeRows_line (z δ : (Σ R : V, G.Production R) → ℝ) (R : V) (p :
    G.Production R)
    (hz : ∑ q, z ⟨R, q⟩ ≠ 0) :
    HasDerivAt (fun t : ℝ => G.normalizeRows (fun R p => (z + t • δ) ⟨R, p⟩) R p)
      ((δ ⟨R, p⟩ * ∑ q, z ⟨R, q⟩ - z ⟨R, p⟩ * ∑ q, δ ⟨R, q⟩) / (∑ q, z ⟨R, q⟩) ^ 2) 0 := by
  refine (hasDerivAt_div_sum_line (z ⟨R, p⟩) (δ ⟨R, p⟩) (fun q => z ⟨R, q⟩) (fun q => δ ⟨R, q⟩)
    hz).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [normalizeRows_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **The chart differential applied to the derivative of the count shares** is the derivative of
the row normalisation of the counts: at a share vector `m_true` of an admissible grammar, on either
arm, for every direction `δ` of the counts, `Dχ·(D𝔣_pl δ) = (δ(⟨R,p⟩) − P(p|R)·Σ_q δ(⟨R,q⟩))/v_s(R)`
in local coordinates, with `P` the drawn rows at `m_true` and `v_s` their tree-law visitation from
`s`. -/
theorem chartCoordJacobian_mulVec_countShareMap {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {mstar : G.ProdFun}
    (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) (δ : (Σ R : V, G.Production R) → ℝ) :
    G.chartCoordJacobian cut γ mstar *ᵥ (fun b => fderiv ℝ (countShareMap cut γ m0)
        (fun a => meanPerTreeStats cut γ mstar s (Sum.inl a)) δ b.1.1 b.1.2) =
      fun a => (δ a - G.drawnChart cut γ mstar a.1 a.2 * ∑ q, δ ⟨a.1, q⟩) /
        G.drawnTreeLawVisitation cut γ mstar s a.1 := by
  set z : (Σ R : V, G.Production R) → ℝ := fun a => meanPerTreeStats cut γ mstar s (Sum.inl a) with
      hzdef
  set f := countShareMap cut γ m0 with hfdef
  set Φ : (G.CoordIdx → ℝ) → G.ProdFun := fun ϑ => G.drawnChart cut γ (G.coordShares ϑ) with hΦ
  set ϑ0 := G.simplexCoords mstar with hϑ0
  obtain ⟨hf, hfd, -⟩ := countShareMap_meanPerTreeStats hadm cut hmstar m0
  set Ls : G.ProdFun →L[ℝ] (G.CoordIdx → ℝ) := simplexCoordsL with hLs
  have hΦd : DifferentiableAt ℝ Φ ϑ0 := differentiableAt_drawnChart_coordShares hadm cut hmstar
  have hLf : HasFDerivAt (fun N => G.simplexCoords (f N)) (Ls.comp (fderiv ℝ f z)) z :=
    Ls.hasFDerivAt.comp z hfd.hasFDerivAt
  have hf' : f z = mstar := hf
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ ϑ0) (G.simplexCoords (f z)) := by
    rw [hf']
    exact hΦd.hasFDerivAt
  have hg1 := hΦ'.comp z hLf
  have hnf : HasFDerivAt (fun N : (Σ R : V, G.Production R) → ℝ => G.normalizeRows fun R p => N ⟨R,
      p⟩)
      ((fderiv ℝ Φ ϑ0).comp (Ls.comp (fderiv ℝ f z))) z :=
    hg1.congr_of_eventuallyEq ((eventually_drawnChart_countShareMap hadm cut hmstar m0).mono
      fun N h => h.symm)
  have hcomp : HasDerivAt (fun t : ℝ => G.normalizeRows fun R p => (z + t • δ) ⟨R, p⟩)
      (((fderiv ℝ Φ ϑ0).comp (Ls.comp (fderiv ℝ f z))) δ) 0 := hnf.hasLineDerivAt δ
  funext a
  obtain ⟨R, p⟩ := a
  have hrow : ∀ R, ∑ q, z ⟨R, q⟩ = G.drawnTreeLawVisitation cut γ mstar s R := fun R => by
    simp only [hzdef, meanPerTreeStats_inl_eq hadm cut hmstar]
    rw [← Finset.mul_sum, (drawnChart_safe hadm cut hmstar).1.2 R, mul_one]
  have hv := drawnTreeLawVisitation_pos hadm cut hmstar R
  have hcoord := hasDerivAt_pi.1 (hasDerivAt_pi.1 hcomp R) p
  have hdir := hasDerivAt_normalizeRows_line (G := G) z δ R p (by rw [hrow]; exact hv.ne')
  have huniq := hcoord.unique hdir
  rw [chartCoordJacobian_mulVec]
  change (fderiv ℝ Φ ϑ0) (Ls (fderiv ℝ f z δ)) R p = _
  have hc : (fderiv ℝ Φ ϑ0) (Ls (fderiv ℝ f z δ)) R p =
      ((fderiv ℝ Φ ϑ0).comp (Ls.comp (fderiv ℝ f z))) δ R p := rfl
  have hza : z ⟨R, p⟩ = G.drawnTreeLawVisitation cut γ mstar s R * G.drawnChart cut γ mstar R p :=
    meanPerTreeStats_inl_eq hadm cut hmstar ⟨R, p⟩
  rw [hc, huniq, hrow, hza]
  field_simp

/-- **The linearisation of the plug-in estimate is the efficient influence.** At a share vector
`m_true` of an admissible grammar, on either arm, for every derivation `τ`, the derivative of the
count share map at the mean counts applied to the count deviation `cnt_τ − 𝔼[cnt]`, read in local
coordinates, is `I(m_true)⁻¹ℓ̇(τ)`. -/
theorem countShareMap_influence_eq {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    (τ : G.Derivation s) :
    G.efficientInfluence cut γ mstar s τ = fun b => fderiv ℝ (countShareMap cut γ m0)
        (fun a => meanPerTreeStats cut γ mstar s (Sum.inl a))
        (fun a => (Corpus.unweighted ![τ]).count a.1 a.2 - meanPerTreeStats cut γ mstar s (Sum.inl
            a))
        b.1.1 b.1.2 := by
  set δ : (Σ R : V, G.Production R) → ℝ :=
    fun a => (Corpus.unweighted ![τ]).count a.1 a.2 - meanPerTreeStats cut γ mstar s (Sum.inl a)
    with hδ
  set ψ : G.CoordIdx → ℝ := fun b => fderiv ℝ (countShareMap cut γ m0)
    (fun a => meanPerTreeStats cut γ mstar s (Sum.inl a)) δ b.1.1 b.1.2 with hψ
  set I := G.fisherInfo cut γ mstar s with hI
  set J := G.chartCoordJacobian cut γ mstar with hJ
  set Q := G.drawnChart cut γ mstar with hQ
  set v := G.drawnTreeLawVisitation cut γ mstar s with hv
  have hQpos := (drawnChart_safe hadm cut hmstar).2.1
  have hQsum : ∀ R, ∑ q, Q R q = 1 := fun R => (drawnChart_safe hadm cut hmstar).1.2 R
  have hvpos := drawnTreeLawVisitation_pos hadm cut hmstar
  have hcnt : ∀ a : Σ R : V, G.Production R,
      (Corpus.unweighted ![τ]).count a.1 a.2 = (Derivation.useCount a τ : ℝ) := fun a =>
    count_unweighted_single τ a.1 a.2
  have hJψ : J *ᵥ ψ = fun a => ((Derivation.useCount a τ : ℝ) -
      Q a.1 a.2 * ∑ q, (Derivation.useCount ⟨a.1, q⟩ τ : ℝ)) / v a.1 := by
    rw [hJ, hψ, chartCoordJacobian_mulVec_countShareMap hadm cut hmstar m0 δ]
    funext a
    congr 1
    simp only [hδ, hcnt, meanPerTreeStats_inl_eq hadm cut hmstar, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← hQ, ← hv, hQsum, mul_one]
    ring
  have hIψ : I *ᵥ ψ = G.score cut γ mstar τ := by
    classical
    rw [hI, fisherInfo_eq_chartCoordJacobian hadm cut hmstar, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← hJ, hJψ, outputFisher_eq]
    have hd : ∀ (d y : (Σ R : V, G.Production R) → ℝ), Matrix.diagonal d *ᵥ y = fun a => d a * y a
        :=
      fun d y => funext fun a => Matrix.mulVec_diagonal d y a
    rw [hd]
    funext b
    rw [score_eq_pathStat hadm cut hmstar, pathStat_eq_sum_useCount]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hterm : ∀ a : Σ R : V, G.Production R, J a b * (v a.1 / Q a.1 a.2 *
        (((Derivation.useCount a τ : ℝ) -
          Q a.1 a.2 * ∑ q, (Derivation.useCount ⟨a.1, q⟩ τ : ℝ)) / v a.1)) =
        (Derivation.useCount a τ : ℝ) * (J a b / Q a.1 a.2) -
          (∑ q, (Derivation.useCount ⟨a.1, q⟩ τ : ℝ)) * J a b := by
      intro a
      have h1 : Q a.1 a.2 ≠ 0 := (hQpos a.1 a.2).ne'
      have h2 : v a.1 ≠ 0 := (hvpos a.1).ne'
      field_simp
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_sub_distrib]
    have hzero : ∑ a : Σ R : V, G.Production R,
        (∑ q, (Derivation.useCount ⟨a.1, q⟩ τ : ℝ)) * J a b = 0 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun R _ => ?_
      have h : ∑ p, J ⟨R, p⟩ b = 0 := sum_chartCoordJacobian hadm cut hmstar R b
      calc ∑ p, (∑ q, (Derivation.useCount ⟨R, q⟩ τ : ℝ)) * J ⟨R, p⟩ b
          = (∑ q, (Derivation.useCount ⟨R, q⟩ τ : ℝ)) * ∑ p, J ⟨R, p⟩ b :=
            (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [h, mul_zero]
    rw [hzero, sub_zero]
  have hdet : IsUnit I.det :=
    (Matrix.isUnit_iff_isUnit_det I).1 (posDef_fisherInfo hadm cut hmstar).isUnit
  rw [efficientInfluence_eq, ← hI, ← hIψ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul I hdet,
    Matrix.one_mulVec]

/-! ### The efficient influence -/

/-- **The efficient influence is centred, square integrable and regular** at a share vector of an
admissible grammar, on either arm: `𝔼[I⁻¹ℓ̇] = 0`, `I⁻¹ℓ̇ ∈ L²` and `𝔼[(I⁻¹ℓ̇) ℓ̇ᵀ] = Id`. -/
theorem efficientInfluence_moments {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    (∀ a, MemLp (fun t => G.efficientInfluence cut γ m s t a) 2 (G.shareLaw cut γ m s)) ∧
    (∀ a, ∫ t, G.efficientInfluence cut γ m s t a ∂G.shareLaw cut γ m s = 0) ∧
    ∀ a b, ∫ t, G.efficientInfluence cut γ m s t a * G.score cut γ m t b
      ∂G.shareLaw cut γ m s = if a = b then 1 else 0 := by
  have := isProbabilityMeasure_shareLaw hadm cut hm s
  set I := G.fisherInfo cut γ m s with hI
  have heff : ∀ t a, G.efficientInfluence cut γ m s t a = ∑ c, I⁻¹ a c * G.score cut γ m t c :=
    fun t a => rfl
  have hℓ := memLp_score (s := s) hadm cut hm
  refine ⟨fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · simp only [heff]
    exact memLp_finsetSum _ fun c _ => (hℓ c).const_mul _
  · simp only [heff]
    rw [integral_finsetSum _ fun c _ => ((hℓ c).const_mul _).integrable one_le_two]
    simp only [integral_const_mul, integral_score hadm cut hm, mul_zero, Finset.sum_const_zero]
  · simp only [heff, Finset.sum_mul]
    rw [integral_finsetSum _ fun c _ => by
      simp only [mul_assoc]
      exact ((hℓ c).integrable_mul (hℓ b)).const_mul _]
    simp only [mul_assoc, integral_const_mul]
    have hdet : IsUnit I.det :=
      (Matrix.isUnit_iff_isUnit_det I).1 (posDef_fisherInfo hadm cut hm).isUnit
    have h := congrArg (fun M : Matrix G.CoordIdx G.CoordIdx ℝ => M a b)
      (Matrix.nonsing_inv_mul I hdet)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    rfl

/-- **The covariance of the efficient influence is the inverse Fisher information** at a share
vector of an admissible grammar, on either arm. -/
theorem limitCovariance_efficientInfluence {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    G.limitCovariance cut γ m s (G.efficientInfluence cut γ m s) = (G.fisherInfo cut γ m s)⁻¹ := by
  have := isProbabilityMeasure_shareLaw hadm cut hm s
  obtain ⟨hmem, h0, hreg⟩ := efficientInfluence_moments hadm cut hm
  have h := ProbabilityTheory.covMatrix_sub_inv_eq hmem (memLp_score hadm cut hm) h0
    (integral_score hadm cut hm) hreg
  have hz : ProbabilityTheory.covMatrix (fun a t =>
      G.efficientInfluence cut γ m s t a -
        ((Matrix.of fun a b => ∫ t, G.score cut γ m t a * G.score cut γ m t b
          ∂G.shareLaw cut γ m s)⁻¹ *ᵥ G.score cut γ m t) a) (G.shareLaw cut γ m s) = 0 := by
    ext a b
    simp only [covMatrix_apply, Matrix.zero_apply]
    have hzero : (fun t => G.efficientInfluence cut γ m s t a -
        ((Matrix.of fun a b => ∫ t, G.score cut γ m t a * G.score cut γ m t b
          ∂G.shareLaw cut γ m s)⁻¹ *ᵥ G.score cut γ m t) a) = fun _ => 0 := by
      funext t
      exact sub_self _
    rw [hzero]
    exact covariance_const_left _
  rw [hz] at h
  exact sub_eq_zero.1 h

omit [Fintype V] in
/-- A continuous linear map on coordinate vectors is the sum of its values on the coordinate
directions, weighted by the coordinates. -/
theorem clm_apply_eq_sum_single {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : (ι → ℝ) →L[ℝ] F) (δ : ι → ℝ) :
    L δ = ∑ j, δ j • L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single δ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul]
  congr 1
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

/-- **The limit covariance of a linear image.** Under the law at a share vector of an admissible
grammar, on either arm, if `ψ(τ) = D·(X_τ − z)` for square-integrable statistics `X`, a vector `z`
and a matrix `D`, the limit covariance of `ψ` is `D·Cov(X)·Dᵀ`. -/
theorem limitCovariance_eq_mul_covariance_mul {κ : Type*} [Fintype κ] {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    {X : G.Derivation s → κ → ℝ} (hX : ∀ j, MemLp (fun t => X t j) 2 (G.shareLaw cut γ m s))
    (z : κ → ℝ) (D : Matrix G.CoordIdx κ ℝ) {ψ : G.Derivation s → G.CoordIdx → ℝ}
    (hψ : ∀ t, ψ t = D *ᵥ (X t - z)) :
    G.limitCovariance cut γ m s ψ =
      D * (Matrix.of fun i j => covariance (fun t => X t i) (fun t => X t j)
        (G.shareLaw cut γ m s)) * Dᵀ := by
  have := isProbabilityMeasure_shareLaw hadm cut hm s
  have hY : ∀ j, MemLp (fun t => (X t - z) j) 2 (G.shareLaw cut γ m s) := fun j =>
    (hX j).sub (memLp_const (z j))
  have hcov : ProbabilityTheory.covMatrix (fun j t => (X t - z) j) (G.shareLaw cut γ m s) =
      Matrix.of fun i j => covariance (fun t => X t i) (fun t => X t j)
        (G.shareLaw cut γ m s) := by
    ext i j
    exact (covariance_sub_const_left ((hX i).integrable one_le_two) (z i)).trans
      (covariance_sub_const_right ((hX j).integrable one_le_two) (z j))
  have hlim : G.limitCovariance cut γ m s ψ = ProbabilityTheory.crossCovMatrix
      (fun a t => (D *ᵥ fun j => (X t - z) j) a) (fun a t => (D *ᵥ fun j => (X t - z) j) a)
      (G.shareLaw cut γ m s) := by
    ext a b
    rw [limitCovariance_apply]
    simp only [hψ]
    rfl
  rw [hlim, ProbabilityTheory.crossCovMatrix_mulVec_left D hY
    (ProbabilityTheory.memLp_mulVec D hY), ProbabilityTheory.crossCovMatrix_mulVec_right D hY hY,
    ← Matrix.mul_assoc, ← hcov]
  rfl

/-- The production counts of one derivation are square integrable under the law at a share vector of
an admissible grammar, on either arm. -/
theorem memLp_count_unweighted_single {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) (a : Σ R : V, G.Production R) :
    MemLp (fun τ : G.Derivation s => (Corpus.unweighted ![τ]).count a.1 a.2) 2
      (G.shareLaw cut γ m s) :=
  memLp_perTreeStats hadm cut hm (Sum.inl a)

/-- **The delta method in local coordinates.** Under the law at a share vector of an admissible
grammar, on either arm, for square-integrable statistics `X`, a vector `z` and a continuous linear
map `L` into the production functions, the matrix `L·Cov(X)·Lᵀ`, read at the non-pivot productions,
is the limit covariance of the local coordinates of `L·(X_τ − z)`. -/
theorem deltaMethod_covariance_coords {κ : Type*} [Fintype κ] [DecidableEq κ] {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : G.IsShareVector m) {X : G.Derivation s → κ → ℝ}
    (hX : ∀ j, MemLp (fun t => X t j) 2 (G.shareLaw cut γ m s)) (z : κ → ℝ)
    (L : (κ → ℝ) →L[ℝ] G.ProdFun) :
    (Matrix.of fun a b : G.CoordIdx =>
      ((Matrix.of fun (a : Σ R : V, G.Production R) (j : κ) => L (Pi.single j 1) a.1 a.2) *
        (Matrix.of fun i j => covariance (fun t => X t i) (fun t => X t j)
          (G.shareLaw cut γ m s)) *
        (Matrix.of fun (a : Σ R : V, G.Production R) (j : κ) =>
          L (Pi.single j 1) a.1 a.2)ᵀ) a.1 b.1) =
      G.limitCovariance cut γ m s (fun t b => L (X t - z) b.1.1 b.1.2) := by
  rw [limitCovariance_eq_mul_covariance_mul hadm cut hm hX z
    (Matrix.of fun (a : G.CoordIdx) j => L (Pi.single j 1) a.1.1 a.1.2) fun t => ?_]
  · rfl
  · funext b
    rw [clm_apply_eq_sum_single L]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

open Classical in
/-- **The delta-method covariance of the plug-in estimate is the inverse Fisher information.** At
a share vector `m_true` of an admissible grammar, on either arm, for any base shares, the matrix
`D𝔣_pl·Cov(cnt)·D𝔣_plᵀ` (with `D𝔣_pl` the derivative of the count share map at the mean counts
and `Cov(cnt)` the covariance of the production counts of one derivation), read in local
coordinates, is `I(m_true)⁻¹`. -/
theorem plugIn_covariance_coords {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    (Matrix.of fun a b : G.CoordIdx =>
      ((Matrix.of fun (a j : Σ R : V, G.Production R) => fderiv ℝ (countShareMap cut γ m0)
            (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
            (Pi.single j 1) a.1 a.2) *
        (Matrix.of fun i j : Σ R : V, G.Production R =>
          covariance (fun τ => (Corpus.unweighted ![τ]).count i.1 i.2)
            (fun τ => (Corpus.unweighted ![τ]).count j.1 j.2) (G.shareLaw cut γ mstar s)) *
        (Matrix.of fun (a j : Σ R : V, G.Production R) => fderiv ℝ (countShareMap cut γ m0)
            (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
            (Pi.single j 1) a.1 a.2)ᵀ) a.1 b.1) =
      (G.fisherInfo cut γ mstar s)⁻¹ := by
  rw [← limitCovariance_efficientInfluence hadm cut hmstar,
    funext (countShareMap_influence_eq hadm cut hmstar m0)]
  have hz : (fun j : Σ R : V, G.Production R => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2
      ∂G.shareLaw cut γ mstar s) = fun a => meanPerTreeStats cut γ mstar s (Sum.inl a) := rfl
  rw [hz]
  have h := deltaMethod_covariance_coords hadm cut hmstar
    (memLp_count_unweighted_single hadm cut hmstar)
    (fun a => meanPerTreeStats cut γ mstar s (Sum.inl a))
    (fderiv ℝ (countShareMap cut γ m0) fun a => meanPerTreeStats cut γ mstar s (Sum.inl a))
  exact h

/-! ### The remainder of a linearisation along a tight sequence -/

section Remainder

variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Fintype V] [DecidableEq V] in
/-- **The scaled remainder of a linearisation vanishes in probability along a tight sequence.** If
`g` is Fréchet differentiable at `a` with derivative `L`, and the scaled deviations
`√n·‖Y_n − a‖` are uniformly tight with a Chebyshev bound `P(√n‖Y_n − a‖ ≥ K) ≤ C/K²`, then
`√n·(g(Y_n) − g(a) − L(Y_n − a)) → 0` in probability. -/
theorem tendstoInMeasure_sqrt_smul_remainder {Y : ℕ → Ω → E} {a : E} {g : E → F}
    {L : E →L[ℝ] F} (hg : HasFDerivAt g L a) {C : ℝ}
    (htight : ∀ n : ℕ, 0 < n → ∀ K : ℝ, 0 < K →
      P {ω | K ≤ Real.sqrt n * ‖Y n ω - a‖} ≤ ENNReal.ofReal (C / K ^ 2)) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n • (g (Y n ω) - g a - L (Y n ω - a))) atTop
      (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp only [sub_zero]
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  rcases eq_or_ne δ ⊤ with hδt | hδt
  · exact ⟨0, fun n _ => hδt ▸ le_top⟩
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδt
  set K : ℝ := Real.sqrt ((|C| + 1) / δ.toReal) with hK
  have hKpos : 0 < K := Real.sqrt_pos.2 (div_pos (by positivity) hδr)
  have hKsq : K ^ 2 = (|C| + 1) / δ.toReal := Real.sq_sqrt (div_pos (by positivity) hδr).le
  have hCK : ENNReal.ofReal (C / K ^ 2) ≤ δ := by
    have hle : C / K ^ 2 ≤ δ.toReal := by
      rw [hKsq, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self C, abs_nonneg C]
    calc ENNReal.ofReal (C / K ^ 2) ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal hle
      _ = δ := ENNReal.ofReal_toReal hδt
  have hc : 0 < ε / (2 * K) := div_pos hε (by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hg.isLittleO.def hc)
  obtain ⟨N, hN⟩ := exists_nat_gt ((K / r) ^ 2)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnpos : 0 < n := by omega
  have hsqrt : K / r < Real.sqrt n := by
    rw [Real.lt_sqrt (div_pos hKpos hr).le]
    calc (K / r) ^ 2 < N := hN
      _ ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hnpos)
  refine le_trans (measure_mono fun ω hω => ?_) ((htight n hnpos K hKpos).trans hCK)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have hdist : dist (Y n ω) a < r := by
    rw [dist_eq_norm]
    have h1 : ‖Y n ω - a‖ < K / Real.sqrt n := by
      rw [lt_div_iff₀ hsn]; linarith
    have h2 : K / Real.sqrt n < r := by
      rw [div_lt_iff₀ hsn]
      rw [div_lt_iff₀ hr] at hsqrt
      linarith
    linarith
  have hrem := hball hdist
  rw [norm_smul, Real.norm_of_nonneg hsn.le] at hω
  have : Real.sqrt n * ‖g (Y n ω) - g a - L (Y n ω - a)‖ < ε := by
    calc Real.sqrt n * ‖g (Y n ω) - g a - L (Y n ω - a)‖
        ≤ Real.sqrt n * (ε / (2 * K) * ‖Y n ω - a‖) :=
          mul_le_mul_of_nonneg_left hrem hsn.le
      _ = ε / (2 * K) * (Real.sqrt n * ‖Y n ω - a‖) := by ring
      _ ≤ ε / (2 * K) * K := mul_le_mul_of_nonneg_left hlt.le hc.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  linarith

end Remainder

/-! ### The expansion of a smooth map of sample means -/

omit [DecidableEq V] in
/-- **The expansion of an estimator that is a differentiable map of sample means.** Along
independent draws from a law `μ`, if the local coordinates `ϑ(est_n)` of the estimate of the first
`n ≥ 1` draws are `g` of the sample mean of square-integrable statistics `X`, `g` is differentiable
at the mean `z` with derivative `L`, the target coordinates `ϑ(m)` are `g(z)`, and the influence
function `ψ` is `L(X − z)`, then `√n·(ϑ(est_n) − ϑ(m)) − n^{-1/2}·Σ_{i<n} ψ(τ_i) → 0` in
probability. -/
theorem tendstoInMeasure_expansion_of_sampleMean {ι : Type*} [Finite ι] {s : V}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} {μ : Measure (G.Derivation s)}
    (hdata : G.IsDataSample P τ μ) {X : G.Derivation s → ι → ℝ}
    (hmem : ∀ j, MemLp (fun t => X t j) 2 μ) {z : ι → ℝ} (hz : ∀ j, ∫ t, X t j ∂μ = z j)
    {g : (ι → ℝ) → G.CoordIdx → ℝ} {L : (ι → ℝ) →L[ℝ] (G.CoordIdx → ℝ)}
    (hg : HasFDerivAt g L z) {est : ∀ n : ℕ, (Fin n → G.Derivation s) → G.ProdFun}
    (hest : ∀ n, 0 < n → ∀ t : Fin n → G.Derivation s,
      G.simplexCoords (est n t) = g ((n : ℝ)⁻¹ • ∑ i, X (t i)))
    {m : G.ProdFun} (hm : G.simplexCoords m = g z) {ψ : G.Derivation s → G.CoordIdx → ℝ}
    (hψ : ∀ t, ψ t = L (X t - z)) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      Real.sqrt n • (G.simplexCoords (est n fun i => τ i ω) - G.simplexCoords m)
        - (Real.sqrt n)⁻¹ • ∑ i : Fin n, ψ (τ i ω)) atTop 0 := by
  have := Fintype.ofFinite ι
  set Xs : ℕ → Ω → ι → ℝ := fun i ω => X (τ i ω) with hXs
  set Y : ℕ → Ω → ι → ℝ := fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Xs i ω with hY
  have hmeas : ∀ j, Measurable fun t : G.Derivation s => X t j := fun j => Measurable.of_discrete
  have hmemP : ∀ i j, MemLp (fun ω => Xs i ω j) 2 P := by
    intro i j
    have h := hmem j
    rw [← (hdata.hasLaw i).map_eq] at h
    exact (memLp_map_measure_iff h.1 (hdata.hasLaw i).aemeasurable).1 h
  have hmeanP : ∀ i j, ∫ ω, Xs i ω j ∂P = z j := fun i j =>
    ((hdata.hasLaw i).integral_comp (hmeas j).aestronglyMeasurable).trans (hz j)
  have hvarP : ∀ i j, variance (fun ω => Xs i ω j) P = variance (fun t => X t j) μ := by
    intro i j
    rw [← (hdata.hasLaw i).map_eq, variance_map (hmeas j).aemeasurable
      (hdata.hasLaw i).aemeasurable]
    rfl
  have hindP : ∀ j, Pairwise fun i i' =>
      IndepFun (fun ω => Xs i ω j) (fun ω => Xs i' ω j) P := fun j i i' hii' =>
    (hdata.indep.indepFun hii').comp (hmeas j) (hmeas j)
  have htight := meas_le_sqrt_mul_norm_sampleMean_sub hmemP hmeanP hvarP hindP
  have hrem := tendstoInMeasure_sqrt_smul_remainder (P := P) (Y := Y) hg htight
  refine hrem.congr_left fun n => Eventually.of_forall fun ω => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hest' : G.simplexCoords (est n fun i => τ i ω) = g (Y n ω) := by
    rw [hest n hn, hY]
    simp only [hXs]
    rw [Fin.sum_univ_eq_sum_range (fun i => X (τ i ω))]
  have hsum : ∑ i : Fin n, ψ (τ i ω) = (n : ℝ) • L (Y n ω - z) := by
    simp only [hψ]
    rw [← map_sum, ← map_smul]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, hY, smul_smul, mul_inv_cancel₀ hnr.ne', one_smul, Fin.sum_univ_eq_sum_range
        (fun i => X (τ i ω)), Nat.cast_smul_eq_nsmul]
  dsimp only
  rw [hest', hsum, hm, smul_smul, smul_sub, smul_sub]
  have hsq : (Real.sqrt n)⁻¹ * n = Real.sqrt n := by
    rw [inv_mul_eq_div, Real.div_sqrt]
  rw [hsq]

/-! ### The plug-in estimate is regular asymptotically linear -/

/-- **The plug-in estimate is regular asymptotically linear with the efficient influence.** At a
share vector `m_true` of an admissible grammar, on either arm, for any base shares, along
independent draws from the law at `m_true`, the plug-in estimate of the unweighted corpus of the
first `n` draws (the `plugInEstimate`, or `cutPlugInEstimate` on the cut arm) satisfies
`√n·(ϑ(m̂^pl_n) − ϑ(m_true)) − n^{-1/2}·Σ_{i<n} I(m_true)⁻¹ℓ̇(τ_i) → 0` in probability, and its
influence function `I(m_true)⁻¹ℓ̇` is centred, square integrable and regular. -/
theorem plugIn_isRAL {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    G.IsRAL P τ cut γ mstar
      (fun _ t => cond cut ((Corpus.unweighted t).cutPlugInEstimate γ m0)
        ((Corpus.unweighted t).plugInEstimate γ m0))
      (G.efficientInfluence cut γ mstar s) := by
  obtain ⟨hmem, h0, hreg⟩ := efficientInfluence_moments hadm cut hmstar
  refine ⟨hmem, h0, ?_, hreg⟩
  obtain ⟨hf, hfd, -⟩ := countShareMap_meanPerTreeStats hadm cut hmstar m0
  have hest : ∀ n, 0 < n → ∀ t : Fin n → G.Derivation s,
      G.simplexCoords (cond cut ((Corpus.unweighted t).cutPlugInEstimate γ m0)
        ((Corpus.unweighted t).plugInEstimate γ m0)) =
      G.simplexCoords (countShareMap cut γ m0
        ((n : ℝ)⁻¹ • ∑ i, fun a => (Corpus.unweighted ![t i]).count a.1 a.2)) := by
    intro n hn t
    have hcount : (Corpus.unweighted t).count = fun R p =>
        ∑ i, (Corpus.unweighted ![t i]).count R p := by
      funext R p
      rw [Corpus.count_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Corpus.count_apply]
      change (1 : ℝ) * _ = ∑ k : Fin 1, (1 : ℝ) *
        (DerivationLaw.derivProductionCount G p (![t i] k)).toReal
      rw [Fin.sum_univ_one]
      rfl
    have hest' : cond cut ((Corpus.unweighted t).cutPlugInEstimate γ m0)
        ((Corpus.unweighted t).plugInEstimate γ m0) =
        (G.cutIf cut).countSystemShares γ m0 (Corpus.unweighted t).count := by
      cases cut <;> rfl
    have hmap : countShareMap cut γ m0
        ((n : ℝ)⁻¹ • ∑ i, fun a => (Corpus.unweighted ![t i]).count a.1 a.2) =
        (G.cutIf cut).countSystemShares γ m0 (fun R p =>
          (n : ℝ)⁻¹ * ∑ i, (Corpus.unweighted ![t i]).count R p) := by
      unfold countShareMap
      congr 1
      funext R p
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hest', hcount, hmap]
    exact congrArg G.simplexCoords (countSystemShares_const_mul (G.cutIf cut) γ m0 _
      (inv_pos.2 (Nat.cast_pos.2 hn : (0 : ℝ) < n))).symm
  have hz : ∀ a : Σ R : V, G.Production R, ∫ t, (Corpus.unweighted ![t]).count a.1 a.2
      ∂G.shareLaw cut γ mstar s = meanPerTreeStats cut γ mstar s (Sum.inl a) := fun _ => rfl
  exact tendstoInMeasure_expansion_of_sampleMean hdata
    (memLp_count_unweighted_single hadm cut hmstar) hz
    (hasFDerivAt_simplexCoords_comp hfd.hasFDerivAt) hest
    (congrArg G.simplexCoords hf.symm) (countShareMap_influence_eq hadm cut hmstar m0)

end Skeleton

end PricedGrammars
