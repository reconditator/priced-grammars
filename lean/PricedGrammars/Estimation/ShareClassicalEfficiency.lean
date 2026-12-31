/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PricedGrammars.Classical.Probability.CovarianceMatrix
public import PricedGrammars.Estimation.ClassicalRegularity
public import PricedGrammars.Estimation.ShareEstimators
import Mathlib.Probability.HasLawExists
import Mathlib.Topology.UniformSpace.Uniformizable
import PricedGrammars.Classical.Probability.GaussianTilt
import PricedGrammars.Classical.Probability.LeCamThird
import PricedGrammars.Estimation.PlugInEfficiency
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Estimation.ShareLocalAsymptoticNormality
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Classical efficiency of share estimation

At a share vector `m_true` of an admissible grammar, on either arm, this file identifies the limit
laws of classically regular share estimators (`IsClassicallyRegular`: the scaled coordinate error
under the local n-sample laws converges in law to the same L in every direction). The derivation
sample is locally asymptotically normal (`isLocallyAsymptoticallyNormal_localSampleLaw`), so the
textbook theorems apply as instances.

* For an estimator asymptotically linear along a data sample, with a centred and square integrable
  influence function `ψ`, the scaled error minus the direction, under the local laws in direction h,
  converges in law to the Gaussian `𝒩((𝔼[ψℓ̇ᵀ] − Id)h, Cov ψ)`, with `ℓ̇` the score at `m_true` (Le
  Cam's third lemma in its Gaussian form,
  `ProbabilityTheory.tendsto_integral_withDensity_exp_of_tendsto_integral_gaussian`). Hence
  classical regularity and regularity in derivative form (`IsRAL`) agree for asymptotically linear
  estimators, and the limit law is then `𝒩(0, Cov ψ)`.
* **Hájek's convolution theorem** (`ProbabilityTheory.IsLocallyAsymptoticallyNormal.exists_eq_conv`
  for the identity matrix). The limit law of every classically regular estimator is
  `𝒩(0, I(m_true)⁻¹) ∗ M` for a probability law M, with `I(m_true)` the Fisher information.
* **The plug-in attains the Gaussian factor.** The plug-in estimate is classically regular with
  limit law `𝒩(0, I(m_true)⁻¹)`, the Gaussian factor of the convolution theorem; by that theorem
  every other classically regular limit law is this law convolved with a probability law.

## Main results

* `Skeleton.tendsto_localSampleLaw_of_asymptoticallyLinear` — Le Cam's third lemma for an
  asymptotically linear estimator (influence function centred and square integrable, expansion in
  probability along a data sample at `m_true`).
* `Skeleton.isClassicallyRegular_iff_isRAL` — for such an estimator: every limit law of
  classical regularity forces `IsRAL` and equals `𝒩(0, Cov ψ)`, and `IsRAL` gives classical
  regularity with that limit law.
* `Skeleton.exists_eq_conv_of_isClassicallyRegular` — Hájek's convolution theorem, for every
  estimator classically regular at `m_true`, asymptotically linear or not.
* `Skeleton.plugIn_isClassicallyRegular` — the plug-in estimate from any base shares is
  classically regular at `m_true` with limit law `𝒩(0, I(m_true)⁻¹)`.

## Modeling decisions

* **Gaussians on the coordinates.** `𝒩(μ, Σ)` is Mathlib's `multivariateGaussian` on
  `EuclideanSpace ℝ CoordIdx`, pushed to the coordinate vectors `CoordIdx → ℝ` by `WithLp.ofLp`;
  the convolution is Mathlib's `Measure.conv` on `CoordIdx → ℝ`.
* **Regularity in derivative form** is the sibling `IsRAL` along a data sample; `Cov ψ` is
  `limitCovariance`, `𝔼[ψℓ̇ᵀ]` the matrix of integrals `∫ ψ_a ℓ̇_b` under the law at `m_true`.
* **Classical regularity read in Euclidean coordinates.** The convolution theorem is applied to
  the scaled error `√n·(ϑ(T_n) − ϑ(m_true))` read in `EuclideanSpace ℝ CoordIdx`, with the
  estimand's derivative the identity matrix; the limit law is moved back to `CoordIdx → ℝ` by
  `WithLp.ofLp`.
* **A data sample is built when none is given.** Classical regularity reads only the local laws;
  the efficiency of the plug-in builds an independent sample from the law at `m_true` (Mathlib's
  `exists_iid`) to use its derivative-form regularity, and the conclusion does not mention it.

## Scope

* Every result is at a share vector `m_true` of an admissible grammar, on either arm. The
  equivalence of classical regularity and `IsRAL` is for asymptotically linear estimators only (the
  asymptotic-linearity hypotheses are kept); the convolution theorem has no such hypothesis.
* The factor M of the convolution is shown to exist; this file does not identify it (the
  theorem `ProbabilityTheory.IsLocallyAsymptoticallyNormal.eq_conv_of_tendsto_integral` of
  `PricedGrammars.Classical.Probability.HajekConvolution`
  identifies it along a convergent subsequence of the joint laws), and no uniqueness is claimed.
* Efficiency is stated through the convolution form only; no loss function or minimax statement is
  claimed.

## References

* J. Hájek, *A characterization of limiting distributions of regular estimates*, Z.
  Wahrscheinlichkeitstheorie verw. Gebiete **14** (1970), 323–330.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Ch. 8 (Thm 8.8).

## Tags

classical regularity, convolution theorem, efficiency, Le Cam's third lemma, share estimation
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **A statistic and the score are jointly square integrable.** At an admissible grammar, on either
arm, at a share vector `m`, for statistics `ψ_a` of a derivation from `s` that are square integrable
under the law at `m`, every member of the joint family of the `ψ_a` and the score coordinates is
square integrable under that law. -/
theorem memLp_sumElim_score (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : G.IsShareVector m) {κ : Type*} {ψ : G.Derivation s → κ → ℝ}
    (hL2 : ∀ a, MemLp (fun t => ψ t a) 2 (G.shareLaw cut γ m s)) (k : κ ⊕ G.CoordIdx) :
    MemLp (Sum.elim (fun a t => ψ t a) (fun b t => G.score cut γ m t b) k) 2
      (G.shareLaw cut γ m s) := by
  rcases k with a | b
  · exact hL2 a
  · exact memLp_score hadm cut hm b

/-- **The scaled error and the normalised score sum are jointly asymptotically Gaussian.** At an
admissible grammar, on either arm, along a data sample at a share vector `m`, for an estimator whose
scaled coordinate error differs from `n^{-1/2} Σ_{i<n} ψ(τ_i)` by a term tending to zero in
probability, `ψ` centred and square integrable: under the n-sample law at `m`, the pair (scaled
error, normalised score sum) converges in law to the pair of block projections of the centred
Gaussian with the joint covariance of `ψ` and the score (bounded continuous test functions). -/
theorem tendsto_integral_error_score_localSampleLaw_zero (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    {est : ∀ n : ℕ, (Fin n → G.Derivation s) → G.ProdFun}
    {ψ : G.Derivation s → G.CoordIdx → ℝ}
    (hL2 : ∀ a, MemLp (fun t => ψ t a) 2 (G.shareLaw cut γ mstar s))
    (hmean : ∀ a, ∫ t, ψ t a ∂G.shareLaw cut γ mstar s = 0)
    (hAL : TendstoInMeasure P
      (fun (n : ℕ) ω =>
        Real.sqrt n • (G.simplexCoords (est n fun i => τ i ω) - G.simplexCoords mstar)
          - (Real.sqrt n)⁻¹ • ∑ i : Fin n, ψ (τ i ω))
      atTop 0)
    (f : EuclideanSpace ℝ G.CoordIdx × EuclideanSpace ℝ G.CoordIdx →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ x,
        f (WithLp.toLp 2 (Real.sqrt n • (G.simplexCoords (est n x) - G.simplexCoords mstar)),
          (Real.sqrt n)⁻¹ • ∑ i, vecLp (fun b t => G.score cut γ mstar t b) (x i))
        ∂G.localSampleLaw cut γ mstar s 0 n) atTop
      (𝓝 (∫ z, f z ∂(multivariateGaussian 0 (ProbabilityTheory.covMatrix
          (Sum.elim (fun a t => ψ t a) (fun b t => G.score cut γ mstar t b))
          (G.shareLaw cut γ mstar s))).map
        (fun z : EuclideanSpace ℝ (G.CoordIdx ⊕ G.CoordIdx) =>
          (WithLp.toLp 2 (fun a => WithLp.ofLp z (Sum.inl a)),
            WithLp.toLp 2 (fun b => WithLp.ofLp z (Sum.inr b)))))) := by
  classical
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  set μ := G.shareLaw cut γ mstar s with hμ
  set XJ : G.CoordIdx ⊕ G.CoordIdx → G.Derivation s → ℝ :=
    Sum.elim (fun a t => ψ t a) (fun b t => G.score cut γ mstar t b) with hXJ
  have hXJm : ∀ k, MemLp (XJ k) 2 μ := memLp_sumElim_score hadm cut hmstar hL2
  have hXJ0 : ∀ k, ∫ t, XJ k t ∂μ = 0 := by
    rintro (a | b)
    · exact hmean a
    · exact integral_score hadm cut hmstar b
  set SJ := ProbabilityTheory.covMatrix XJ μ with hSJ
  set split : EuclideanSpace ℝ (G.CoordIdx ⊕ G.CoordIdx) →
      EuclideanSpace ℝ G.CoordIdx × EuclideanSpace ℝ G.CoordIdx :=
    fun z => (WithLp.toLp 2 (fun a => WithLp.ofLp z (Sum.inl a)),
      WithLp.toLp 2 (fun b => WithLp.ofLp z (Sum.inr b))) with hsplit
  have hsplitc : Continuous split := continuous_toLp_sumInl_toLp_sumInr
  have hclt := hdata.tendstoInDistribution_sum_vecLp hXJm hXJ0
  have hJ := hclt.continuous_comp hsplitc
  set Xs : G.CoordIdx → G.Derivation s → ℝ := fun b t => G.score cut γ mstar t b with hXs
  set X : ∀ n : ℕ, (Fin n → G.Derivation s) → EuclideanSpace ℝ G.CoordIdx :=
    fun n x => WithLp.toLp 2 (Real.sqrt n • (G.simplexCoords (est n x) - G.simplexCoords mstar))
    with hX
  have hsplitS : ∀ (n : ℕ) ω,
      split ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, vecLp XJ (τ i ω))
        = (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, ψ (τ i ω)),
          (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, vecLp Xs (τ i ω)) := by
    intro n ω
    refine Prod.ext (PiLp.ext fun a => ?_) (PiLp.ext fun b => ?_)
    · simp [hsplit, hXJ, vecLp, Finset.sum_apply]
    · simp [hsplit, hXJ, hXs, vecLp, Finset.sum_apply]
  have hτm : ∀ i, AEMeasurable (τ i) P := fun i => (hdata.hasLaw i).aemeasurable
  have hmeasY : ∀ n : ℕ, AEMeasurable (fun ω => (X n (fun i => τ i ω),
      (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, vecLp Xs (τ i ω))) P := by
    intro n
    have h1 := Finset.aemeasurable_sum (Finset.range n) fun i (_ : i ∈ Finset.range n) =>
      (Measurable.of_discrete (f := vecLp Xs)).comp_aemeasurable (hτm i)
    have hfun : (∑ i ∈ Finset.range n, (vecLp Xs ∘ τ i))
        = fun ω => ∑ i ∈ Finset.range n, vecLp Xs (τ i ω) := by
      funext ω; simp [Finset.sum_apply]
    rw [hfun] at h1
    exact AEMeasurable.prodMk ((Measurable.of_discrete (f := X n)).comp_aemeasurable
      (aemeasurable_pi_lambda _ fun i => hτm i))
      ((measurable_const_smul (Real.sqrt n)⁻¹).comp_aemeasurable h1)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ v : G.CoordIdx → ℝ, ‖WithLp.toLp 2 v‖ ≤ K * ‖v‖ := by
    obtain ⟨K0, hlip⟩ : ∃ K0 : NNReal, LipschitzWith K0
        (WithLp.toLp 2 : (G.CoordIdx → ℝ) → EuclideanSpace ℝ G.CoordIdx) :=
      ⟨_, PiLp.lipschitzWith_toLp 2 (fun _ : G.CoordIdx => ℝ)⟩
    refine ⟨(K0 : ℝ) + 1, by positivity, fun v => (hlip.norm_le_mul (by simp) v).trans ?_⟩
    gcongr
    linarith
  have hpair : TendstoInDistribution (fun (n : ℕ) ω => (X n (fun i => τ i ω),
      (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, vecLp Xs (τ i ω))) atTop split
      (fun _ => P) (multivariateGaussian 0 SJ) := by
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hJ ?_ hmeasY
    rw [tendstoInMeasure_iff_norm] at hAL ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hAL (ε / K) (div_pos hε hK.1)) (fun n => bot_le) (fun n => measure_mono ?_)
    intro ω hω
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Function.comp_apply, Pi.zero_apply,
      sub_zero] at hω ⊢
    rw [hsplitS n ω, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _)] at hω
    have heq : X n (fun i => τ i ω)
        - WithLp.toLp 2 ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, ψ (τ i ω))
        = WithLp.toLp 2 (Real.sqrt n • (G.simplexCoords (est n fun i => τ i ω)
          - G.simplexCoords mstar) - (Real.sqrt n)⁻¹ • ∑ i : Fin n, ψ (τ i ω)) := by
      rw [hX, ← WithLp.toLp_sub, Fin.sum_univ_eq_sum_range (fun i => ψ (τ i ω))]
    rw [heq] at hω
    rw [div_le_iff₀ hK.1, mul_comm]
    exact hω.trans (hK.2 _)
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hpair.tendsto f
  simp only [ProbabilityMeasure.coe_mk] at h1
  refine h1.congr fun n => ?_
  rw [hdata.integral_localSampleLaw_zero cut hmstar.2,
    integral_map (hpair.forall_aemeasurable n) f.continuous.aestronglyMeasurable]
  congr 1
  funext ω
  rw [Fin.sum_univ_eq_sum_range (fun i => vecLp Xs (τ i ω)) n]

/-- **Le Cam's third lemma for an asymptotically linear share estimator.** At a share vector
`m_true` of an admissible grammar, on either arm, along a data sample at `m_true`: if an estimator
`T_n` has a centred and square integrable influence function `ψ` with
`√n·(ϑ(T_n) − ϑ(m_true)) − n^{-1/2}·Σ_{i<n} ψ(τ_i) → 0` in probability, then for every direction h,
under the local n-sample laws in direction h, `√n·(ϑ(T_n) − ϑ(m_true)) − h` converges in law
(bounded continuous test functions) to the Gaussian with mean `(𝔼[ψℓ̇ᵀ] − Id)·h` and covariance
`Cov ψ`. Here `ϑ` reads the local share coordinates and `ℓ̇` is the score at `m_true`. -/
theorem tendsto_localSampleLaw_of_asymptoticallyLinear (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    {est : ∀ n : ℕ, (Fin n → G.Derivation s) → G.ProdFun}
    {ψ : G.Derivation s → G.CoordIdx → ℝ}
    (hL2 : ∀ a, MemLp (fun t => ψ t a) 2 (G.shareLaw cut γ mstar s))
    (hmean : ∀ a, ∫ t, ψ t a ∂G.shareLaw cut γ mstar s = 0)
    (hAL : TendstoInMeasure P
      (fun (n : ℕ) ω =>
        Real.sqrt n • (G.simplexCoords (est n fun i => τ i ω) - G.simplexCoords mstar)
          - (Real.sqrt n)⁻¹ • ∑ i : Fin n, ψ (τ i ω))
      atTop 0)
    (h : G.CoordIdx → ℝ) (g : (G.CoordIdx → ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, g (Real.sqrt n • (G.simplexCoords (est n x)
        - G.simplexCoords mstar) - h) ∂G.localSampleLaw cut γ mstar s h n) atTop
      (𝓝 (∫ y, g y ∂((multivariateGaussian (WithLp.toLp 2
        (((Matrix.of fun a b => ∫ t, ψ t a * G.score cut γ mstar t b ∂G.shareLaw cut γ mstar s)
          - 1).mulVec h)) (G.limitCovariance cut γ mstar s ψ)).map WithLp.ofLp))) := by
  classical
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  set μ := G.shareLaw cut γ mstar s with hμ
  set XJ : G.CoordIdx ⊕ G.CoordIdx → G.Derivation s → ℝ :=
    Sum.elim (fun a t => ψ t a) (fun b t => G.score cut γ mstar t b) with hXJ
  have hXJm : ∀ k, MemLp (XJ k) 2 μ := memLp_sumElim_score hadm cut hmstar hL2
  set SJ := ProbabilityTheory.covMatrix XJ μ with hSJ
  have hSJpsd : SJ.PosSemidef := ProbabilityTheory.posSemidef_covMatrix hXJm
  set C : Matrix G.CoordIdx G.CoordIdx ℝ :=
    Matrix.of fun a b => ∫ t, ψ t a * G.score cut γ mstar t b ∂μ with hC
  -- the blocks of the joint covariance
  have hSJlr : ∀ a b, SJ (Sum.inl a) (Sum.inr b) = C a b := by
    intro a b
    simp only [hSJ, covMatrix_apply, hXJ, Sum.elim_inl, Sum.elim_inr, hC]
    rw [covariance_eq_sub (hL2 a) (memLp_score hadm cut hmstar b), hmean a, zero_mul, sub_zero]
    rfl
  have hSJrr : ∀ b b', SJ (Sum.inr b) (Sum.inr b') = G.fisherInfo cut γ mstar s b b' := by
    intro b b'
    rw [← covMatrix_score hadm cut hmstar]
    rfl
  -- the joint central limit theorem, read as a pair
  set split : EuclideanSpace ℝ (G.CoordIdx ⊕ G.CoordIdx) →
      EuclideanSpace ℝ G.CoordIdx × EuclideanSpace ℝ G.CoordIdx :=
    fun z => (WithLp.toLp 2 (fun a => WithLp.ofLp z (Sum.inl a)),
      WithLp.toLp 2 (fun b => WithLp.ofLp z (Sum.inr b))) with hsplit
  have hsplitc : Continuous split := continuous_toLp_sumInl_toLp_sumInr
  set Xs : G.CoordIdx → G.Derivation s → ℝ := fun b t => G.score cut γ mstar t b with hXs
  set X : ∀ n : ℕ, (Fin n → G.Derivation s) → EuclideanSpace ℝ G.CoordIdx :=
    fun n x => WithLp.toLp 2 (Real.sqrt n • (G.simplexCoords (est n x) - G.simplexCoords mstar))
    with hX
  -- the joint law under the n-sample law at `m_true`
  have hLAN := isLocallyAsymptoticallyNormal_localSampleLaw (s := s) hadm cut hmstar
  have := hLAN.isProbabilityMeasure_zero
  have : IsProbabilityMeasure ((multivariateGaussian 0 SJ).map split) :=
    Measure.isProbabilityMeasure_map hsplitc.aemeasurable
  have hconv : ∀ f : EuclideanSpace ℝ G.CoordIdx × EuclideanSpace ℝ G.CoordIdx →ᵇ ℝ,
      Tendsto (fun n : ℕ => ∫ x, f (X n x, (Real.sqrt n)⁻¹ • ∑ i, vecLp Xs (x i))
        ∂G.localSampleLaw cut γ mstar s (WithLp.ofLp (0 : EuclideanSpace ℝ G.CoordIdx)) n) atTop
        (𝓝 (∫ z, f z ∂(multivariateGaussian 0 SJ).map split)) := fun f =>
    tendsto_integral_error_score_localSampleLaw_zero hadm cut hmstar hdata hL2 hmean hAL f
  -- the joint law with the log-likelihood ratio (local asymptotic normality)
  set H : EuclideanSpace ℝ G.CoordIdx := WithLp.toLp 2 h with hH
  have hA := hLAN.tendsto_integral_prod_logRatio (S := X)
    (fun n => Measurable.of_discrete.aemeasurable) (φ := fun n => n) tendsto_id hconv H
  -- the log-likelihood ratio is a linear functional of the joint Gaussian
  set bJ : EuclideanSpace ℝ (G.CoordIdx ⊕ G.CoordIdx) := WithLp.toLp 2 (Sum.elim 0 h) with hbJ
  have hinner : ∀ z, inner ℝ (split z).2 H = inner ℝ z bJ := by
    intro z
    simp [hsplit, hbJ, hH, PiLp.inner_apply, Fintype.sum_sum_type]
  have hquad : h ⬝ᵥ (G.fisherInfo cut γ mstar s).mulVec h
      = WithLp.ofLp bJ ⬝ᵥ SJ.mulVec (WithLp.ofLp bJ) := by
    simp [hbJ, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, hSJrr]
  -- Le Cam's third lemma, Gaussian form, at a test function shifted by the direction
  set g' : EuclideanSpace ℝ G.CoordIdx →ᵇ ℝ :=
    g.compContinuous ⟨fun y => WithLp.ofLp (y - H), by fun_prop⟩ with hg'
  have hM := tendsto_integral_withDensity_exp_of_tendsto_integral_gaussian
    (P := fun n : ℕ =>
      G.localSampleLaw cut γ mstar s (WithLp.ofLp (0 : EuclideanSpace ℝ G.CoordIdx)) n)
    (Q := fun n : ℕ => G.localSampleLaw cut γ mstar s h n) (l := atTop) hSJpsd bJ
    (f := fun y => (split y).1) (continuous_fst.comp hsplitc) (X := X)
    (Λ := fun n => G.localLogRatio cut γ mstar s h n)
    (fun n => Measurable.of_discrete.aemeasurable) (fun n => Measurable.of_discrete.aemeasurable)
    (hLAN.eventually_eq_withDensity H)
    (eventually_isProbabilityMeasure_localSampleLaw hadm cut hmstar h) (fun F => by
      have := hA F
      rw [integral_map hsplitc.aemeasurable (by fun_prop)] at this
      refine this.trans (le_of_eq (congrArg nhds
        (integral_congr_ae (Eventually.of_forall fun z => ?_))))
      simp only [hH, WithLp.ofLp_toLp, hquad]
      rw [← hH, hinner]) g'
  have hlhs : ∀ (n : ℕ) (x : Fin n → G.Derivation s), g' (X n x)
      = g (Real.sqrt n • (G.simplexCoords (est n x) - G.simplexCoords mstar) - h) := by
    intro n x
    simp [hg', hX, hH]
  -- the tilted Gaussian, read through the scaled error minus the direction
  set mJ : EuclideanSpace ℝ (G.CoordIdx ⊕ G.CoordIdx) := WithLp.toLp 2 (SJ.mulVec (WithLp.ofLp bJ))
    with hmJ
  have hlaw : (multivariateGaussian mJ SJ).map (fun z => (split z).1 - H)
      = multivariateGaussian (WithLp.toLp 2 ((C - 1).mulVec h))
          (G.limitCovariance cut γ mstar s ψ) := by
    refine (map_fst_sub_multivariateGaussian hSJpsd mJ H).trans ?_
    congr 1
    refine PiLp.ext fun a => ?_
    simp only [hmJ, hH, hbJ, PiLp.sub_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, hSJlr, Matrix.sub_apply, Matrix.one_apply, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  have hT : Measurable (fun z => (split z).1 - H) :=
    ((continuous_fst.comp hsplitc).sub continuous_const).measurable
  have hlimit : ∫ y, g' (split y).1 ∂(multivariateGaussian mJ SJ)
      = ∫ y, g y ∂((multivariateGaussian (WithLp.toLp 2 ((C - 1).mulVec h))
          (G.limitCovariance cut γ mstar s ψ)).map WithLp.ofLp) := by
    have hgc : Continuous (fun y : EuclideanSpace ℝ G.CoordIdx => g (WithLp.ofLp y)) :=
      g.continuous.comp (PiLp.continuous_ofLp 2 _)
    rw [← hlaw, integral_map (PiLp.continuous_ofLp 2 _).aemeasurable
      g.continuous.aestronglyMeasurable, integral_map hT.aemeasurable hgc.aestronglyMeasurable]
    rfl
  rw [hlimit] at hM
  refine hM.congr fun n => ?_
  exact integral_congr_ae (Eventually.of_forall fun x => hlhs n x)

/-- **Classical regularity and regularity in derivative form agree for an asymptotically linear
estimator.** At a share vector `m_true` of an admissible grammar, on either arm, along a data sample
at `m_true`, for an estimator asymptotically linear with a centred and square integrable influence
function `ψ`: every limit law L of classical regularity forces `IsRAL` and is `𝒩(0, Cov ψ)`; and
`IsRAL` gives classical regularity with limit law `𝒩(0, Cov ψ)`. -/
theorem isClassicallyRegular_iff_isRAL (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    {est : ∀ n : ℕ, (Fin n → G.Derivation s) → G.ProdFun}
    {ψ : G.Derivation s → G.CoordIdx → ℝ}
    (hL2 : ∀ a, MemLp (fun t => ψ t a) 2 (G.shareLaw cut γ mstar s))
    (hmean : ∀ a, ∫ t, ψ t a ∂G.shareLaw cut γ mstar s = 0)
    (hAL : TendstoInMeasure P
      (fun (n : ℕ) ω =>
        Real.sqrt n • (G.simplexCoords (est n fun i => τ i ω) - G.simplexCoords mstar)
          - (Real.sqrt n)⁻¹ • ∑ i : Fin n, ψ (τ i ω))
      atTop 0) :
    (∀ L : Measure (G.CoordIdx → ℝ), G.IsClassicallyRegular cut γ mstar s est L →
      G.IsRAL P τ cut γ mstar est ψ ∧
        L = (multivariateGaussian 0 (G.limitCovariance cut γ mstar s ψ)).map WithLp.ofLp) ∧
    (G.IsRAL P τ cut γ mstar est ψ →
      G.IsClassicallyRegular cut γ mstar s est
        ((multivariateGaussian 0 (G.limitCovariance cut γ mstar s ψ)).map WithLp.ofLp)) := by
  classical
  set Cm : Matrix G.CoordIdx G.CoordIdx ℝ := Matrix.of fun a b =>
    ∫ t, ψ t a * G.score cut γ mstar t b ∂G.shareLaw cut γ mstar s with hCm
  set Spsi := G.limitCovariance cut γ mstar s ψ with hSpsi
  set Lh : (G.CoordIdx → ℝ) → Measure (G.CoordIdx → ℝ) := fun h =>
    (multivariateGaussian (WithLp.toLp 2 ((Cm - 1).mulVec h)) Spsi).map WithLp.ofLp with hLh
  have hLhprob : ∀ h, IsProbabilityMeasure (Lh h) := fun h =>
    Measure.isProbabilityMeasure_map (PiLp.continuous_ofLp 2 _).aemeasurable
  have hlim : ∀ h (g : (G.CoordIdx → ℝ) →ᵇ ℝ), Tendsto (fun n : ℕ => ∫ x, g (Real.sqrt n •
      (G.simplexCoords (est n x) - G.simplexCoords mstar) - h)
        ∂G.localSampleLaw cut γ mstar s h n) atTop (𝓝 (∫ y, g y ∂Lh h)) :=
    fun h g => tendsto_localSampleLaw_of_asymptoticallyLinear hadm cut hmstar hdata hL2 hmean
      hAL h g
  have hL0 : Lh 0 = (multivariateGaussian 0 Spsi).map WithLp.ofLp := by
    simp only [hLh, Matrix.mulVec_zero]
    rfl
  refine ⟨fun L hreg => ?_, fun hral => ?_⟩
  · have := hreg.isProbabilityMeasure
    have hLeq : ∀ h, L = Lh h := fun h =>
      ext_of_forall_integral_eq_of_IsFiniteMeasure fun g =>
        tendsto_nhds_unique (hreg.tendsto h g) (hlim h g)
    have hC1 : Cm = 1 := by
      ext a b
      have hb := (hLeq (Pi.single b 1)).symm.trans (hLeq 0)
      have hb' := congrArg (fun μ => μ.map (WithLp.toLp 2)) hb
      simp only [hLh, Measure.map_map (PiLp.continuous_toLp 2 _).measurable
        (PiLp.continuous_ofLp 2 _).measurable] at hb'
      have hid : (WithLp.toLp 2 ∘ WithLp.ofLp : EuclideanSpace ℝ G.CoordIdx → _) = id :=
        funext fun _ => rfl
      rw [hid, Measure.map_id, Measure.map_id] at hb'
      have hmeans := congrArg (fun μ => ∫ x, x ∂μ) hb'
      simp only [integral_id_multivariateGaussian, Matrix.mulVec_zero] at hmeans
      have := congrArg (fun v : EuclideanSpace ℝ G.CoordIdx => WithLp.ofLp v a) hmeans
      simp only [Matrix.mulVec_single_one, Pi.zero_apply] at this
      rw [← sub_eq_zero]
      simpa [Matrix.sub_apply] using this
    refine ⟨⟨hL2, hmean, hAL, fun a b => ?_⟩, (hLeq 0).trans hL0⟩
    have := congrArg (fun M : Matrix G.CoordIdx G.CoordIdx ℝ => M a b) hC1
    simpa [hCm, Matrix.one_apply] using this
  · have hC1 : Cm = 1 := by
      ext a b
      simpa [hCm, Matrix.one_apply] using hral.regular a b
    refine ⟨Measure.isProbabilityMeasure_map (PiLp.continuous_ofLp 2 _).aemeasurable,
      fun h g => ?_⟩
    have := hlim h g
    simp only [hLh, hC1, sub_self, Matrix.zero_mulVec] at this
    exact this

/-- **The plug-in estimate is classically regular with the efficient limit law.** At a share vector
`m_true` of an admissible grammar, on either arm, from any base shares, the plug-in estimate of the
unweighted corpus of the first n derivations is classically regular at `m_true` with limit law
`𝒩(0, I(m_true)⁻¹)`. -/
theorem plugIn_isClassicallyRegular (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    G.IsClassicallyRegular cut γ mstar s
      (fun _ t => cond cut ((Corpus.unweighted t).cutPlugInEstimate γ m0)
        ((Corpus.unweighted t).plugInEstimate γ m0))
      ((multivariateGaussian 0 (G.fisherInfo cut γ mstar s)⁻¹).map WithLp.ofLp) := by
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  obtain ⟨Ω, mΩ, P, τ, -, hlaw, hind, hP⟩ := exists_iid ℕ (G.shareLaw cut γ mstar s)
  have hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s) := ⟨hlaw, hind⟩
  have hral := plugIn_isRAL hadm cut hmstar m0 hdata
  have h := (isClassicallyRegular_iff_isRAL (ψ := G.efficientInfluence cut γ mstar s)
    (est := fun _ t => cond cut ((Corpus.unweighted t).cutPlugInEstimate γ m0)
      ((Corpus.unweighted t).plugInEstimate γ m0)) hadm cut hmstar hdata hral.memLp
    hral.integral_eq_zero hral.expansion).2 hral
  rwa [limitCovariance_efficientInfluence hadm cut hmstar] at h

/-- **Hájek's convolution theorem for the shares.** At a share vector `m_true` of an admissible
grammar, on either arm, the limit law of every estimator classically regular at `m_true` is
`𝒩(0, I(m_true)⁻¹)` convolved with a probability law, `I(m_true)` the Fisher information. -/
theorem exists_eq_conv_of_isClassicallyRegular (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) :
    ∀ (est : ∀ n : ℕ, (Fin n → G.Derivation s) → G.ProdFun) (L : Measure (G.CoordIdx → ℝ)),
      G.IsClassicallyRegular cut γ mstar s est L →
      ∃ M : Measure (G.CoordIdx → ℝ), IsProbabilityMeasure M ∧
        L = ((multivariateGaussian 0 (G.fisherInfo cut γ mstar s)⁻¹).map WithLp.ofLp) ∗ M := by
  classical
  intro est L hreg
  have := hreg.isProbabilityMeasure
  have hLE : IsProbabilityMeasure (L.map (WithLp.toLp 2)) :=
    Measure.isProbabilityMeasure_map (PiLp.continuous_toLp 2 _).aemeasurable
  -- the scaled error in Euclidean coordinates is regular for the identity matrix
  have hreg' : ∀ (H : EuclideanSpace ℝ G.CoordIdx) (f : EuclideanSpace ℝ G.CoordIdx →ᵇ ℝ),
      Tendsto (fun n : ℕ => ∫ x, f (WithLp.toLp 2 (Real.sqrt n • (G.simplexCoords (est n x)
        - G.simplexCoords mstar)) - WithLp.toLp 2 ((1 : Matrix G.CoordIdx G.CoordIdx ℝ).mulVec
          (WithLp.ofLp H))) ∂G.localSampleLaw cut γ mstar s (WithLp.ofLp H) n) atTop
        (𝓝 (∫ y, f y ∂L.map (WithLp.toLp 2))) := by
    intro H f
    have := hreg.tendsto (WithLp.ofLp H)
      (f.compContinuous ⟨WithLp.toLp 2, PiLp.continuous_toLp 2 _⟩)
    rw [integral_map (PiLp.continuous_toLp 2 _).aemeasurable f.continuous.aestronglyMeasurable]
    refine this.congr fun n => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [Matrix.one_mulVec]
  obtain ⟨M, hM, hLM⟩ := (isLocallyAsymptoticallyNormal_localSampleLaw (s := s) hadm cut
    hmstar).exists_eq_conv 1 (fun n => Measurable.of_discrete.aemeasurable) hreg'
  refine ⟨M.map WithLp.ofLp,
    Measure.isProbabilityMeasure_map (PiLp.continuous_ofLp 2 _).aemeasurable, ?_⟩
  have hL : L = (L.map (WithLp.toLp 2)).map WithLp.ofLp := by
    rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
    have hid : (WithLp.ofLp ∘ WithLp.toLp 2 : (G.CoordIdx → ℝ) → G.CoordIdx → ℝ) = id :=
      funext fun _ => rfl
    rw [hid, Measure.map_id]
  rw [hL, hLM, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have := Measure.map_conv_continuousLinearMap (μ := multivariateGaussian 0
    (G.fisherInfo cut γ mstar s)⁻¹) (ν := M)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : G.CoordIdx => ℝ)).toContinuousLinearMap
  simpa [PiLp.coe_continuousLinearEquiv] using this

end Skeleton

end PricedGrammars
