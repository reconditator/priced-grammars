/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PricedGrammars.Classical.Probability.CovarianceMatrix
public import PricedGrammars.Classical.Probability.HajekConvolution
public import PricedGrammars.Estimation.ClassicalRegularity
public import PricedGrammars.Estimation.CountShareDifferentiability
import Mathlib.Probability.HasLawExists
import PricedGrammars.Classical.Calculus.LogExpansion
import PricedGrammars.Classical.Probability.GaussianTilt
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Local asymptotic normality of the derivation sample

At a share vector `m_true` of an admissible grammar, on either arm, the local n-sample laws (n
independent derivations at the shares moved by `h/√n` in local coordinates) are compared with the
n-sample law at `m_true` through their exact likelihood ratio, which is linear in the production
counts. This file proves that these laws form a locally asymptotically normal sequence of
experiments in the sense of `ProbabilityTheory.IsLocallyAsymptoticallyNormal`, with the
normalised score sum as central sequence and the Fisher information `I(m_true)` as information. Le
Cam's third lemma and Hájek's convolution theorem then apply in their textbook form
(`PricedGrammars.Classical.Probability.LeCamThird`,
`PricedGrammars.Classical.Probability.HajekConvolution`).

## Main definitions

* `Skeleton.localLogRatio` — the log-likelihood ratio of the local n-sample law against the
  n-sample law at `m_true`, at a sample.

## Main results

* `Skeleton.shareLaw_singleton` — the mass of one derivation under the law at a share vector
  is `exp` of its log-likelihood.
* `Skeleton.localSampleLaw_eq_withDensity` — when the local shares are a share vector, the
  local n-sample law is the n-sample law at `m_true` with density `exp` of the log-likelihood
  ratio.
* `Skeleton.IsDataSample.map_prefix_eq_pi` — the first n draws of a data sample have the
  product law; `Skeleton.IsDataSample.integral_localSampleLaw_zero` and
  `Skeleton.IsDataSample.localSampleLaw_zero_apply` read integrals and masses under the
  n-sample law at `m_true` along a data sample.
* `Skeleton.tendsto_sum_meanPerTreeStats_logRatio_div_sq` — along the line `ϑ(m_true) + t·h`, the
  sum over productions of the mean count at `m_true` times the log ratio of the drawn rows, minus
  its first-order term in `t`, divided by `t²`, tends to `−hᵀI(m_true)h/2` as `t → 0`, `t ≠ 0`.
* `Skeleton.tendstoInMeasure_localLogRatio` — the quadratic expansion: along a data sample
  at `m_true`, the log-likelihood ratio minus `hᵀ` times the normalised score sum tends to
  `−hᵀI(m_true)h/2` in probability.
* `Skeleton.IsDataSample.tendstoInDistribution_sum_vecLp` — the multivariate central limit
  theorem for centred square-integrable statistics of a data sample.
* `Skeleton.covMatrix_score` — the covariance matrix of the score is the Fisher information.
* `Skeleton.isLocallyAsymptoticallyNormal_localSampleLaw` — **local asymptotic
  normality**: the local n-sample laws, with the log-likelihood ratios `localLogRatio`, the
  normalised score sums and the Fisher information, are LAN.

## Modeling decisions

* **The alternative moves the shares, never the law.** The local laws are those of the sibling
  `PricedGrammars.Estimation.ClassicalRegularity`: the pricing output at the shares
  `coordShares (ϑ(m_true) + h/√n)`. The likelihood ratio compares two such outputs.
* **Exact likelihood ratio.** The ratio is computed exactly from the counts (`prob_eq_exp_sum`); it
  is a density only when the local shares are a share vector, which holds for all large n.
* **Directions in Euclidean coordinates.** The LAN statement indexes the local laws by
  `h : EuclideanSpace ℝ CoordIdx`, read back to coordinates by `WithLp.ofLp`; the central
  sequence is the normalised sum of the score vectors over the sample.
* **Only one derivative of the chart is used.** The second-order term of the expansion comes from
  `log (1 + r) = r − r²/2 + O(r³)` and from the rows staying proper along the line, so the
  first derivative of the drawn rows in the local coordinates suffices.
* **Data samples.** The expansion is proved along a data sample `τ` at `m_true` (independent draws
  from the law at `m_true`); its first n draws have the n-sample law at `m_true`. The LAN statement
  does not mention a data sample: one is built in the proof (Mathlib's `exists_iid`).
* **Counts.** The production counts of a derivation are `Derivation.useCount`, read as reals; the
  per-tree statistics `perTreeStats` are the same counts.

## Scope

* The density of the local n-sample law, the quadratic expansion, the covariance of the score and
  local asymptotic normality are at a share vector `m_true` of an admissible grammar, on either arm.
* The quadratic expansion along a data sample is stated in probability, not almost surely.
* Nothing here identifies the limit law of any particular estimator.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Ch. 7.

## Tags

local asymptotic normality, likelihood ratio, Fisher information, score
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **The mass of one derivation** under the law at a share vector of an admissible grammar, on
either arm, is `exp` of its log-likelihood. -/
theorem shareLaw_singleton (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : G.IsShareVector m) (τ : G.Derivation s) :
    G.shareLaw cut γ m s {τ} = ENNReal.ofReal (Real.exp (G.shareLogLik cut γ m τ)) := by
  classical
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm cut hm
  rw [G.shareLaw_of_isProperLaw cut γ m s hQ, RootConditioning.derivationMeasure_singleton G hQ hsub
      τ,
    prob_eq_exp_sum hpos, shareLogLik_eq, logLik_eq, pathStat_eq_sum_useCount]

variable (G) in
/-- **The log-likelihood ratio of the local sample**: at shares m, a direction h and a size
n, the sum over the sample of the log-likelihood at the local shares `localShares m h n` minus
the log-likelihood at m (`Real.log` conventions). -/
noncomputable def localLogRatio (cut : Bool) (γ m : G.ProdFun) (s : V) (h : G.CoordIdx → ℝ)
    (n : ℕ) (x : Fin n → G.Derivation s) : ℝ :=
  ∑ i, (G.shareLogLik cut γ (G.localShares m h n) (x i) - G.shareLogLik cut γ m (x i))

/-- **The local sample law has a density.** At a share vector m of an admissible grammar, on
either arm, when the local shares are a share vector the local n-sample law is the n-sample law
at m with density `exp` of the log-likelihood ratio. -/
theorem localSampleLaw_eq_withDensity (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : G.ProdFun} (hm : G.IsShareVector m) {h : G.CoordIdx → ℝ} {n : ℕ}
    (hn : G.IsShareVector (G.localShares m h n)) :
    G.localSampleLaw cut γ m s h n = (Measure.pi fun _ : Fin n => G.shareLaw cut γ m s).withDensity
      fun x => ENNReal.ofReal (Real.exp (G.localLogRatio cut γ m s h n x)) := by
  have := isProbabilityMeasure_shareLaw hadm cut hm s
  have := isProbabilityMeasure_shareLaw hadm cut hn s
  refine Measure.ext_iff_singleton.2 fun x => ?_
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton, localSampleLaw_eq,
    Measure.pi_singleton, Measure.pi_singleton]
  simp only [shareLaw_singleton hadm cut hn, shareLaw_singleton hadm cut hm]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, localLogRatio, Real.exp_sum,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.exp_add, sub_add_cancel]

omit [DecidableEq V] in
/-- **The first n draws of a data sample** have the n-fold product law. -/
theorem IsDataSample.map_prefix_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → G.Derivation s} {μ : Measure (G.Derivation s)}
    (hdata : G.IsDataSample P τ μ) (n : ℕ) :
    P.map (fun ω (i : Fin n) => τ i ω) = Measure.pi fun _ : Fin n => μ := by
  have hind : iIndepFun (fun i : Fin n => τ i) P := hdata.indep.precomp Fin.val_injective
  rw [hind.map_fun_eq_pi_map fun i : Fin n => (hdata.hasLaw i.1).aemeasurable]
  congr 1
  funext i
  exact (hdata.hasLaw i.1).map_eq

/-- **The drawn rows along a line** through the coordinates of a share vector of an admissible
grammar have, on either arm, at the share vector, the derivative given by the chart differential in
local coordinates. -/
theorem hasDerivAt_drawnChart_line (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : G.IsShareVector m) (h : G.CoordIdx → ℝ) (a : Σ R : V, G.Production R) :
    HasDerivAt
      (fun t : ℝ => G.drawnChart cut γ (G.coordShares (G.simplexCoords m + t • h)) a.1 a.2)
      ((G.chartCoordJacobian cut γ m).mulVec h a) 0 := by
  have hline : HasDerivAt (fun t : ℝ => G.simplexCoords m + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add (G.simplexCoords m)
  have hΦ := (differentiableAt_drawnChart_coordShares hadm cut hm).hasFDerivAt
  have hc := hΦ.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [chartCoordJacobian_mulVec]
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 hc a.1) a.2

omit [DecidableEq V] in
/-- Along a line through the coordinates of a share vector, the shares of the coordinates are a
share vector near the share vector. -/
theorem eventually_isShareVector_line {m : G.ProdFun} (hm : G.IsShareVector m)
    (h : G.CoordIdx → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), G.IsShareVector (G.coordShares (G.simplexCoords m + t • h)) := by
  have hc : Tendsto (fun t : ℝ => G.simplexCoords m + t • h) (𝓝 0) (𝓝 (G.simplexCoords m)) := by
    have hcont : Continuous (fun t : ℝ => G.simplexCoords m + t • h) := by fun_prop
    simpa using hcont.tendsto 0
  exact hc.eventually (eventually_isShareVector_coordShares hm)

/-- **The expected log-likelihood ratio of one derivation is quadratic to second order.** At a share
vector m of an admissible grammar, on either arm, along the line `ϑ(m) + t·h`,
`Σ_a 𝔼[cnt(a)]·(log P_t(a) − log P(a) − t·(Dχh)(a)/P(a)) = −t²·hᵀI(m)h/2 + o(t²)` as `t → 0`, with
`P_t` the drawn rows at the shares of `ϑ(m) + t·h`, `P` those at `m`, `Dχ` the chart differential in
local coordinates and `I(m)` the Fisher information. -/
theorem tendsto_sum_meanPerTreeStats_logRatio_div_sq (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : G.ProdFun} (hm : G.IsShareVector m) (h : G.CoordIdx → ℝ) :
    Tendsto (fun t : ℝ => (∑ a : Σ R : V, G.Production R, meanPerTreeStats cut γ m s (Sum.inl a) *
        (Real.log (G.drawnChart cut γ (G.coordShares (G.simplexCoords m + t • h)) a.1 a.2)
          - Real.log (G.drawnChart cut γ m a.1 a.2)
          - t * ((G.chartCoordJacobian cut γ m).mulVec h a / G.drawnChart cut γ m a.1 a.2)))
        / t ^ 2)
      (𝓝[≠] 0) (𝓝 (-(h ⬝ᵥ (G.fisherInfo cut γ m s).mulVec h) / 2)) := by
  classical
  set Q := G.drawnChart cut γ m with hQdef
  set J := G.chartCoordJacobian cut γ m with hJ
  set v := G.drawnTreeLawVisitation cut γ m s with hv
  set q : ℝ → G.ProdFun := fun t => G.drawnChart cut γ (G.coordShares (G.simplexCoords m + t • h))
    with hq
  obtain ⟨hQp, hQpos, -⟩ := drawnChart_safe hadm cut hm
  have hq0 : q 0 = Q := by simp [hq, hQdef, coordShares_simplexCoords hm.2]
  have hμ : ∀ a : Σ R : V, G.Production R, meanPerTreeStats cut γ m s (Sum.inl a) = v a.1 * Q a.1
      a.2 :=
    fun a => meanPerTreeStats_inl_eq hadm cut hm a
  -- the score directions sum to zero on every rule
  have hsumD : ∀ R : V, ∑ p : G.Production R, J.mulVec h ⟨R, p⟩ = 0 := by
    intro R
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_mul, sum_chartCoordJacobian hadm cut hm R b, zero_mul]
  -- the information form
  have hI : h ⬝ᵥ (G.fisherInfo cut γ m s).mulVec h
      = ∑ a : Σ R : V, G.Production R, v a.1 * (J.mulVec h a) ^ 2 / Q a.1 a.2 := by
    rw [fisherInfo_eq_chartCoordJacobian hadm cut hm, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, outputFisher_eq]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hJ, ← hv, ← hQdef]
    ring
  -- along the line the rows are proper and positive near zero
  have hev := eventually_isShareVector_line hm h
  have hevQ : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ R (p : G.Production R), 0 < q t R p) ∧
      ∀ R, ∑ p : G.Production R, q t R p = 1 := by
    filter_upwards [hev] with t ht
    exact ⟨(drawnChart_safe hadm cut ht).2.1, fun R => (drawnChart_safe hadm cut ht).1.2 R⟩
  have hevQ' := nhdsWithin_le_nhds hevQ (s := {(0 : ℝ)}ᶜ)
  -- the relative increments of the rows
  set r : (Σ R : V, G.Production R) → ℝ → ℝ := fun a t => q t a.1 a.2 / Q a.1 a.2 - 1 with hr
  have hder : ∀ a : Σ R : V, G.Production R, HasDerivAt (fun t => q t a.1 a.2) (J.mulVec h a) 0 :=
    fun a => hasDerivAt_drawnChart_line hadm cut hm h a
  have hrt : ∀ a : Σ R : V, G.Production R,
      Tendsto (fun t => r a t / t) (𝓝[≠] 0) (𝓝 (J.mulVec h a / Q a.1 a.2)) := by
    intro a
    have hs := (hder a).tendsto_slope_zero
    have hs' := hs.div_const (Q a.1 a.2)
    refine hs'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [hr, zero_add, smul_eq_mul, hq0]
    have : Q a.1 a.2 ≠ 0 := (hQpos a.1 a.2).ne'
    field_simp
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Σ R : V, G.Production R)) fun a _ =>
    (Real.tendsto_log_one_add_sub_div_sq (hrt a)).const_mul (v a.1 * Q a.1 a.2)
  have hval : ∑ a : Σ R : V, G.Production R, v a.1 * Q a.1 a.2 * (-(J.mulVec h a / Q a.1 a.2) ^ 2
      / 2)
      = -(h ⬝ᵥ (G.fisherInfo cut γ m s).mulVec h) / 2 := by
    rw [hI, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : Q a.1 a.2 ≠ 0 := (hQpos a.1 a.2).ne'
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hevQ'] with t ⟨hpos, hone⟩
  -- the linear parts vanish: the rows stay proper and the score is centred
  have hlin : ∑ a : Σ R : V, G.Production R, v a.1 * Q a.1 a.2 * r a t = 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun R _ => ?_
    have h1 : ∀ p : G.Production R, v R * Q R p * r ⟨R, p⟩ t = v R * (q t R p - Q R p) := by
      intro p
      simp only [hr]
      have : Q R p ≠ 0 := (hQpos R p).ne'
      field_simp
    rw [Finset.sum_congr rfl fun p _ => h1 p, ← Finset.mul_sum, Finset.sum_sub_distrib, hone R,
      hQp.2 R, sub_self, mul_zero]
  have hcent : ∑ a : Σ R : V, G.Production R, v a.1 * Q a.1 a.2 * (J.mulVec h a / Q a.1 a.2) = 0
      := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun R _ => ?_
    have h1 : ∀ p : G.Production R, v R * Q R p * (J.mulVec h ⟨R, p⟩ / Q R p)
        = v R * J.mulVec h ⟨R, p⟩ := by
      intro p
      have : Q R p ≠ 0 := (hQpos R p).ne'
      field_simp
    rw [Finset.sum_congr rfl fun p _ => h1 p, ← Finset.mul_sum, hsumD R, mul_zero]
  simp only [hμ]
  rw [Finset.sum_div]
  have hterm : ∀ a : Σ R : V, G.Production R,
      v a.1 * Q a.1 a.2 * (Real.log (q t a.1 a.2) - Real.log (Q a.1 a.2)
        - t * (J.mulVec h a / Q a.1 a.2)) / t ^ 2
      = v a.1 * Q a.1 a.2 * ((Real.log (1 + r a t) - r a t) / t ^ 2)
        + (v a.1 * Q a.1 a.2 * r a t - t * (v a.1 * Q a.1 a.2 * (J.mulVec h a / Q a.1 a.2)))
          / t ^ 2 := by
    intro a
    have hQa := (hQpos a.1 a.2).ne'
    have hqa := (hpos a.1 a.2).ne'
    have hlog : Real.log (q t a.1 a.2) - Real.log (Q a.1 a.2) = Real.log (1 + r a t) := by
      rw [← Real.log_div hqa hQa]
      congr 1
      simp only [hr]
      ring
    rw [hlog]
    ring
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, hlin, ← Finset.mul_sum, hcent]
  simp

/-- **The quadratic expansion of the log-likelihood ratio.** Along a data sample at a share vector
`m_true` of an admissible grammar, on either arm, the log-likelihood ratio of the local n-sample law
in direction h, evaluated at the first n draws, minus `hᵀ` times the normalised score sum
`n^{-1/2}·Σ_{i<n} ℓ̇`, tends to `−hᵀI(m_true)h/2` in probability. -/
theorem tendstoInMeasure_localLogRatio (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → Ω → G.Derivation s}
    (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) (h : G.CoordIdx → ℝ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω => G.localLogRatio cut γ mstar s h n (fun i => τ i ω)
        - h ⬝ᵥ ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, G.score cut γ mstar (τ i ω)))
      atTop (fun _ => -(h ⬝ᵥ (G.fisherInfo cut γ mstar s).mulVec h) / 2) := by
  classical
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  set Q := G.drawnChart cut γ mstar with hQdef
  set J := G.chartCoordJacobian cut γ mstar with hJ
  set q : ℝ → G.ProdFun :=
    fun t => G.drawnChart cut γ (G.coordShares (G.simplexCoords mstar + t • h)) with hq
  obtain ⟨-, hQpos, -⟩ := drawnChart_safe hadm cut hmstar
  have hQne : ∀ a : Σ R : V, G.Production R, Q a.1 a.2 ≠ 0 := fun a => (hQpos a.1 a.2).ne'
  have hq0 : q 0 = Q := by simp [hq, hQdef, coordShares_simplexCoords hmstar.2]
  set c := -(h ⬝ᵥ (G.fisherInfo cut γ mstar s).mulVec h) / 2 with hc
  set φ' : (Σ R : V, G.Production R) → ℝ := fun a => J.mulVec h a / Q a.1 a.2 with hφ'
  set φ : (Σ R : V, G.Production R) → ℝ → ℝ :=
    fun a t => Real.log (q t a.1 a.2) - Real.log (Q a.1 a.2) with hφ
  set μa : (Σ R : V, G.Production R) → ℝ := fun a => meanPerTreeStats cut γ mstar s (Sum.inl a) with
      hμa
  set cnt : G.Derivation s → (Σ R : V, G.Production R) → ℝ := fun t a => (t.useCount a : ℝ)
    with hcnt
  set tn : ℕ → ℝ := fun n => (Real.sqrt n)⁻¹ with htn
  -- the per-tree statistics are the production counts
  have hstat : ∀ t a, perTreeStats cut γ t (Sum.inl a) = cnt t a := by
    intro t a
    rw [perTreeStats_inl, ← VisitationNeumann.useCount_cast]
    rfl
  -- the log-likelihood ratio minus the score sum is a count-weighted sum
  have hident : ∀ (n : ℕ) ω, G.localLogRatio cut γ mstar s h n (fun i => τ i ω)
      - h ⬝ᵥ ((Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, G.score cut γ mstar (τ i ω))
      = ∑ a, (∑ i ∈ Finset.range n, cnt (τ i ω) a) * (φ a (tn n) - tn n * φ' a) := by
    intro n ω
    have hll : ∀ (m : G.ProdFun) (t : G.Derivation s),
        G.shareLogLik cut γ m t = ∑ a, cnt t a * Real.log (G.drawnChart cut γ m a.1 a.2) :=
      fun m t => by rw [shareLogLik_eq, logLik_eq, pathStat_eq_sum_useCount]
    have hsc : ∀ t : G.Derivation s, h ⬝ᵥ G.score cut γ mstar t = ∑ a, cnt t a * φ' a := by
      intro t
      simp only [dotProduct, score_eq_pathStat hadm cut hmstar, pathStat_eq_sum_useCount,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hφ', Matrix.mulVec, dotProduct, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hJ, ← hQdef]
      ring
    have hloc : G.drawnChart cut γ (G.localShares mstar h n) = q (tn n) := rfl
    rw [localLogRatio, dotProduct_smul, ← Fin.sum_univ_eq_sum_range
      (fun i => G.score cut γ mstar (τ i ω)), dotProduct_sum]
    simp only [hll, hloc, hsc, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => cnt (τ i ω) _)]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [hφ, htn, hQdef]
    ring
  -- the deterministic part: the expected log-likelihood ratio, scaled by `n`
  have htn0 : Tendsto tn atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [htn, Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero]
      exact (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have hdet : Tendsto (fun n : ℕ => (n : ℝ) * ∑ a, μa a * (φ a (tn n) - tn n * φ' a)) atTop
      (𝓝 c) := by
    have := (tendsto_sum_meanPerTreeStats_logRatio_div_sq hadm cut hmstar h).comp htn0
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hsq : tn n ^ 2 = (n : ℝ)⁻¹ := by
      simp [htn, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp only [Function.comp, hφ, hφ', hμa, hq, ← hQdef, ← hJ]
    rw [hsq, div_inv_eq_mul, mul_comm]
  -- the random part: a scaled slope that vanishes, against tight scaled count deviations
  have hslope : ∀ a, Tendsto (fun n : ℕ => Real.sqrt n * (φ a (tn n) - tn n * φ' a)) atTop
      (𝓝 0) := by
    intro a
    have hd : HasDerivAt (φ a) (φ' a) 0 := by
      have hne : G.drawnChart cut γ (G.coordShares (G.simplexCoords mstar + (0 : ℝ) • h))
          a.1 a.2 ≠ 0 := by
        rw [zero_smul, add_zero, coordShares_simplexCoords hmstar.2]; exact hQne a
      have h1 := ((hasDerivAt_drawnChart_line hadm cut hmstar h a).log hne).sub_const
        (Real.log (Q a.1 a.2))
      rw [zero_smul, add_zero, coordShares_simplexCoords hmstar.2] at h1
      exact h1
    have hφ0 : φ a 0 = 0 := by simp [hφ, hq0]
    have hs := (hd.tendsto_slope_zero.comp htn0).sub_const (φ' a)
    rw [sub_self] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    simp only [Function.comp, zero_add, hφ0, sub_zero, smul_eq_mul, htn, inv_inv]
    simp only [hφ]
    have hs1 : Real.sqrt n * (Real.sqrt n)⁻¹ = 1 := mul_inv_cancel₀ hsn.ne'
    linear_combination (φ' a) * hs1
  -- tightness of the scaled count deviations (Chebyshev)
  set X : ℕ → Ω → (Σ R : V, G.Production R) → ℝ := fun i ω => cnt (τ i ω) with hX
  have hmemμ : ∀ j, MemLp (fun t => cnt t j) 2 (G.shareLaw cut γ mstar s) := fun j => by
    simpa only [hstat] using memLp_perTreeStats hadm cut hmstar (Sum.inl j)
  have hmemP : ∀ i j, MemLp (fun ω => X i ω j) 2 P := by
    intro i j
    have hj := hmemμ j
    rw [← (hdata.hasLaw i).map_eq] at hj
    exact (memLp_map_measure_iff hj.1 (hdata.hasLaw i).aemeasurable).1 hj
  have hmeanP : ∀ i j, ∫ ω, X i ω j ∂P = μa j := by
    intro i j
    rw [show μa j = ∫ t, cnt t j ∂G.shareLaw cut γ mstar s by simp only [hμa, meanPerTreeStats,
        hstat]]
    exact (hdata.hasLaw i).integral_comp
      (Measurable.of_discrete (f := fun t => cnt t j)).aestronglyMeasurable
  have hvarP : ∀ i j, variance (fun ω => X i ω j) P =
      variance (fun t => cnt t j) (G.shareLaw cut γ mstar s) := by
    intro i j
    rw [← (hdata.hasLaw i).map_eq,
      variance_map (Measurable.of_discrete (f := fun t => cnt t j)).aemeasurable
      (hdata.hasLaw i).aemeasurable]
    rfl
  have hindP : ∀ j, Pairwise fun i i' =>
      IndepFun (fun ω => X i ω j) (fun ω => X i' ω j) P := fun j i i' hii' =>
    (hdata.indep.indepFun hii').comp (Measurable.of_discrete (f := fun t => cnt t j))
      (Measurable.of_discrete (f := fun t => cnt t j))
  refine (tendstoInMeasure_sum_mul_of_tendsto_sqrt_mul hmemP hmeanP hvarP hindP
    (w := fun n a => φ a (tn n) - tn n * φ' a) hdet hslope).congr_left
    fun n => Filter.Eventually.of_forall fun ω => (hident n ω).symm

omit [DecidableEq V] in
/-- **The multivariate central limit theorem for a data sample.** For a finite family of
centred, square-integrable statistics of a derivation, the normalised sums over the first n draws
of a data sample converge in law to the centred Gaussian with the covariance matrix of the
family. -/
theorem IsDataSample.tendstoInDistribution_sum_vecLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → Ω → G.Derivation s}
    {μ : Measure (G.Derivation s)} [IsProbabilityMeasure μ] (hdata : G.IsDataSample P τ μ)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {X : κ → G.Derivation s → ℝ}
    (hX : ∀ k, MemLp (X k) 2 μ) (h0 : ∀ k, ∫ t, X k t ∂μ = 0) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, vecLp X (τ i ω))
      atTop id (fun _ => P) (multivariateGaussian 0 (ProbabilityTheory.covMatrix X μ)) := by
  refine (tendstoInDistribution_sampleMean_vecLp X hX τ hdata.hasLaw
    hdata.indep).congr (fun n => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun _ => rfl)
  have h0' : WithLp.toLp 2 (fun k => ∫ t, X k t ∂μ) = (0 : EuclideanSpace ℝ κ) := by
    simp only [h0]
    rfl
  simp only [h0', sub_zero, smul_smul]
  rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]

/-- **The covariance matrix of the score is the Fisher information**, at a share vector of an
admissible grammar, on either arm. -/
theorem covMatrix_score (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : G.IsShareVector m) :
    ProbabilityTheory.covMatrix (fun b t => G.score cut γ m t b) (G.shareLaw cut γ m s)
      = G.fisherInfo cut γ m s := by
  have := isProbabilityMeasure_shareLaw hadm cut hm s
  ext a b
  rw [covMatrix_apply, covariance_eq_sub (memLp_score hadm cut hm a)
    (memLp_score hadm cut hm b), integral_score hadm cut hm a, integral_score hadm cut hm b,
    mul_zero, sub_zero, fisherInfo_apply]
  rfl

/-- **Integrals under the n-sample law at `m_true` along a data sample.** When `m_true` sums to
`n_R` at every rule, the integral of a function of an n-sample under the local n-sample law in the
direction `0` is its integral at the first n draws of a data sample at `m_true`. -/
theorem IsDataSample.integral_localSampleLaw_zero (cut : Bool) {mstar : G.ProdFun}
    (hm : G.IsShareNormalized mstar) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    (n : ℕ) (F : (Fin n → G.Derivation s) → ℝ) :
    ∫ x, F x ∂G.localSampleLaw cut γ mstar s 0 n = ∫ ω, F (fun i => τ i ω) ∂P := by
  rw [localSampleLaw_zero cut γ hm s n, ← hdata.map_prefix_eq_pi n,
    integral_map (aemeasurable_pi_lambda (fun ω (i : Fin n) => τ i ω) fun i =>
      (hdata.hasLaw i).aemeasurable) Measurable.of_discrete.aestronglyMeasurable]

/-- **Masses under the n-sample law at `m_true` along a data sample.** When `m_true` sums to `n_R`
at every rule, the mass of a set of n-samples under the local n-sample law in the direction `0` is
the probability that the first n draws of a data sample at `m_true` fall in it. -/
theorem IsDataSample.localSampleLaw_zero_apply (cut : Bool) {mstar : G.ProdFun}
    (hm : G.IsShareNormalized mstar) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    (n : ℕ) (B : Set (Fin n → G.Derivation s)) :
    G.localSampleLaw cut γ mstar s 0 n B = P {ω | (fun i : Fin n => τ i ω) ∈ B} := by
  rw [localSampleLaw_zero cut γ hm s n, ← hdata.map_prefix_eq_pi n,
    Measure.map_apply_of_aemeasurable
      (aemeasurable_pi_lambda (fun ω (i : Fin n) => τ i ω) fun i =>
        (hdata.hasLaw i).aemeasurable) (MeasurableSet.of_discrete)]
  rfl

/-- **Local asymptotic normality of the derivation sample.** At a share vector `m_true` of an
admissible grammar, on either arm, the local n-sample laws in the directions `h` (Euclidean
coordinates), with the log-likelihood ratios `localLogRatio`, the normalised score sums
`n^{-1/2}·Σ_{i<n} ℓ̇(x_i)` as central sequence and the Fisher information `I(m_true)` as
information, form a locally asymptotically normal sequence of experiments. -/
theorem isLocallyAsymptoticallyNormal_localSampleLaw (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) :
    IsLocallyAsymptoticallyNormal
      (fun n (h : EuclideanSpace ℝ G.CoordIdx) =>
        G.localSampleLaw cut γ mstar s (WithLp.ofLp h) n)
      (fun n h => G.localLogRatio cut γ mstar s (WithLp.ofLp h) n)
      (fun n x => (Real.sqrt n)⁻¹ •
        ∑ i, vecLp (fun b t => G.score cut γ mstar t b) (x i))
      (G.fisherInfo cut γ mstar s) := by
  classical
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  obtain ⟨Ω, mΩ, P, τ, -, hlaw, hind, hP⟩ := exists_iid ℕ (G.shareLaw cut γ mstar s)
  have hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s) := ⟨hlaw, hind⟩
  set Xs : G.CoordIdx → G.Derivation s → ℝ := fun b t => G.score cut γ mstar t b with hXs
  have hsum : ∀ (n : ℕ) ω, ∑ i : Fin n, vecLp Xs (τ i ω)
      = ∑ i ∈ Finset.range n, vecLp Xs (τ i ω) := fun n ω =>
    Fin.sum_univ_eq_sum_range (fun i => vecLp Xs (τ i ω)) n
  refine ⟨posDef_fisherInfo hadm cut hmstar, fun n => ?_, fun h => ?_, fun h => ?_,
    fun n h => Measurable.of_discrete.aemeasurable, fun n => Measurable.of_discrete.aemeasurable,
    fun h ε hε => ?_, fun g => ?_⟩
  · rw [WithLp.ofLp_zero, localSampleLaw_zero cut γ hmstar.2]
    infer_instance
  · exact eventually_isProbabilityMeasure_localSampleLaw hadm cut hmstar _
  · filter_upwards [eventually_isShareVector_localShares hmstar (WithLp.ofLp h)] with n hn
    rw [localSampleLaw_eq_withDensity hadm cut hmstar hn, WithLp.ofLp_zero,
      localSampleLaw_zero cut γ hmstar.2]
  · have hlan := tendstoInMeasure_localLogRatio hadm cut hmstar hdata (WithLp.ofLp h)
    rw [tendstoInMeasure_iff_norm] at hlan
    refine (hlan ε hε).congr fun n => ?_
    simp only [WithLp.ofLp_zero]
    rw [hdata.localSampleLaw_zero_apply cut hmstar.2]
    congr 1
    ext ω
    have hinner : (inner ℝ ((Real.sqrt n)⁻¹ • ∑ i : Fin n, vecLp Xs (τ i ω)) h : ℝ)
        = WithLp.ofLp h ⬝ᵥ ((Real.sqrt n)⁻¹ •
          ∑ i ∈ Finset.range n, G.score cut γ mstar (τ i ω)) := by
      rw [hsum]
      simp only [inner_smul_left, sum_inner, inner_vecLp, hXs, dotProduct,
        smul_eq_mul, Finset.mul_sum, RCLike.conj_to_real, Pi.smul_apply, Finset.sum_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, hinner]
    constructor <;> intro hx <;> convert hx using 2 <;> ring
  · have hclt := hdata.tendstoInDistribution_sum_vecLp (fun b => memLp_score hadm cut hmstar b)
      (fun b => integral_score hadm cut hmstar b)
    rw [covMatrix_score hadm cut hmstar] at hclt
    have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hclt.tendsto g
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hlim
    refine hlim.congr fun n => ?_
    rw [WithLp.ofLp_zero, hdata.integral_localSampleLaw_zero cut hmstar.2,
      integral_map (hclt.forall_aemeasurable n) g.continuous.aestronglyMeasurable]
    congr 1
    funext ω
    rw [← hsum]

end Skeleton

end PricedGrammars
