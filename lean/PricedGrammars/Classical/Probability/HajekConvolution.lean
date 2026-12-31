/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import PricedGrammars.Classical.Probability.GaussianTilt
import PricedGrammars.Classical.Probability.LeCamThird

/-!
# Hájek's convolution theorem

A sequence of experiments `P_{n,h}` on sample spaces `Ω_n`, indexed by a local parameter
`h ∈ ℝ^ι`, is **locally asymptotically normal** (LAN) with central sequence `Δ_n` and information
matrix `I` (positive definite) when, under `P_{n,0}`, the log-likelihood ratio is
`log dP_{n,h}/dP_{n,0} = ⟪Δ_n, h⟫ − hᵀIh/2 + o_P(1)` and `Δ_n` converges in law to `𝒩(0, I)`.
A statistic sequence `S_n` with values in `ℝ^κ` is **regular** for a linear map `A` (the
derivative of the estimand) with limit law `L` when, for every `h`, the law of `S_n − Ah` under
`P_{n,h}` converges to `L`.

**Hájek's convolution theorem.** The limit law of a regular statistic sequence in a LAN sequence of
experiments is `L = 𝒩(0, A I⁻¹ Aᵀ) ∗ M` for a probability law `M`; and `M` is the law of
`s − A I⁻¹ δ` under every joint limit law of `(S_n, Δ_n)` along a subsequence.

The proof runs through the **limit experiment**: Le Cam's third lemma turns regularity into the
identity `L = law of s − Ah under ν tilted by exp(⟪δ, h⟫ − hᵀIh/2)` for every `h`, where `ν` is a
joint limit law of `(S_n, Δ_n)`, and the identity alone forces the convolution form (analytic
continuation of a characteristic function in the direction `h`).

## Main definitions

* `ProbabilityTheory.IsLocallyAsymptoticallyNormal` — local asymptotic normality of a sequence of
  experiments, with its log-likelihood ratios, central sequence and information matrix.

## Main results

* `MeasureTheory.isTightMeasureSet_range_of_tendsto` — a weakly convergent sequence of probability
  measures on a complete second-countable metric space is tight.
* `ProbabilityTheory.analyticOnNhd_integral_mul_cexp` — `ζ ↦ ∫ F·exp(ζX)` is entire when `F` is
  bounded and measurable and every real exponential moment of `X` is finite.
* `ProbabilityTheory.eq_multivariateGaussian_conv_of_forall_tilt` — the convolution theorem in the
  limit experiment, for positive definite `I` and any matrix `A`.
* `ProbabilityTheory.IsLocallyAsymptoticallyNormal.map_snd_eq_multivariateGaussian` — the central
  sequence part of a joint limit law is `𝒩(0, I)`.
* `ProbabilityTheory.IsLocallyAsymptoticallyNormal.tendsto_integral_prod_logRatio` — a joint limit
  of `(S_n, Δ_n)` gives the joint limit of `(S_n, log dP_{n,h}/dP_{n,0})`.
* `ProbabilityTheory.IsLocallyAsymptoticallyNormal.tendsto_integral` — Le Cam's third lemma under
  LAN: the limit law of `S_n` under `P_{n,h}` is the joint limit tilted by `exp(⟪δ, h⟫ − hᵀIh/2)`.
* `ProbabilityTheory.IsLocallyAsymptoticallyNormal.eq_conv_of_tendsto_integral` — the convolution
  theorem with the factor identified from a joint limit law along a subsequence.
* `ProbabilityTheory.IsLocallyAsymptoticallyNormal.exists_eq_conv` — **Hájek's convolution
  theorem**.

## Modeling decisions

* **Coordinates.** Local parameters live in `EuclideanSpace ℝ ι`, statistics in
  `EuclideanSpace ℝ κ`; Gaussians are Mathlib's `multivariateGaussian` with covariance a matrix,
  and a matrix acts on the underlying coordinate vector (`WithLp.ofLp`, `WithLp.toLp`). The
  derivative of the estimand is a matrix `A : Matrix κ ι ℝ`; `A = 1` is the case of estimating the
  parameter itself.
* **Varying sample spaces.** The experiment at sample size `n` lives on its own space `Ω n`.
* **The log-likelihood ratio is data.** `Λ n h` is a function on `Ω n` with
  `P_{n,h} = P_{n,0}.withDensity (exp Λ n h)` for all large `n`; the expansion is in
  `P_{n,0}`-probability, written as the convergence to zero of the masses of
  `{ε ≤ |Λ − (⟪Δ, h⟫ − hᵀIh/2)|}`.
* **Probability measures eventually.** `P_{n,0}` is a probability measure for every `n`; each
  `P_{n,h}` is one, with density `exp Λ n h`, for all large `n`. No hypothesis constrains
  `P_{n,h}` at finitely many `n`, so an experiment defined by a formula that is meaningful only
  for large `n` is covered.
* **Convergence in law by test functions.** The convergence of `Δ_n`, the regularity of `S_n` and
  the joint convergence along a subsequence are all written as the convergence of the integrals
  of every bounded continuous function against the limit law.

## Scope

* The experiments are taken mutually absolutely continuous for large `n` (the likelihood ratio is
  a density); LAN in the general sense, where `P_{n,h}` may have a vanishing singular part, is not
  covered.
* The convolution factor `M` is identified as the law of `s − A I⁻¹ δ` under a joint limit law
  along a subsequence; that it does not depend on the subsequence is not stated.
* Efficiency is stated through the convolution form only; no loss function, minimax or
  local asymptotic minimax statement is made.

## References

* J. Hájek, *A characterization of limiting distributions of regular estimates*, Z.
  Wahrscheinlichkeitstheorie verw. Gebiete **14** (1970), 323–330.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Ch. 7 and 8
  (Thm 8.8).

## Tags

convolution theorem, local asymptotic normality, regular estimator, Le Cam's third lemma,
limit experiment
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory BoundedContinuousFunction Complex

namespace MeasureTheory

/-- **A weakly convergent sequence of probability measures is tight**, on a complete
second-countable metric space: its range together with the limit is compact. -/
theorem isTightMeasureSet_range_of_tendsto {X : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {μ₀ : ProbabilityMeasure X} (h : Tendsto μ atTop (𝓝 μ₀)) :
    IsTightMeasureSet {((ν : ProbabilityMeasure X) : Measure X) | ν ∈ Set.range μ} := by
  have hc := h.isCompact_insert_range
  have hsub : closure (Set.range μ) ⊆ insert μ₀ (Set.range μ) :=
    closure_minimal (Set.subset_insert _ _) hc.isClosed
  exact isTightMeasureSet_of_isCompact_closure (hc.of_isClosed_subset isClosed_closure hsub)


end MeasureTheory

namespace ProbabilityTheory

/-- **An entire function from a bounded factor.** If every real exponential moment of X is
finite and F is bounded and measurable, then `ζ ↦ ∫ F·exp(ζX)` is analytic on
all of `ℂ`. -/
theorem analyticOnNhd_integral_mul_cexp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X)
    (hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ) {F : Ω → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ ω, F ω * Complex.exp (z * X ω) ∂μ) Set.univ := by
  -- a piece with a bounded nonnegative density is a complex moment-generating function
  have hpiece : ∀ f : Ω → NNReal, Measurable f → (∀ ω, (f ω : ℝ) ≤ C) →
      (∀ z : ℂ, Integrable (fun ω => ((f ω : ℝ) : ℂ) * Complex.exp (z * X ω)) μ) ∧
      AnalyticOnNhd ℂ (fun z : ℂ => ∫ ω, ((f ω : ℝ) : ℂ) * Complex.exp (z * X ω) ∂μ)
        Set.univ := by
    intro f hf hfC
    have hbd : ∀ (t : ℝ) ω, (f ω : ℝ) * Real.exp (t * X ω) ≤ C * Real.exp (t * X ω) :=
      fun t ω => mul_le_mul_of_nonneg_right (hfC ω) (Real.exp_pos _).le
    refine ⟨fun z => ?_, ?_⟩
    · refine ((hint z.re).const_mul C).mono' (by fun_prop) (Eventually.of_forall fun ω => ?_)
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq,
        Complex.re_mul_ofReal]
      exact hbd z.re ω
    have hset : integrableExpSet X (μ.withDensity fun ω => (f ω : ENNReal)) = Set.univ := by
      refine Set.eq_univ_of_forall fun t => ?_
      change Integrable _ _
      rw [integrable_withDensity_iff_integrable_smul hf]
      refine ((hint t).const_mul C).mono' (by fun_prop) (Eventually.of_forall fun ω => ?_)
      rw [NNReal.smul_def, smul_eq_mul, Real.norm_eq_abs, abs_mul, NNReal.abs_eq,
        abs_of_nonneg (Real.exp_pos _).le]
      exact hbd t ω
    have h := analyticOnNhd_complexMGF (X := X) (μ := μ.withDensity fun ω => (f ω : ENNReal))
    rw [hset, interior_univ] at h
    have heq : complexMGF X (μ.withDensity fun ω => (f ω : ENNReal))
        = fun z => ∫ ω, ((f ω : ℝ) : ℂ) * Complex.exp (z * X ω) ∂μ := by
      funext z
      rw [complexMGF, integral_withDensity_eq_integral_smul hf]
      congr 1
    rw [← heq]
    exact fun z _ => h z (by simp)
  -- the four nonnegative parts of `F`
  have hre : ∀ x : ℝ, ((x.toNNReal : ℝ) : ℂ) - (((-x).toNNReal : ℝ) : ℂ) = (x : ℂ) := by
    intro x
    rw [Real.coe_toNNReal', Real.coe_toNNReal', ← Complex.ofReal_sub]
    congr 1
    rcases le_total 0 x with h | h
    · simp [h]
    · simp [h]
  have hbdre : ∀ ω, |(F ω).re| ≤ C := fun ω => (Complex.abs_re_le_norm _).trans (hC ω)
  have hbdim : ∀ ω, |(F ω).im| ≤ C := fun ω => (Complex.abs_im_le_norm _).trans (hC ω)
  have hle : ∀ x : ℝ, |x| ≤ C → ((x.toNNReal : ℝ) ≤ C ∧ ((-x).toNNReal : ℝ) ≤ C) := by
    intro x hx
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    have := abs_le.1 hx
    exact ⟨max_le (by linarith) ((abs_nonneg x).trans hx),
      max_le (by linarith) ((abs_nonneg x).trans hx)⟩
  have hm1 : Measurable fun ω => (F ω).re.toNNReal :=
    (Complex.measurable_re.comp hF).real_toNNReal
  have hm2 : Measurable fun ω => (-(F ω).re).toNNReal :=
    (Complex.measurable_re.comp hF).neg.real_toNNReal
  have hm3 : Measurable fun ω => (F ω).im.toNNReal :=
    (Complex.measurable_im.comp hF).real_toNNReal
  have hm4 : Measurable fun ω => (-(F ω).im).toNNReal :=
    (Complex.measurable_im.comp hF).neg.real_toNNReal
  obtain ⟨i1, a1⟩ := hpiece _ hm1 fun ω => (hle _ (hbdre ω)).1
  obtain ⟨i2, a2⟩ := hpiece _ hm2 fun ω => (hle _ (hbdre ω)).2
  obtain ⟨i3, a3⟩ := hpiece _ hm3 fun ω => (hle _ (hbdim ω)).1
  obtain ⟨i4, a4⟩ := hpiece _ hm4 fun ω => (hle _ (hbdim ω)).2
  have hfun : (fun z : ℂ => ∫ ω, F ω * Complex.exp (z * X ω) ∂μ) = fun z =>
      (∫ ω, (((F ω).re.toNNReal : ℝ) : ℂ) * Complex.exp (z * X ω) ∂μ
        - ∫ ω, (((-(F ω).re).toNNReal : ℝ) : ℂ) * Complex.exp (z * X ω) ∂μ)
      + Complex.I * (∫ ω, (((F ω).im.toNNReal : ℝ) : ℂ) * Complex.exp (z * X ω) ∂μ
        - ∫ ω, (((-(F ω).im).toNNReal : ℝ) : ℂ) * Complex.exp (z * X ω) ∂μ) := by
    funext z
    rw [← integral_sub (i1 z) (i2 z), ← integral_sub (i3 z) (i4 z), ← integral_const_mul,
      ← integral_add]
    · congr 1
      funext ω
      rw [← sub_mul, ← sub_mul, hre, hre, ← mul_assoc, ← add_mul]
      congr 1
      exact (Complex.re_add_im (F ω)).symm.trans (by ring)
    · exact (i1 z).sub (i2 z)
    · exact ((i3 z).sub (i4 z)).const_mul _
  rw [hfun]
  exact (a1.sub a2).add (analyticOnNhd_const.mul (a3.sub a4))

/-- **Hájek's convolution theorem, limit-experiment form.** Let `ν` be a probability law of pairs
`(s, δ)` whose second marginal is `𝒩(0, I)`, I positive definite, let A be a matrix, and let L be a
probability law equal, for every direction h, to the law of `s − Ah` under `ν` tilted by
`exp(⟪δ, h⟫ − hᵀIh/2)`. Then L is `𝒩(0, A I⁻¹ Aᵀ)` convolved with the law of `s − A I⁻¹ δ` under
`ν`. -/
theorem eq_multivariateGaussian_conv_of_forall_tilt {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {I : Matrix ι ι ℝ} (hI : I.PosDef) (A : Matrix κ ι ℝ)
    {ν : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hν : ν.map Prod.snd = multivariateGaussian 0 I)
    {L : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure L]
    (hL : ∀ h : EuclideanSpace ℝ ι, L = (ν.withDensity fun z => ENNReal.ofReal (Real.exp
        (inner ℝ z.2 h - WithLp.ofLp h ⬝ᵥ I.mulVec (WithLp.ofLp h) / 2))).map
        (fun z => z.1 - WithLp.toLp 2 (A.mulVec (WithLp.ofLp h)))) :
    L = multivariateGaussian 0 (A * I⁻¹ * A.transpose) ∗
      ν.map (fun z => z.1 - WithLp.toLp 2 (A.mulVec (I⁻¹.mulVec (WithLp.ofLp z.2)))) := by
  set T : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → EuclideanSpace ℝ κ :=
    fun z => z.1 - WithLp.toLp 2 (A.mulVec (I⁻¹.mulVec (WithLp.ofLp z.2))) with hT
  have hTc : Continuous T := by
    simp only [hT]
    fun_prop
  have hTm : Measurable T := hTc.measurable
  have hdet : IsUnit I.det := (Matrix.isUnit_iff_isUnit_det I).1 hI.isUnit
  have hIinvT : I⁻¹.transpose = I⁻¹ := by
    have := hI.inv.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hcovpsd : (A * I⁻¹ * A.transpose).PosSemidef := by
    have := hI.inv.posSemidef.mul_mul_conjTranspose_same A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  refine Measure.ext_of_charFun (funext fun u => ?_)
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = A.transpose.mulVec (WithLp.ofLp u) := ⟨_, rfl⟩
  set w : EuclideanSpace ℝ ι := WithLp.toLp 2 (I⁻¹.mulVec v) with hw
  set q : ℝ := v ⬝ᵥ I⁻¹.mulVec v with hq
  -- pairing `A x` with `u` is pairing `x` with `v = Aᵀu`
  have hAu : ∀ x : ι → ℝ, (inner ℝ (WithLp.toLp 2 (A.mulVec x)) u : ℝ) = v ⬝ᵥ x := by
    intro x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (WithLp.ofLp u) ⬝ᵥ A.mulVec x = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv]
  -- pairing `A I⁻¹ δ` with `u` is pairing `δ` with `w`
  have hpair : ∀ x : EuclideanSpace ℝ ι,
      (inner ℝ (WithLp.toLp 2 (A.mulVec (I⁻¹.mulVec (WithLp.ofLp x)))) u : ℝ) = inner ℝ x w := by
    intro x
    rw [hAu]
    simp only [hw, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change v ⬝ᵥ I⁻¹.mulVec (WithLp.ofLp x) = I⁻¹.mulVec v ⬝ᵥ WithLp.ofLp x
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hIinvT]
  have hwu : (inner ℝ (WithLp.toLp 2 (A.mulVec (WithLp.ofLp w))) u : ℝ) = q := by
    rw [hAu, hw, WithLp.ofLp_toLp]
  have hwIw : WithLp.ofLp w ⬝ᵥ I.mulVec (WithLp.ofLp w) = q := by
    rw [hw, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv I hdet,
      Matrix.one_mulVec, dotProduct_comm]
  have hcov : WithLp.ofLp u ⬝ᵥ (A * I⁻¹ * A.transpose).mulVec (WithLp.ofLp u) = q := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← hv, hq]
  -- the score projection has Gaussian exponential moments
  set Y : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → ℝ := fun z => inner ℝ z.2 w with hY
  have hYm : Measurable Y := by simp only [hY]; fun_prop
  have hYlaw : ν.map Y = gaussianReal 0 (WithLp.ofLp w ⬝ᵥ I.mulVec (WithLp.ofLp w)).toNNReal := by
    have h1 : Y = (fun x : EuclideanSpace ℝ ι => (inner ℝ x w : ℝ)) ∘ Prod.snd := rfl
    rw [h1, ← Measure.map_map (by fun_prop) measurable_snd, hν,
      map_inner_multivariateGaussian hI.posSemidef, inner_zero_left]
  have hYexp : ∀ t : ℝ, Integrable (fun z => Real.exp (t * Y z)) ν := by
    intro t
    have h := integrable_exp_mul_gaussianReal (μ := 0)
      (v := (WithLp.ofLp w ⬝ᵥ I.mulVec (WithLp.ofLp w)).toNNReal) t
    rw [← hYlaw] at h
    exact (integrable_map_measure (by fun_prop) hYm.aemeasurable).1 h
  -- the two entire functions
  set F : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → ℂ :=
    fun z => cexp ((inner ℝ z.1 u : ℝ) * Complex.I) with hF
  have hFm : Measurable F := by simp only [hF]; fun_prop
  have hFb : ∀ z, ‖F z‖ ≤ 1 := fun z => by
    simp only [hF, Complex.norm_exp_ofReal_mul_I, le_refl]
  set Gf : ℂ → ℂ := fun ζ => ∫ z, F z * cexp (ζ * Y z) ∂ν with hGf
  set Hf : ℂ → ℂ := fun ζ => charFun L u * cexp (ζ * q * Complex.I + ζ ^ 2 * q / 2) with hHf
  have hGa : AnalyticOnNhd ℂ Gf Set.univ := analyticOnNhd_integral_mul_cexp hYm hYexp hFm hFb
  have hHa : AnalyticOnNhd ℂ Hf Set.univ := by
    have : Differentiable ℂ Hf := by simp only [hHf]; fun_prop
    exact this.differentiableOn.analyticOnNhd isOpen_univ
  -- they agree on the real line, by the hypothesis at `h = t • w`
  have hreal : ∀ t : ℝ, Gf t = Hf t := by
    intro t
    have hLt := congrArg (fun μ => charFun μ u) (hL (t • w))
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hLt
    have hpt : ∀ z : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι,
        (ENNReal.ofReal (Real.exp (inner ℝ z.2 (t • w) - WithLp.ofLp (t • w) ⬝ᵥ
          I.mulVec (WithLp.ofLp (t • w)) / 2))).toReal •
          cexp ((inner ℝ (z.1 - WithLp.toLp 2 (A.mulVec (WithLp.ofLp (t • w)))) u : ℝ)
            * Complex.I)
        = F z * cexp ((t : ℂ) * Y z) * cexp (-((t : ℂ) * q * Complex.I + (t : ℂ) ^ 2 * q / 2)) := by
      intro z
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp,
        ← Complex.exp_add]
      simp only [hF, hY, ← Complex.exp_add]
      congr 1
      simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hwIw, inner_sub_left, real_inner_smul_left,
        real_inner_smul_right, hwu]
      push_cast
      ring
    simp_rw [hpt, integral_mul_const] at hLt
    simp only [hGf, hHf]
    rw [charFun_apply, hLt, mul_assoc, ← Complex.exp_add]
    simp
  have hall : Gf = Hf := by
    have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), Gf ζ = Hf ζ := by
      have hseq : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
        · have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          convert (Complex.continuous_ofReal.tendsto 0).comp this using 2 <;> simp
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
          positivity
      exact hseq.frequently (Frequently.of_forall fun n => hreal _)
    exact funext fun ζ => hGa.eqOn_of_preconnected_of_frequently_eq hHa isPreconnected_univ
      (Set.mem_univ 0) hfreq (Set.mem_univ ζ)
  -- evaluate at `ζ = -i`
  have hM : charFun (ν.map T) u = Gf (-Complex.I) := by
    rw [charFun_apply, integral_map hTm.aemeasurable (by fun_prop)]
    simp only [hGf, hF, hY, hT, ← Complex.exp_add]
    congr 1
    funext z
    congr 1
    rw [inner_sub_left, hpair]
    push_cast
    ring
  rw [charFun_conv, charFun_multivariateGaussian hcovpsd, hM, hall]
  simp only [hHf, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [mul_left_comm, ← Complex.exp_add, hcov]
  have : -((q : ℂ) / 2) + (-Complex.I * q * Complex.I + (-Complex.I) ^ 2 * q / 2) = 0 := by
    linear_combination (-(q : ℂ) / 2) * Complex.I_sq
  rw [this, Complex.exp_zero, mul_one]

/-! ### Locally asymptotically normal experiments -/

section LocalAsymptoticNormality

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **A locally asymptotically normal sequence of experiments.** The experiments `P n h` on the
sample spaces `Ω n`, indexed by a local parameter `h`, are LAN with log-likelihood ratios `Λ`,
central sequence `Δ` and information matrix `I` when: `I` is positive definite; `P n 0` is a
probability measure and, for all large `n`, so is `P n h`, with density `exp (Λ n h)` against
`P n 0`; under `P n 0` the expansion `Λ n h = ⟪Δ n, h⟫ − hᵀIh/2 + o_P(1)` holds; and `Δ n` under
`P n 0` converges in law to `𝒩(0, I)`. -/
structure IsLocallyAsymptoticallyNormal (P : ∀ n, EuclideanSpace ℝ ι → Measure (Ω n))
    (Λ : ∀ n, EuclideanSpace ℝ ι → Ω n → ℝ) (Δ : ∀ n, Ω n → EuclideanSpace ℝ ι)
    (I : Matrix ι ι ℝ) : Prop where
  /-- The information matrix is positive definite. -/
  posDef : I.PosDef
  /-- The experiment at the local parameter `0` is a probability measure. -/
  isProbabilityMeasure_zero : ∀ n, IsProbabilityMeasure (P n 0)
  /-- The experiment at every local parameter is a probability measure for all large `n`. -/
  eventually_isProbabilityMeasure : ∀ h, ∀ᶠ n in atTop, IsProbabilityMeasure (P n h)
  /-- For all large `n`, `exp (Λ n h)` is a density of `P n h` against `P n 0`. -/
  eventually_eq_withDensity : ∀ h, ∀ᶠ n in atTop,
    P n h = (P n 0).withDensity fun ω => ENNReal.ofReal (Real.exp (Λ n h ω))
  /-- The log-likelihood ratios are almost everywhere measurable. -/
  aemeasurable_logRatio : ∀ n h, AEMeasurable (Λ n h) (P n 0)
  /-- The central sequence is almost everywhere measurable. -/
  aemeasurable_centralSeq : ∀ n, AEMeasurable (Δ n) (P n 0)
  /-- The quadratic expansion of the log-likelihood ratio, in probability under `P n 0`. -/
  tendsto_measure_logRatio : ∀ h ε, 0 < ε → Tendsto (fun n => P n 0
    {ω | ε ≤ |Λ n h ω - (inner ℝ (Δ n ω) h - WithLp.ofLp h ⬝ᵥ I.mulVec (WithLp.ofLp h) / 2)|})
    atTop (𝓝 0)
  /-- The central sequence under `P n 0` converges in law to `𝒩(0, I)`. -/
  tendsto_integral_centralSeq : ∀ g : EuclideanSpace ℝ ι →ᵇ ℝ,
    Tendsto (fun n => ∫ ω, g (Δ n ω) ∂P n 0) atTop (𝓝 (∫ x, g x ∂multivariateGaussian 0 I))

namespace IsLocallyAsymptoticallyNormal

variable {P : ∀ n, EuclideanSpace ℝ ι → Measure (Ω n)} {Λ : ∀ n, EuclideanSpace ℝ ι → Ω n → ℝ}
  {Δ : ∀ n, Ω n → EuclideanSpace ℝ ι} {I : Matrix ι ι ℝ} {κ : Type*}

/-- **The central-sequence part of a joint limit.** For a locally asymptotically normal sequence of
experiments with central sequence `Δ`, if `(S_n, Δ_n)` under `P n 0` converges in law to `ν` along
sample sizes `φ k → ∞`, the second marginal of `ν` is `𝒩(0, I)`. -/
theorem map_snd_eq_multivariateGaussian (hP : IsLocallyAsymptoticallyNormal P Λ Δ I)
    {S : ∀ n, Ω n → EuclideanSpace ℝ κ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hconv : ∀ f : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι →ᵇ ℝ,
      Tendsto (fun k => ∫ ω, f (S (φ k) ω, Δ (φ k) ω) ∂P (φ k) 0) atTop (𝓝 (∫ z, f z ∂ν))) :
    ν.map Prod.snd = multivariateGaussian 0 I := by
  have : IsProbabilityMeasure (ν.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique (hconv (g.compContinuous ⟨Prod.snd, continuous_snd⟩))
    ((hP.tendsto_integral_centralSeq g).comp hφ)

/-- **The joint limit with the log-likelihood ratio.** If `(S_n, Δ_n)` under `P n 0` converges in
law to `ν` along sample sizes `φ k → ∞`, then for every `h` the pair `(S_n, Λ n h)` converges in law
to the law of `(s, ⟪δ, h⟫ − hᵀIh/2)` for `(s, δ) ~ ν`. Here the experiments are locally
asymptotically normal with log-likelihood ratios `Λ`, central sequence `Δ` and information matrix
`I`. -/
theorem tendsto_integral_prod_logRatio [Finite κ]
    (hP : IsLocallyAsymptoticallyNormal P Λ Δ I) {S : ∀ n, Ω n → EuclideanSpace ℝ κ}
    (hS : ∀ n, AEMeasurable (S n) (P n 0)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hconv : ∀ f : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι →ᵇ ℝ,
      Tendsto (fun k => ∫ ω, f (S (φ k) ω, Δ (φ k) ω) ∂P (φ k) 0) atTop (𝓝 (∫ z, f z ∂ν)))
    (h : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ κ × ℝ →ᵇ ℝ) :
    Tendsto (fun k => ∫ ω, f (S (φ k) ω, Λ (φ k) h ω) ∂P (φ k) 0) atTop
      (𝓝 (∫ z, f (z.1, inner ℝ z.2 h - WithLp.ofLp h ⬝ᵥ I.mulVec (WithLp.ofLp h) / 2) ∂ν)) := by
  have := hP.isProbabilityMeasure_zero
  have := Fintype.ofFinite κ
  set c := WithLp.ofLp h ⬝ᵥ I.mulVec (WithLp.ofLp h) / 2 with hc
  set F1 : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → EuclideanSpace ℝ κ × ℝ :=
    fun z => (z.1, inner ℝ z.2 h - c) with hF1
  have hF1c : Continuous F1 := by simp only [hF1]; fun_prop
  have : IsProbabilityMeasure (ν.map F1) := Measure.isProbabilityMeasure_map hF1c.aemeasurable
  have hlim := tendsto_integral_of_tendsto_measure_norm_sub (l := atTop)
    (P := fun k => P (φ k) 0) (X := fun k ω => F1 (S (φ k) ω, Δ (φ k) ω))
    (Y := fun k ω => (S (φ k) ω, Λ (φ k) h ω))
    (fun k => hF1c.measurable.comp_aemeasurable ((hS _).prodMk (hP.aemeasurable_centralSeq _)))
    (fun k => (hS _).prodMk (hP.aemeasurable_logRatio _ h)) (ν := ν.map F1) ?_ ?_ f
  · rwa [integral_map hF1c.aemeasurable f.continuous.aestronglyMeasurable] at hlim
  · intro g
    rw [integral_map hF1c.aemeasurable g.continuous.aestronglyMeasurable]
    exact hconv (g.compContinuous ⟨F1, hF1c⟩)
  · intro ε hε
    refine ((hP.tendsto_measure_logRatio h ε hε).comp hφ).congr fun k => ?_
    simp only [Function.comp_apply]
    congr 1
    ext ω
    simp [hF1, hc, Prod.norm_def]

/-- **Le Cam's third lemma under local asymptotic normality.** If `(S_n, Δ_n)` under `P n 0`
converges in law to `ν` along sample sizes `φ k → ∞`, then for every `h` the statistic `S_n`
under `P n h` converges in law to the law of `s` under `ν` tilted by `exp(⟪δ, h⟫ − hᵀIh/2)`: the
integral of every bounded continuous `g` converges to `∫ g(s)·exp(⟪δ, h⟫ − hᵀIh/2) dν(s, δ)`. -/
theorem tendsto_integral [Finite κ] (hP : IsLocallyAsymptoticallyNormal P Λ Δ I)
    {S : ∀ n, Ω n → EuclideanSpace ℝ κ} (hS : ∀ n, AEMeasurable (S n) (P n 0)) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    {ν : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hconv : ∀ f : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι →ᵇ ℝ,
      Tendsto (fun k => ∫ ω, f (S (φ k) ω, Δ (φ k) ω) ∂P (φ k) 0) atTop (𝓝 (∫ z, f z ∂ν)))
    (h : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ κ →ᵇ ℝ) :
    Tendsto (fun k => ∫ ω, g (S (φ k) ω) ∂P (φ k) h) atTop
      (𝓝 (∫ z, g z.1 * Real.exp (inner ℝ z.2 h - WithLp.ofLp h ⬝ᵥ I.mulVec (WithLp.ofLp h) / 2)
        ∂ν)) := by
  have := hP.isProbabilityMeasure_zero
  have := Fintype.ofFinite κ
  set c := WithLp.ofLp h ⬝ᵥ I.mulVec (WithLp.ofLp h) / 2 with hc
  set F2 : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → EuclideanSpace ℝ κ × ℝ :=
    fun z => (z.1, Real.exp (inner ℝ z.2 h - c)) with hF2
  have hF2c : Continuous F2 := by simp only [hF2]; fun_prop
  have : IsFiniteMeasure (ν.map F2) := Measure.isFiniteMeasure_map ν F2
  have hmarg := hP.map_snd_eq_multivariateGaussian hφ hconv
  have hint : ∫ z, z.2 ∂(ν.map F2) = 1 := by
    rw [integral_map hF2c.aemeasurable continuous_snd.aestronglyMeasurable]
    have h1 : ∫ z, (F2 z).2 ∂ν
        = ∫ δ, Real.exp (inner ℝ δ h) * Real.exp (-c) ∂(ν.map Prod.snd) := by
      rw [integral_map measurable_snd.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [hF2, sub_eq_add_neg, Real.exp_add]
    rw [h1, hmarg, integral_mul_const,
      integral_exp_inner_multivariateGaussian hP.posDef.posSemidef, inner_zero_left, zero_add,
      ← Real.exp_add, hc, add_neg_cancel, Real.exp_zero]
  have hexp : Continuous fun p : EuclideanSpace ℝ κ × ℝ => (p.1, Real.exp p.2) := by fun_prop
  have h' : ∀ f : EuclideanSpace ℝ κ × ℝ →ᵇ ℝ, Tendsto (fun k => ∫ ω,
      f (S (φ k) ω, Real.exp (Λ (φ k) h ω)) ∂P (φ k) 0) atTop (𝓝 (∫ z, f z ∂(ν.map F2))) := by
    intro f
    rw [integral_map hF2c.aemeasurable f.continuous.aestronglyMeasurable]
    exact hP.tendsto_integral_prod_logRatio hS hφ hconv h (f.compContinuous ⟨_, hexp⟩)
  have hlim := tendsto_integral_withDensity_of_tendsto_integral_prod (P := fun k => P (φ k) 0)
    (Q := fun k => P (φ k) h) (fun k => hS _)
    (fun k => Real.measurable_exp.comp_aemeasurable (hP.aemeasurable_logRatio _ h))
    (fun k ω => (Real.exp_pos _).le) (hφ.eventually (hP.eventually_eq_withDensity h))
    (hφ.eventually (hP.eventually_isProbabilityMeasure h)) hint h' g
  rwa [integral_map hF2c.aemeasurable (by fun_prop)] at hlim

/-- **Hájek's convolution theorem, with the factor identified.** In a LAN sequence of experiments,
let `S_n` be regular for the matrix `A` with limit law `L`: for every `h`, the law of `S_n − Ah`
under `P n h` converges to `L`. If `(S_n, Δ_n)` under `P n 0` converges in law to `ν` along
sample sizes `φ k → ∞`, then `L = 𝒩(0, A I⁻¹ Aᵀ) ∗ M` with `M` the law of `s − A I⁻¹ δ` under
`ν`. -/
theorem eq_conv_of_tendsto_integral [Fintype κ] [DecidableEq κ]
    (hP : IsLocallyAsymptoticallyNormal P Λ Δ I)
    (A : Matrix κ ι ℝ) {S : ∀ n, Ω n → EuclideanSpace ℝ κ}
    (hS : ∀ n, AEMeasurable (S n) (P n 0)) {L : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure L]
    (hreg : ∀ (h : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ κ →ᵇ ℝ),
      Tendsto (fun n => ∫ ω, g (S n ω - WithLp.toLp 2 (A.mulVec (WithLp.ofLp h))) ∂P n h) atTop
        (𝓝 (∫ y, g y ∂L)))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hconv : ∀ f : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι →ᵇ ℝ,
      Tendsto (fun k => ∫ ω, f (S (φ k) ω, Δ (φ k) ω) ∂P (φ k) 0) atTop (𝓝 (∫ z, f z ∂ν))) :
    L = multivariateGaussian 0 (A * I⁻¹ * A.transpose) ∗
      ν.map (fun z => z.1 - WithLp.toLp 2 (A.mulVec (I⁻¹.mulVec (WithLp.ofLp z.2)))) := by
  have hmarg := hP.map_snd_eq_multivariateGaussian hφ hconv
  refine eq_multivariateGaussian_conv_of_forall_tilt hP.posDef A hmarg fun h => ?_
  set c := WithLp.ofLp h ⬝ᵥ I.mulVec (WithLp.ofLp h) / 2 with hc
  set Ah : EuclideanSpace ℝ κ := WithLp.toLp 2 (A.mulVec (WithLp.ofLp h)) with hAh
  set ρ : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → ℝ :=
    fun z => Real.exp (inner ℝ z.2 h - c) with hρ
  have hρi : Integrable ρ ν := by
    have h1 : Integrable (fun δ : EuclideanSpace ℝ ι => Real.exp (inner ℝ δ h)
        * Real.exp (-c)) (multivariateGaussian 0 I) :=
      (Integrable.of_integral_ne_zero (by
        rw [integral_exp_inner_multivariateGaussian hP.posDef.posSemidef]
        exact (Real.exp_pos _).ne')).mul_const _
    rw [← hmarg] at h1
    refine ((integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).1 h1).congr
      (Eventually.of_forall fun z => ?_)
    simp [hρ, sub_eq_add_neg, Real.exp_add]
  have : IsFiniteMeasure (ν.withDensity fun z => ENNReal.ofReal (ρ z)) :=
    isFiniteMeasure_withDensity_ofReal hρi.2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map (by fun_prop : Measurable fun z : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι =>
      z.1 - Ah).aemeasurable f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq : ∫ z, (ENNReal.ofReal (ρ z)).toReal • f (z.1 - Ah) ∂ν
      = ∫ z, f (z.1 - Ah) * Real.exp (inner ℝ z.2 h - c) ∂ν :=
    integral_congr_ae (Eventually.of_forall fun z => by
      simp [hρ, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm])
  rw [heq]
  exact tendsto_nhds_unique ((hreg h f).comp hφ)
    (hP.tendsto_integral hS hφ hconv h (f.compContinuous ⟨fun y => y - Ah, by fun_prop⟩))

/-- **Hájek's convolution theorem.** In a LAN sequence of experiments with information `I`, the
limit law `L` of a statistic sequence regular for the matrix `A` (for every `h`, the law of
`S_n − Ah` under `P n h` converges to `L`) is `𝒩(0, A I⁻¹ Aᵀ)` convolved with a probability
law. -/
theorem exists_eq_conv [Fintype κ] [DecidableEq κ] (hP : IsLocallyAsymptoticallyNormal P Λ Δ I)
    (A : Matrix κ ι ℝ)
    {S : ∀ n, Ω n → EuclideanSpace ℝ κ} (hS : ∀ n, AEMeasurable (S n) (P n 0))
    {L : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure L]
    (hreg : ∀ (h : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ κ →ᵇ ℝ),
      Tendsto (fun n => ∫ ω, g (S n ω - WithLp.toLp 2 (A.mulVec (WithLp.ofLp h))) ∂P n h) atTop
        (𝓝 (∫ y, g y ∂L))) :
    ∃ M : Measure (EuclideanSpace ℝ κ), IsProbabilityMeasure M ∧
      L = multivariateGaussian 0 (A * I⁻¹ * A.transpose) ∗ M := by
  have := hP.isProbabilityMeasure_zero
  have hΔm := hP.aemeasurable_centralSeq
  -- the laws of the statistic and of the central sequence converge
  set μS : ℕ → ProbabilityMeasure (EuclideanSpace ℝ κ) :=
    fun n => ⟨(P n 0).map (S n), Measure.isProbabilityMeasure_map (hS n)⟩ with hμS
  have hμSlim : Tendsto μS atTop (𝓝 ⟨L, inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
    simp only [hμS, ProbabilityMeasure.coe_mk]
    refine (hreg 0 g).congr fun n => ?_
    rw [integral_map (hS n) g.continuous.aestronglyMeasurable]
    simp
  set μΔ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι) :=
    fun n => ⟨(P n 0).map (Δ n), Measure.isProbabilityMeasure_map (hΔm n)⟩ with hμΔ
  have hμΔlim : Tendsto μΔ atTop (𝓝 ⟨multivariateGaussian 0 I, inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
    simp only [hμΔ, ProbabilityMeasure.coe_mk]
    refine (hP.tendsto_integral_centralSeq g).congr fun n => ?_
    rw [integral_map (hΔm n) g.continuous.aestronglyMeasurable]
  -- the joint laws are tight, so a subsequence converges
  set μJ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) :=
    fun n => ⟨(P n 0).map (fun ω => (S n ω, Δ n ω)),
      Measure.isProbabilityMeasure_map ((hS n).prodMk (hΔm n))⟩ with hμJ
  have hμJc : ∀ n, (μJ n : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι))
      = (P n 0).map (fun ω => (S n ω, Δ n ω)) := fun n => rfl
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure _) : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι)) |
        μ ∈ Set.range μJ} := by
    refine IsTightMeasureSet.prodMk ?_ ?_
    · refine (isTightMeasureSet_range_of_tendsto hμSlim).subset ?_
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨μS n, ⟨n, rfl⟩, by simp [hμS, hμJ, Measure.fst_map_prodMk₀ (hΔm n)]⟩
    · refine (isTightMeasureSet_range_of_tendsto hμΔlim).subset ?_
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨μΔ n, ⟨n, rfl⟩, by simp [hμΔ, hμJ, Measure.snd_map_prodMk₀ (hS n)]⟩
  obtain ⟨ν, -, φ, hφmono, hφlim⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
      (fun n => subset_closure ⟨n, rfl⟩)
  have hconv : ∀ f : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι →ᵇ ℝ,
      Tendsto (fun k => ∫ ω, f (S (φ k) ω, Δ (φ k) ω) ∂P (φ k) 0) atTop
        (𝓝 (∫ z, f z ∂(ν : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι)))) := by
    intro f
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hφlim f).congr fun k => ?_
    rw [Function.comp_apply, hμJc,
      integral_map ((hS _).prodMk (hΔm _)) f.continuous.aestronglyMeasurable]
  exact ⟨_, Measure.isProbabilityMeasure_map (by fun_prop),
    hP.eq_conv_of_tendsto_integral A hS hreg hφmono.tendsto_atTop hconv⟩

end IsLocallyAsymptoticallyNormal

end LocalAsymptoticNormality

end ProbabilityTheory
