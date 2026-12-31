/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PricedGrammars.Classical.Probability.CovarianceMatrix
import Mathlib.Probability.Distributions.Gaussian.Fernique
import PricedGrammars.Classical.Probability.CramerWold

/-!
# Projections, exponential moments and tilting of a multivariate Gaussian

Textbook facts about Mathlib's multivariate Gaussian `𝒩(m, S)` on `EuclideanSpace ℝ ι`, for a
positive semidefinite covariance matrix `S`, and the multivariate central limit theorem with
`𝒩(0, S)` as its limit.

* **Projections.** The pairing `⟪·, v⟫` pushes `𝒩(m, S)` to the real Gaussian with mean `⟪m, v⟫`
  and variance `vᵀSv`.
* **Exponential moments.** `∫ exp ⟪z, v⟫ d𝒩(m, S) = exp (⟪m, v⟫ + vᵀSv/2)`.
* **Gaussian tilting (Cameron–Martin in finite dimension).** The centred Gaussian `𝒩(0, S)` with
  density `exp(⟪z, b⟫ − bᵀSb/2)` is the Gaussian `𝒩(Sb, S)`.
* **The central limit theorem with a Gaussian limit.** For an i.i.d. square-integrable sequence
  of random vectors whose projection variances are the quadratic forms of `S`, the centred and
  `√n`-scaled partial sums converge in distribution to `𝒩(0, S)`. For the sample means of a
  finite family of square-integrable statistics, `S` is the covariance matrix of the family.
* **Blocks.** On a sum index, the first block of a Gaussian vector minus a constant is Gaussian,
  and splitting the space into its two blocks is continuous.

## Main results

* `ProbabilityTheory.map_inner_multivariateGaussian` — the projections, for positive semidefinite
  `S`.
* `ProbabilityTheory.integral_exp_inner_multivariateGaussian` — the exponential moments of the
  projections, for positive semidefinite `S`.
* `ProbabilityTheory.withDensity_exp_inner_multivariateGaussian` — Gaussian tilting, for a centred
  Gaussian and positive semidefinite `S`.
* `ProbabilityTheory.tendstoInDistribution_clt_multivariateGaussian` — the multivariate central
  limit theorem with the limit `𝒩(0, S)`, for positive semidefinite `S`.
* `ProbabilityTheory.tendstoInDistribution_sampleMean_vecLp` — the multivariate central limit
  theorem for the sample means of square-integrable statistics of independent draws.
* `ProbabilityTheory.map_fst_sub_multivariateGaussian` — the first block of a Gaussian on a sum
  index, minus a constant, is Gaussian.
* `ProbabilityTheory.continuous_toLp_sumInl_toLp_sumInr` — splitting a Euclidean space on a sum
  index is continuous.

## Modeling decisions

* **Coordinates.** Gaussians are Mathlib's `multivariateGaussian` on `EuclideanSpace ℝ ι`, with
  covariance a matrix; the pairing is the Euclidean inner product and a matrix acts on the
  underlying coordinate vector (`WithLp.ofLp`, `WithLp.toLp`).
* **Tilts are densities.** A tilted law is `Measure.withDensity` of the real exponential, read in
  `ℝ≥0∞` through `ENNReal.ofReal`.
* **The limit of the central limit theorem is constructed.** The Cramér–Wold form
  `ProbabilityTheory.tendstoInDistribution_clt` takes a limit with prescribed projection laws as a
  hypothesis; here `𝒩(0, S)` is shown to be such a limit, so no hypothesis on the limit remains.

## Scope

Gaussian tilting is stated for a centred Gaussian only (a mean `m` is recovered by translating).
Every statement about a Gaussian with a given covariance matrix assumes it positive semidefinite,
as `multivariateGaussian` requires for its covariance to be `S`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Ch. 6.

## Tags

multivariate Gaussian, moment generating function, Gaussian tilting, Cameron–Martin
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory

namespace ProbabilityTheory

/-- **The projections of a multivariate Gaussian**: `⟪·, v⟫` pushes `𝒩(m, S)` to the real Gaussian
with mean `⟪m, v⟫` and variance `vᵀSv`. Here `S` is positive semidefinite. -/
theorem map_inner_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m v : EuclideanSpace ℝ ι) :
    (multivariateGaussian m S).map (fun z => (inner ℝ z v : ℝ))
      = gaussianReal (inner ℝ m v) (WithLp.ofLp v ⬝ᵥ S.mulVec (WithLp.ofLp v)).toNNReal := by
  have hcoe : (⇑(innerSL ℝ v) : EuclideanSpace ℝ ι → ℝ) = fun u => (inner ℝ v u : ℝ) := rfl
  have hfun : (fun z : EuclideanSpace ℝ ι => (inner ℝ z v : ℝ)) = ⇑(innerSL ℝ v) := by
    rw [hcoe]; funext z; exact real_inner_comm v z
  have hmem : MemLp id 2 (multivariateGaussian m S) := IsGaussian.memLp_two_id
  have hvar : Var[⇑(innerSL ℝ v); multivariateGaussian m S]
      = WithLp.ofLp v ⬝ᵥ S.mulVec (WithLp.ofLp v) := by
    rw [hcoe, ← covarianceBilin_self hmem v, covarianceBilin_multivariateGaussian hS v v]
  have hint : ∫ x, (innerSL ℝ v) x ∂(multivariateGaussian m S) = inner ℝ m v := by
    rw [IsGaussian.integral_dual, integral_id_multivariateGaussian, hcoe]
    exact real_inner_comm _ _
  rw [hfun, IsGaussian.map_eq_gaussianReal, hint, hvar]

/-- **The exponential moments of a multivariate Gaussian along a direction**:
`∫ exp ⟪z, v⟫ d𝒩(m, S) = exp (⟪m, v⟫ + vᵀ S v / 2)`. Here `S` is positive semidefinite. -/
theorem integral_exp_inner_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m v : EuclideanSpace ℝ ι) :
    ∫ z, Real.exp (inner ℝ z v) ∂(multivariateGaussian m S)
      = Real.exp (inner ℝ m v + WithLp.ofLp v ⬝ᵥ S.mulVec (WithLp.ofLp v) / 2) := by
  have hq : 0 ≤ WithLp.ofLp v ⬝ᵥ S.mulVec (WithLp.ofLp v) := by
    simpa using hS.dotProduct_mulVec_nonneg (WithLp.ofLp v)
  have h := mgf_gaussianReal (map_inner_multivariateGaussian hS m v) 1
  simp only [mgf, one_mul, one_pow, mul_one, Real.coe_toNNReal _ hq] at h
  exact h

/-- **Gaussian tilting.** The centred Gaussian `𝒩(0, S)` with density `exp(⟪z, b⟫ − bᵀSb/2)` is the
Gaussian `𝒩(Sb, S)`. Here `S` is positive semidefinite. -/
theorem withDensity_exp_inner_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (b : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 S).withDensity (fun z => ENNReal.ofReal
        (Real.exp (inner ℝ z b - WithLp.ofLp b ⬝ᵥ S.mulVec (WithLp.ofLp b) / 2)))
      = multivariateGaussian (WithLp.toLp 2 (S.mulVec (WithLp.ofLp b))) S := by
  set N := multivariateGaussian (0 : EuclideanSpace ℝ ι) S with hN
  set c := WithLp.ofLp b ⬝ᵥ S.mulVec (WithLp.ofLp b) with hc
  have hproj := map_inner_multivariateGaussian hS
  have hq : ∀ v : EuclideanSpace ℝ ι, 0 ≤ WithLp.ofLp v ⬝ᵥ S.mulVec (WithLp.ofLp v) := fun v => by
    simpa using hS.dotProduct_mulVec_nonneg (WithLp.ofLp v)
  -- exponential moments of the projections under the centred Gaussian
  have hexp : ∀ v : EuclideanSpace ℝ ι, ∫ z, Real.exp (inner ℝ z v) ∂N
      = Real.exp (WithLp.ofLp v ⬝ᵥ S.mulVec (WithLp.ofLp v) / 2) := fun v => by
    rw [hN, integral_exp_inner_multivariateGaussian hS, inner_zero_left, zero_add]
  have hexpi : ∀ v : EuclideanSpace ℝ ι, Integrable (fun z => Real.exp (inner ℝ z v)) N :=
    fun v => Integrable.of_integral_ne_zero (by rw [hexp v]; exact (Real.exp_pos _).ne')
  set ρ : EuclideanSpace ℝ ι → ℝ := fun z => Real.exp (inner ℝ z b - c / 2) with hρ
  have hρm : Measurable ρ := by fun_prop
  have hρexp : ∀ (t : ℝ) (a z : EuclideanSpace ℝ ι),
      ρ z * Real.exp (t * inner ℝ z a)
        = Real.exp (inner ℝ z (t • a + b)) * Real.exp (-(c / 2)) := by
    intro t a z
    rw [hρ]; dsimp only
    rw [← Real.exp_add, ← Real.exp_add, inner_add_right, real_inner_smul_right]
    ring_nf
  -- the tilted law is a probability law
  have hmass : ∫ z, ρ z ∂N = 1 := by
    have : ∀ z, ρ z = Real.exp (inner ℝ z b) * Real.exp (-(c / 2)) := fun z => by
      simpa using hρexp 0 b z
    simp_rw [this, integral_mul_const, hexp b, ← Real.exp_add]
    simp [hc]
  have hρi : Integrable ρ N := Integrable.of_integral_ne_zero (by rw [hmass]; exact one_ne_zero)
  have hLprob : IsProbabilityMeasure (N.withDensity fun z => ENNReal.ofReal (ρ z)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρi (Eventually.of_forall fun z => (Real.exp_pos _).le),
      hmass, ENNReal.ofReal_one]
  -- every projection has the shifted Gaussian law
  refine Measure.ext_of_forall_map_inner_eq fun a => ?_
  set X : EuclideanSpace ℝ ι → ℝ := fun z => inner ℝ z a with hX
  have hXm : Measurable X := by fun_prop
  -- symmetric quadratic algebra
  have hsym : WithLp.ofLp b ⬝ᵥ S.mulVec (WithLp.ofLp a)
      = WithLp.ofLp a ⬝ᵥ S.mulVec (WithLp.ofLp b) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hT : S.transpose = S := by
      have := hS.isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [hT]
  have hquad : ∀ t : ℝ, WithLp.ofLp (t • a + b) ⬝ᵥ S.mulVec (WithLp.ofLp (t • a + b))
      = t ^ 2 * (WithLp.ofLp a ⬝ᵥ S.mulVec (WithLp.ofLp a))
        + 2 * t * (WithLp.ofLp a ⬝ᵥ S.mulVec (WithLp.ofLp b)) + c := by
    intro t
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hc, hsym]
    ring
  have hmgfL : ∀ t : ℝ, mgf X (N.withDensity fun z => ENNReal.ofReal (ρ z)) t
      = Real.exp (inner ℝ (WithLp.toLp 2 (S.mulVec (WithLp.ofLp b))) a * t
          + (WithLp.ofLp a ⬝ᵥ S.mulVec (WithLp.ofLp a)) * t ^ 2 / 2) := by
    intro t
    rw [mgf, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have h1 : ∀ z, (ENNReal.ofReal (ρ z)).toReal • Real.exp (t * X z)
        = Real.exp (inner ℝ z (t • a + b)) * Real.exp (-(c / 2)) := fun z => by
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, hX, hρexp t a]
    simp_rw [h1, integral_mul_const, hexp, ← Real.exp_add, hquad]
    congr 1
    have : (inner ℝ (WithLp.toLp 2 (S.mulVec (WithLp.ofLp b))) a : ℝ)
        = WithLp.ofLp a ⬝ᵥ S.mulVec (WithLp.ofLp b) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [this]; ring
  have hmgfR : ∀ t : ℝ, mgf X (multivariateGaussian (WithLp.toLp 2 (S.mulVec (WithLp.ofLp b))) S) t
      = Real.exp (inner ℝ (WithLp.toLp 2 (S.mulVec (WithLp.ofLp b))) a * t
          + (WithLp.ofLp a ⬝ᵥ S.mulVec (WithLp.ofLp a)) * t ^ 2 / 2) := by
    intro t
    rw [mgf_gaussianReal (hproj _ a) t, Real.coe_toNNReal _ (hq a)]
  have hmgf : mgf X (N.withDensity fun z => ENNReal.ofReal (ρ z))
      = mgf X (multivariateGaussian (WithLp.toLp 2 (S.mulVec (WithLp.ofLp b))) S) :=
    funext fun t => (hmgfL t).trans (hmgfR t).symm
  have hset : integrableExpSet X (N.withDensity fun z => ENNReal.ofReal (ρ z)) = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    have h := hmgfL t
    exact Integrable.of_integral_ne_zero (by rw [← mgf, h]; exact (Real.exp_pos _).ne')
  have hcm := eqOn_complexMGF_of_mgf hmgf
  rw [hset, interior_univ] at hcm
  exact Measure.ext_of_complexMGF_eq hXm.aemeasurable hXm.aemeasurable
    (funext fun z => hcm (Set.mem_univ z.re))

/-- **The multivariate central limit theorem with a Gaussian limit.** For an i.i.d.
square-integrable sequence of random vectors whose projection variances are the quadratic forms of
a positive semidefinite matrix `S`, the centred and `√n`-scaled partial sums converge in
distribution to `𝒩(0, S)`. -/
theorem tendstoInDistribution_clt_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hL2 : MemLp (Y 0) 2 P)
    (hvar : ∀ a : EuclideanSpace ℝ ι, Var[fun ω => (inner ℝ (Y 0 ω) a : ℝ); P]
      = WithLp.ofLp a ⬝ᵥ S.mulVec (WithLp.ofLp a)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ •
        (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • (∫ ω, Y 0 ω ∂P)))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ => P)
      (multivariateGaussian 0 S) := by
  refine tendstoInDistribution_clt aemeasurable_id hindep hident hL2 fun a => ⟨by fun_prop, ?_⟩
  have h := map_inner_multivariateGaussian hS 0 a
  rw [inner_zero_left] at h
  rw [hvar a]
  exact h

/-- **A shifted block of a multivariate Gaussian is Gaussian.** The image of the Gaussian with mean
`m` and positive semidefinite covariance `S` on a sum index, under the first block of coordinates
minus a constant `H`, is the Gaussian with mean the first block of `m` minus `H` and covariance the
first diagonal block of `S`. -/
theorem map_fst_sub_multivariateGaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef)
    (m : EuclideanSpace ℝ (ι ⊕ κ)) (H : EuclideanSpace ℝ ι) :
    (multivariateGaussian m S).map (fun z : EuclideanSpace ℝ (ι ⊕ κ) =>
        WithLp.toLp 2 (fun a => WithLp.ofLp z (Sum.inl a)) - H)
      = multivariateGaussian (WithLp.toLp 2 (fun a => WithLp.ofLp m (Sum.inl a)) - H)
          (S.submatrix Sum.inl Sum.inl) := by
  have hm : Measurable (fun z : EuclideanSpace ℝ (ι ⊕ κ) =>
      WithLp.toLp 2 (fun a => WithLp.ofLp z (Sum.inl a)) - H) :=
    (by fun_prop : Continuous _).measurable
  have : IsProbabilityMeasure ((multivariateGaussian m S).map
      (fun z : EuclideanSpace ℝ (ι ⊕ κ) =>
        WithLp.toLp 2 (fun a => WithLp.ofLp z (Sum.inl a)) - H)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine Measure.ext_of_forall_map_inner_eq fun u => ?_
  set ub : EuclideanSpace ℝ (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim (WithLp.ofLp u) 0) with hub
  have h1 : (fun y => (inner ℝ y u : ℝ)) ∘
        (fun z : EuclideanSpace ℝ (ι ⊕ κ) =>
          WithLp.toLp 2 (fun a => WithLp.ofLp z (Sum.inl a)) - H)
      = (fun x => x - inner ℝ H u) ∘ (fun z => (inner ℝ z ub : ℝ)) := by
    funext z
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Function.comp_apply, PiLp.sub_apply, hub, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [Measure.map_map (by fun_prop) hm, h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_inner_multivariateGaussian hS, gaussianReal_map_sub_const,
    map_inner_multivariateGaussian (hS.submatrix Sum.inl)]
  congr 1
  · simp only [hub, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  · congr 1
    simp [hub, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]

/-- **Splitting a Euclidean space on a sum index is continuous**: the map sending a vector indexed
by `ι ⊕ κ` to the pair of its `ι`-block and its `κ`-block. -/
theorem continuous_toLp_sumInl_toLp_sumInr {ι κ : Type*} :
    Continuous (fun z : EuclideanSpace ℝ (ι ⊕ κ) =>
      (WithLp.toLp 2 (fun a => WithLp.ofLp z (Sum.inl a)),
        WithLp.toLp 2 (fun b => WithLp.ofLp z (Sum.inr b)))) := by
  fun_prop

section SampleMean

variable {α Ω : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι] [decι : DecidableEq ι]

/-- **The multivariate central limit theorem for sample means.** For independent draws `W_k` with
law `ν` and a finite family of square-integrable statistics `X_i`,
`√n·(n⁻¹ Σ_{k<n} X(W_k) − ∫X dν)` converges in law to the centred Gaussian with the covariance
matrix of the family. -/
theorem tendstoInDistribution_sampleMean_vecLp (X : ι → α → ℝ)
    (hX : ∀ i, MemLp (X i) 2 ν) (W : ℕ → Ω → α) (hlaw : ∀ i, HasLaw (W i) ν P)
    (hindep : iIndepFun W P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, vecLp X (W k ω)
        - WithLp.toLp 2 (fun i => ∫ a, X i a ∂ν)))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ => P)
      (multivariateGaussian 0 (ProbabilityTheory.covMatrix X ν)) := by
  set m : ι → ℝ := fun i => ∫ a, X i a ∂ν with hm
  set Y : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω => vecLp X (W k ω) with hY
  -- the per-draw vectors: measurable, independent, identically distributed, square integrable
  have hmemν : MemLp (vecLp X) 2 ν := MemLp.of_eval_piLp hX
  have hae : AEMeasurable (vecLp X) ν := hmemν.aestronglyMeasurable.aemeasurable
  have hmap : ∀ i, P.map (W i) = ν := fun i => (hlaw i).map_eq
  have hbase : ∀ i, IdentDistrib (W i) (W 0) P P := fun i =>
    ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable, by rw [hmap i, hmap 0]⟩
  have hident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i =>
    show IdentDistrib (vecLp X ∘ W i) (vecLp X ∘ W 0) P P from
      (hbase i).comp_of_aemeasurable (by rw [hmap i]; exact hae)
  have hindep' : iIndepFun Y P := hindep.comp₀ (fun _ : ℕ => vecLp X)
    (fun i => (hlaw i).aemeasurable) fun i => by rw [hmap i]; exact hae
  have hasm : AEStronglyMeasurable (vecLp X) (P.map (W 0)) := by
    rw [hmap 0]
    exact hmemν.aestronglyMeasurable
  have hL2 : MemLp (Y 0) 2 P :=
    (memLp_map_measure_iff (μ := P) (f := W 0) (g := vecLp X) hasm
      (hlaw 0).aemeasurable).mp (by rw [hmap 0]; exact hmemν)
  have hmean : ∫ ω, Y 0 ω ∂P = WithLp.toLp 2 m := by
    rw [← integral_map (hlaw 0).aemeasurable hasm, hmap 0,
      integral_vecLp fun i => (hX i).integrable one_le_two]
  have hvar : ∀ c : EuclideanSpace ℝ ι,
      Var[fun ω => (inner ℝ (Y 0 ω) c : ℝ); P]
        = WithLp.ofLp c ⬝ᵥ (ProbabilityTheory.covMatrix X ν).mulVec (WithLp.ofLp c) := by
    intro c
    have hmi : AEMeasurable (fun a : α => (inner ℝ (vecLp X a) c : ℝ)) ν :=
      ((continuous_id.inner continuous_const).measurable).comp_aemeasurable hae
    have hcomp : (fun ω => (inner ℝ (Y 0 ω) c : ℝ))
        = (fun a => (inner ℝ (vecLp X a) c : ℝ)) ∘ W 0 := rfl
    rw [hcomp, ← variance_map (by rw [hmap 0]; exact hmi)
      (hlaw 0).aemeasurable, hmap 0]
    exact variance_inner_vecLp hX c
  -- the central limit theorem for the per-draw vectors
  have hclt := tendstoInDistribution_clt_multivariateGaussian
    (ProbabilityTheory.posSemidef_covMatrix hX) hindep' hident hL2 hvar
  rw [hmean] at hclt
  refine hclt.congr (fun n => Filter.Eventually.of_forall fun ω => ?_)
    (Filter.Eventually.of_forall fun _ => rfl)
  change (Real.sqrt n)⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • WithLp.toLp 2 m) =
    Real.sqrt n • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω - WithLp.toLp 2 m)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have e1 : (Real.sqrt n)⁻¹ = Real.sqrt n * ((n : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
    have e2 : (Real.sqrt n)⁻¹ * (n : ℝ) = Real.sqrt n := by
      rw [inv_mul_eq_div, Real.div_sqrt]
    rw [smul_sub, smul_sub, smul_smul, smul_smul]
    congr 1
    · rw [e1]
    · rw [e2]

end SampleMean

end ProbabilityTheory
