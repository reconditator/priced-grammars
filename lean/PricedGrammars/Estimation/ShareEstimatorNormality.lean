/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PricedGrammars.Estimation.CountShareDifferentiability
import PricedGrammars.Classical.Probability.CovarianceMatrix
import PricedGrammars.Classical.Probability.DeltaMethod
import PricedGrammars.Classical.Probability.GaussianTilt
import PricedGrammars.Classical.Probability.RatioDelta
import PricedGrammars.Classical.Probability.VectorRatio
import PricedGrammars.Estimation.CorpusStrongLaw
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Asymptotic normality of the share estimators at every charge, through the delta method for sample
  means

For independent identically distributed draws `W_k` from a law `ν`, and a finite family of square
integrable real statistics `X_i`, the sample means `X̄_n = n⁻¹·Σ_{k<n} X(W_k)` are asymptotically
normal (the multivariate central limit theorem), and so is `F(X̄_n)` for any map `F` of the means
that is differentiable at the true mean: `√n·(F(X̄_n) − F(mean)) ⇒ 𝒩(0, D·C·Dᵀ)`, with `C` the
covariance matrix of the statistics and `D` the matrix of the derivative of `F` at the mean on the
coordinate directions.

Applied to independent derivations drawn from the law at a share vector `m_true` of an admissible
grammar, on either arm (the grammar itself, or its cut skeleton, where the subtree charge is the
piece charge), the two share estimators of the unweighted corpora of the first `n` draws, and the
pooled subtree charges, are asymptotically normal at the general charge and for any base shares:

* `√n·(m̂^loc_n − m_true) ⇒ 𝒩(0, D_loc·C·D_locᵀ)`, with `C` the covariance matrix of the per-tree
  statistics (production counts, then subtree charges) and `D_loc` the derivative of the pooled
  share map at their mean;
* `√n·(m̂^pl_n − m_true) ⇒ 𝒩(0, D_pl·C_cnt·D_plᵀ)`, with `C_cnt` the covariance matrix of the
  per-tree production counts and `D_pl` the derivative of the count share map at their mean;
* `√n·(Γ̂_n − Γ̄_{γ,m_true}) ⇒ 𝒩(0, Σ_{Γ̂})` for some covariance matrix `Σ_{Γ̂}`;
* the block of the productions of each rule `R` in either share covariance has rank at most
  `n_R − 1`.

## Main definitions

* `Skeleton.sampleMeanPerTreeStats` — the mean per-tree statistics (production counts, then subtree
  charges) of the first `n` draws.

## Main results

### The delta method for sample means

* `tendstoInDistribution_map_sampleMean` — asymptotic normality of a differentiable map of the
  sample means, with the limit covariance `D·C·Dᵀ` written out; it rests on the delta method of
  `PricedGrammars.Classical.Probability.DeltaMethod` in the form that asks the
  measurability of the transformed sequence rather than of the map.

### The share estimators

* `Skeleton.shareAtCounts_const_mul`, `Skeleton.countSystemSolution_const_mul`,
  `Skeleton.countSystemShares_const_mul` — the share maps read counts up to scale.
* `Skeleton.rank_submatrix_mul_mul_transpose_le` — a block whose derivative rows sum to zero
  has rank at most its size minus one.
* `Skeleton.differentiableAt_flatten` — flattening rows commutes with differentiation.
* `Skeleton.pooledEstimate_ofSeq_eq`, `Skeleton.plugInEstimate_ofSeq_eq`,
  `Skeleton.pooledCharge_ofSeq_eq` — the estimators of a sample of `n ≥ 1` draws are the maps of its
  mean per-tree statistics.
* `Skeleton.tendstoInDistribution_pooledEstimate`,
  `Skeleton.tendstoInDistribution_plugInEstimate`,
  `Skeleton.tendstoInDistribution_pooledCharge` — the three limit laws, at an admissible
  grammar, on either arm.
* `Skeleton.rank_pooledCovariance_le`, `Skeleton.rank_plugInCovariance_le` — the
  per-rule rank bounds.

## Modeling decisions

* **The estimator is any random vector that agrees with the map of the sample means.** An
  estimator is often defined by its own formula (a statistic of a corpus) and agrees with `F` of
  the sample means only for `n ≥ 1`; the general theorem takes the estimator and the agreement as
  hypotheses, together with the measurability of the estimator. The map `F` need not be
  measurable.
* **Estimators are maps of per-tree means.** Every share estimator of a corpus of `n ≥ 1` trees is
  the corresponding share map (or pooled subtree-charge map) of the mean per-tree statistics,
  because every estimator reads counts and charges up to a common scale. The base shares enter only
  through the fallback at rules with no counts, which the maps never use near the mean, so no
  hypothesis on them is needed.
* **Pricing coordinates only.** The estimators are share maps read at charges computed from the
  counts; the drawn rows enter only as the law the corpus is drawn from. No probability row is
  formed or edited.
* **Vectors are read in Euclidean space.** The statistics, the means and the values of `F` are
  plain functions on finite index types; the convergence is stated for their `WithLp.toLp 2`
  readings, where Mathlib's `multivariateGaussian` lives.
* **Covariances are written out.** The share covariances are `D·C·Dᵀ` with `D` read from Mathlib's
  `fderiv` on coordinate directions and `C` from Mathlib's `covariance`; the covariance of the
  pooled subtree charges is only asserted to exist. The decidable-equality instances used to form
  the coordinate directions are arguments, so the statements hold for any choice of them.

## Scope

* Only first-order (delta-method) asymptotics; no rate and no moment of an estimator is claimed.
* No estimator of a covariance is constructed, and no closed form of the derivatives is given.
* The corpora are unweighted.
-/

@[expose] public section
section DeltaMethodSampleMeans

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace PricedGrammars

section SampleMean

variable {α Ω : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι] [decι : DecidableEq ι]

/-- **Asymptotic normality of a differentiable map of the sample means.** Let `W_k` be independent
draws with law `ν`, `X_i` a finite family of square-integrable statistics with mean
vector `m`, and `F` a map of mean vectors differentiable at `m`, with value `F(m) = Fm`. If an
estimator agrees, for every `n ≥ 1`, with `F` of the sample means of the first `n` draws, and is
measurable, then `√n·(estimator − Fm) ⇒ 𝒩(0, D·C·Dᵀ)`, where `D a j` is the derivative of `F` at
`m` in the coordinate direction `j`, read at `a`, and `C` is the covariance matrix of the
statistics. -/
theorem tendstoInDistribution_map_sampleMean {κ : Type*} [Fintype κ] [decκ : DecidableEq κ]
    (X : ι → α → ℝ) (hX : ∀ i, MemLp (X i) 2 ν)
    (W : ℕ → Ω → α) (hlaw : ∀ i, HasLaw (W i) ν P) (hindep : iIndepFun W P)
    {m : ι → ℝ} (hmean : ∀ i, ∫ a, X i a ∂ν = m i)
    {F : (ι → ℝ) → κ → ℝ} (hF : DifferentiableAt ℝ F m) {Fm : κ → ℝ} (hFm : F m = Fm)
    {D : Matrix κ ι ℝ} (hDF : ∀ a j, fderiv ℝ F m (Pi.single j 1) a = D a j)
    (est : ℕ → Ω → κ → ℝ)
    (hest : ∀ n, 0 < n → ∀ ω,
      est n ω = F (fun i => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X i (W k ω)))
    (hestm : ∀ n, AEMeasurable (fun ω => WithLp.toLp 2 (est n ω)) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n • (WithLp.toLp 2 (est n ω) - WithLp.toLp 2 Fm))
      atTop (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (fun _ => P)
      (multivariateGaussian 0 (D * Matrix.of (fun i j => covariance (X i) (X j) ν) * Dᵀ)) := by
  subst hFm
  set C : Matrix ι ι ℝ := Matrix.of (fun i j => covariance (X i) (X j) ν) with hCdef
  set Y : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω => vecLp X (W k ω) with hY
  have hC : C.PosSemidef := ProbabilityTheory.posSemidef_covMatrix hX
  set bar : ℕ → Ω → EuclideanSpace ℝ ι :=
    fun n ω => if n = 0 then WithLp.toLp 2 m else (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω
    with hbar
  have hbase' : TendstoInDistribution
      (fun n ω => ProbabilityTheory.sqrtScale n • (bar n ω - WithLp.toLp 2 m))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ => P)
      (multivariateGaussian 0 C) := by
    have h := ProbabilityTheory.tendstoInDistribution_sampleMean_vecLp X hX W hlaw hindep
    rw [show (fun i => ∫ a, X i a ∂ν) = m from funext hmean] at h
    refine h.congr (fun n => Filter.Eventually.of_forall fun ω => ?_)
      (Filter.Eventually.of_forall fun _ => rfl)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [ProbabilityTheory.sqrtScale, hbar]
    · have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
      simp only [ProbabilityTheory.sqrtScale, hbar, hY, if_neg hn0]
  -- the map in Euclidean coordinates and its derivative
  set eι := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ) with heι
  set eκ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ => ℝ) with heκ
  set g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ :=
    fun y => WithLp.toLp 2 (F (WithLp.ofLp y)) with hg
  set J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    (eκ.symm : (κ → ℝ) →L[ℝ] EuclideanSpace ℝ κ).comp
      ((fderiv ℝ F m).comp (eι : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ))) with hJ
  have hgd : HasFDerivAt g J (WithLp.toLp 2 m) := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι => F (eι y))
        ((fderiv ℝ F m).comp (eι : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ))) (WithLp.toLp 2 m) :=
      hF.hasFDerivAt.comp (WithLp.toLp 2 m) eι.hasFDerivAt
    exact eκ.symm.hasFDerivAt.comp (WithLp.toLp 2 m) h1
  have hJx : ∀ x, J x = WithLp.toLp 2 (D *ᵥ WithLp.ofLp x) := by
    intro x
    simp only [hJ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.coe_continuousLinearEquiv, PiLp.coe_symm_continuousLinearEquiv, heι, heκ]
    have hDm : D = Matrix.of (fun a j => fderiv ℝ F m (Pi.single j 1) a) := by
      ext a j
      exact (hDF a j).symm
    rw [Matrix.fderiv_apply_eq_mulVec, ← hDm]
  have hbarF : ∀ n, 0 < n → ∀ ω, g (bar n ω) = WithLp.toLp 2 (est n ω) := by
    intro n hn ω
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    rw [hest n hn ω, hg]
    simp only [hbar, if_neg hn0]
    congr 2
    funext i
    simp [hY, vecLp, Finset.sum_apply]
  have hYm : ∀ n, AEMeasurable
      (fun ω => ProbabilityTheory.sqrtScale n • (g (bar n ω) - g (WithLp.toLp 2 m))) P := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [hbar, if_true, sub_self, smul_zero]
      exact aemeasurable_const
    · have : (fun ω => ProbabilityTheory.sqrtScale n • (g (bar n ω) - g (WithLp.toLp 2 m))) =
          fun ω => ProbabilityTheory.sqrtScale n • (WithLp.toLp 2 (est n ω) - g (WithLp.toLp 2 m))
              :=
        funext fun ω => by rw [hbarF n hn ω]
      rw [this]
      change AEMeasurable (ProbabilityTheory.sqrtScale n •
        ((fun ω => WithLp.toLp 2 (est n ω)) - fun _ => g (WithLp.toLp 2 m))) P
      exact ((hestm n).sub aemeasurable_const).const_smul (ProbabilityTheory.sqrtScale n)
  have hdelta := tendstoInDistribution_deltaMethod_of_aemeasurable hgd
    ProbabilityTheory.sqrtScale_ne_zero ProbabilityTheory.tendsto_sqrtScale_inv hbase' hYm
  have hstep2 : TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n • (WithLp.toLp 2 (est n ω) - WithLp.toLp 2 (F m)))
      atTop (fun x => J (id x)) (fun _ => P) (multivariateGaussian 0 C) := by
    refine hdelta.congr (fun n => Filter.Eventually.of_forall fun ω => ?_)
      (Filter.Eventually.of_forall fun _ => rfl)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [ProbabilityTheory.sqrtScale, hbar]
    · have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
      change ProbabilityTheory.sqrtScale n • (g (bar n ω) - g (WithLp.toLp 2 m)) = _
      rw [hbarF n hn ω, ProbabilityTheory.sqrtScale, if_neg hn0]
  refine ProbabilityTheory.tendstoInDistribution_id_of_map hstep2 ?_
  -- the image of the Gaussian limit under the derivative
  have hadj : ∀ y, ContinuousLinearMap.adjoint J y = WithLp.toLp 2 (Dᵀ *ᵥ WithLp.ofLp y) := by
    intro y
    refine ext_inner_right ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hJx]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hDC : (D * C * Dᵀ).PosSemidef := by
    have := hC.mul_mul_conjTranspose_same D
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  refine ProbabilityTheory.map_multivariateGaussian hC hDC J fun y => ?_
  rw [hadj, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  conv_rhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

end SampleMean

end PricedGrammars

end DeltaMethodSampleMeans

section ShareEstimatorLimits

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

namespace PricedGrammars

namespace Skeleton

section Scaling

variable {V : Type*} [Fintype V] (H : Skeleton V)

/-- **The share map at counts is invariant under scaling the counts** by a positive constant. -/
theorem shareAtCounts_const_mul (γ m0 : H.ProdFun) (x : V → ℝ) (N : H.ProdFun) {c : ℝ}
    (hc : 0 < c) : H.shareAtCounts γ m0 x (fun R p => c * N R p) = H.shareAtCounts γ m0 x N := by
  funext R p
  have hm : H.ruleMass (fun R p => c * N R p) R = c * H.ruleMass N R := by
    simp only [ruleMass_apply, Finset.mul_sum]
  by_cases h : 0 < H.ruleMass N R
  · rw [H.shareAtCounts_of_pos γ m0 x _ (by rw [hm]; exact mul_pos hc h) p,
      H.shareAtCounts_of_pos γ m0 x _ h p]
    exact H.rowShareAt_const_mul γ x R (N R) hc.ne' p
  · rw [H.shareAtCounts_of_not_pos γ m0 x _ (by rw [hm]; exact fun h' => h (pos_of_mul_pos_right
      h' hc.le)) p, H.shareAtCounts_of_not_pos γ m0 x _ h p]

variable [DecidableEq V]

/-- **The count system solve is invariant under scaling the counts** by a nonzero constant: the
count matrix and the per-visit charge are ratios of counts. -/
theorem countSystemSolution_const_mul (γ N : H.ProdFun) {c : ℝ} (hc : c ≠ 0) :
    H.countSystemSolution γ (fun R p => c * N R p) = H.countSystemSolution γ N := by
  have hm : ∀ R, H.ruleMass (fun R p => c * N R p) R = c * H.ruleMass N R := fun R => by
    simp only [ruleMass_apply, Finset.mul_sum]
  have hM : H.countMatrix (fun R p => c * N R p) = H.countMatrix N := by
    ext R S
    rw [countMatrix_apply, countMatrix_apply, hm]
    rw [show ∑ p : H.Production R, c * N R p * (H.mult R p S : ℝ) =
      c * ∑ p : H.Production R, N R p * (H.mult R p S : ℝ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact mul_div_mul_left _ _ hc
  have hd : H.countCharge γ (fun R p => c * N R p) = H.countCharge γ N := by
    funext R
    rw [countCharge_apply, countCharge_apply, hm]
    rw [show ∑ p : H.Production R, c * N R p * γ R p = c * ∑ p : H.Production R, N R p * γ R p by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact mul_div_mul_left _ _ hc
  simp only [countSystemSolution, hM, hd]

/-- **The shares of a count vector are invariant under scaling the counts** by a positive
constant. -/
theorem countSystemShares_const_mul (γ m0 N : H.ProdFun) {c : ℝ} (hc : 0 < c) :
    H.countSystemShares γ m0 (fun R p => c * N R p) = H.countSystemShares γ m0 N := by
  simp only [countSystemShares, H.countSystemSolution_const_mul γ N hc.ne']
  exact H.shareAtCounts_const_mul γ m0 _ N hc

end Scaling

section BlockRank

/-- **A block with a null row sum has rank at most its size minus one.** For a matrix `D` whose
rows are grouped in blocks `Σ R, β R`, if the rows of the block `R` sum to zero, then the `R`
block of `D·C·Dᵀ` has rank at most `|β R| − 1`, for any square `C`. -/
theorem rank_submatrix_mul_mul_transpose_le {V : Type*} {β : V → Type*} [∀ R, Fintype (β R)]
    {ι : Type*} [Fintype ι] (D : Matrix (Σ R : V, β R) ι ℝ) (C : Matrix ι ι ℝ) (R : V)
    (h : ∀ j, ∑ q, D ⟨R, q⟩ j = 0) :
    ((D * C * Dᵀ).submatrix (Sigma.mk R) (Sigma.mk R)).rank ≤ Fintype.card (β R) - 1 := by
  set B := (D * C * Dᵀ).submatrix (Sigma.mk R) (Sigma.mk R) with hB
  have hB1 : B *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    funext p
    simp only [hB, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply, mul_one, Pi.zero_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h, mul_zero, Finset.sum_const_zero]
  by_cases hc : Fintype.card (β R) = 0
  · rw [hc]
    exact (B.rank_le_card_width).trans (by rw [hc])
  · obtain ⟨q⟩ : Nonempty (β R) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hc)
    have hne : (fun _ => (1 : ℝ)) ≠ (0 : β R → ℝ) := fun h1 => one_ne_zero (congrFun h1 q)
    have hk : LinearMap.ker B.mulVecLin ≠ ⊥ := by
      intro hbot
      have hmem : (fun _ => (1 : ℝ)) ∈ LinearMap.ker B.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hB1]
      rw [hbot, Submodule.mem_bot] at hmem
      exact hne hmem
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker B.mulVecLin) :=
      Nat.pos_of_ne_zero fun h0 => hk (Submodule.finrank_eq_zero.mp h0)
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at hrn
    rw [Matrix.rank]
    omega

end BlockRank

section Flatten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Type*} [Fintype V]
  {G : Skeleton V}

/-- **Flattening a family of rows commutes with differentiation.** A map into families of rows that
is differentiable at `x`, read as a map into functions on the disjoint union of the rows, is
differentiable at `x`, and its derivative is the flattened derivative. -/
theorem differentiableAt_flatten {F : E → G.ProdFun} {x : E} (hF : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ (fun y (a : Σ R : V, G.Production R) => F y a.1 a.2) x ∧
      ∀ v (a : Σ R : V, G.Production R),
        fderiv ℝ (fun y (a : Σ R : V, G.Production R) => F y a.1 a.2) x v a = fderiv ℝ F x v a.1 a.2
            := by
  set L : E →L[ℝ] ((Σ R : V, G.Production R) → ℝ) := ContinuousLinearMap.pi fun a =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Production a.1 => ℝ) a.2).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun R => G.Production R → ℝ) a.1).comp (fderiv ℝ F
          x))
    with hL
  have h : HasFDerivAt (fun y (a : Σ R : V, G.Production R) => F y a.1 a.2) L x :=
    hasFDerivAt_pi'.2 fun a =>
      hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hF.hasFDerivAt a.1) a.2
  exact ⟨h.differentiableAt, fun v a => by rw [h.fderiv]; rfl⟩

end Flatten

section Sample

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **The sample mean of the per-tree statistics** of the first `n` derivations of a sequence. JUNK
VALUE: `0` at `n = 0`. -/
noncomputable def sampleMeanPerTreeStats (cut : Bool) (γ : G.ProdFun) (τ : ℕ → G.Derivation s)
    (n : ℕ) : ((Σ R : V, G.Production R) ⊕ V) → ℝ :=
  fun j => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, perTreeStats cut γ (τ k) j

/-- The production coordinates of the sample mean totals are the counts of the unweighted corpus of
the first `n` derivations, over `n`. -/
theorem sampleMeanPerTreeStats_inl (cut : Bool) (γ : G.ProdFun) (τ : ℕ → G.Derivation s) (n : ℕ)
    (R : V) (p : G.Production R) :
    sampleMeanPerTreeStats cut γ τ n (Sum.inl ⟨R, p⟩) =
      (n : ℝ)⁻¹ * (Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n).count R p := by
  simp only [sampleMeanPerTreeStats, perTreeStats_inl, Corpus.ofSeq_count, one_mul]

/-- The rule coordinates of the sample mean totals are the subtree charges (piece charges on the cut
arm) of the unweighted corpus of the first `n` derivations, over `n`. -/
theorem sampleMeanPerTreeStats_inr (cut : Bool) (γ : G.ProdFun) (τ : ℕ → G.Derivation s) (n : ℕ)
    (S : V) :
    sampleMeanPerTreeStats cut γ τ n (Sum.inr S) = (n : ℝ)⁻¹ *
      cond cut ((Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n).pieceSubtreeCharge γ S)
        ((Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n).subtreeCharge γ S) := by
  simp only [sampleMeanPerTreeStats, perTreeStats_inr]
  cases cut <;> simp [Corpus.ofSeq_subtreeCharge, Corpus.ofSeq_pieceSubtreeCharge]

/-- **The pooled subtree charges of a sample are the pooled subtree charges of its mean totals**, on
either arm (pooled piece charges on the cut arm). Here the sample is the unweighted corpus of the
first `n ≥ 1` derivations. -/
theorem pooledCharge_ofSeq_eq (cut : Bool) (γ : G.ProdFun) (τ : ℕ → G.Derivation s) {n : ℕ}
    (hn : 0 < n) :
    cond cut ((Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n).piecePooledCharge γ)
        ((Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n).pooledCharge γ) =
      G.pooledChargeOfTotals (sampleMeanPerTreeStats cut γ τ n) := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  funext S
  simp only [pooledChargeOfTotals, sampleMeanPerTreeStats_inr, sampleMeanPerTreeStats_inl,
      ruleMass_apply,
    ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hn']
  cases cut <;> rfl

/-- **The pooled estimate of a sample is the pooled share map of its mean totals**, on either arm
and at any base shares. Here the sample is the unweighted corpus of the first `n ≥ 1` derivations.
-/
theorem pooledEstimate_ofSeq_eq (cut : Bool) (γ m0 : G.ProdFun) (τ : ℕ → G.Derivation s)
    {n : ℕ} (hn : 0 < n) :
    cond cut ((Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n).cutPooledEstimate γ m0)
        ((Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n).pooledEstimate γ m0) =
      pooledShareMap cut γ m0 (sampleMeanPerTreeStats cut γ τ n) := by
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hw := pooledCharge_ofSeq_eq cut γ τ hn
  have hN : (fun R p => sampleMeanPerTreeStats cut γ τ n (Sum.inl ⟨R, p⟩)) =
      fun R p => (n : ℝ)⁻¹ * (Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n).count R p :=
    funext fun R => funext fun p => sampleMeanPerTreeStats_inl cut γ τ n R p
  set c := Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n with hc
  set z := sampleMeanPerTreeStats cut γ τ n with hz
  cases cut
  · change G.shareAtCounts γ m0 (c.pooledCharge γ) c.count =
      G.shareAtCounts γ m0 (G.pooledChargeOfTotals z) (fun R p => z (Sum.inl ⟨R, p⟩))
    change c.pooledCharge γ = G.pooledChargeOfTotals z at hw
    rw [← hw, hN, G.shareAtCounts_const_mul γ m0 _ _ hpos]
  · change (Condensation.cutGraph G).shareAtCounts γ m0 (c.piecePooledCharge γ) c.count =
      (Condensation.cutGraph G).shareAtCounts γ m0 (G.pooledChargeOfTotals z)
        (fun R p => z (Sum.inl ⟨R, p⟩))
    change c.piecePooledCharge γ = G.pooledChargeOfTotals z at hw
    rw [← hw]
    exact ((Condensation.cutGraph G).shareAtCounts_const_mul γ m0 _ c.count hpos).symm.trans
      (congrArg ((Condensation.cutGraph G).shareAtCounts γ m0 (c.piecePooledCharge γ)) hN.symm)

/-- **The plug-in estimate of a sample is the count share map of its mean counts.** -/
theorem plugInEstimate_ofSeq_eq (cut : Bool) (γ m0 : G.ProdFun) (τ : ℕ → G.Derivation s)
    {n : ℕ} (hn : 0 < n) :
    cond cut ((Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate γ m0)
        ((Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n).plugInEstimate γ m0) =
      countShareMap cut γ m0 (fun a => sampleMeanPerTreeStats cut γ τ n (Sum.inl a)) := by
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hN : (fun R p => sampleMeanPerTreeStats cut γ τ n (Sum.inl ⟨R, p⟩)) =
      fun R p => (n : ℝ)⁻¹ * (Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n).count R p :=
    funext fun R => funext fun p => sampleMeanPerTreeStats_inl cut γ τ n R p
  set c := Corpus.ofSeq τ (fun _ => 1) (fun _ => one_pos) n with hc
  set z := sampleMeanPerTreeStats cut γ τ n with hz
  cases cut
  · change G.countSystemShares γ m0 c.count =
      G.countSystemShares γ m0 (fun R p => z (Sum.inl ⟨R, p⟩))
    rw [hN, G.countSystemShares_const_mul γ m0 _ hpos]
  · change (Condensation.cutGraph G).countSystemShares γ m0 c.count =
      (Condensation.cutGraph G).countSystemShares γ m0 (fun R p => z (Sum.inl ⟨R, p⟩))
    exact ((Condensation.cutGraph G).countSystemShares_const_mul γ m0 c.count hpos).symm.trans
      (congrArg ((Condensation.cutGraph G).countSystemShares γ m0) hN.symm)

omit [DecidableEq V] in
/-- **Every statistic of the first `n` draws is almost everywhere measurable.** The draws take
values in a countable space with measurable singletons, so any function of finitely many of them is
measurable. -/
theorem aemeasurable_of_firstDraws {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → G.Derivation s} (hτ : ∀ i, AEMeasurable (τ i) P) (n : ℕ) {β : Type*}
    [MeasurableSpace β] (Φ : (Fin n → G.Derivation s) → β) :
    AEMeasurable (fun ω => Φ (fun i => τ i ω)) P :=
  (measurable_of_countable Φ).comp_aemeasurable (aemeasurable_pi_lambda _ fun i => hτ i)

end Sample

section Normality

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **Asymptotic normality of the pooled estimate.** For a data sample from the law at a share
vector `m_true` of an admissible grammar, on either arm, and any base shares, the pooled estimates
of the unweighted corpora of the first `n` draws satisfy `√n·(m̂^loc_n − m_true) ⇒ 𝒩(0, D·C·Dᵀ)`,
with `D` the derivative of the pooled share map at the mean per-tree statistics and `C` the
covariance matrix of the per-tree statistics. -/
theorem tendstoInDistribution_pooledEstimate (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    {instT : DecidableEq ((Σ R : V, G.Production R) ⊕ V)} {instS : DecidableEq (Σ R : V,
        G.Production R)} :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n •
        (WithLp.toLp 2 (fun a : Σ R : V, G.Production R =>
            cond cut
              ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPooledEstimate
                γ m0)
              ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledEstimate
                γ m0) a.1 a.2)
          - WithLp.toLp 2 (fun a : Σ R : V, G.Production R => mstar a.1 a.2)))
      atTop (id : EuclideanSpace ℝ (Σ R : V, G.Production R) → EuclideanSpace ℝ (Σ R : V,
          G.Production R))
      (fun _ => P)
      (multivariateGaussian 0
        (Matrix.of (fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
            fderiv ℝ (pooledShareMap cut γ m0) (meanPerTreeStats cut γ mstar s)
              (@Pi.single _ (fun _ => ℝ) _ instT j 1) a.1 a.2) *
          Matrix.of (fun (i j : (Σ R : V, G.Production R) ⊕ V) =>
            covariance (fun τ => perTreeStats cut γ τ i)
            (fun τ => perTreeStats cut γ τ j) (G.shareLaw cut γ mstar s)) *
          (Matrix.of (fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
            fderiv ℝ (pooledShareMap cut γ m0) (meanPerTreeStats cut γ mstar s)
              (@Pi.single _ (fun _ => ℝ) _ instT j 1) a.1 a.2))ᵀ)) := by
  have hprob := isProbabilityMeasure_shareLaw hadm cut hmstar s
  obtain ⟨hval, hdiff, -⟩ := pooledShareMap_meanPerTreeStats hadm cut hmstar m0
  obtain ⟨hdF, hfd⟩ := differentiableAt_flatten hdiff
  exact tendstoInDistribution_map_sampleMean (decι := instT) (decκ := instS)
    (ν := G.shareLaw cut γ mstar s) (X := fun j τ => perTreeStats cut γ τ j)
    (fun j => memLp_perTreeStats hadm cut hmstar j) τ
    hdata.hasLaw hdata.indep (m := meanPerTreeStats cut γ mstar s) (fun i => rfl) hdF
    (funext fun a => by rw [hval]) (fun a j => hfd _ a)
    (fun n ω a => cond cut
      ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPooledEstimate γ m0)
      ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledEstimate γ m0)
      a.1 a.2)
    (fun n hn ω => by
      funext a
      rw [pooledEstimate_ofSeq_eq cut γ m0 (fun i => τ i ω) hn]
      rfl)
    (fun n => aemeasurable_of_firstDraws (fun i => (hdata.hasLaw i).aemeasurable) n
      (fun t => WithLp.toLp 2 (fun a : Σ R : V, G.Production R => cond cut
        ((⟨n, t, fun _ => 1, fun _ => one_pos⟩ : G.Corpus s).cutPooledEstimate γ m0)
        ((⟨n, t, fun _ => 1, fun _ => one_pos⟩ : G.Corpus s).pooledEstimate γ m0) a.1 a.2)))

/-- **Asymptotic normality of the plug-in estimate.** For a data sample from the law at a share
vector `m_true` of an admissible grammar, on either arm, and any base shares, the plug-in estimates
of the unweighted corpora of the first `n` draws satisfy `√n·(m̂^pl_n − m_true) ⇒ 𝒩(0, D·C·Dᵀ)`,
with `D` the derivative of the count share map at the mean production counts and `C` the covariance
matrix of the per-tree production counts. -/
theorem tendstoInDistribution_plugInEstimate (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    {instS : DecidableEq (Σ R : V, G.Production R)} :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n •
        (WithLp.toLp 2 (fun a : Σ R : V, G.Production R =>
            cond cut
              ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate
                γ m0)
              ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate
                γ m0) a.1 a.2)
          - WithLp.toLp 2 (fun a : Σ R : V, G.Production R => mstar a.1 a.2)))
      atTop (id : EuclideanSpace ℝ (Σ R : V, G.Production R) → EuclideanSpace ℝ (Σ R : V,
          G.Production R))
      (fun _ => P)
      (multivariateGaussian 0
        (Matrix.of (fun (a : Σ R : V, G.Production R) (j : Σ R : V, G.Production R) =>
            fderiv ℝ (countShareMap cut γ m0)
              (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
              (@Pi.single _ (fun _ => ℝ) _ instS j 1) a.1 a.2) *
          Matrix.of (fun (i j : Σ R : V, G.Production R) =>
            covariance (fun τ => (Corpus.unweighted ![τ]).count i.1 i.2)
            (fun τ => (Corpus.unweighted ![τ]).count j.1 j.2) (G.shareLaw cut γ mstar s)) *
          (Matrix.of (fun (a : Σ R : V, G.Production R) (j : Σ R : V, G.Production R) =>
            fderiv ℝ (countShareMap cut γ m0)
              (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
              (@Pi.single _ (fun _ => ℝ) _ instS j 1) a.1 a.2))ᵀ)) := by
  have hprob := isProbabilityMeasure_shareLaw hadm cut hmstar s
  obtain ⟨hval, hdiff, -⟩ := countShareMap_meanPerTreeStats hadm cut hmstar m0
  obtain ⟨hdF, hfd⟩ := differentiableAt_flatten hdiff
  exact tendstoInDistribution_map_sampleMean (decι := instS) (decκ := instS)
    (ν := G.shareLaw cut γ mstar s) (X := fun j τ => (Corpus.unweighted ![τ]).count j.1 j.2)
    (fun j => memLp_perTreeStats hadm cut hmstar (Sum.inl j)) τ
    hdata.hasLaw hdata.indep (m := fun a => meanPerTreeStats cut γ mstar s (Sum.inl a)) (fun i
        => rfl)
    hdF (funext fun a => by rw [hval]) (fun a j => hfd _ a)
    (fun n ω a => cond cut
      ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate γ m0)
      ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate γ m0)
      a.1 a.2)
    (fun n hn ω => by
      funext a
      rw [plugInEstimate_ofSeq_eq cut γ m0 (fun i => τ i ω) hn]
      rfl)
    (fun n => aemeasurable_of_firstDraws (fun i => (hdata.hasLaw i).aemeasurable) n
      (fun t => WithLp.toLp 2 (fun a : Σ R : V, G.Production R => cond cut
        ((⟨n, t, fun _ => 1, fun _ => one_pos⟩ : G.Corpus s).cutPlugInEstimate γ m0)
        ((⟨n, t, fun _ => 1, fun _ => one_pos⟩ : G.Corpus s).plugInEstimate γ m0) a.1 a.2)))

/-- **Asymptotic normality of the pooled subtree charges.** For a data sample from the law at a
share vector `m_true` of an admissible grammar, on either arm, the pooled subtree charges (piece
charges on the cut arm) of the unweighted corpora of the first `n` draws satisfy
`√n·(Γ̂_n − Γ̄_{γ,m_true}) ⇒ 𝒩(0, Σ)` for some covariance matrix `Σ`, with `Γ̄_{γ,m_true}` the
solved charges at `m_true` on that arm. -/
theorem tendstoInDistribution_pooledCharge (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∃ SigmaW : Matrix V V ℝ, TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n •
        (WithLp.toLp 2 (cond cut
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).piecePooledCharge γ)
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledCharge γ))
          - WithLp.toLp 2 ((G.cutIf cut).chargedLfp γ mstar)))
      atTop (id : EuclideanSpace ℝ V → EuclideanSpace ℝ V) (fun _ => P)
      (multivariateGaussian 0 SigmaW) := by
  classical
  have hprob := isProbabilityMeasure_shareLaw hadm cut hmstar s
  obtain ⟨hval, hdiff⟩ := pooledChargeOfTotals_meanPerTreeStats hadm cut hmstar
  exact ⟨_, tendstoInDistribution_map_sampleMean
    (ν := G.shareLaw cut γ mstar s) (X := fun j τ => perTreeStats cut γ τ j)
    (fun j => memLp_perTreeStats hadm cut hmstar j) τ
    hdata.hasLaw hdata.indep (m := meanPerTreeStats cut γ mstar s) (fun i => rfl) hdiff hval
    (D := Matrix.of fun a j => fderiv ℝ G.pooledChargeOfTotals (meanPerTreeStats cut γ mstar s)
      (Pi.single j 1) a) (fun a j => rfl)
    (fun n ω => cond cut
      ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).piecePooledCharge γ)
      ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledCharge γ))
    (fun n hn ω => pooledCharge_ofSeq_eq cut γ (fun i => τ i ω) hn)
    (fun n => aemeasurable_of_firstDraws (fun i => (hdata.hasLaw i).aemeasurable) n
      (fun t => WithLp.toLp 2 (cond cut
        ((⟨n, t, fun _ => 1, fun _ => one_pos⟩ : G.Corpus s).piecePooledCharge γ)
        ((⟨n, t, fun _ => 1, fun _ => one_pos⟩ : G.Corpus s).pooledCharge γ))))⟩

/-- **The pooled covariance has per-rule rank at most `n_R − 1`.** At an admissible charge and a
share vector `m_true`, on either arm, the block of the productions of a rule `R` in `D·C·Dᵀ` (the
limit covariance of the pooled estimate, with `D` the derivative of the pooled share map at the mean
per-tree statistics and `C` the covariance matrix of the per-tree statistics) has rank at most
`n_R − 1`: every row of the pooled share map sums to `n_R` near the mean totals, so the rows of `D`
in the block of `R` sum to zero. -/
theorem rank_pooledCovariance_le (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    {instT : DecidableEq ((Σ R : V, G.Production R) ⊕ V)} (R : V) :
    ((Matrix.of (fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
            fderiv ℝ (pooledShareMap cut γ m0) (meanPerTreeStats cut γ mstar s)
              (@Pi.single _ (fun _ => ℝ) _ instT j 1) a.1 a.2) *
          Matrix.of (fun (i j : (Σ R : V, G.Production R) ⊕ V) =>
            covariance (fun τ => perTreeStats cut γ τ i)
            (fun τ => perTreeStats cut γ τ j) (G.shareLaw cut γ mstar s)) *
          (Matrix.of (fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
            fderiv ℝ (pooledShareMap cut γ m0) (meanPerTreeStats cut γ mstar s)
              (@Pi.single _ (fun _ => ℝ) _ instT j 1) a.1 a.2))ᵀ).submatrix
      (Sigma.mk R) (Sigma.mk R)).rank ≤ G.n R - 1 := by
  obtain ⟨-, hdiff, hsum⟩ := pooledShareMap_meanPerTreeStats hadm cut hmstar m0
  exact rank_submatrix_mul_mul_transpose_le _ _ R fun j => sum_fderiv_apply_eq_zero hdiff hsum _ R

/-- **The plug-in covariance has per-rule rank at most `n_R − 1`.** At an admissible charge and a
share vector `m_true`, on either arm, the block of the productions of a rule `R` in `D·C·Dᵀ` (the
limit covariance of the plug-in estimate, with `D` the derivative of the count share map at the mean
production counts and `C` the covariance matrix of the per-tree production counts) has rank at most
`n_R − 1`. -/
theorem rank_plugInCovariance_le (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    {instS : DecidableEq (Σ R : V, G.Production R)} (R : V) :
    ((Matrix.of (fun (a : Σ R : V, G.Production R) (j : Σ R : V, G.Production R) =>
            fderiv ℝ (countShareMap cut γ m0)
              (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
              (@Pi.single _ (fun _ => ℝ) _ instS j 1) a.1 a.2) *
          Matrix.of (fun (i j : Σ R : V, G.Production R) =>
            covariance (fun τ => (Corpus.unweighted ![τ]).count i.1 i.2)
            (fun τ => (Corpus.unweighted ![τ]).count j.1 j.2) (G.shareLaw cut γ mstar s)) *
          (Matrix.of (fun (a : Σ R : V, G.Production R) (j : Σ R : V, G.Production R) =>
            fderiv ℝ (countShareMap cut γ m0)
              (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
              (@Pi.single _ (fun _ => ℝ) _ instS j 1) a.1 a.2))ᵀ).submatrix
      (Sigma.mk R) (Sigma.mk R)).rank ≤ G.n R - 1 := by
  obtain ⟨-, hdiff, hsum⟩ := countShareMap_meanPerTreeStats hadm cut hmstar m0
  exact rank_submatrix_mul_mul_transpose_le _ _ R fun j => sum_fderiv_apply_eq_zero hdiff hsum _ R

/-- **The shares of a count vector are invariant under scaling the counts of each rule** by a
positive factor of that rule. -/
theorem countSystemShares_rule_mul {V : Type*} [Fintype V] [DecidableEq V]
    (H : PricedGrammars.Skeleton V) (γ m0 N : H.ProdFun) {c : V → ℝ}
    (hc : ∀ (R : V), (0 : ℝ) < c R) : (H.countSystemShares γ m0 fun R p ↦ c R * N R p) =
    H.countSystemShares γ m0 N := by
  have hmass : ∀ R, H.ruleMass (fun R p => c R * N R p) R = c R * H.ruleMass N R := fun R => by
    simp only [ruleMass_apply, Finset.mul_sum]
  have hM : H.countMatrix (fun R p => c R * N R p) = H.countMatrix N := by
    funext R S
    rw [countMatrix_apply, countMatrix_apply, hmass]
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (hc R).ne'
  have hd : H.countCharge γ (fun R p => c R * N R p) = H.countCharge γ N := by
    funext R
    rw [countCharge_apply, countCharge_apply, hmass]
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (hc R).ne'
  have hx : H.countSystemSolution γ (fun R p => c R * N R p) = H.countSystemSolution γ N := by
    simp only [countSystemSolution, hM, hd]
  rw [countSystemShares_eq, countSystemShares_eq, hx]
  funext R p
  simp only [shareAtCounts, hmass, mul_pos_iff_of_pos_left (hc R)]
  split_ifs
  · exact H.rowShareAt_const_mul γ _ R (N R) (hc R).ne' p
  · rfl

end Normality

end Skeleton

end PricedGrammars

end ShareEstimatorLimits
