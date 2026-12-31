/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Tools for a vector ratio central limit theorem

A delta-method route to a vector central limit theorem for ratio estimators needs three pieces of
linear and probabilistic bookkeeping, which this module supplies: the image of a centred
multivariate Gaussian under a continuous linear map, the restatement of a convergence in
distribution at an identified limit law, and the vector of coordinate ratios on a Euclidean
space. It also records that the derivative of a map of coordinate vectors acts as its matrix.

## Main definitions

* `ProbabilityTheory.coordRatio` — the ratio of two coordinates of a Euclidean space.
* `ProbabilityTheory.vecRatioMap` — the vector of coordinate ratios, numerators indexed by `(i, 0)`
  and denominators by `(i, 1)`.

## Main results

* `ProbabilityTheory.map_multivariateGaussian` — the image of a centred multivariate Gaussian
  `N(0, C)` under a continuous linear map `L` is `N(0, D)`, for positive semidefinite `C`,
  `D` with `Lᵀy ⬝ C ⬝ Lᵀy = y ⬝ D ⬝ y` for every `y`.
* `ProbabilityTheory.charFun_map_clm` — the characteristic function of a pushforward along a
  continuous linear map is the characteristic function reparametrized by the adjoint.
* `ProbabilityTheory.tendstoInDistribution_id_of_map` — a convergence in distribution whose limit
  variable has an identified law is restated with that law as the limit measure and the
  identity as the limit variable.
* `ProbabilityTheory.ofLp_vecRatioMap` — the `i`-th coordinate of the vector ratio map is the ratio
  of
  the coordinates `(i, 0)` and `(i, 1)`.
* `Matrix.fderiv_apply_eq_mulVec` — the derivative of a map of coordinate vectors, applied to a
  vector,
  is the matrix of its values on the coordinate directions applied to that vector.

## Modeling decisions

* **Ratio map.** The raw statistics live on `ι × Fin 2` (numerator `(i, 0)`, denominator
  `(i, 1)`) and the ratios on `ι`, so the ratio map is a map between two Euclidean spaces.
* **Covariance on quadratic forms.** The Gaussian image takes the conjugated covariance as a
  hypothesis on quadratic forms rather than through a matrix representation of `L`.
* **Division.** `coordRatio` divides in `ℝ`, so a vanishing denominator gives the junk value
  `0`.

## Scope

* No central limit theorem, ratio-map derivative or estimator is stated in this module: it
  supplies the characteristic function of a linear image, the Gaussian image, the limit-law
  restatement, the ratio map and the matrix form of a Fréchet derivative only.
* The Gaussian image is for centred Gaussians and needs both covariances positive
  semidefinite.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, ch. 3 (the delta
  method).

## Tags

delta method, multivariate Gaussian, ratio estimator, covariance, characteristic function
-/

@[expose] public section

open scoped ENNReal Matrix
open MeasureTheory ProbabilityTheory


namespace ProbabilityTheory

/-! ### Linear images of centred multivariate Gaussians

`isGaussian_map` says a linear image of a Gaussian is Gaussian; the statements below
identify the resulting *covariance*, through the characteristic function:
`charFun_multivariateGaussian` evaluates it, `Measure.ext_of_charFun` says it
determines the measure. -/

section GaussianImage

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The characteristic function of a pushforward along a continuous linear map is
the characteristic function reparametrized by the adjoint. No hypothesis on `μ`; in
particular `μ` need not be a probability measure. -/
theorem charFun_map_clm (μ : Measure (EuclideanSpace ℝ ι))
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) :
    charFun (μ.map L) y = charFun μ (ContinuousLinearMap.adjoint L y) := by
  rw [charFun_apply, charFun_apply,
    integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [ContinuousLinearMap.adjoint_inner_right])

/-- **The linear image of a centred multivariate Gaussian is the centred multivariate Gaussian of
the conjugated covariance.** For positive semidefinite covariances `C` and `D` and a continuous
linear map `L`, the conjugation is supplied as a hypothesis on quadratic forms —
`Lᵀ y ⬝ C ⬝ Lᵀ y = y ⬝ D ⬝ y` — which is exactly the shape a variance computation produces, and
avoids committing to a matrix representation of `L`. -/
theorem map_multivariateGaussian {C : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    (hC : C.PosSemidef) (hD : D.PosSemidef)
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (hquad : ∀ y : EuclideanSpace ℝ κ,
      WithLp.ofLp (ContinuousLinearMap.adjoint L y) ⬝ᵥ
          C.mulVec (WithLp.ofLp (ContinuousLinearMap.adjoint L y))
        = WithLp.ofLp y ⬝ᵥ D.mulVec (WithLp.ofLp y)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) C).map L
      = multivariateGaussian (0 : EuclideanSpace ℝ κ) D := by
  refine Measure.ext_of_charFun (funext fun y => ?_)
  rw [charFun_map_clm _ L y, charFun_multivariateGaussian hC,
    charFun_multivariateGaussian hD]
  simp [hquad y]

end GaussianImage

/-! ### Convergence in distribution, restated at an identified limit law

`TendstoInDistribution` names both a limit random variable and the measure it
lives on; only the pushforward is a statement about the sequence. This is the
bookkeeping that turns an identified pushforward into the `id`-form. -/

section LimitLaw

variable {ι E Ω Ω' Ω'' : Type*} {l : Filter ι}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]

/-- If the limit variable's law is identified, the convergence may be restated
with that law as the limit measure and the identity as the limit variable. -/
theorem tendstoInDistribution_id_of_map {X : ι → Ω → E} {Z : Ω' → E}
    {ν : Measure E} [IsProbabilityMeasure ν]
    (h : TendstoInDistribution X l Z (fun _ => μ) μ') (hmap : μ'.map Z = ν) :
    TendstoInDistribution X l (id : E → E) (fun _ => μ) ν := by
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert h.tendsto using 2
  simp only [Measure.map_id]
  exact congrArg nhds (Subtype.ext hmap.symm)

end LimitLaw

/-! ### Coordinate ratios on a Euclidean space

The ratio of an arbitrary pair of coordinates of an arbitrary finite-dimensional Euclidean
space. -/

section CoordRatio

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The ratio of two coordinates. JUNK VALUE: `0` where `x q = 0`. -/
noncomputable def coordRatio (p q : J) (x : EuclideanSpace ℝ J) : ℝ :=
  WithLp.ofLp x p / WithLp.ofLp x q

end CoordRatio

/-! ### The vector ratio map

One coordinate ratio per index, assembled into a map between Euclidean spaces. -/

section VecRatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vector of coordinate ratios: numerators indexed by `(i, 0)`, denominators by `(i, 1)`; a
coordinate with denominator `0` is `0`. -/
noncomputable def vecRatioMap (x : EuclideanSpace ℝ (ι × Fin 2)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => coordRatio (i, 0) (i, 1) x

omit [Fintype ι] [DecidableEq ι] in
/-- The `i`-th coordinate of the vector ratio map. -/
@[simp] theorem ofLp_vecRatioMap (x : EuclideanSpace ℝ (ι × Fin 2)) (i : ι) :
    WithLp.ofLp (vecRatioMap x) i = WithLp.ofLp x (i, 0) / WithLp.ofLp x (i, 1) := rfl

end VecRatio

end ProbabilityTheory

namespace Matrix

open Filter Topology in
/-- The derivative of a map of coordinate vectors, read on the coordinate directions, acts as its
matrix. -/
theorem fderiv_apply_eq_mulVec {ι : Type*} [Fintype ι] [decι : DecidableEq ι] {κ : Type*}
    {F : (ι → ℝ) → κ → ℝ} {m : ι → ℝ} (v : ι → ℝ) : (fderiv ℝ F m : (ι → ℝ) → κ → ℝ) v = ((Matrix.of
    : (κ → ι → ℝ) → Matrix κ ι ℝ) fun a j ↦ (fderiv ℝ F m : (ι → ℝ) → κ → ℝ) (Pi.single j (1 : ℝ))
    a).mulVec v := by
  funext a
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Pi.single j (v j) : ι → ℝ) = v j • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

end Matrix
