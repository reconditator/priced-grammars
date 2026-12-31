/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.Variance
public import PricedGrammars.Classical.PolynomialSystem.HarrisBackbone
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Classical.PolynomialSystem.LeastSolution

/-!
# The offspring generating function of a multitype Galton–Watson process

A multitype Galton–Watson process with a finite set `V` of types is given by one offspring law per
type: `μ R` is a probability measure on offspring vectors `x : V → ℕ`, `x S` counting the children
of type `S` of an individual of type `R`. This module works at the level of the **offspring
generating function** `genFun μ s R = ∫ x, ∏ S, s S ^ x S ∂μ R`, a vector of power series in
`s : V → ℝ`: its elementary properties on the cube `[0, 1]^V`, the mean matrix, the tangent bound at
`𝟙`, and the extinction vector as the least fixed point of `genFun μ` in the cube, reached by the
iterates `(genFun μ)^[n] 0`. A probabilistic monotone polynomial system is the finitely supported
case: its offspring laws are finite sums of point masses, and its generating function, mean matrix
and extinction vector are `MonotonePolySystem.evalReal`, `MonotonePolySystem.meanMatrix` and
`MonotonePolySystem.extinctionProb`.

## Main definitions

* `MultitypeGaltonWatson.genFun` — the offspring generating function `s ↦ (∫ ∏ S, s S ^ x S)_R`.
* `MultitypeGaltonWatson.lmeanMatrix` — the mean matrix `(R, S) ↦ ∫⁻ x, x S ∂μ R` in `ℝ≥0∞`.
* `MultitypeGaltonWatson.HasMeanMatrix` — `M` is the real mean matrix of `μ`: nonnegative
  entries, each the finite mean number of children of a type.
* `MultitypeGaltonWatson.extinctionVector` — the supremum of the iterates `(genFun μ)^[n] 0`.
* `MonotonePolySystem.offspringMeasure` — the offspring law of a type under a monotone
  polynomial system: mass `coeff R k` at the exponent vector `exponent R k` of each monomial.

## Main results

The results on `genFun μ` and `extinctionVector μ` in `MultitypeGaltonWatson` take `μ R` a
probability measure for every type `R`; the mean-matrix bridges take none. The polynomial-system
identities hold for every monotone polynomial system, probabilistic or not, except the variance,
which takes the offspring measure of the type to be a probability measure.

* `MultitypeGaltonWatson.genFun_eq_tsum` — for every `s : V → ℝ`,
  `genFun μ s R = ∑' x, (μ R).real {x} * ∏ S, s S ^ x S`.
* `MultitypeGaltonWatson.genFun_one`, `MultitypeGaltonWatson.genFun_zero`,
  `MultitypeGaltonWatson.genFun_mem_Icc`, `MultitypeGaltonWatson.monotoneOn_genFun`,
  `MultitypeGaltonWatson.continuousOn_genFun` — `genFun μ 𝟙 = 𝟙`, `genFun μ 0 R` is the mass of
  the empty offspring vector, and on `[0, 1]^V` the generating function takes values in
  `[0, 1]^V` and is monotone and continuous.
* `MultitypeGaltonWatson.iterate_genFun_mem_Icc`,
  `MultitypeGaltonWatson.monotone_iterate_genFun_zero` — the iterates stay in the cube, and the
  iterates from `0` increase with `n`.
* `MultitypeGaltonWatson.tendsto_iterate_genFun_zero`,
  `MultitypeGaltonWatson.genFun_extinctionVector`,
  `MultitypeGaltonWatson.isLeast_extinctionVector` — the iterates `(genFun μ)^[n] 0` converge to
  `extinctionVector μ`, the least fixed point of `genFun μ` in `[0, 1]^V`.
* `MultitypeGaltonWatson.HasMeanMatrix.lmeanMatrix_eq_map`,
  `MultitypeGaltonWatson.HasMeanMatrix.integrable_natCast`,
  `MultitypeGaltonWatson.HasMeanMatrix.integral_eq` — under `HasMeanMatrix μ M`, the mean matrix
  is `M` read in `ℝ≥0∞`, each coordinate `x S` is integrable, and its mean is `M R S`.
* `MultitypeGaltonWatson.one_sub_genFun_le`, `MultitypeGaltonWatson.one_sub_genFun_one_sub_le` —
  the tangent bound at `𝟙`: under `HasMeanMatrix μ M` and for `y` in the cube,
  `1 - genFun μ y R ≤ (M *ᵥ (𝟙 - y)) R`, equivalently `𝟙 - genFun μ (𝟙 - y) ≤ M *ᵥ y`.
* `MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff` — the offspring measures of a
  monotone polynomial system are probability measures exactly when it is probabilistic.
* `MonotonePolySystem.genFun_offspringMeasure`, `MonotonePolySystem.hasMeanMatrix_offspringMeasure`,
  `MonotonePolySystem.extinctionVector_offspringMeasure` — for every monotone polynomial system
  `F`: the generating function of its offspring measures is `F.evalReal` at every real point,
  their real mean matrix is `F.meanMatrix`, and their extinction vector is `F.extinctionProb`.
* `MonotonePolySystem.offspringMeasure_apply_eq_sum`,
  `MonotonePolySystem.ae_offspringMeasure_eq_zero` — the mass of a set of offspring vectors is
  the sum of the coefficients of the monomials whose exponent vector lies in it; a type absent
  from every monomial of `R` is almost surely absent from the offspring vector of `R`.
* `MonotonePolySystem.integral_offspringMeasure`, `MonotonePolySystem.integrable_offspringMeasure`,
  `MonotonePolySystem.memLp_two_offspringMeasure`,
  `MonotonePolySystem.lintegral_sq_offspringMeasure_ne_top`,
  `MonotonePolySystem.variance_offspringMeasure` — the moments at finite support: every real
  function `f` of the offspring vector is integrable and square-integrable under each offspring
  measure, with integral `Σ_k coeff R k · f (exponent R k)`; the offspring counts have finite
  second moments; and, when the offspring measure of `R` is a probability measure, the variance of
  `f` is `Σ_k coeff R k · f (exponent R k) ^ 2 − (Σ_k coeff R k · f (exponent R k)) ^ 2`.
* `MonotonePolySystem.summable_mul_log_measureReal_offspringMeasure` — the `L log L` condition
  `Σ_k k log k · ℙ(|ξ_R| = k) < ∞` on the total number of children `|ξ_R|` holds under the
  offspring measures of every monotone polynomial system: the series has finitely many nonzero
  terms.

## Modeling decisions

* An offspring law is a measure `μ R` on `V → ℕ` with the product σ-algebra; for finite `V` this
  space is countable with measurable singletons, so every function on it is measurable and every
  integral is a sum over point masses (`genFun_eq_tsum`). Laws of infinite support are covered.
* `V` is a finite type. A countably infinite type set is not covered: `V → ℕ` is then
  uncountable and the mean matrix is infinite.
* The generating function is defined at every real point as a Bochner integral; off the cube,
  where the integrand may fail to be integrable, it is the Bochner convention's value, and the
  analytic statements are made on the cube.
* The mean matrix is defined in `ℝ≥0∞`, where it exists for every law. A real mean matrix `M`
  enters as the hypothesis `HasMeanMatrix μ M`: `M ≥ 0` entrywise and
  `∫⁻ x, x S ∂μ R = ENNReal.ofReal (M R S)`, the analogue of the single-type
  `GaltonWatson.lintegral_natCast_eq_ofReal`. Nonnegativity is part of the hypothesis because the
  `ℝ≥0∞` equation alone does not force it (a negative entry and a zero mean both read as `0`).
* The orientation is that of `MonotonePolySystem.meanMatrix`: `M R S` is the mean number of
  children of type `S` of an individual of type `R`, and the tangent bound reads `M *ᵥ (𝟙 - y)`.
* No random process is constructed here. `extinctionVector μ` is defined as the supremum of the
  iterates `(genFun μ)^[n] 0`, which stand for the probabilities that generation `n` is empty
  through the generating-function identity of the process; the least-fixed-point
  characterisation is a theorem.
* `MonotonePolySystem.offspringMeasure` sums one point mass per monomial, so two monomials with
  the same exponent vector add their coefficients; no merging is needed.

## Scope

* No process, filtration or martingale is built; the identification of `extinctionVector μ`
  with the extinction probabilities of a process is not stated here.
* The tangent bound is proved at `𝟙` only; no bound at a general point of the cube, no convexity
  statement and no Jacobian of `genFun μ` away from the polynomial case are proved here.
* Nothing is said about when `extinctionVector μ` is `𝟙` or below `𝟙`, nor about the uniqueness
  of fixed points other than the extinction vector.
* The generating function is studied on `[0, 1]^V` only; no analytic continuation is considered.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, chapter II.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, chapter V.

## Tags

multitype Galton–Watson process, branching process, probability generating function,
extinction probability, mean matrix
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Set Topology
open scoped ENNReal Matrix

namespace MultitypeGaltonWatson

variable {V : Type*} {μ : V → Measure (V → ℕ)}

/-! ### The mean matrix -/

section Mean

variable (μ) in
/-- The **mean matrix** of the offspring laws `μ`, in `ℝ≥0∞`: the `(R, S)` entry is the mean
number of children of type `S` of an individual of type `R`. -/
def lmeanMatrix : Matrix V V ℝ≥0∞ := Matrix.of fun R S ↦ ∫⁻ x, (x S : ℝ≥0∞) ∂μ R

theorem lmeanMatrix_apply (R S : V) : lmeanMatrix μ R S = ∫⁻ x, (x S : ℝ≥0∞) ∂μ R := rfl

variable (μ) in
/-- `M` is the **real mean matrix** of the offspring laws `μ`: every entry `M R S` is
nonnegative and is the (finite) mean number of children of type `S` of an individual of type
`R`. -/
structure HasMeanMatrix (M : Matrix V V ℝ) : Prop where
  /-- The entries are nonnegative. -/
  nonneg : ∀ R S, 0 ≤ M R S
  /-- The mean number of children of type `S` of a type-`R` individual is `M R S`. -/
  lintegral_eq : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ∂μ R = ENNReal.ofReal (M R S)

namespace HasMeanMatrix

variable {M : Matrix V V ℝ}

/-- Under a real mean matrix `M`, `lmeanMatrix μ` is `M` read in `ℝ≥0∞`. -/
theorem lmeanMatrix_eq_map (hM : HasMeanMatrix μ M) : lmeanMatrix μ = M.map ENNReal.ofReal := by
  ext R S
  exact hM.lintegral_eq R S

variable [Finite V]

/-- Under a real mean matrix, the number of children of each type is integrable. -/
theorem integrable_natCast (hM : HasMeanMatrix μ M) (R S : V) :
    Integrable (fun x : V → ℕ ↦ (x S : ℝ)) (μ R) := by
  refine ⟨(Measurable.of_discrete).aestronglyMeasurable, ?_⟩
  simp [HasFiniteIntegral, hM.lintegral_eq]

/-- Under a real mean matrix `M`, `M R S` is the mean number of children of type `S` of an
individual of type `R`, as a Bochner integral. -/
theorem integral_eq (hM : HasMeanMatrix μ M) (R S : V) : ∫ x, (x S : ℝ) ∂μ R = M R S := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ Nat.cast_nonneg _)
    (Measurable.of_discrete).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]
  rw [hM.lintegral_eq, ENNReal.toReal_ofReal (hM.nonneg R S)]

end HasMeanMatrix

end Mean

variable [Fintype V]

/-! ### The generating function on the cube -/

/-- The **offspring generating function** of the multitype Galton–Watson process whose type-`R`
individuals have offspring law `μ R`: `genFun μ s R = ∫ x, ∏ S, s S ^ x S ∂μ R`, the generating
function of the offspring vector of a type-`R` individual. JUNK VALUE: `0` at an `s` where the
product is not integrable (the Bochner convention); at a law and `s ∈ [0, 1]^V` it is integrable
(`MultitypeGaltonWatson.integrable_prod_pow`). -/
def genFun (μ : V → Measure (V → ℕ)) (s : V → ℝ) (R : V) : ℝ :=
  ∫ x, ∏ S, s S ^ x S ∂μ R

variable (μ) in
/-- The **extinction vector** of the multitype Galton–Watson process with offspring laws `μ`: the
supremum (and limit) of the iterates `(genFun μ)^[n] 0`, whose `R` coordinate stands for the
probability that generation `n` of the process started from one type-`R` individual is empty. -/
def extinctionVector : V → ℝ := ⨆ n, (genFun μ)^[n] 0

theorem extinctionVector_apply (R : V) :
    extinctionVector μ R = ⨆ n, (genFun μ)^[n] 0 R :=
  iSup_apply

theorem prod_pow_mem_Icc {s : V → ℝ} (hs : s ∈ Icc (0 : V → ℝ) 1) (x : V → ℕ) :
    ∏ S, s S ^ x S ∈ Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg fun S _ ↦ pow_nonneg (hs.1 S) _,
    prod_le_one (fun S _ ↦ pow_nonneg (hs.1 S) _) fun S _ ↦ pow_le_one₀ (hs.1 S) (hs.2 S)⟩

variable [∀ R, IsProbabilityMeasure (μ R)]

/-- **The generating function as a power series**: for offspring laws that are probability measures,
at every real point, `genFun μ s R = ∑' x, (μ R).real {x} * ∏ S, s S ^ x S`. -/
theorem genFun_eq_tsum (s : V → ℝ) (R : V) :
    genFun μ s R = ∑' x, (μ R).real {x} * ∏ S, s S ^ x S := by
  rw [genFun]
  conv_lhs => rw [← Measure.sum_smul_dirac (μ R)]
  rw [integral_sum_dirac fun x ↦ measure_ne_top _ _]
  rfl

/-- At `0` the generating function is the probability of having no children. -/
theorem genFun_zero (R : V) : genFun μ 0 R = (μ R).real {0} := by
  rw [genFun_eq_tsum, tsum_eq_single 0 fun x hx ↦ ?_]
  · simp
  obtain ⟨S, hS⟩ := Function.ne_iff.1 hx
  rw [Finset.prod_eq_zero (mem_univ S) (by simp [zero_pow hS]), mul_zero]

theorem integrable_prod_pow {s : V → ℝ} (hs : s ∈ Icc (0 : V → ℝ) 1) (R : V) :
    Integrable (fun x ↦ ∏ S, s S ^ x S) (μ R) :=
  Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (prod_pow_mem_Icc hs x).1]
      exact (prod_pow_mem_Icc hs x).2)

/-- **The generating function at `𝟙`**: for offspring laws that are probability measures,
`genFun μ 𝟙 = 𝟙`. -/
theorem genFun_one : genFun μ 1 = 1 := by
  funext R
  simp [genFun]

/-- The generating function maps the cube `[0, 1]^V` into itself, for offspring laws that are
probability measures. -/
theorem genFun_mem_Icc {s : V → ℝ} (hs : s ∈ Icc (0 : V → ℝ) 1) :
    genFun μ s ∈ Icc (0 : V → ℝ) 1 := by
  refine ⟨fun R ↦ integral_nonneg fun _ ↦ (prod_pow_mem_Icc hs _).1, fun R ↦ ?_⟩
  calc genFun μ s R ≤ ∫ _, (1 : ℝ) ∂μ R :=
        integral_mono (integrable_prod_pow hs R) (integrable_const 1)
          fun x ↦ (prod_pow_mem_Icc hs x).2
    _ = 1 := by simp

theorem genFun_le_genFun {s t : V → ℝ} (hs : s ∈ Icc (0 : V → ℝ) 1)
    (ht : t ∈ Icc (0 : V → ℝ) 1) (hst : s ≤ t) : genFun μ s ≤ genFun μ t := fun R ↦
  integral_mono (integrable_prod_pow hs R) (integrable_prod_pow ht R) fun _ ↦
    prod_le_prod (fun S _ ↦ pow_nonneg (hs.1 S) _) fun S _ ↦ pow_le_pow_left₀ (hs.1 S) (hst S) _

/-- The generating function is monotone on the cube `[0, 1]^V`, for offspring laws that are
probability measures. -/
theorem monotoneOn_genFun : MonotoneOn (genFun μ) (Icc 0 1) :=
  fun _ hs _ ht hst ↦ genFun_le_genFun hs ht hst

/-- The generating function is continuous on the cube `[0, 1]^V`, by dominated convergence, for
offspring laws that are probability measures. -/
theorem continuousOn_genFun : ContinuousOn (genFun μ) (Icc 0 1) := by
  refine continuousOn_pi.2 fun R ↦ ?_
  refine continuousOn_of_dominated (bound := fun _ ↦ 1)
    (fun s _ ↦ (Measurable.of_discrete).aestronglyMeasurable)
    (fun s hs ↦ ae_of_all _ fun x ↦ ?_) (integrable_const 1)
    (ae_of_all _ fun x ↦ (continuous_finsetProd _ fun S _ ↦
      (continuous_apply S).pow _).continuousOn)
  rw [Real.norm_eq_abs, abs_of_nonneg (prod_pow_mem_Icc hs x).1]
  exact (prod_pow_mem_Icc hs x).2

/-! ### The iterates and the extinction vector -/

/-- **The iterates stay in the cube**: for offspring laws that are probability measures and
`s ∈ [0, 1]^V`, every iterate `(genFun μ)^[n] s` lies in `[0, 1]^V`. -/
theorem iterate_genFun_mem_Icc {s : V → ℝ} (hs : s ∈ Icc (0 : V → ℝ) 1) (n : ℕ) :
    (genFun μ)^[n] s ∈ Icc (0 : V → ℝ) 1 := by
  induction n with
  | zero => exact hs
  | succ n ih => rw [Function.iterate_succ_apply']; exact genFun_mem_Icc ih

/-- **The iterates from `0` increase** with `n`, for offspring laws that are probability measures.
-/
theorem monotone_iterate_genFun_zero : Monotone fun n ↦ (genFun μ)^[n] (0 : V → ℝ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact (genFun_mem_Icc (left_mem_Icc.2 zero_le_one)).1
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n + 1)]
    rw [Function.iterate_succ_apply' _ n] at ih ⊢
    exact genFun_le_genFun (iterate_genFun_mem_Icc (left_mem_Icc.2 zero_le_one) n)
      (genFun_mem_Icc (iterate_genFun_mem_Icc (left_mem_Icc.2 zero_le_one) n)) ih

theorem iterate_genFun_zero_le {t : V → ℝ} (ht : t ∈ Icc (0 : V → ℝ) 1)
    (hfix : genFun μ t = t) (n : ℕ) : (genFun μ)^[n] 0 ≤ t := by
  induction n with
  | zero => exact ht.1
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← hfix]
    exact genFun_le_genFun (iterate_genFun_mem_Icc (left_mem_Icc.2 zero_le_one) n) ht ih

/-- The iterates `(genFun μ)^[n] 0` converge to the extinction vector, for offspring laws that are
probability measures. -/
theorem tendsto_iterate_genFun_zero :
    Tendsto (fun n ↦ (genFun μ)^[n] 0) atTop (𝓝 (extinctionVector μ)) :=
  tendsto_atTop_ciSup monotone_iterate_genFun_zero
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (iterate_genFun_mem_Icc (left_mem_Icc.2 zero_le_one) n).2⟩

theorem extinctionVector_mem_Icc : extinctionVector μ ∈ Icc (0 : V → ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto tendsto_iterate_genFun_zero
    (Eventually.of_forall (iterate_genFun_mem_Icc (left_mem_Icc.2 zero_le_one)))

/-- The extinction vector is a fixed point of the generating function, for offspring laws that are
probability measures. -/
theorem genFun_extinctionVector : genFun μ (extinctionVector μ) = extinctionVector μ := by
  have h := tendsto_iterate_genFun_zero (μ := μ)
  have h1 : Tendsto (fun n ↦ genFun μ ((genFun μ)^[n] 0)) atTop
      (𝓝 (genFun μ (extinctionVector μ))) :=
    (continuousOn_genFun _ extinctionVector_mem_Icc).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall
        (iterate_genFun_mem_Icc (left_mem_Icc.2 zero_le_one))⟩)
  have h2 : Tendsto (fun n ↦ genFun μ ((genFun μ)^[n] 0)) atTop (𝓝 (extinctionVector μ)) := by
    simpa only [Function.comp_def, ← Function.iterate_succ_apply' (genFun μ)] using
      h.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

/-- **The extinction vector is the least fixed point** of the generating function in the cube
`[0, 1]^V`, for offspring laws that are probability measures. -/
theorem isLeast_extinctionVector :
    IsLeast {t | t ∈ Icc (0 : V → ℝ) 1 ∧ genFun μ t = t} (extinctionVector μ) :=
  ⟨⟨extinctionVector_mem_Icc, genFun_extinctionVector⟩, fun _ ht ↦
    ciSup_le (iterate_genFun_zero_le ht.1 ht.2)⟩

/-! ### The tangent bound at `𝟙` -/

/-- **The tangent bound at `𝟙`**: under a real mean matrix `M` of the offspring laws, which are
probability measures, and for `y` in the cube, `1 - genFun μ y R ≤ (M *ᵥ (𝟙 - y)) R`, by Bernoulli's
inequality for the product. -/
theorem one_sub_genFun_le {M : Matrix V V ℝ} (hM : HasMeanMatrix μ M) {y : V → ℝ}
    (hy : y ∈ Icc (0 : V → ℝ) 1) (R : V) :
    1 - genFun μ y R ≤ (M *ᵥ (1 - y)) R := by
  have hint : Integrable (fun x : V → ℕ ↦ ∑ S, (x S : ℝ) * (1 - y S)) (μ R) :=
    integrable_finsetSum _ fun S _ ↦ (hM.integrable_natCast R S).mul_const _
  calc 1 - genFun μ y R = ∫ x, (1 - ∏ S, y S ^ x S) ∂μ R := by
        rw [integral_sub (integrable_const 1) (integrable_prod_pow hy R)]
        simp [genFun]
    _ ≤ ∫ x, ∑ S, (x S : ℝ) * (1 - y S) ∂μ R :=
        integral_mono ((integrable_const 1).sub (integrable_prod_pow hy R)) hint fun x ↦ by
          have := Finset.one_sub_sum_mul_le_prod_pow hy.1 hy.2 x
          linarith
    _ = (M *ᵥ (1 - y)) R := by
        rw [integral_finsetSum _ fun S _ ↦ (hM.integrable_natCast R S).mul_const _]
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.one_apply]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [integral_mul_const, hM.integral_eq]

/-- The tangent bound at `𝟙` in vector form: under a real mean matrix `M` and for `y` in the
cube, `𝟙 - genFun μ (𝟙 - y) ≤ M *ᵥ y`. -/
theorem one_sub_genFun_one_sub_le {M : Matrix V V ℝ} (hM : HasMeanMatrix μ M) {y : V → ℝ}
    (hy : y ∈ Icc (0 : V → ℝ) 1) : 1 - genFun μ (1 - y) ≤ M *ᵥ y := fun R ↦ by
  have h := one_sub_genFun_le hM (y := 1 - y)
    ⟨fun S ↦ sub_nonneg.2 (hy.2 S), fun S ↦ sub_le_self _ (hy.1 S)⟩ R
  rwa [sub_sub_cancel] at h

end MultitypeGaltonWatson

/-! ### Monotone polynomial systems: the finitely supported case -/

namespace MonotonePolySystem

open MultitypeGaltonWatson

variable {V : Type*} (F : MonotonePolySystem V)

/-- The **offspring law** of a type `R` under a monotone polynomial system `F`: the measure on
offspring vectors with mass `coeff R k` at the exponent vector `exponent R k` of each monomial
`k` of `𝔉_R` (masses of monomials with the same exponent vector add up). For a probabilistic
system it is the offspring law of the multitype Galton–Watson process whose generating function
is `F.evalReal`. -/
def offspringMeasure (R : V) : Measure (V → ℕ) :=
  Measure.sum fun k : F.Monomial R ↦ ENNReal.ofReal (F.coeff R k) • Measure.dirac (F.exponent R k)

section Finite

variable [Finite V]

theorem lintegral_offspringMeasure (f : (V → ℕ) → ℝ≥0∞) (R : V) :
    ∫⁻ x, f x ∂F.offspringMeasure R = ∑ k, ENNReal.ofReal (F.coeff R k) * f (F.exponent R k) := by
  simp [offspringMeasure]

theorem offspringMeasure_univ (R : V) :
    F.offspringMeasure R univ = ENNReal.ofReal (∑ k, F.coeff R k) := by
  rw [← setLIntegral_one, Measure.restrict_univ, lintegral_offspringMeasure,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ F.coeff_nonneg R k]
  simp

/-- **The real mean matrix of a polynomial system's offspring measures is the system's mean
matrix** `F.meanMatrix`. -/
theorem hasMeanMatrix_offspringMeasure : HasMeanMatrix F.offspringMeasure F.meanMatrix where
  nonneg := F.meanMatrix_nonneg
  lintegral_eq R S := by
    rw [lintegral_offspringMeasure, meanMatrix, Matrix.of_apply,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (F.coeff_nonneg R k) (Nat.cast_nonneg _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_mul (F.coeff_nonneg R k), ENNReal.ofReal_natCast]

/-- The mass that the offspring law of `F` at `R` gives to a set `s` of offspring vectors: the sum
of the coefficients of the monomials of `R` whose exponent vector lies in `s`. -/
theorem offspringMeasure_apply_eq_sum (s : Set (V → ℕ)) (R : V) :
    F.offspringMeasure R s =
      ∑ k, ENNReal.ofReal (F.coeff R k) * s.indicator 1 (F.exponent R k) := by
  rw [← lintegral_indicator_one (Set.to_countable s).measurableSet,
    MonotonePolySystem.lintegral_offspringMeasure]

/-- A type `S` absent from every monomial of `R` is absent, almost surely, from the offspring
vector of `R`. -/
theorem ae_offspringMeasure_eq_zero (R S : V) (h : ∀ k, F.exponent R k S = 0) :
    ∀ᵐ x ∂F.offspringMeasure R, x S = 0 := by
  rw [ae_iff, offspringMeasure_apply_eq_sum]
  exact Finset.sum_eq_zero fun k _ => by simp [h k]

end Finite

variable [Fintype V]

/-- The offspring measures of `F` are probability measures exactly when `F` is probabilistic. -/
theorem isProbabilityMeasure_offspringMeasure_iff :
    (∀ R, IsProbabilityMeasure (F.offspringMeasure R)) ↔ F.IsProbabilistic := by
  simp only [isProbabilityMeasure_iff, offspringMeasure_univ, F.isProbabilistic_iff]
  refine forall_congr' fun R ↦ ?_
  rw [ENNReal.ofReal_eq_one]

theorem isProbabilityMeasure_offspringMeasure (hF : F.IsProbabilistic) (R : V) :
    IsProbabilityMeasure (F.offspringMeasure R) :=
  F.isProbabilityMeasure_offspringMeasure_iff.2 hF R

/-- **The generating function of a polynomial system's offspring measures is the system**: at
every real point, `genFun F.offspringMeasure s = F.evalReal s`. -/
theorem genFun_offspringMeasure (s : V → ℝ) : genFun F.offspringMeasure s = F.evalReal s := by
  funext R
  rw [genFun, offspringMeasure, integral_sum_dirac fun k ↦ ENNReal.ofReal_ne_top, tsum_fintype,
    evalReal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_ofReal (F.coeff_nonneg R k), smul_eq_mul]

/-- **The extinction vector of a polynomial system's offspring measures is the system's
extinction vector** `F.extinctionProb`, the least solution read in real numbers. -/
theorem extinctionVector_offspringMeasure :
    extinctionVector F.offspringMeasure = F.extinctionProb := by
  funext R
  rw [extinctionVector_apply, funext F.genFun_offspringMeasure, extinctionProb]
  have hmono : Monotone fun n ↦ (F.evalReal)^[n] 0 R := fun m n hmn ↦ by
    have h := F.monotone_iterate hmn R
    rw [F.iterate_eq_ofReal, F.iterate_eq_ofReal] at h
    exact (ENNReal.ofReal_le_ofReal_iff (F.iterate_evalReal_nonneg n R)).1 h
  by_cases hR : F.leastSolution R = ⊤
  · rw [hR, ENNReal.toReal_top]
    refine Real.iSup_of_not_bddAbove fun ⟨b, hb⟩ ↦ ?_
    have h : F.leastSolution R ≤ ENNReal.ofReal b := by
      rw [← F.iSup_iterate, iSup_apply]
      refine iSup_le fun n ↦ ?_
      rw [F.iterate_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal (hb ⟨n, rfl⟩)
    rw [hR] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
  · exact (isLUB_of_tendsto_atTop hmono (F.tendsto_iterate_evalReal hR)).ciSup_eq

end MonotonePolySystem

/-! ### Monotone polynomial systems: moments of the offspring measures -/

namespace MonotonePolySystem

open ProbabilityTheory

section Moments

variable {V : Type*} [Finite V] (F : MonotonePolySystem V)

/-- The integral of a real function against the offspring measure of a type is the finite sum of
its values at the offspring vectors, weighted by the coefficients. -/
theorem integral_offspringMeasure (f : (V → ℕ) → ℝ) (R : V) :
    ∫ x, f x ∂F.offspringMeasure R = ∑ k, F.coeff R k * f (F.exponent R k) := by
  rw [offspringMeasure, integral_sum_dirac fun k ↦ ENNReal.ofReal_ne_top, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_ofReal (F.coeff_nonneg R k), smul_eq_mul]

/-- Every real function is integrable against an offspring measure (a finite sum of point
masses). -/
theorem integrable_offspringMeasure (f : (V → ℕ) → ℝ) (R : V) :
    Integrable f (F.offspringMeasure R) :=
  integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) (Summable.of_finite)

/-- Every real function is square-integrable against an offspring measure. -/
theorem memLp_two_offspringMeasure (f : (V → ℕ) → ℝ) (R : V) :
    MemLp f 2 (F.offspringMeasure R) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
    (F.integrable_offspringMeasure _ R)

/-- **The variance under an offspring measure**, when it is a probability measure:
`Σ_k a_k f(x_k)² − (Σ_k a_k f(x_k))²` over the monomials `a_k Y^{x_k}` of the type. -/
theorem variance_offspringMeasure (f : (V → ℕ) → ℝ) (R : V)
    [IsProbabilityMeasure (F.offspringMeasure R)] :
    variance f (F.offspringMeasure R) =
      ∑ k, F.coeff R k * f (F.exponent R k) ^ 2 - (∑ k, F.coeff R k * f (F.exponent R k)) ^ 2 := by
  rw [variance_eq_sub (F.memLp_two_offspringMeasure f R), F.integral_offspringMeasure,
    F.integral_offspringMeasure]
  rfl

/-- **Finite second moments at finite support.** For every monotone polynomial system, the offspring
counts of every type have finite second moments under the offspring measures. -/
theorem lintegral_sq_offspringMeasure_ne_top (R S : V) :
    ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂F.offspringMeasure R ≠ ⊤ := by
  rw [lintegral_offspringMeasure]
  exact ENNReal.sum_ne_top.2 fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))

end Moments

section LLogL

variable {V : Type*} [Fintype V]

/-- **The `L log L` condition holds at finite support.** For every monotone polynomial system,
the total offspring count `|ξ|` of a `T`-individual under the offspring measure has
`Σ_k k log k · P(|ξ| = k) < ∞`: the law is a finite sum of point masses, so the series has finitely
many nonzero terms. No probabilistic normalisation is needed. -/
theorem summable_mul_log_measureReal_offspringMeasure (F : MonotonePolySystem V) (T : V) :
    Summable fun k : ℕ => (k : ℝ) * Real.log k *
      (F.offspringMeasure T).real {x | ∑ S, x S = k} := by
  classical
  refine summable_of_ne_finset_zero (s := Finset.univ.image fun j => ∑ S, F.exponent T j S)
    fun k hk => ?_
  have h0 : F.offspringMeasure T {x | ∑ S, x S = k} = 0 := by
    rw [offspringMeasure, Measure.sum_apply _ (MeasurableSet.of_discrete)]
    refine ENNReal.tsum_eq_zero.2 fun j => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem (s := {x : V → ℕ | ∑ S, x S = k})
        fun h => hk (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h⟩),
      smul_zero]
  rw [measureReal_def, h0, ENNReal.toReal_zero, mul_zero]

end LLogL

end MonotonePolySystem
