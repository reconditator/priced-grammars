/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigumVariance
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.FixedPoint
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# Harris's `L²` theorem for the multitype Galton–Watson process

For the multitype Galton–Watson process `Z n = MultitypeGaltonWatson.generationVector z₀ n` on the
offspring array of `MultitypeGaltonWatson.offspringArrayLaw`, with a finite set `V` of types,
offspring laws `μ R` of real mean matrix `M` (`HasMeanMatrix μ M`) and finite second moments, and a
strictly positive right eigenvector `M *ᵥ v = ρ • v` with `ρ > 1`, the Perron martingale
`W n = ⟨Z n, v⟩ / ρ ^ n` is bounded in `L²` and converges in `L²` to its almost sure limit `W`; the
limit has mean `⟨z₀, v⟩` (`v R₀` from one type-`R₀` individual) and its variance is an explicit
series. The Laplace transforms `φ R t = 𝔼[exp (-t W)]` of the limits from one individual of each
type satisfy `φ (ρ t) = genFun μ (φ t)`, and `φ R t → ℙ(W = 0)` as `t → ∞`, so the null
probabilities of the limits form a fixed point of the offspring generating function. At an
irreducible mean matrix, when the limit from one type has nonzero mean, this fixed point is the
extinction vector, with no moment beyond the mean: `ℙ(W = 0)` is the extinction probability and
`{W > 0}` is the survival event up to a null set. Under finite second moments the mean is nonzero,
and this is the finite-second-moment case of the multitype Kesten–Stigum theorem, for the projection
of `Z n` on the right Perron vector.

## Main results

Throughout, `μ R` are probability measures on `V → ℕ`, `hM : HasMeanMatrix μ M`, the finite second
moments are `h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤`, the process starts from the vector `z₀`
(or from `Pi.single R₀ 1`, one type-`R₀` individual), `σ R` is the variance of `⟨x, v⟩` under `μ R`,
and `W` is `filtration.limitProcess (fun n ω ↦ ⟨Z n ω, v⟩ / ρ ^ n) ℙ`. In every statement on the
limit `W`, `v` is a right eigenvector, `M *ᵥ v = ρ • v`.

* `MultitypeGaltonWatson.integral_sq_dotProduct_div_succ`,
  `MultitypeGaltonWatson.integral_sq_dotProduct_div`,
  `MultitypeGaltonWatson.integral_generationVector_le`,
  `MultitypeGaltonWatson.integral_sq_dotProduct_div_le` — (a) the second moments: for
  `M *ᵥ v = ρ • v`, `ρ ≠ 0`, `𝔼[W (n + 1)²] = 𝔼[W n²] + ⟨z₀ ᵥ* M ^ n, σ⟩ / ρ ^ (2 (n + 1))` and the
  closed form; for `v > 0`, `𝔼[Z n R] ≤ ρ ^ n ⟨z₀, v⟩ / v R`; for `v > 0` and `ρ > 1`, the bound
  `𝔼[W n²] ≤ ⟨z₀, v⟩² + ⟨z₀, v⟩ (∑ R, σ R / v R) / (ρ (ρ - 1))`.
* `MultitypeGaltonWatson.tendsto_eLpNorm_dotProduct_div_sub_limitProcess`,
  `MultitypeGaltonWatson.integral_limitProcess_dotProduct_div`,
  `MultitypeGaltonWatson.integral_limitProcess_dotProduct_div_single`,
  `MultitypeGaltonWatson.hasSum_variance_limitProcess_dotProduct_div` — (b) for `v > 0`,
  `ρ > 1`: `W n → W` in `L²`, `𝔼 W = ⟨z₀, v⟩` (`= v R₀` from one type-`R₀` individual), and
  `Var W = ∑_n ⟨z₀ ᵥ* M ^ n, σ⟩ / ρ ^ (2 (n + 1))`.
* `MultitypeGaltonWatson.integral_exp_neg_mul_dotProduct_div`,
  `MultitypeGaltonWatson.tendsto_integral_exp_neg_mul_dotProduct_div`,
  `MultitypeGaltonWatson.integral_exp_neg_mul_limitProcess_dotProduct_div_mul`,
  `MultitypeGaltonWatson.integral_exp_neg_mul_limitProcess_dotProduct_div`,
  `MultitypeGaltonWatson.tendsto_integral_exp_neg_mul_limitProcess_atTop` — (c) for `v ≥ 0`,
  `ρ > 0`, `t ≥ 0`, without a second moment:
  `𝔼[exp (-t W n)] = ∏ R, ((genFun μ)^[n] (S ↦ exp (-t v S / ρ ^ n)) R) ^ z₀ R`, its limit
  `𝔼[exp (-t W)]`, the functional equation `φ R₀ (ρ t) = genFun μ (φ · t) R₀`, the product
  `𝔼[exp (-t W)] = ∏ R, φ R t ^ z₀ R` from `z₀`, and `𝔼[exp (-t W)] → ℙ(W = 0)` as `t → ∞`.
* `MultitypeGaltonWatson.genFun_measureReal_limitProcess_eq_zero`,
  `MultitypeGaltonWatson.measureReal_limitProcess_eq_zero_eq_prod` — for `v ≥ 0`, `ρ > 0`,
  without a second moment: `ψ R = ℙ(W = 0)` from one type-`R` individual is a fixed point of
  `genFun μ`, and `ℙ(W = 0) = ∏ R, ψ R ^ z₀ R` from `z₀`.
* `MultitypeGaltonWatson.measureReal_limitProcess_eq_zero_eq_extinctionVector_of_integral_ne_zero`,
  `MultitypeGaltonWatson.measureReal_limitProcess_dotProduct_div_eq_zero_of_eq_extinctionVector`,
  `MultitypeGaltonWatson.setOf_limitProcess_dotProduct_div_pos_ae_eq_of_eq_extinctionVector` — (d)
  the identification, with no moment beyond the mean: for an irreducible `M`, `v > 0` and `ρ > 1`,
  if the limit from one type-`R₁` individual has nonzero mean then `ψ = extinctionVector μ`; and for
  `v ≥ 0`, `ρ > 0`, once `ψ = extinctionVector μ`, from every start `z₀`,
  `ℙ(W = 0) = ∏ R, extinctionVector μ R ^ z₀ R` and `{W > 0}` is `{∀ n, Z n ≠ 0}` up to a null set.
* `MultitypeGaltonWatson.measureReal_limitProcess_eq_zero_eq_extinctionVector`,
  `MultitypeGaltonWatson.measureReal_limitProcess_eq_zero_single`,
  `MultitypeGaltonWatson.measureReal_limitProcess_dotProduct_div_eq_zero`,
  `MultitypeGaltonWatson.setOf_limitProcess_dotProduct_div_pos_ae_eq` — (e) Harris's theorem, the
  case of (d) where (b) makes the mean nonzero: for an irreducible `M`, `v > 0`, `ρ > 1` and
  finite second moments, `ψ = extinctionVector μ`,
  `ℙ(W = 0) = ∏ R, extinctionVector μ R ^ z₀ R`, and `{W > 0}` is `{∀ n, Z n ≠ 0}` up to a null
  set.
* `MultitypeGaltonWatson.limitProcess_dotProduct_div_single_of_lintegral_sq_ne_top` — (b) from one
  type-`R` individual in one statement: under finite second moments, `M *ᵥ v = ρ • v`, `v > 0`
  and `ρ > 1`, the martingale `⟨Z n, v⟩ / ρ ^ n` of constant mean `v R`, its almost-sure and `L²`
  limit `W ≥ 0`, `𝔼 W = v R`, and `Var W = ∑_k ∑_T (M ^ k) R T σ T / ρ ^ (2 (k + 1))`.
* `MultitypeGaltonWatson.limitProcess_dotProduct_div_single_pos_ae_eq_survival` — (e) from one
  type-`R` individual, with the fixed points: under the hypotheses of (e), the fixed points of
  `genFun μ` in `[0, 1]^V` are exactly `extinctionVector μ` and `𝟙`, `ℙ(W = 0)` is
  `extinctionVector μ R`, and `{W > 0}` is the survival event up to a null set.

## Modeling decisions

* The filtration is `MultitypeGaltonWatson.filtration`, by generations, and `W n` is the Perron
  martingale of `MultitypeGaltonWatson.martingale_dotProduct_div`; the limit `W` is
  Mathlib's `Filtration.limitProcess`, the almost sure limit by
  `MultitypeGaltonWatson.ae_tendsto_dotProduct_div`. All start vectors live on one sample space,
  so the limits from the different one-individual starts are random variables on it, and the
  start vector is a parameter of every statement on the process.
* The finite second moments are the lower integrals `∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤`, one per
  pair of types; the variance `σ R` is Mathlib's `variance` of `⟨x, v⟩` under `μ R`, whose mean
  is `ρ v R`. Only the scalar projection `⟨ξ_R, v⟩` enters: no covariance matrix is formed.
* One generation's increment `⟨Z (n + 1), v⟩ - ρ ⟨Z n, v⟩` is a sum of the centred
  contributions `⟨ω n (R, i), v⟩ - ρ v R` over the random set of individuals of generation `n`,
  whose second moment is `ProbabilityTheory.lintegral_ofReal_sq_sum_finset_eq_of_indep`; the
  `L²` theory is that of the single-type case
  (`MeasureTheory.Martingale.tendsto_eLpNorm_two_limitProcess`,
  `MeasureTheory.Martingale.integral_sub_sq_eq`).
* The Perron pair enters as a strictly positive right eigenvector `v` with eigenvalue `ρ`; its
  eigenvalue is then the spectral radius of `M` (`Matrix.spectralRadius_eq_of_mulVec_eq`), which
  is how `ρ > 1` meets the hypothesis of
  `MultitypeGaltonWatson.eq_extinctionVector_of_genFun_eq`. No left eigenvector is used.
* The Laplace transform is the real integral `∫ exp (-t W)`, used for `t ≥ 0` only; events are
  sets of offspring arrays and "up to a null set" is `=ᵐ[offspringArrayLaw μ]`.

## Scope

* (a), (b) and (e) are the finite-second-moment case. The `L log L` criterion (`𝔼 W = ⟨z₀, v⟩` if
  and only if `𝔼[|ξ_R| log |ξ_R|] < ∞` at every type, `W = 0` almost surely otherwise) is not proved
  here: its sufficiency is in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/KestenStigum.lean` and its necessity
  in `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/KestenStigumConverse.lean`.
* Only the scalar limit is treated here. The type direction `Z n / ρ ^ n → W • u` (`u` the left
  Perron vector) is not treated in this module; under finite second moments and a primitive mean
  matrix it is in `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/TypeDirection.lean`.
* The first statement of (d), and (e), assume an irreducible mean matrix, the hypothesis of
  `MultitypeGaltonWatson.eq_extinctionVector_of_genFun_eq`; reducible mean matrices are not covered.
  Types whose lines never die out are: the extinction vector may vanish. (a)–(c) do not use
  irreducibility.
* The bound of (a), (b), (e) and the first statement of (d) assume `ρ > 1`; the critical and
  subcritical cases are not treated here. The law of `W` is described through its mean, its variance
  and its Laplace transform; the uniqueness of solutions of the functional equation, absolute
  continuity of `W` on `(0, ∞)` and rates of convergence are not stated.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, Chapter II.8–II.9.
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, Chapter V.6.
* H. Kesten, B. P. Stigum, *A limit theorem for multidimensional Galton–Watson processes*,
  Ann. Math. Statist. 37 (1966).

## Tags

multitype Galton–Watson process, Harris's theorem, Kesten–Stigum theorem, martingale
convergence, Perron vector, extinction
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Topology
open scoped ENNReal Matrix

namespace MultitypeGaltonWatson

open ProbabilityTheory

variable {V : Type*} [Fintype V] {μ : V → Measure (V → ℕ)} {M : Matrix V V ℝ}

/-- Under a real mean matrix, `⟨x, v⟩` is integrable under every offspring law. -/
theorem HasMeanMatrix.integrable_dotProduct (hM : HasMeanMatrix μ M) (v : V → ℝ) (R : V) :
    Integrable (fun x => (fun S => (x S : ℝ)) ⬝ᵥ v) (μ R) := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun S _ => (hM.integrable_natCast R S).mul_const _

/-- The mean of `⟨x, v⟩` under the offspring law of type `R` is `(M *ᵥ v) R`, `M` the real mean
matrix of the offspring laws. -/
theorem HasMeanMatrix.integral_dotProduct (hM : HasMeanMatrix μ M) (v : V → ℝ) (R : V) :
    ∫ x, (fun S => (x S : ℝ)) ⬝ᵥ v ∂μ R = (M *ᵥ v) R := by
  simp only [dotProduct, Matrix.mulVec]
  rw [integral_finsetSum _ fun S _ => (hM.integrable_natCast R S).mul_const _]
  simp only [integral_mul_const, hM.integral_eq]

variable [∀ R, IsProbabilityMeasure (μ R)]

section SecondMoments

omit [Fintype V] in
/-- An integral of a function of one offspring vector of the array is the integral under its
offspring law. -/
theorem integral_comp_offspring [Finite V] (g : (V → ℕ) → ℝ) (n : ℕ) (j : V × ℕ) :
    ∫ ω, g (ω n j) ∂(offspringArrayLaw μ) = ∫ x, g x ∂μ j.1 := by
  obtain ⟨R, i⟩ := j
  rw [← integral_map (φ := fun ω : ℕ → V × ℕ → V → ℕ => ω n (R, i))
    ((measurable_pi_apply (R, i)).comp (measurable_pi_apply n)).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, map_offspring]

omit [Fintype V] in
/-- Under finite second moments, every coordinate of every offspring vector of the array is
square-integrable. -/
theorem memLp_offspring [Finite V] (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (n : ℕ) (j : V × ℕ)
    (S : V) : MemLp (fun ω => (ω n j S : ℝ)) 2 (offspringArrayLaw μ) := by
  obtain ⟨R, i⟩ := j
  have hR : MemLp (fun x : V → ℕ => (x S : ℝ)) 2 (μ R) := by
    refine (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 ?_
    have h := integrable_toReal_of_lintegral_ne_top
      (f := fun x : V → ℕ => (x S : ℝ≥0∞) ^ 2) Measurable.of_discrete.aemeasurable (h2 R S)
    simpa using h
  exact hR.comp_measurePreserving (f := fun ω : ℕ → V × ℕ → V → ℕ => ω n (R, i))
    ⟨(measurable_pi_apply (R, i)).comp (measurable_pi_apply n), map_offspring μ n R i⟩

/-- The increment `⟨Z (n + 1), v⟩ - ρ ⟨Z n, v⟩` is the sum, over the individuals `(R, i)` of
generation `n`, of the centred contributions `⟨ω n (R, i), v⟩ - ρ v R`. -/
theorem dotProduct_generationVector_succ_sub [DecidableEq V] (z₀ : V → ℕ) (n : ℕ)
    (ω : ℕ → V × ℕ → V → ℕ) (v : V → ℝ) (ρ : ℝ) :
    (fun S => (generationVector z₀ (n + 1) ω S : ℝ)) ⬝ᵥ v -
        ρ * (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v =
      ∑ j ∈ (univ : Finset V).biUnion (fun R => {R} ×ˢ range (generationVector z₀ n ω R)),
        ((fun S => (ω n j S : ℝ)) ⬝ᵥ v - ρ * v j.1) := by
  rw [sum_biUnion_singleton_product]
  simp only [dotProduct, generationVector_succ, Nat.cast_sum, sum_mul, sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul, mul_sum]
  rw [sum_comm]
  congr 1
  · exact sum_congr rfl fun R _ => sum_comm
  · exact sum_congr rfl fun R _ => by ring

variable {M : Matrix V V ℝ} {v : V → ℝ} {ρ : ℝ}

/-- **The second moment of one generation's increment**, in `ℝ≥0∞`: under a real mean matrix `M`
with finite second moments and a right eigenvector `M *ᵥ v = ρ • v`,
`𝔼[(⟨Z (n + 1), v⟩ - ρ ⟨Z n, v⟩)²] = 𝔼[∑ R, Z n R · Var⟨ξ_R, v⟩]`, `ξ_R` an offspring vector of
type `R`. -/
theorem lintegral_ofReal_sq_dotProduct_generationVector_succ_sub
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤)
    (hv : M *ᵥ v = ρ • v) (z₀ : V → ℕ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (((fun S => (generationVector z₀ (n + 1) ω S : ℝ)) ⬝ᵥ v -
        ρ * (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v) ^ 2) ∂(offspringArrayLaw μ) =
      ∫⁻ ω, ENNReal.ofReal (∑ R, (generationVector z₀ n ω R : ℝ) *
        Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ R]) ∂(offspringArrayLaw μ) := by
  classical
  set Y : V × ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ :=
    fun j ω => (fun S => (ω n j S : ℝ)) ⬝ᵥ v - ρ * v j.1 with hYdef
  set G : (V × ℕ → V → ℕ) → V × ℕ → ℝ :=
    fun x j => (fun S => (x j S : ℝ)) ⬝ᵥ v - ρ * v j.1 with hGdef
  have hGm : Measurable G :=
    measurable_pi_lambda _ fun j =>
      (Measurable.of_discrete (f := fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v - ρ * v j.1)).comp
        (measurable_pi_apply j)
  have hY : ∀ j, Measurable (Y j) := fun j =>
    ((measurable_pi_apply j).comp hGm).comp (measurable_pi_apply n)
  have hYi : iIndepFun Y (offspringArrayLaw μ) :=
    (iIndepFun_offspring μ n).comp (fun j x => (fun S => (x S : ℝ)) ⬝ᵥ v - ρ * v j.1)
      fun j => Measurable.of_discrete
  have hind : Indep (filtration n)
      (MeasurableSpace.comap (fun ω j => Y j ω) MeasurableSpace.pi) (offspringArrayLaw μ) :=
    indep_of_indep_of_le_right (indep_filtration_row μ n)
      (measurable_iff_comap_le.1 (hGm.comp (comap_measurable _)))
  have hY2 : ∀ j, MemLp (Y j) 2 (offspringArrayLaw μ) := fun j => by
    refine MemLp.sub ?_ (memLp_const _)
    simp only [dotProduct]
    exact memLp_finsetSum _ fun S _ => (memLp_offspring h2 n j S).mul_const _
  have hmean : ∀ R, ∫ x, (fun S => (x S : ℝ)) ⬝ᵥ v ∂μ R = ρ * v R := fun R => by
    rw [hM.integral_dotProduct, hv, Pi.smul_apply, smul_eq_mul]
  have h0 : ∀ j, ∫ ω, Y j ω ∂(offspringArrayLaw μ) = 0 := fun j => by
    rw [integral_comp_offspring (fun x => (fun S => (x S : ℝ)) ⬝ᵥ v - ρ * v j.1),
      integral_sub (hM.integrable_dotProduct v j.1) (integrable_const _), hmean]
    simp
  have hσ : ∀ j, ∫ ω, Y j ω ^ 2 ∂(offspringArrayLaw μ) =
      Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ j.1] := fun j => by
    rw [integral_comp_offspring (fun x => ((fun S => (x S : ℝ)) ⬝ᵥ v - ρ * v j.1) ^ 2),
      variance_eq_integral Measurable.of_discrete.aemeasurable, hmean]
  have hS := measurableSet_biUnion_singleton_product_range_eq (𝓖 := filtration n) fun R =>
    (measurable_pi_apply R).comp (measurable_generationVector_filtration z₀ n)
  have key := lintegral_ofReal_sq_sum_finset_eq_of_indep (filtration.le n) hY hYi hind hS hY2 h0
    hσ
  simp_rw [dotProduct_generationVector_succ_sub]
  refine key.trans (lintegral_congr fun ω => ?_)
  rw [sum_biUnion_singleton_product]
  simp [sum_const, card_range, nsmul_eq_mul]

/-- Under a real mean matrix with finite second moments and a right eigenvector
`M *ᵥ v = ρ • v`, the increment `⟨Z (n + 1), v⟩ - ρ ⟨Z n, v⟩` is square-integrable. -/
theorem memLp_dotProduct_generationVector_succ_sub (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v) (z₀ : V → ℕ)
    (n : ℕ) :
    MemLp (fun ω => (fun S => (generationVector z₀ (n + 1) ω S : ℝ)) ⬝ᵥ v -
      ρ * (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v) 2 (offspringArrayLaw μ) := by
  classical
  have hm : ∀ k, Measurable fun ω => (fun R => (generationVector z₀ k ω R : ℝ)) ⬝ᵥ v :=
    fun k => by
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun R _ => (measurable_from_nat.comp
        ((measurable_pi_apply R).comp (measurable_generationVector z₀ k))).mul_const _
  have hD := ((hm (n + 1)).sub ((hm n).const_mul ρ))
  refine (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).2
    ⟨(hD.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun ω => sq_nonneg _)).2 ?_⟩
  simp only [Pi.sub_apply]
  rw [lintegral_ofReal_sq_dotProduct_generationVector_succ_sub hM h2 hv]
  exact (integrable_dotProduct_generationVector hM z₀ n _).lintegral_lt_top

/-- **The second moment of one generation's increment**: under a real mean matrix `M` with finite
second moments and a right eigenvector `M *ᵥ v = ρ • v`,
`𝔼[(⟨Z (n + 1), v⟩ - ρ ⟨Z n, v⟩)²] = ⟨z₀ ᵥ* M ^ n, σ⟩` with `σ R = Var⟨ξ_R, v⟩` the variance of
`⟨x, v⟩` under the offspring law of type `R`. Here `z₀` is the start vector. -/
theorem integral_sq_dotProduct_generationVector_succ_sub [DecidableEq V] (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v) (z₀ : V → ℕ)
    (n : ℕ) :
    ∫ ω, ((fun S => (generationVector z₀ (n + 1) ω S : ℝ)) ⬝ᵥ v -
        ρ * (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v) ^ 2 ∂(offspringArrayLaw μ) =
      ((fun R => (z₀ R : ℝ)) ᵥ* M ^ n) ⬝ᵥ
        fun R => Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ R] := by
  set σ : V → ℝ := fun R => Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ R]
  have hσ : ∀ R, 0 ≤ σ R := fun R => variance_nonneg _ _
  have hI := integrable_dotProduct_generationVector hM z₀ n σ
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
    (memLp_dotProduct_generationVector_succ_sub hM h2 hv z₀ n).integrable_sq.1,
    lintegral_ofReal_sq_dotProduct_generationVector_succ_sub hM h2 hv,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω =>
      sum_nonneg fun R _ => mul_nonneg (Nat.cast_nonneg _) (hσ R)) hI.1,
    integral_finsetSum _ fun R _ => (integrable_generationVector hM z₀ n R).mul_const _]
  simp only [integral_mul_const, integral_generationVector hM, dotProduct]

/-- Under a real mean matrix with finite second moments and a right eigenvector
`M *ᵥ v = ρ • v`, every `⟨Z n, v⟩` is square-integrable. -/
theorem memLp_dotProduct_generationVector (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v) (z₀ : V → ℕ)
    (n : ℕ) :
    MemLp (fun ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v) 2 (offspringArrayLaw μ) := by
  classical
  induction n with
  | zero =>
    simp only [generationVector_zero]
    exact memLp_const _
  | succ n ih =>
    refine MemLp.ae_eq (ae_of_all _ fun ω => ?_)
      ((ih.const_mul ρ).add (memLp_dotProduct_generationVector_succ_sub hM h2 hv z₀ n))
    simp only [Pi.add_apply]
    ring

/-- Under a real mean matrix with finite second moments and a right eigenvector
`M *ᵥ v = ρ • v`, every `W n = ⟨Z n, v⟩ / ρ ^ n` is square-integrable. -/
theorem memLp_dotProduct_div (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v) (z₀ : V → ℕ)
    (n : ℕ) :
    MemLp (fun ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) 2
      (offspringArrayLaw μ) := by
  classical
  simpa only [div_eq_mul_inv] using
    (memLp_dotProduct_generationVector hM h2 hv z₀ n).mul_const (ρ ^ n)⁻¹

/-- **The second moments of the Perron martingale** `W n = ⟨Z n, v⟩ / ρ ^ n`: under a real mean
matrix `M` with finite second moments and a right eigenvector `M *ᵥ v = ρ • v`, `ρ ≠ 0`,
`𝔼[W (n + 1)²] = 𝔼[W n²] + ⟨z₀ ᵥ* M ^ n, σ⟩ / ρ ^ (2 (n + 1))`, with `σ R = Var⟨ξ_R, v⟩` the
variance of `⟨x, v⟩` under the offspring law of type `R`. Here `z₀` is the start vector. -/
theorem integral_sq_dotProduct_div_succ [DecidableEq V] (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v) (hρ : ρ ≠ 0)
    (z₀ : V → ℕ) (n : ℕ) :
    ∫ ω, ((fun R => (generationVector z₀ (n + 1) ω R : ℝ)) ⬝ᵥ v / ρ ^ (n + 1)) ^ 2
        ∂(offspringArrayLaw μ) =
      ∫ ω, ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) ^ 2 ∂(offspringArrayLaw μ) +
        ((fun R => (z₀ R : ℝ)) ᵥ* M ^ n) ⬝ᵥ
          (fun R => Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ R]) /
            ρ ^ (2 * (n + 1)) := by
  have h := (martingale_dotProduct_div hM z₀ hv hρ).integral_sub_sq_eq
    (memLp_dotProduct_div hM h2 hv z₀) n.le_succ
  have e : ∀ ω : ℕ → V × ℕ → V → ℕ,
      ((fun R => (generationVector z₀ (n + 1) ω R : ℝ)) ⬝ᵥ v / ρ ^ (n + 1) -
        (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) ^ 2 =
      ((fun S => (generationVector z₀ (n + 1) ω S : ℝ)) ⬝ᵥ v -
        ρ * (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v) ^ 2 / ρ ^ (2 * (n + 1)) :=
    fun ω => by
      field_simp
      ring
  rw [integral_congr_ae (ae_of_all _ e), integral_div,
    integral_sq_dotProduct_generationVector_succ_sub hM h2 hv] at h
  linarith

/-- **The closed form of the second moments of the Perron martingale**: under a real mean matrix `M`
with finite second moments and a right eigenvector `M *ᵥ v = ρ • v`, `ρ ≠ 0`,
`𝔼[W n²] = ⟨z₀, v⟩² + ∑_{k < n} ⟨z₀ ᵥ* M ^ k, σ⟩ / ρ ^ (2 (k + 1))`, `σ R = Var⟨ξ_R, v⟩`. Here
`W n = ⟨Z n, v⟩ / ρ ^ n`, `z₀` is the start vector and `ξ_R` an offspring vector of type `R`. -/
theorem integral_sq_dotProduct_div [DecidableEq V] (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v) (hρ : ρ ≠ 0)
    (z₀ : V → ℕ) (n : ℕ) :
    ∫ ω, ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) ^ 2 ∂(offspringArrayLaw μ) =
      ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) ^ 2 + ∑ k ∈ range n, ((fun R => (z₀ R : ℝ)) ᵥ* M ^ k) ⬝ᵥ
          (fun R => Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ R]) /
            ρ ^ (2 * (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [integral_sq_dotProduct_div_succ hM h2 hv hρ, ih, sum_range_succ, add_assoc]

/-- **The means against a positive Perron vector**: under a real mean matrix `M` and a strictly
positive right eigenvector `M *ᵥ v = ρ • v`, the mean number of type-`R` individuals of generation
`n` is at most `ρ ^ n ⟨z₀, v⟩ / v R`, `z₀` the start vector. -/
theorem integral_generationVector_le (hM : HasMeanMatrix μ M)
    (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (z₀ : V → ℕ) (n : ℕ) (R : V) :
    ∫ ω, (generationVector z₀ n ω R : ℝ) ∂(offspringArrayLaw μ) ≤
      ρ ^ n * ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) / v R := by
  classical
  set z : V → ℝ := fun R => (z₀ R : ℝ)
  set a := z ᵥ* M ^ n
  have ha : ∀ R, 0 ≤ a R :=
    Matrix.vecMul_nonneg (fun i j => Matrix.pow_apply_nonneg hM.nonneg n i j)
      fun R => Nat.cast_nonneg _
  have hav : a ⬝ᵥ v = ρ ^ n * (z ⬝ᵥ v) := by
    have hMn : M ^ n *ᵥ v = ρ ^ n • v := funext fun i =>
      Matrix.pow_mulVec_eq_of_mulVec_eq (fun i => by rw [hv]; rfl) n i
    rw [← Matrix.dotProduct_mulVec, hMn, dotProduct_smul, smul_eq_mul]
  rw [integral_generationVector hM, le_div_iff₀ (hvpos R), ← hav]
  exact single_le_sum (f := fun S => a S * v S)
    (fun S _ => mul_nonneg (ha S) (hvpos S).le) (mem_univ R)

/-- **The Perron martingale is bounded in `L²`**: under a real mean matrix `M` with finite second
moments, a strictly positive right eigenvector `M *ᵥ v = ρ • v` and `ρ > 1`,
`𝔼[W n²] ≤ ⟨z₀, v⟩² + ⟨z₀, v⟩ · (∑ R, σ R / v R) / (ρ (ρ - 1))` for every `n`, with
`σ R = Var⟨ξ_R, v⟩` the variance of `⟨x, v⟩` under the offspring law of type `R`. Here
`W n = ⟨Z n, v⟩ / ρ ^ n` and `z₀` is the start vector. -/
theorem integral_sq_dotProduct_div_le (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) (z₀ : V → ℕ) (n : ℕ) :
    ∫ ω, ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) ^ 2 ∂(offspringArrayLaw μ) ≤
      ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) ^ 2 + ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) *
        (∑ R, Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ R] / v R) /
          (ρ * (ρ - 1)) := by
  classical
  set σ : V → ℝ := fun R => Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ R]
  set z : V → ℝ := fun R => (z₀ R : ℝ)
  set C := ∑ R, σ R / v R
  have hρ0 : 0 < ρ := by linarith
  have hσ : ∀ R, 0 ≤ σ R := fun R => variance_nonneg _ _
  have hz : 0 ≤ z ⬝ᵥ v := dotProduct_nonneg_of_nonneg (fun R => Nat.cast_nonneg _)
    fun R => (hvpos R).le
  have hC : 0 ≤ C := sum_nonneg fun R _ => div_nonneg (hσ R) (hvpos R).le
  have hterm : ∀ k, (z ᵥ* M ^ k) ⬝ᵥ σ / ρ ^ (2 * (k + 1)) ≤ z ⬝ᵥ v * C / ρ ^ (k + 2) := by
    intro k
    set a := z ᵥ* M ^ k
    have haR : ∀ R, a R ≤ ρ ^ k * (z ⬝ᵥ v) / v R := fun R => by
      rw [show a R = ∫ ω, (generationVector z₀ k ω R : ℝ) ∂(offspringArrayLaw μ) from
        (integral_generationVector hM z₀ k R).symm]
      exact integral_generationVector_le hM hv hvpos z₀ k R
    have hsum : a ⬝ᵥ σ ≤ ρ ^ k * (z ⬝ᵥ v) * C := by
      rw [show a ⬝ᵥ σ = ∑ R, a R * σ R from rfl, mul_sum]
      refine sum_le_sum fun R _ => ?_
      calc a R * σ R ≤ ρ ^ k * (z ⬝ᵥ v) / v R * σ R := mul_le_mul_of_nonneg_right (haR R) (hσ R)
        _ = ρ ^ k * (z ⬝ᵥ v) * (σ R / v R) := by ring
    calc a ⬝ᵥ σ / ρ ^ (2 * (k + 1)) ≤ ρ ^ k * (z ⬝ᵥ v) * C / ρ ^ (2 * (k + 1)) :=
          div_le_div_of_nonneg_right hsum (by positivity)
      _ = z ⬝ᵥ v * C / ρ ^ (k + 2) := by
          field_simp
          ring
  have hgeom : ∀ n, ∑ k ∈ range n, z ⬝ᵥ v * C / ρ ^ (k + 2) =
      z ⬝ᵥ v * C * (1 - (ρ ^ n)⁻¹) / (ρ * (ρ - 1)) := by
    intro n
    have hρ1 : ρ - 1 ≠ 0 := sub_ne_zero.2 hρ.ne'
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      field_simp
      ring
  rw [integral_sq_dotProduct_div hM h2 hv hρ0.ne']
  refine add_le_add le_rfl ((sum_le_sum fun k _ => hterm k).trans ?_)
  rw [hgeom]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg hz hC)
    (sub_le_self _ (inv_nonneg.2 (pow_nonneg hρ0.le n)))) (mul_pos hρ0 (by linarith)).le

end SecondMoments

section Limit

variable {M : Matrix V V ℝ} {v : V → ℝ} {ρ : ℝ}

/-- **Harris's theorem, convergence in `L²`**: under a real mean matrix `M` with finite second
moments, a strictly positive right eigenvector `M *ᵥ v = ρ • v` and `ρ > 1`, the Perron
martingale `W n = ⟨Z n, v⟩ / ρ ^ n` converges in `L²` to its almost sure limit
`W = filtration.limitProcess W ℙ`. -/
theorem tendsto_eLpNorm_dotProduct_div_sub_limitProcess (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) (z₀ : V → ℕ) :
    Tendsto (fun n => eLpNorm (fun ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n -
      filtration.limitProcess
        (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω) 2 (offspringArrayLaw μ)) atTop (𝓝 0) :=
  (martingale_dotProduct_div hM z₀ hv (by linarith : (0 : ℝ) < ρ).ne'
    ).tendsto_eLpNorm_two_limitProcess (memLp_dotProduct_div hM h2 hv z₀)
    (integral_sq_dotProduct_div_le hM h2 hv hvpos hρ z₀)

/-- Under a real mean matrix `M` with finite second moments, a strictly positive right eigenvector
`M *ᵥ v = ρ • v` and `ρ > 1`, the limit `W` of `⟨Z n, v⟩ / ρ ^ n` is square-integrable. -/
theorem memLp_limitProcess_dotProduct_div (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) (z₀ : V → ℕ) :
    MemLp (filtration.limitProcess
      (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ)) 2 (offspringArrayLaw μ) :=
  Filtration.memLp_limitProcess_of_integral_sq_le (ℱ := filtration)
    (memLp_dotProduct_div hM h2 hv z₀) (integral_sq_dotProduct_div_le hM h2 hv hvpos hρ z₀)

/-- **Harris's theorem, the mean of the limit**: under a real mean matrix `M` with finite second
moments, a strictly positive right eigenvector `M *ᵥ v = ρ • v` and `ρ > 1`, the limit `W` of
`⟨Z n, v⟩ / ρ ^ n` from the start vector `z₀` has mean `⟨z₀, v⟩`. -/
theorem integral_limitProcess_dotProduct_div (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) (z₀ : V → ℕ) :
    ∫ ω, filtration.limitProcess
      (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) = (fun R => (z₀ R : ℝ)) ⬝ᵥ v := by
  have hρ0 : ρ ≠ 0 := (by linarith : (0 : ℝ) < ρ).ne'
  have hW := memLp_limitProcess_dotProduct_div hM h2 hv hvpos hρ z₀
  have hL2 := memLp_dotProduct_div hM h2 hv z₀
  have h := tendsto_integral_of_L1' _ hW.1
    (Eventually.of_forall fun n => (hL2 n).integrable one_le_two)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_dotProduct_div_sub_limitProcess hM h2 hv hvpos hρ z₀) (fun _ => zero_le)
      fun n => eLpNorm_le_eLpNorm_of_exponent_le one_le_two ((hL2 n).1.sub hW.1))
  simp only [integral_dotProduct_div hM z₀ hv hρ0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- **Harris's theorem, the mean of the limit from one ancestor**: from one type-`R₀` individual the
limit `W` of `⟨Z n, v⟩ / ρ ^ n` has mean `v R₀` (finite second moments, a real mean matrix `M`, a
strictly positive right eigenvector `M *ᵥ v = ρ • v`, `ρ > 1`). -/
theorem integral_limitProcess_dotProduct_div_single [DecidableEq V] (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) (R₀ : V) :
    ∫ ω, filtration.limitProcess
      (fun n ω => (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) = v R₀ := by
  rw [integral_limitProcess_dotProduct_div hM h2 hv hvpos hρ]
  have h : (fun R => ((Pi.single R₀ 1 : V → ℕ) R : ℝ)) = Pi.single R₀ 1 := by
    funext R
    by_cases hR : R = R₀
    · subst hR; simp
    · simp [hR]
  rw [h, single_dotProduct, one_mul]

/-- **Harris's theorem, the variance of the limit**: under a real mean matrix `M` with finite second
moments, a strictly positive right eigenvector `M *ᵥ v = ρ • v` and `ρ > 1`, the variance of the
limit `W` from the start vector `z₀` is the sum of the series
`∑_n ⟨z₀ ᵥ* M ^ n, σ⟩ / ρ ^ (2 (n + 1))`, `σ R = Var⟨ξ_R, v⟩`, `ξ_R` an offspring vector of type
`R`. -/
theorem hasSum_variance_limitProcess_dotProduct_div [DecidableEq V] (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) (z₀ : V → ℕ) :
    HasSum (fun n => ((fun R => (z₀ R : ℝ)) ᵥ* M ^ n) ⬝ᵥ
        (fun R => Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ R]) / ρ ^ (2 * (n + 1)))
      (Var[filtration.limitProcess
        (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ); offspringArrayLaw μ]) := by
  have hρ0 : 0 < ρ := by linarith
  have hW := memLp_limitProcess_dotProduct_div hM h2 hv hvpos hρ z₀
  have h := tendsto_integral_sq_of_tendsto_eLpNorm_two (memLp_dotProduct_div hM h2 hv z₀) hW
    (tendsto_eLpNorm_dotProduct_div_sub_limitProcess hM h2 hv hvpos hρ z₀)
  simp only [integral_sq_dotProduct_div hM h2 hv hρ0.ne'] at h
  rw [variance_eq_sub hW, integral_limitProcess_dotProduct_div hM h2 hv hvpos hρ]
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => div_nonneg
    (dotProduct_nonneg_of_nonneg
      (Matrix.vecMul_nonneg (fun i j => Matrix.pow_apply_nonneg hM.nonneg n i j)
        fun R => Nat.cast_nonneg _) fun R => variance_nonneg _ _)
    (pow_nonneg hρ0.le _)) _).2 ?_
  have h' := h.sub_const (((fun R => (z₀ R : ℝ)) ⬝ᵥ v) ^ 2)
  simp only [add_sub_cancel_left] at h'
  simpa only [Pi.pow_apply] using h'

end Limit

section Laplace

variable {M : Matrix V V ℝ} {v : V → ℝ} {ρ : ℝ}

omit [Fintype V] [∀ R, IsProbabilityMeasure (μ R)] in
/-- The point `S ↦ exp (-t v S / ρ ^ n)` lies in the cube for `t ≥ 0`, `v ≥ 0`, `ρ > 0`. -/
theorem exp_neg_mul_div_mem_Icc (hv0 : 0 ≤ v) (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (fun S => Real.exp (-t * v S / ρ ^ n)) ∈ Set.Icc (0 : V → ℝ) 1 :=
  ⟨fun S => (Real.exp_pos _).le, fun S => Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [hv0 S, mul_nonneg ht (hv0 S)]) (pow_nonneg hρ.le n))⟩

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- `exp (-t ⟨z, v⟩ / c) = ∏ S, exp (-t v S / c) ^ z S`. -/
theorem exp_neg_mul_dotProduct_div (z : V → ℕ) (v : V → ℝ) (t c : ℝ) :
    Real.exp (-t * ((fun R => (z R : ℝ)) ⬝ᵥ v / c)) = ∏ S, Real.exp (-t * v S / c) ^ z S := by
  simp_rw [← Real.exp_nat_mul, ← Real.exp_sum]
  congr 1
  simp only [dotProduct, sum_div, mul_sum]
  exact sum_congr rfl fun S _ => by ring

/-- **The Laplace transform of the Perron martingale**: for `v ≥ 0`, `ρ > 0` and `t ≥ 0`,
`𝔼[exp (-t ⟨Z n, v⟩ / ρ ^ n)] = ∏ R, ((genFun μ)^[n] (S ↦ exp (-t v S / ρ ^ n)) R) ^ z₀ R`, `z₀` the
start vector. -/
theorem integral_exp_neg_mul_dotProduct_div (hv0 : 0 ≤ v) (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    (z₀ : V → ℕ) (n : ℕ) :
    ∫ ω, Real.exp (-t * ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n))
        ∂(offspringArrayLaw μ) =
      ∏ R, ((genFun μ)^[n] (fun S => Real.exp (-t * v S / ρ ^ n)) R) ^ z₀ R := by
  rw [← integral_prod_pow_generationVector μ z₀ (exp_neg_mul_div_mem_Icc hv0 hρ ht n) n]
  simp_rw [exp_neg_mul_dotProduct_div]

/-- **The Laplace transform of the Perron martingale from one ancestor**: from one type-`R₀`
individual, `𝔼[exp (-t ⟨Z n, v⟩ / ρ ^ n)] = (genFun μ)^[n] (S ↦ exp (-t v S / ρ ^ n)) R₀`
(`v ≥ 0`, `ρ > 0`, `t ≥ 0`). -/
theorem integral_exp_neg_mul_dotProduct_div_single [DecidableEq V] (hv0 : 0 ≤ v) (hρ : 0 < ρ)
    {t : ℝ} (ht : 0 ≤ t) (R₀ : V) (n : ℕ) :
    ∫ ω, Real.exp (-t * ((fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v / ρ ^ n))
        ∂(offspringArrayLaw μ) =
      (genFun μ)^[n] (fun S => Real.exp (-t * v S / ρ ^ n)) R₀ := by
  rw [integral_exp_neg_mul_dotProduct_div hv0 hρ ht, Fintype.prod_pow_pi_single_one]

/-- Under a real mean matrix and a nonnegative right eigenvector `M *ᵥ v = ρ • v`, `ρ > 0`, the
limit `W` of `⟨Z n, v⟩ / ρ ^ n` is almost surely nonnegative. -/
theorem ae_nonneg_limitProcess_dotProduct_div (hM : HasMeanMatrix μ M) (hv : M *ᵥ v = ρ • v)
    (hv0 : 0 ≤ v) (hρ : 0 < ρ) (z₀ : V → ℕ) :
    ∀ᵐ ω ∂(offspringArrayLaw μ), 0 ≤ filtration.limitProcess
      (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) ω := by
  filter_upwards [ae_tendsto_dotProduct_div hM z₀ hv hv0 hρ] with ω hω
  exact ge_of_tendsto' hω fun n => div_nonneg
    (dotProduct_nonneg_of_nonneg (fun R => Nat.cast_nonneg _) hv0) (pow_nonneg hρ.le n)

/-- Under a real mean matrix and a nonnegative right eigenvector `M *ᵥ v = ρ • v`, `ρ > 0`, for
`t ≥ 0` the Laplace transforms `𝔼[exp (-t W n)]` converge to `𝔼[exp (-t W)]` (no second moment is
needed). Here `W n = ⟨Z n, v⟩ / ρ ^ n` and `W` is its limit. -/
theorem tendsto_integral_exp_neg_mul_dotProduct_div (hM : HasMeanMatrix μ M)
    (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t) (z₀ : V → ℕ) :
    Tendsto (fun n => ∫ ω, Real.exp (-t * ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v /
        ρ ^ n)) ∂(offspringArrayLaw μ)) atTop
      (𝓝 (∫ ω, Real.exp (-t * filtration.limitProcess
        (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
    (integrable_const 1) (fun n => Eventually.of_forall fun ω => ?_) ?_
  · refine (Real.measurable_exp.comp (measurable_const.mul ?_)).aestronglyMeasurable
    simp only [dotProduct]
    exact (Finset.measurable_sum _ fun R _ => (measurable_from_nat.comp
      ((measurable_pi_apply R).comp (measurable_generationVector z₀ n))).mul_const _).div_const _
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg ht (div_nonneg (dotProduct_nonneg_of_nonneg (fun R => Nat.cast_nonneg _)
      hv0) (pow_nonneg hρ.le n))
  · filter_upwards [ae_tendsto_dotProduct_div hM z₀ hv hv0 hρ] with ω hω
    exact (Real.continuous_exp.tendsto _).comp (hω.const_mul (-t))

/-- The Laplace transforms of the Perron martingales from one individual of each type, as a vector,
converge to the vector of Laplace transforms of their limits (a real mean matrix `M`,
`M *ᵥ v = ρ • v`, `v ≥ 0`, `ρ > 0`, `t ≥ 0`). -/
theorem tendsto_iterate_genFun_exp_neg_mul_div [DecidableEq V] (hM : HasMeanMatrix μ M)
    (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (genFun μ)^[n] (fun S => Real.exp (-t * v S / ρ ^ n))) atTop
      (𝓝 fun R => ∫ ω, Real.exp (-t * filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ)) := by
  refine tendsto_pi_nhds.2 fun R => ?_
  have h := tendsto_integral_exp_neg_mul_dotProduct_div hM hv hv0 hρ ht (Pi.single R 1)
  simp_rw [integral_exp_neg_mul_dotProduct_div_single hv0 hρ ht] at h
  exact h

/-- **The functional equation of the Laplace transforms**: under a real mean matrix and a
nonnegative right eigenvector `M *ᵥ v = ρ • v`, `ρ > 0`, write `φ R t = 𝔼[exp (-t W)]` for the
limit `W` of `⟨Z n, v⟩ / ρ ^ n` from one type-`R` individual. Then for `t ≥ 0`,
`φ R₀ (ρ t) = genFun μ (φ · t) R₀` (no second moment is needed). -/
theorem integral_exp_neg_mul_limitProcess_dotProduct_div_mul [DecidableEq V]
    (hM : HasMeanMatrix μ M) (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ) {t : ℝ}
    (ht : 0 ≤ t) (R₀ : V) :
    ∫ ω, Real.exp (-(ρ * t) * filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ) =
      genFun μ (fun R => ∫ ω, Real.exp (-t * filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ)) R₀ := by
  have hφ := tendsto_iterate_genFun_exp_neg_mul_div hM hv hv0 hρ ht
  have hmem : ∀ n : ℕ, (genFun μ)^[n] (fun S => Real.exp (-t * v S / ρ ^ n)) ∈
      Set.Icc (0 : V → ℝ) 1 := fun n =>
    iterate_genFun_mem_Icc (exp_neg_mul_div_mem_Icc hv0 hρ ht n) n
  have hlim := isClosed_Icc.mem_of_tendsto hφ (Eventually.of_forall hmem)
  have hC := (((continuous_apply R₀).tendsto _).comp
    ((continuousOn_genFun (μ := μ) _ hlim).tendsto)).comp
    (tendsto_nhdsWithin_iff.2 ⟨hφ, Eventually.of_forall hmem⟩)
  have hA := (tendsto_pi_nhds.1 (tendsto_iterate_genFun_exp_neg_mul_div hM hv hv0 hρ
    (mul_nonneg hρ.le ht)) R₀).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique hA (hC.congr fun n => ?_)
  simp only [Function.comp_apply]
  rw [Function.iterate_succ_apply']
  congr 3
  funext S
  rw [pow_succ]
  field_simp

/-- **The Laplace transform of the limit from a start vector**: under a real mean matrix and a
nonnegative right eigenvector `M *ᵥ v = ρ • v`, `ρ > 0`, for `t ≥ 0` the limit `W` from the start
vector `z₀` has `𝔼[exp (-t W)] = ∏ R, φ R t ^ z₀ R`, `φ R t` the Laplace transform of the limit
from one type-`R` individual: the start individuals contribute independent copies. -/
theorem integral_exp_neg_mul_limitProcess_dotProduct_div [DecidableEq V] (hM : HasMeanMatrix μ M)
    (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t) (z₀ : V → ℕ) :
    ∫ ω, Real.exp (-t * filtration.limitProcess
        (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ) =
      ∏ R, (∫ ω, Real.exp (-t * filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ)) ^ z₀ R := by
  have hφ := tendsto_iterate_genFun_exp_neg_mul_div hM hv hv0 hρ ht
  have hc : Continuous fun x : V → ℝ => ∏ R, x R ^ z₀ R :=
    continuous_finsetProd _ fun R _ => (continuous_apply R).pow _
  have h := tendsto_integral_exp_neg_mul_dotProduct_div hM hv hv0 hρ ht z₀
  simp_rw [integral_exp_neg_mul_dotProduct_div hv0 hρ ht] at h
  exact tendsto_nhds_unique h ((hc.tendsto _).comp hφ)

/-- Under a real mean matrix and a nonnegative right eigenvector `M *ᵥ v = ρ • v`, `ρ > 0`, the
Laplace transform `t ↦ 𝔼[exp (-t W)]` of the limit `W` of `⟨Z n, v⟩ / ρ ^ n` is antitone on
`[0, ∞)`. -/
theorem antitoneOn_integral_exp_neg_mul_limitProcess (hM : HasMeanMatrix μ M)
    (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ) (z₀ : V → ℕ) :
    AntitoneOn (fun t : ℝ => ∫ ω, Real.exp (-t * filtration.limitProcess
        (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ)) (Set.Ici 0) := by
  set W := filtration.limitProcess
    (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) (offspringArrayLaw μ)
  have hWm : Measurable W := Filtration.stronglyMeasurable_limit_process'.measurable
  have hW0 : ∀ᵐ ω ∂(offspringArrayLaw μ), 0 ≤ W ω :=
    ae_nonneg_limitProcess_dotProduct_div hM hv hv0 hρ z₀
  have hint : ∀ t : ℝ, 0 ≤ t → Integrable (fun ω => Real.exp (-t * W ω)) (offspringArrayLaw μ) :=
    fun t ht => (integrable_const (1 : ℝ)).mono'
      (Real.measurable_exp.comp (measurable_const.mul hWm)).aestronglyMeasurable (by
        filter_upwards [hW0] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
        exact mul_nonneg ht hω)
  intro s hs t ht hst
  refine integral_mono_ae (hint t ht) (hint s hs) ?_
  filter_upwards [hW0] with ω hω
  exact Real.exp_le_exp.2 (by nlinarith)

/-- Under a real mean matrix and a nonnegative right eigenvector `M *ᵥ v = ρ • v`, `ρ > 0`, the
Laplace transform `𝔼[exp (-t W)]` of the limit tends to `ℙ(W = 0)` as `t → ∞`. -/
theorem tendsto_integral_exp_neg_mul_limitProcess_atTop (hM : HasMeanMatrix μ M)
    (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ) (z₀ : V → ℕ) :
    Tendsto (fun t : ℝ => ∫ ω, Real.exp (-t * filtration.limitProcess
        (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ)) atTop
      (𝓝 ((offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0})) := by
  set W := filtration.limitProcess
    (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) (offspringArrayLaw μ)
  have hWm : Measurable W := Filtration.stronglyMeasurable_limit_process'.measurable
  have hZ : MeasurableSet {ω | W ω = 0} := hWm (measurableSet_singleton 0)
  have hW0 : ∀ᵐ ω ∂(offspringArrayLaw μ), 0 ≤ W ω :=
    ae_nonneg_limitProcess_dotProduct_div hM hv hv0 hρ z₀
  rw [← integral_indicator_one hZ]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun t =>
      (Real.measurable_exp.comp (measurable_const.mul hWm)).aestronglyMeasurable) ?_
    (integrable_const 1) ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    filter_upwards [hW0] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg ht hω
  · filter_upwards [hW0] with ω hω
    rcases hω.eq_or_lt with h0 | hpos
    · have h0' : ω ∈ {ω | W ω = 0} := h0.symm
      rw [Set.indicator_of_mem h0', ← h0]
      simp only [mul_zero, Real.exp_zero, Pi.one_apply]
      exact tendsto_const_nhds
    · have h0' : ω ∉ {ω | W ω = 0} := hpos.ne'
      rw [Set.indicator_of_notMem h0']
      have h := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hpos))
      refine h.congr fun t => ?_
      simp only [Function.comp_apply, id, neg_mul]

/-- The Laplace transform `𝔼[exp (-t W)]` of the limit `W` of `⟨Z n, v⟩ / ρ ^ n` lies in `[0, 1]`
for `t ≥ 0` (real mean matrix, nonnegative right eigenvector `M *ᵥ v = ρ • v`, `ρ > 0`). -/
theorem integral_exp_neg_mul_limitProcess_mem_Icc (hM : HasMeanMatrix μ M)
    (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t) (z₀ : V → ℕ) :
    ∫ ω, Real.exp (-t * filtration.limitProcess
        (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun ω => (Real.exp_pos _).le, ?_⟩
  have hb := norm_integral_le_of_norm_le_const (μ := offspringArrayLaw μ) (C := 1)
    (f := fun ω => Real.exp (-t * filtration.limitProcess
        (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω)) (by
      filter_upwards [ae_nonneg_limitProcess_dotProduct_div hM hv hv0 hρ z₀] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
      exact mul_nonneg ht hω)
  rw [probReal_univ, mul_one] at hb
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)

end Laplace

/-! ### Identification: no moment beyond the mean

The null probabilities of the limits are identified with the extinction vector as soon as the
limit from one type has nonzero mean; Harris's theorem is the case where the finite second
moments supply that mean. -/

section Identification

variable {M : Matrix V V ℝ} {v : V → ℝ} {ρ : ℝ}

/-- **The null probabilities of the limits form a fixed point**: under a real mean matrix and a
nonnegative right eigenvector `M *ᵥ v = ρ • v`, `ρ > 0`, the vector `ψ R = ℙ(W = 0)`, `W` the
limit of `⟨Z n, v⟩ / ρ ^ n` from one type-`R` individual, satisfies `genFun μ ψ = ψ` (no second
moment is needed). -/
theorem genFun_measureReal_limitProcess_eq_zero [DecidableEq V] (hM : HasMeanMatrix μ M)
    (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ) :
    genFun μ (fun R => (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0}) =
      fun R => (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0} := by
  set ψ : V → ℝ := fun R => (offspringArrayLaw μ).real {ω | filtration.limitProcess
    (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
    (offspringArrayLaw μ) ω = 0}
  set φ : ℝ → V → ℝ := fun t R => ∫ ω, Real.exp (-t * filtration.limitProcess
    (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
    (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ)
  have hψ : ψ ∈ Set.Icc (0 : V → ℝ) 1 :=
    ⟨fun R => measureReal_nonneg, fun R => measureReal_le_one⟩
  have hT : Tendsto φ atTop (𝓝 ψ) := tendsto_pi_nhds.2 fun R =>
    tendsto_integral_exp_neg_mul_limitProcess_atTop hM hv hv0 hρ (Pi.single R 1)
  have hmem : ∀ᶠ t in atTop, φ t ∈ Set.Icc (0 : V → ℝ) 1 := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact ⟨fun R => (integral_exp_neg_mul_limitProcess_mem_Icc hM hv hv0 hρ ht _).1,
      fun R => (integral_exp_neg_mul_limitProcess_mem_Icc hM hv hv0 hρ ht _).2⟩
  have hC := ((continuousOn_genFun (μ := μ)) _ hψ).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hT, hmem⟩)
  have hA := hT.comp (tendsto_id.const_mul_atTop hρ)
  refine tendsto_nhds_unique hC (hA.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  funext R₀
  exact integral_exp_neg_mul_limitProcess_dotProduct_div_mul hM hv hv0 hρ ht R₀

/-- **The null probability of the limit from a start vector**: under a real mean matrix and a
nonnegative right eigenvector `M *ᵥ v = ρ • v`, `ρ > 0`, the limit `W` from the start vector
`z₀` has `ℙ(W = 0) = ∏ R, ψ R ^ z₀ R`, `ψ R = ℙ(W = 0)` from one type-`R` individual (no second
moment is needed). -/
theorem measureReal_limitProcess_eq_zero_eq_prod [DecidableEq V] (hM : HasMeanMatrix μ M)
    (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ) (z₀ : V → ℕ) :
    (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0} =
      ∏ R, ((offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0}) ^ z₀ R := by
  have hT : Tendsto (fun t : ℝ => fun R => ∫ ω, Real.exp (-t * filtration.limitProcess
      (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ)) atTop
      (𝓝 fun R => (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0}) := tendsto_pi_nhds.2 fun R =>
    tendsto_integral_exp_neg_mul_limitProcess_atTop hM hv hv0 hρ (Pi.single R 1)
  have hc : Continuous fun x : V → ℝ => ∏ R, x R ^ z₀ R :=
    continuous_finsetProd _ fun R _ => (continuous_apply R).pow _
  refine tendsto_nhds_unique (tendsto_integral_exp_neg_mul_limitProcess_atTop hM hv hv0 hρ z₀)
    (((hc.tendsto _).comp hT).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (integral_exp_neg_mul_limitProcess_dotProduct_div hM hv hv0 hρ ht z₀).symm

/-- **A nondegenerate limit vanishes with the extinction probability**: at an irreducible real mean
matrix `M` with a strictly positive right eigenvector `M *ᵥ v = ρ • v`, `ρ > 1`, if the limit `W` of
`⟨Z n, v⟩ / ρ ^ n` from one type-`R₁` individual has nonzero mean for one type `R₁`, then `ℙ(W = 0)`
from one type-`R` individual is `extinctionVector μ R` for every `R`. No moment beyond the mean is
assumed. -/
theorem measureReal_limitProcess_eq_zero_eq_extinctionVector_of_integral_ne_zero [DecidableEq V]
    (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) (R₁ : V)
    (hW : ∫ ω, filtration.limitProcess
      (fun n ω => (fun S => (generationVector (Pi.single R₁ 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) ≠ 0) :
    (fun R => (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0}) = extinctionVector μ := by
  have : Nonempty V := ⟨R₁⟩
  have hρ0 : 0 < ρ := by linarith
  have hv0 : 0 ≤ v := fun R => (hvpos R).le
  have hspec : 1 < spectralRadius ℂ (M.map Complex.ofReal) := by
    rw [Matrix.spectralRadius_eq_of_mulVec_eq hM.nonneg hvpos (fun i => by rw [hv]; rfl)]
    exact ENNReal.one_lt_ofReal.2 hρ
  refine eq_extinctionVector_of_genFun_eq hM hirr hspec
    ⟨fun R => measureReal_nonneg, fun R => measureReal_le_one⟩
    (genFun_measureReal_limitProcess_eq_zero hM hv hv0 hρ0) ⟨R₁, ?_⟩
  set W := filtration.limitProcess
    (fun n ω => (fun S => (generationVector (Pi.single R₁ 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
    (offspringArrayLaw μ)
  have hWm : Measurable W := Filtration.stronglyMeasurable_limit_process'.measurable
  have hZ : MeasurableSet {ω | W ω = 0} := hWm (measurableSet_singleton 0)
  refine lt_of_le_of_ne measureReal_le_one fun h1 => hW ?_
  have h1' : offspringArrayLaw μ {ω | W ω = 0} = 1 := by
    rw [← ofReal_measureReal]
    exact (congrArg ENNReal.ofReal h1).trans ENNReal.ofReal_one
  have hae : W =ᵐ[offspringArrayLaw μ] 0 := by
    rw [EventuallyEq, ae_iff]
    exact (prob_compl_eq_zero_iff hZ).2 h1'
  rw [integral_congr_ae hae]
  simp

/-- **The null probability of the limit from a start vector**, given the null probabilities from
one individual: under a real mean matrix and a nonnegative right eigenvector `M *ᵥ v = ρ • v`,
`ρ > 0`, if `ℙ(W = 0)` from one type-`R` individual is `extinctionVector μ R` for every `R`, then
from the start vector `z₀`, `ℙ(W = 0) = ∏ R, extinctionVector μ R ^ z₀ R`. -/
theorem measureReal_limitProcess_dotProduct_div_eq_zero_of_eq_extinctionVector [DecidableEq V]
    (hM : HasMeanMatrix μ M) (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ)
    (hψ : (fun R => (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0}) = extinctionVector μ) (z₀ : V → ℕ) :
    (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0} = ∏ R, extinctionVector μ R ^ z₀ R := by
  rw [measureReal_limitProcess_eq_zero_eq_prod hM hv hv0 hρ z₀]
  exact prod_congr rfl fun R _ => by rw [← congrFun hψ R]

/-- **The limit vanishes exactly on extinction**, given the null probabilities from one
individual: under a real mean matrix and a nonnegative right eigenvector `M *ᵥ v = ρ • v`,
`ρ > 0`, if `ℙ(W = 0)` from one type-`R` individual is `extinctionVector μ R` for every `R`, then
from every start vector `z₀` the event `{W > 0}` is the survival event `{∀ n, Z n ≠ 0}` up to a
null set. -/
theorem setOf_limitProcess_dotProduct_div_pos_ae_eq_of_eq_extinctionVector [DecidableEq V]
    (hM : HasMeanMatrix μ M) (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ)
    (hψ : (fun R => (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0}) = extinctionVector μ) (z₀ : V → ℕ) :
    {ω | 0 < filtration.limitProcess
        (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω} =ᵐ[offspringArrayLaw μ]
      {ω | ∀ n, generationVector z₀ n ω ≠ 0} := by
  set W := filtration.limitProcess
    (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) (offspringArrayLaw μ)
  have hW0 : ∀ᵐ ω ∂(offspringArrayLaw μ), 0 ≤ W ω :=
    ae_nonneg_limitProcess_dotProduct_div hM hv hv0 hρ z₀
  have hlim : ∀ᵐ ω ∂(offspringArrayLaw μ), Tendsto
      (fun n => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) atTop (𝓝 (W ω)) :=
    ae_tendsto_dotProduct_div hM z₀ hv hv0 hρ
  have hE : MeasurableSet {ω | ∃ n, generationVector z₀ n ω = 0} := by
    rw [show {ω | ∃ n, generationVector z₀ n ω = 0} =
        ⋃ n, {ω | generationVector z₀ n ω = 0} by ext; simp]
    exact MeasurableSet.iUnion fun n =>
      measurable_generationVector z₀ n (measurableSet_singleton 0)
  have hsub : {ω | ∃ n, generationVector z₀ n ω = 0} ≤ᵐ[offspringArrayLaw μ]
      {ω | W ω = 0} := by
    filter_upwards [hlim] with ω hω hex
    obtain ⟨n, hn⟩ := hex
    refine tendsto_nhds_unique hω (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with k hk
    have : generationVector z₀ k ω = 0 := monotone_setOf_generationVector_eq_zero z₀ hk hn
    simp [this]
  have hmeas : offspringArrayLaw μ {ω | W ω = 0} =
      ENNReal.ofReal (∏ R, extinctionVector μ R ^ z₀ R) := by
    rw [← measureReal_limitProcess_dotProduct_div_eq_zero_of_eq_extinctionVector hM hv hv0 hρ hψ
      z₀, ofReal_measureReal]
  have heq := ae_eq_of_ae_subset_of_measure_ge hsub
    (by rw [hmeas, measure_exists_generationVector_eq_zero μ z₀]) hE.nullMeasurableSet
    (measure_ne_top _ _)
  filter_upwards [heq, hW0] with ω h1 h2
  have h1' : (∃ n, generationVector z₀ n ω = 0) ↔ W ω = 0 := Iff.of_eq h1
  refine propext ⟨?_, ?_⟩
  · intro hpos n hn
    change 0 < W ω at hpos
    exact hpos.ne' (h1'.1 ⟨n, hn⟩)
  · intro hall
    change ∀ n, generationVector z₀ n ω ≠ 0 at hall
    change 0 < W ω
    refine lt_of_le_of_ne h2 fun h0 => ?_
    obtain ⟨n, hn⟩ := h1'.2 h0.symm
    exact hall n hn

/-- **Harris's theorem, the null probabilities of the limits**: under a real mean matrix `M` with
finite second moments that is irreducible and a strictly positive right eigenvector
`M *ᵥ v = ρ • v` with `ρ > 1`, the probability
that the limit `W` of `⟨Z n, v⟩ / ρ ^ n` from one type-`R` individual vanishes is the extinction
probability from that type, `ℙ(W = 0) = extinctionVector μ R`. -/
theorem measureReal_limitProcess_eq_zero_eq_extinctionVector [DecidableEq V]
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤)
    (hirr : M.IsIrreducible) (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) :
    (fun R => (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0}) = extinctionVector μ := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨R₁⟩⟩
  · exact Subsingleton.elim _ _
  refine measureReal_limitProcess_eq_zero_eq_extinctionVector_of_integral_ne_zero hM hirr hv
    hvpos hρ R₁ ?_
  rw [integral_limitProcess_dotProduct_div_single hM h2 hv hvpos hρ R₁]
  exact (hvpos R₁).ne'

/-- **Harris's theorem, the null probability of the limit from one ancestor**: under an irreducible
real mean matrix `M` with finite second moments and a strictly positive right eigenvector
`M *ᵥ v = ρ • v` with `ρ > 1`, from one type-`R₀`
individual the limit `W` of `⟨Z n, v⟩ / ρ ^ n` has `ℙ(W = 0) = extinctionVector μ R₀`. -/
theorem measureReal_limitProcess_eq_zero_single [DecidableEq V] (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hirr : M.IsIrreducible)
    (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) (R₀ : V) :
    (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0} = extinctionVector μ R₀ :=
  congrFun (measureReal_limitProcess_eq_zero_eq_extinctionVector hM h2 hirr hv hvpos hρ) R₀

/-- **Harris's theorem, the null probability of the limit**: under a real mean matrix `M` with
finite second moments that is irreducible and a strictly positive right eigenvector
`M *ᵥ v = ρ • v` with `ρ > 1`, the limit `W` of
`⟨Z n, v⟩ / ρ ^ n` from the start vector `z₀` vanishes with the extinction probability,
`ℙ(W = 0) = ∏ R, extinctionVector μ R ^ z₀ R`. -/
theorem measureReal_limitProcess_dotProduct_div_eq_zero (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hirr : M.IsIrreducible)
    (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ)
    (z₀ : V → ℕ) :
    (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0} = ∏ R, extinctionVector μ R ^ z₀ R := by
  classical
  exact measureReal_limitProcess_dotProduct_div_eq_zero_of_eq_extinctionVector hM hv
    (fun R => (hvpos R).le) (by linarith)
    (measureReal_limitProcess_eq_zero_eq_extinctionVector hM h2 hirr hv hvpos hρ) z₀

/-- **Harris's theorem, `{W > 0}` is survival**: under a real mean matrix `M` with finite second
moments that is irreducible and a strictly positive right eigenvector `M *ᵥ v = ρ • v` with
`ρ > 1`, the event that the limit `W` of
`⟨Z n, v⟩ / ρ ^ n` is positive is, up to a null set, the event that the process from the start
vector `z₀` survives, `{∀ n, Z n ≠ 0}`. -/
theorem setOf_limitProcess_dotProduct_div_pos_ae_eq (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hirr : M.IsIrreducible)
    (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ)
    (z₀ : V → ℕ) :
    {ω | 0 < filtration.limitProcess
        (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω} =ᵐ[offspringArrayLaw μ]
      {ω | ∀ n, generationVector z₀ n ω ≠ 0} := by
  classical
  exact setOf_limitProcess_dotProduct_div_pos_ae_eq_of_eq_extinctionVector hM hv
    (fun R => (hvpos R).le) (by linarith)
    (measureReal_limitProcess_eq_zero_eq_extinctionVector hM h2 hirr hv hvpos hρ) z₀

end Identification

end MultitypeGaltonWatson

/-! ### From one individual -/

namespace MultitypeGaltonWatson

open ProbabilityTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {μ : V → Measure (V → ℕ)}
  [∀ R, IsProbabilityMeasure (μ R)]

/-- **Harris's `L²` theorem from one individual.** For a multitype Galton–Watson process with
probability offspring laws of finite second moments, mean matrix `M`, a real `ρ > 1` and a strictly
positive right eigenvector `M *ᵥ v = ρ • v`, started from one `R`-individual: `W_n = ⟨Z_n, v⟩ / ρ^n`
is a martingale of constant mean `v_R`, converging almost surely and in `L²` to a limit `W ≥ 0`
with `E W = v_R` and `Var W = Σ_k Σ_T (M^k)_{RT} σ_T² / ρ^{2(k+1)}`, `σ_T²` the variance of
`⟨ξ, v⟩` under the offspring law of type `T`. -/
theorem limitProcess_dotProduct_div_single_of_lintegral_sq_ne_top (M : Matrix V V ℝ)
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (ρ : ℝ)
    (hsup : 1 < ρ) (v : V → ℝ) (hv : ∀ R, 0 < v R) (hvm : M *ᵥ v = ρ • v) (R : V) :
    let P := offspringArrayLaw μ
    let Wn : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ := fun n ω =>
      (fun S => (generationVector (Pi.single R 1 : V → ℕ) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n
    let W := (filtration (V := V)).limitProcess Wn P
    Martingale Wn filtration P ∧ (∀ n, ∫ ω, Wn n ω ∂P = v R) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => Wn n ω) atTop (𝓝 (W ω))) ∧ (∀ᵐ ω ∂P, 0 ≤ W ω) ∧
    Tendsto (fun n => eLpNorm (fun ω => Wn n ω - W ω) 2 P) atTop (𝓝 0) ∧
    ∫ ω, W ω ∂P = v R ∧
    HasSum (fun k : ℕ => (∑ T, (M ^ k) R T *
        variance (fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v) (μ T)) /
        ρ ^ (2 * (k + 1)))
      (variance W P) := by
  intro P Wn W
  have hρ : 0 < ρ := zero_lt_one.trans hsup
  refine ⟨martingale_dotProduct_div hM _ hvm hρ.ne', fun n ↦ ?_,
    ae_tendsto_dotProduct_div hM _ hvm (fun S ↦ (hv S).le) hρ,
    ae_nonneg_limitProcess_dotProduct_div hM hvm (fun S ↦ (hv S).le) hρ _,
    tendsto_eLpNorm_dotProduct_div_sub_limitProcess hM h2 hvm hv hsup _,
    integral_limitProcess_dotProduct_div_single hM h2 hvm hv hsup R, ?_⟩
  · rw [integral_dotProduct_div hM _ hvm hρ.ne', natCast_single_dotProduct]
  · have h := hasSum_variance_limitProcess_dotProduct_div hM h2 hvm hv hsup
      (Pi.single R 1 : V → ℕ)
    simp only [natCast_single_vecMul_dotProduct] at h
    exact h

/-- **Growth exactly on survival** (Harris). Under finite second moments, an irreducible mean matrix
`M` and a real `ρ > 1` with a strictly positive right eigenvector `M *ᵥ v = ρ • v`: the fixed points
of the offspring generating function in `[0, 1]^V` are exactly the extinction vector `q`, which may
vanish, and `𝟙`; and from one `R`-individual, `P(W = 0) = q_R` and `{W > 0}` is the survival event
up to null sets. -/
theorem limitProcess_dotProduct_div_single_pos_ae_eq_survival (M : Matrix V V ℝ)
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤)
    (hirr : M.IsIrreducible) (ρ : ℝ) (hsup : 1 < ρ) (v : V → ℝ) (hv : ∀ R, 0 < v R)
    (hvm : M *ᵥ v = ρ • v) :
    (∀ s ∈ Set.Icc (0 : V → ℝ) 1, genFun μ s = s ↔ s = extinctionVector μ ∨ s = 1) ∧
    ∀ R : V,
      let P := offspringArrayLaw μ
      let Z := fun n => generationVector (Pi.single R 1 : V → ℕ) n
      let W := (filtration (V := V)).limitProcess
        (fun n ω => (fun S => (Z n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) P
      P.real {ω | W ω = 0} = extinctionVector μ R ∧
      {ω | 0 < W ω} =ᵐ[P] {ω | ∀ n, Z n ω ≠ 0} := by
  refine ⟨fun s hs ↦ ⟨fun h ↦ ?_, ?_⟩, fun R ↦
    ⟨measureReal_limitProcess_eq_zero_single hM h2 hirr hvm hv hsup R,
      setOf_limitProcess_dotProduct_div_pos_ae_eq hM h2 hirr hvm hv hsup _⟩⟩
  · by_cases hs1 : s = 1
    · exact Or.inr hs1
    refine Or.inl (eq_extinctionVector_of_genFun_eq hM hirr ?_ hs h ?_)
    · have : Nonempty V := by
        by_contra hV
        rw [not_nonempty_iff] at hV
        exact hs1 (Subsingleton.elim _ _)
      rw [Matrix.spectralRadius_eq_of_mulVec_eq hM.nonneg hv fun i ↦ by
        rw [hvm, Pi.smul_apply, smul_eq_mul]]
      exact (ENNReal.one_lt_ofReal).2 hsup
    · by_contra hlt
      push Not at hlt
      exact hs1 (le_antisymm hs.2 hlt)
  · rintro (rfl | rfl)
    · exact genFun_extinctionVector
    · exact genFun_one

end MultitypeGaltonWatson
