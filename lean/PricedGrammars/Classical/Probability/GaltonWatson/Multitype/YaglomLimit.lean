/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Classical.PolynomialSystem.YaglomCore
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import Mathlib.MeasureTheory.Measure.Portmanteau
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomDistribution
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomLimit
import PricedGrammars.Classical.Probability.LaplaceContinuity

/-!
# Yaglom's limit law for a critical multitype Galton–Watson process

For the multitype Galton–Watson process `Z` of `MultitypeGaltonWatson.generationVector`
started from one individual of type `R₀`, with the offspring laws `F.offspringMeasure` of a
probabilistic monotone polynomial system `F` (finitely many offspring vectors per type), critical
and irreducible in the sense of Kolmogorov's estimate — an irreducible mean matrix `M` with
strictly positive vectors `u ᵥ* M = u`, `M *ᵥ v = v`, `u ⬝ᵥ v = 1`, and a monomial of degree at
least two with positive coefficient — this module proves Yaglom's limit law: given `Z n ≠ 0`, the
projection `⟨Z n, v⟩ / n` converges in law to the exponential law of mean
`B = u ⬝ᵥ F.hessianOne v / 2 > 0`, through its Laplace transform `1 / (1 + t B)`; and, for a
primitive mean matrix, `⟨Z n, w⟩ / n` converges in law to the exponential law of mean
`⟨u, w⟩ B` for every direction `w ≥ 0` with `⟨u, w⟩ > 0`.

## Main results

* `MultitypeGaltonWatson.integral_cond_prod_pow_generationVector_single` — for every family of
  offspring laws and `s` in the cube `[0, 1]^V`, from one type-`R₀` individual,
  `𝔼[∏ S, s S ^ Z n S | Z n ≠ 0] = ((genFun μ)^[n] s R₀ - (genFun μ)^[n] 0 R₀) /
  (1 - (genFun μ)^[n] 0 R₀)` (both sides `0` when survival has probability `0`).
* `MultitypeGaltonWatson.isProbabilityMeasure_cond_generationVector_ne_zero_single` — for every
  family of offspring laws, conditioning on `Z n ≠ 0` gives a probability measure when
  `(genFun μ)^[n] 0 R₀ < 1`.
* `MultitypeGaltonWatson.tendsto_integral_cond_exp_neg_mul_dotProduct_div` — **Yaglom's limit
  law, Laplace form**: under the hypotheses of Kolmogorov's estimate above (irreducible `M`,
  periodic allowed) and `t ≥ 0`, `𝔼[exp (-t ⟨Z n, v⟩ / n) | Z n ≠ 0] → 1 / (1 + t B)`;
  `MultitypeGaltonWatson.tendsto_integral_cond_exp_neg_mul_dotProduct_div_expMeasure` writes the
  limit as `∫ x, exp (-t x) ∂(expMeasure B⁻¹)`.
* `MultitypeGaltonWatson.tendsto_cond_dotProduct_div_expMeasure` — **Yaglom's limit law**: under
  the same hypotheses, any sequence `ν n` of probability measures on `ℝ` equal to the laws of
  `⟨Z n, v⟩ / n` given `Z n ≠ 0` converges weakly to `expMeasure B⁻¹` (rate `1 / B`, mean `B`);
  `MultitypeGaltonWatson.tendsto_cond_dotProduct_div_gt` gives the tails
  `ℙ(⟨Z n, v⟩ / n > x | Z n ≠ 0) → exp (-x / B)` for `x ≥ 0`.
* `MultitypeGaltonWatson.tendsto_integral_cond_exp_neg_mul_dotProduct_div_of_isPrimitive` —
  **every direction, Laplace form**: with a primitive mean matrix in place of an irreducible one
  and the other hypotheses above, for `w ≥ 0` and `t ≥ 0`,
  `𝔼[exp (-t ⟨Z n, w⟩ / n) | Z n ≠ 0] → 1 / (1 + t ⟨u, w⟩ B)`.
* `MultitypeGaltonWatson.tendsto_cond_dotProduct_div_expMeasure_of_isPrimitive`,
  `MultitypeGaltonWatson.tendsto_cond_dotProduct_div_gt_of_isPrimitive` — **every direction, in
  law**: with a primitive mean matrix, for `w ≥ 0` with `⟨u, w⟩ > 0`, the law of `⟨Z n, w⟩ / n`
  given `Z n ≠ 0` converges weakly to `expMeasure (⟨u, w⟩ B)⁻¹`, and its tails beyond `x ≥ 0`
  to `exp (-x / (⟨u, w⟩ B))`.
* Supporting statements: `MultitypeGaltonWatson.iterate_genFun_offspringMeasure_zero_lt_one` (under
  the hypotheses of Kolmogorov's estimate, `ℙ(Z n ≠ 0) > 0` for every `n`),
  `MultitypeGaltonWatson.tendsto_integral_cond_prod_pow_generationVector_of_tendsto` (the
  conditional generating function along `s n`, eventually in the cube, with `n (𝟙 - 𝔉^n(s n)) → a v`
  tends to `1 - a B`),
  `MultitypeGaltonWatson.tendsto_integral_cond_exp_neg_mul_dotProduct_div_of_tendsto` (its
  Laplace-transform reading),
  `MultitypeGaltonWatson.tendsto_cond_dotProduct_div_expMeasure_of_tendsto_integral` and
  `MultitypeGaltonWatson.tendsto_cond_dotProduct_div_gt_of_tendsto_integral` (for every family of
  offspring laws and `w ≥ 0`: Laplace transforms tending to `1 / (1 + t β)`, `β > 0`, give weak
  convergence to `expMeasure β⁻¹` and, where `ℙ(Z n ≠ 0) > 0` for every `n`, the tails
  `exp (-x / β)`), and `MultitypeGaltonWatson.tendsto_natCast_smul_one_sub_exp_neg_div`
  (`n (1 - exp (-t w S / n)) → t w S` at every coordinate).

## Modeling decisions

* The process, its sample space of offspring arrays and its law are those of
  `MultitypeGaltonWatson.offspringArrayLaw` and `MultitypeGaltonWatson.generationVector`, started
  from the vector `Pi.single R₀ 1`. The finitely supported offspring laws enter as
  `MonotonePolySystem.offspringMeasure`, and their being probability measures as an instance
  argument, equivalent to `F` being probabilistic
  (`MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff`).
* The orientation is the library's: `M R S` is the mean number of type-`S` children of a type-`R`
  individual, `v` is the right Perron vector (the harmonic projection `⟨Z n, v⟩`) and `u` the left
  one (the type profile). The hypotheses are those of
  `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal`, with the same binders, and
  `B = u ⬝ᵥ F.hessianOne v / 2` is written out in every statement; only `u ⬝ᵥ v = 1` is assumed, and
  `⟨u, w⟩ B` is unchanged under `u ↦ c u`, `v ↦ v / c` for `c > 0`, while `⟨Z n, v⟩` and `B` are
  both divided by `c`.
* Conditioning on survival is Mathlib's `ProbabilityTheory.cond`, `P[|{Z n ≠ 0}]`; the Laplace
  transform of `⟨Z n, w⟩ / n` at `t` is the integral of `exp (-t (⟨Z n, w⟩ / n))` against it.
  At `n = 0` the quotient by `0` is `0` by Lean's convention; only the limit `n → ∞` is claimed.
* Weak convergence is the topology of `MeasureTheory.ProbabilityMeasure ℝ`: the theorems in law
  take the sequence `ν` together with the equation identifying each `ν n` with the pushforward of
  the conditioned law along `ω ↦ ⟨Z n ω, w⟩ / n`. The limit is Mathlib's
  `ProbabilityTheory.expMeasure` at the rate `B⁻¹` (respectively `(⟨u, w⟩ B)⁻¹`), the exponential
  law of mean `B` (respectively `⟨u, w⟩ B`).
* The proof is analytic: with `s n = exp (-t w / n)`, the conditional transform is
  `1 - (𝟙 - 𝔉^n(s n))_{R₀} / (𝟙 - 𝔉^n(0))_{R₀}`; the numerator is the generating-function limit
  `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal_one_sub` (respectively its primitive
  form `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal_one_sub_of_isPrimitive`), the
  denominator Kolmogorov's estimate, and the law follows from the continuity theorem for Laplace
  transforms,
  `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg`.

## Scope

* Finitely many offspring vectors per type (a polynomial system): offspring laws of infinite support
  with finite second moments are not covered; the proof uses Kolmogorov's estimate for polynomial
  systems (`MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal`). The conditional generating
  function and the two statements from Laplace transforms to the law hold for every family of
  offspring laws.
* Critical irreducible mean matrices only: the reducible case, the subcritical Yaglom limit (a
  quasi-stationary law) and the supercritical case are not treated.
* The every-direction statements assume a primitive mean matrix; at an irreducible periodic one
  the underlying generating-function limit fails (the witness of
  `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal_one_sub_of_isPrimitive`'s module), and
  no process-level counterexample is stated here. The projection on `v` needs no primitivity.
* Only one-dimensional projections are stated here: the vector form `Z n / n → W u` in law (`W`
  exponential of mean `B`), which needs a continuity theorem for multivariate Laplace transforms,
  is in `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/YaglomVector.lean`.
* The process starts from one individual; other start vectors are not covered. The tails are
  stated for `x ≥ 0` only; no rate of convergence and no local limit theorem are stated.

## References

* A. Joffe and F. Spitzer, *On multitype branching processes with `ρ ≤ 1`*, J. Math. Anal. Appl.
  19 (1967), §3.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, §V.5.
* A. M. Yaglom, *Certain limit theorems of the theory of branching random processes*, Doklady
  Akad. Nauk SSSR 56 (1947), 795–798.

## Tags

multitype Galton–Watson process, Yaglom's theorem, critical branching, conditioning on survival,
Laplace transform, exponential law, primitive matrix
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Topology ProbabilityTheory
open scoped ENNReal Matrix

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

section Process

variable (μ : V → Measure (V → ℕ)) [∀ R, IsProbabilityMeasure (μ R)]

/-- **The generating function of generation `n` given survival**, from one type-`R₀` individual
and for every family of offspring laws: for `s` in the cube `[0, 1]^V`,
`𝔼[∏ S, s S ^ Z n S | Z n ≠ 0] = ((genFun μ)^[n] s R₀ - (genFun μ)^[n] 0 R₀) /
(1 - (genFun μ)^[n] 0 R₀)` (both sides are `0` when `ℙ(Z n ≠ 0) = 0`). -/
theorem integral_cond_prod_pow_generationVector_single (R₀ : V) {s : V → ℝ}
    (hs : s ∈ Set.Icc (0 : V → ℝ) 1) (n : ℕ) :
    ∫ ω, ∏ S, s S ^ generationVector (Pi.single R₀ 1) n ω S
        ∂(offspringArrayLaw μ)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}] =
      ((genFun μ)^[n] s R₀ - (genFun μ)^[n] 0 R₀) / (1 - (genFun μ)^[n] 0 R₀) := by
  set P := offspringArrayLaw μ
  set Z := generationVector (Pi.single R₀ 1) n
  have hZ0 : MeasurableSet {ω | Z ω = 0} :=
    measurable_generationVector _ n (measurableSet_singleton 0)
  have hB : MeasurableSet {ω | Z ω ≠ 0} := hZ0.compl
  have hint : Integrable (fun ω ↦ ∏ S, s S ^ Z ω S) P := by
    refine Integrable.of_bound ((Measurable.of_discrete (f := fun x : V → ℕ ↦
      ∏ S, s S ^ x S)).comp (measurable_generationVector _ n)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (prod_pow_mem_Icc hs _).1]
    exact (prod_pow_mem_Icc hs _).2
  have hcompl : ∫ ω in {ω | Z ω ≠ 0}ᶜ, ∏ S, s S ^ Z ω S ∂P = (genFun μ)^[n] 0 R₀ := by
    have hc : {ω | Z ω ≠ 0}ᶜ = {ω | Z ω = 0} := by
      ext ω
      simp
    have h1 : ∀ ω ∈ {ω | Z ω ≠ 0}ᶜ, ∏ S, s S ^ Z ω S = 1 := fun ω hω ↦ by
      rw [hc] at hω
      simp [show Z ω = 0 from hω]
    rw [setIntegral_congr_fun hB.compl h1, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, hc, measure_generationVector_eq_zero_single,
      ENNReal.toReal_ofReal ((iterate_genFun_mem_Icc ⟨le_rfl, zero_le_one⟩ n).1 R₀)]
  have hsplit := integral_add_compl hB hint
  rw [integral_prod_pow_generationVector_single μ R₀ hs n, hcompl] at hsplit
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    measureReal_generationVector_ne_zero_single, smul_eq_mul, div_eq_inv_mul]
  congr 1
  linarith

/-- Conditioning on survival to generation `n`, from one type-`R₀` individual, gives a
probability measure when `(genFun μ)^[n] 0 R₀ < 1`, that is when `ℙ(Z n ≠ 0) > 0`. -/
theorem isProbabilityMeasure_cond_generationVector_ne_zero_single (R₀ : V) {n : ℕ}
    (hn : (genFun μ)^[n] 0 R₀ < 1) :
    IsProbabilityMeasure
      ((offspringArrayLaw μ)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}]) := by
  refine cond_isProbabilityMeasure fun h ↦ ?_
  have h' := measureReal_generationVector_ne_zero_single μ R₀ n
  rw [measureReal_def, h, ENNReal.toReal_zero] at h'
  linarith

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- **From Laplace transforms to the exponential law**: for every family of offspring laws, a
direction `w ≥ 0`, `β > 0` and `Z n` the vector of generation `n` from one type-`R₀` individual, if
the Laplace transform of `⟨Z n, w⟩ / n` given `Z n ≠ 0` tends to `1 / (1 + t β)` at every `t > 0`,
then any sequence `ν n` of probability measures on `ℝ` equal to the laws of `⟨Z n, w⟩ / n` given
`Z n ≠ 0` converges weakly to the exponential law `expMeasure β⁻¹` of mean `β`. -/
theorem tendsto_cond_dotProduct_div_expMeasure_of_tendsto_integral (R₀ : V) {w : V → ℝ}
    (hw : ∀ S, 0 ≤ w S) {β : ℝ} (hβ : 0 < β)
    (h : ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw μ)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}])
      atTop (𝓝 (1 / (1 + t * β))))
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) =
      ((offspringArrayLaw μ)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}]).map
        (fun ω ↦ (fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n)) :
    Tendsto ν atTop
      (𝓝 (⟨expMeasure β⁻¹, isProbabilityMeasure_expMeasure (inv_pos.2 hβ)⟩ :
        ProbabilityMeasure ℝ)) := by
  have hmeas : ∀ n : ℕ, Measurable fun ω ↦
      (fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n := fun n ↦
    (Measurable.of_discrete (f := fun x : V → ℕ ↦ (fun S ↦ (x S : ℝ)) ⬝ᵥ w / n)).comp
      (measurable_generationVector _ n)
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg
    (fun n ↦ ?_) (ae_nonneg_expMeasure _) fun t ht ↦ ?_
  · rw [hν n, ae_map_iff (hmeas n).aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun ω ↦ div_nonneg
      (dotProduct_nonneg_of_nonneg (fun S ↦ Nat.cast_nonneg _) hw) (Nat.cast_nonneg n)
  · have hl : ∫ x, Real.exp (-t * x) ∂(expMeasure β⁻¹) = 1 / (1 + t * β) := by
      rw [integral_exp_neg_mul_expMeasure (inv_pos.2 hβ) ht.le]
      field_simp
    change Tendsto _ atTop (𝓝 (∫ x, Real.exp (-t * x) ∂(expMeasure β⁻¹)))
    rw [hl]
    refine (h t ht).congr fun n ↦ ?_
    rw [hν n, integral_map (hmeas n).aemeasurable (by fun_prop)]

/-- **From Laplace transforms to the tails**: for every family of offspring laws, a direction
`w ≥ 0`, `β > 0` and `Z n` the vector of generation `n` from one type-`R₀` individual, if the
Laplace transform of `⟨Z n, w⟩ / n` given `Z n ≠ 0` tends to `1 / (1 + t β)` at every `t > 0` and
`ℙ(Z n ≠ 0) > 0` for every `n`, then `ℙ(⟨Z n, w⟩ / n > x | Z n ≠ 0) → exp (-x / β)` for every
`x ≥ 0`. -/
theorem tendsto_cond_dotProduct_div_gt_of_tendsto_integral (R₀ : V) {w : V → ℝ}
    (hw : ∀ S, 0 ≤ w S) {β : ℝ} (hβ : 0 < β) (hP : ∀ n, (genFun μ)^[n] 0 R₀ < 1)
    (h : ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw μ)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}])
      atTop (𝓝 (1 / (1 + t * β)))) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦
      ((offspringArrayLaw μ)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}]).real
        {ω | x < (fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n}) atTop
      (𝓝 (Real.exp (-x / β))) := by
  have hmeas : ∀ n : ℕ, Measurable fun ω ↦
      (fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n := fun n ↦
    (Measurable.of_discrete (f := fun x : V → ℕ ↦ (fun S ↦ (x S : ℝ)) ⬝ᵥ w / n)).comp
      (measurable_generationVector _ n)
  have hr : 0 < β⁻¹ := inv_pos.2 hβ
  let ν : ℕ → ProbabilityMeasure ℝ := fun n ↦
    have := isProbabilityMeasure_cond_generationVector_ne_zero_single μ R₀ (hP n)
    ⟨((offspringArrayLaw μ)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}]).map
      (fun ω ↦ (fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n),
      Measure.isProbabilityMeasure_map (hmeas n).aemeasurable⟩
  let ν₀ : ProbabilityMeasure ℝ := ⟨expMeasure β⁻¹, isProbabilityMeasure_expMeasure hr⟩
  have hconv : Tendsto ν atTop (𝓝 ν₀) :=
    tendsto_cond_dotProduct_div_expMeasure_of_tendsto_integral μ R₀ hw hβ h ν fun _ ↦ rfl
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hconv
    (E := Set.Ioi x) (by
      rw [frontier_Ioi]
      exact (ProbabilityMeasure.null_iff_toMeasure_null ν₀ {x}).2 (expMeasure_singleton _ _))
  have h' := NNReal.tendsto_coe.2 hlim
  simp only [← ProbabilityMeasure.measureReal_eq_coe_coeFn] at h'
  have h0 : (ν₀ : Measure ℝ).real (Set.Ioi x) = Real.exp (-(β⁻¹ * x)) :=
    measureReal_Ioi_expMeasure hr hx
  rw [h0] at h'
  convert h' using 2 with n
  · change _ = (Measure.map _ _).real (Set.Ioi x)
    rw [map_measureReal_apply (hmeas n) measurableSet_Ioi]
    rfl
  · ring_nf

end Process

omit [Fintype V] [DecidableEq V] in
/-- `n (1 - exp (-t w S / n)) → t w S` at every coordinate `S`, for every real `t` and every
vector `w`. -/
theorem tendsto_natCast_smul_one_sub_exp_neg_div (t : ℝ) (w : V → ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) • fun S ↦ 1 - Real.exp (-(t * w S) / n)) atTop
      (𝓝 (t • w)) := by
  refine tendsto_pi_nhds.2 fun S ↦ ?_
  simpa [Pi.smul_apply, smul_eq_mul] using
    GaltonWatson.tendsto_natCast_mul_one_sub_exp_neg_div (t * w S)

section Kolmogorov

variable {F : MonotonePolySystem V} [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]

omit [DecidableEq V] in
/-- Under the hypotheses of Kolmogorov's estimate, the process from one type-`R₀` individual
survives to every generation with positive probability: `(genFun μ)^[n] 0 R₀ < 1` for every `n`, `μ
= F.offspringMeasure`. Here every `F.offspringMeasure R` is a probability law, `F.meanMatrix` is
irreducible with strictly positive left and right fixed vectors `u` and `v` with `u ⬝ᵥ v = 1`, and
some monomial of degree at least two has a positive coefficient. -/
theorem iterate_genFun_offspringMeasure_zero_lt_one (hM : F.meanMatrix.IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V) (n : ℕ) :
    (genFun F.offspringMeasure)^[n] 0 R₀ < 1 := by
  classical
  have hB : 0 < u ⬝ᵥ F.hessianOne v / 2 := by
    have := F.dotProduct_hessianOne_pos hu hv hnl
    linarith
  have h := tendsto_mul_measureReal_generationVector_ne_zero hM hu hv hum hvm huv hnl R₀
  have hpos : 0 < ((u ⬝ᵥ F.hessianOne v / 2)⁻¹ • v) R₀ := by
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 hB) (hv R₀)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds hpos))
  have hNn := hN (max N n) (le_max_left _ _)
  rw [measureReal_generationVector_ne_zero_single] at hNn
  have hlt : (genFun F.offspringMeasure)^[max N n] 0 R₀ < 1 := by
    by_contra hge
    have : ((max N n : ℕ) : ℝ) * (1 - (genFun F.offspringMeasure)^[max N n] 0 R₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith [not_lt.1 hge])
    linarith
  exact lt_of_le_of_lt (monotone_iterate_genFun_zero (le_max_right N n) R₀) hlt

/-- **The conditional generating function along a sequence**: under the hypotheses of Kolmogorov's
estimate, if `s n` lies in the cube eventually and `n (𝟙 - 𝔉^n(s n)) → a v`, then from one type-`R₀`
individual `𝔼[∏ S, s n S ^ Z n S | Z n ≠ 0] → 1 - a B`, `B = u ⬝ᵥ F.hessianOne v / 2`. Here every
`F.offspringMeasure R` is a probability law, `F.meanMatrix` is irreducible with strictly positive
left and right fixed vectors `u` and `v` with `u ⬝ᵥ v = 1`, and some monomial of degree at least two
has a positive coefficient. -/
theorem tendsto_integral_cond_prod_pow_generationVector_of_tendsto
    (hM : F.meanMatrix.IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V) {s : ℕ → V → ℝ}
    (hs : ∀ᶠ n in atTop, s n ∈ Set.Icc (0 : V → ℝ) 1) {a : ℝ}
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) • (1 - (F.evalReal)^[n] (s n))) atTop (𝓝 (a • v))) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ∏ S, s n S ^ generationVector (Pi.single R₀ 1) n ω S
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}])
      atTop (𝓝 (1 - a * (u ⬝ᵥ F.hessianOne v / 2))) := by
  have hF : F.IsProbabilistic :=
    (MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff F).1 inferInstance
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  have hB : 0 < u ⬝ᵥ F.hessianOne v / 2 := by
    have := F.dotProduct_hessianOne_pos hu hv hnl
    linarith
  have hK := tendsto_pi_nhds.1
    (F.tendsto_mul_one_sub_iterate_evalReal hF hM hu hv hum hvm huv hnl) R₀
  have hA := tendsto_pi_nhds.1 ha R₀
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul] at hK hA
  have hK0 : (u ⬝ᵥ F.hessianOne v / 2)⁻¹ * v R₀ ≠ 0 :=
    mul_ne_zero (inv_ne_zero hB.ne') (hv R₀).ne'
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hA.div hK hK0)
  have hval : a * v R₀ / ((u ⬝ᵥ F.hessianOne v / 2)⁻¹ * v R₀) =
      a * (u ⬝ᵥ F.hessianOne v / 2) := by
    field_simp [(hv R₀).ne', hB.ne']
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [hs, eventually_ge_atTop 1] with n hsn hn
  have hlt := iterate_genFun_offspringMeasure_zero_lt_one hM hu hv hum hvm huv hnl R₀ n
  rw [hg] at hlt
  rw [integral_cond_prod_pow_generationVector_single _ R₀ hsn n, hg]
  have h1 : 1 - (F.evalReal)^[n] 0 R₀ ≠ 0 := by linarith
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ hn']
  field_simp
  ring

/-- The Laplace transform of `⟨Z n, w⟩ / n` given survival, along the analytic limit: under the
hypotheses of Kolmogorov's estimate, for `w ≥ 0` and `t ≥ 0`, if `n (𝟙 - 𝔉^n(exp (-t w / n))) → a
v`, then from one type-`R₀` individual `𝔼[exp (-t ⟨Z n, w⟩ / n) | Z n ≠ 0] → 1 - a B`, `B = u ⬝ᵥ
F.hessianOne v / 2`. Here every `F.offspringMeasure R` is a probability law, `F.meanMatrix` is
irreducible with strictly positive left and right fixed vectors `u` and `v` with `u ⬝ᵥ v = 1`, and
some monomial of degree at least two has a positive coefficient. -/
theorem tendsto_integral_cond_exp_neg_mul_dotProduct_div_of_tendsto
    (hM : F.meanMatrix.IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V) {w : V → ℝ}
    (hw : ∀ S, 0 ≤ w S) {t : ℝ} (ht : 0 ≤ t) {a : ℝ}
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) •
      (1 - (F.evalReal)^[n] (fun S ↦ Real.exp (-(t * w S) / n)))) atTop (𝓝 (a • v))) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}])
      atTop (𝓝 (1 - a * (u ⬝ᵥ F.hessianOne v / 2))) := by
  have hs : ∀ n : ℕ, (fun S ↦ Real.exp (-(t * w S) / n)) ∈ Set.Icc (0 : V → ℝ) 1 := fun n ↦
    ⟨fun S ↦ (Real.exp_pos _).le, fun S ↦ Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg ht (hw S))) (Nat.cast_nonneg n))⟩
  refine (tendsto_integral_cond_prod_pow_generationVector_of_tendsto hM hu hv hum hvm huv hnl R₀
    (Eventually.of_forall hs) ha).congr fun n ↦ ?_
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [← Real.exp_nat_mul, ← Real.exp_sum, dotProduct, Finset.sum_div, Finset.mul_sum]
  refine congrArg Real.exp (Finset.sum_congr rfl fun S _ ↦ ?_)
  ring

/-- **Yaglom's limit law for a critical multitype process, Laplace form**: under the hypotheses of
Kolmogorov's estimate (periodic mean matrix allowed), from one type-`R₀` individual and for every
`t ≥ 0`, `𝔼[exp (-t ⟨Z n, v⟩ / n) | Z n ≠ 0] → 1 / (1 + t B)`, `B = u ⬝ᵥ F.hessianOne v / 2`: the
Laplace transform of the exponential law of mean `B`. Here every `F.offspringMeasure R` is a
probability law, `F.meanMatrix` is irreducible with strictly positive left and right fixed vectors
`u` and `v` with `u ⬝ᵥ v = 1`, and some monomial of degree at least two has a positive coefficient.
-/
theorem tendsto_integral_cond_exp_neg_mul_dotProduct_div (hM : F.meanMatrix.IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ v / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}])
      atTop (𝓝 (1 / (1 + t * (u ⬝ᵥ F.hessianOne v / 2)))) := by
  have hF : F.IsProbabilistic :=
    (MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff F).1 inferInstance
  have hB : 0 < u ⬝ᵥ F.hessianOne v / 2 := half_pos (F.dotProduct_hessianOne_pos hu hv hnl)
  have hY := F.tendsto_mul_one_sub_iterate_evalReal_one_sub hF hM hu hv hum hvm huv hnl ht
    (Eventually.of_forall fun n S ↦ sub_nonneg.2 (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg ht (hv S).le))
        (Nat.cast_nonneg n))))
    (tendsto_natCast_smul_one_sub_exp_neg_div t v)
  have e : ∀ n : ℕ, (1 - fun S ↦ 1 - Real.exp (-(t * v S) / n)) =
      fun S ↦ Real.exp (-(t * v S) / n) := fun n ↦ funext fun S ↦ sub_sub_cancel 1 _
  simp only [e] at hY
  have h := tendsto_integral_cond_exp_neg_mul_dotProduct_div_of_tendsto hM hu hv hum hvm huv hnl
    R₀ (fun S ↦ (hv S).le) ht hY
  convert h using 2
  have : 1 + t * (u ⬝ᵥ F.hessianOne v / 2) ≠ 0 := by positivity
  rw [eq_sub_iff_add_eq, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq this]

/-- **Yaglom's limit law for a critical multitype process, Laplace form, limit named**: under the
hypotheses of Kolmogorov's estimate, for every `t ≥ 0`, the Laplace transform of `⟨Z n, v⟩ / n`
given `Z n ≠ 0` converges to that of the exponential law `expMeasure B⁻¹` of mean `B = u ⬝ᵥ
F.hessianOne v / 2`. Here every `F.offspringMeasure R` is a probability law, `F.meanMatrix` is
irreducible with strictly positive left and right fixed vectors `u` and `v` with `u ⬝ᵥ v = 1`, and
some monomial of degree at least two has a positive coefficient. -/
theorem tendsto_integral_cond_exp_neg_mul_dotProduct_div_expMeasure
    (hM : F.meanMatrix.IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ v / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}])
      atTop (𝓝 (∫ x, Real.exp (-t * x) ∂(expMeasure (u ⬝ᵥ F.hessianOne v / 2)⁻¹))) := by
  have hB : 0 < u ⬝ᵥ F.hessianOne v / 2 := half_pos (F.dotProduct_hessianOne_pos hu hv hnl)
  have hX : u ⬝ᵥ F.hessianOne v ≠ 0 := (F.dotProduct_hessianOne_pos hu hv hnl).ne'
  rw [integral_exp_neg_mul_expMeasure (inv_pos.2 hB) ht,
    show (u ⬝ᵥ F.hessianOne v / 2)⁻¹ / ((u ⬝ᵥ F.hessianOne v / 2)⁻¹ + t) =
      1 / (1 + t * (u ⬝ᵥ F.hessianOne v / 2)) by field_simp]
  exact tendsto_integral_cond_exp_neg_mul_dotProduct_div hM hu hv hum hvm huv hnl R₀ ht

/-- **Yaglom's limit law for a critical multitype process**: under the hypotheses of Kolmogorov's
estimate (periodic mean matrix allowed), from one type-`R₀` individual, the law of `⟨Z n, v⟩ / n`
given `Z n ≠ 0` converges weakly to the exponential law `expMeasure B⁻¹` of mean
`B = u ⬝ᵥ F.hessianOne v / 2`. Here every `F.offspringMeasure R` is a probability law,
`F.meanMatrix` is irreducible with strictly positive left and right fixed vectors `u` and `v` with
`u ⬝ᵥ v = 1`, and some monomial of degree at least two has a positive coefficient. -/
theorem tendsto_cond_dotProduct_div_expMeasure (hM : F.meanMatrix.IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V)
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) =
      ((offspringArrayLaw F.offspringMeasure)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}]).map
        (fun ω ↦ (fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ v / n)) :
    Tendsto ν atTop
      (𝓝 (⟨expMeasure (u ⬝ᵥ F.hessianOne v / 2)⁻¹, isProbabilityMeasure_expMeasure
        (inv_pos.2 (half_pos (F.dotProduct_hessianOne_pos hu hv hnl)))⟩ :
        ProbabilityMeasure ℝ)) :=
  tendsto_cond_dotProduct_div_expMeasure_of_tendsto_integral _ R₀ (fun S ↦ (hv S).le)
    (half_pos (F.dotProduct_hessianOne_pos hu hv hnl))
    (fun _ ht ↦ tendsto_integral_cond_exp_neg_mul_dotProduct_div hM hu hv hum hvm huv hnl R₀
      ht.le) ν hν

/-- **Yaglom's limit law for a critical multitype process, tails**: under the hypotheses of
Kolmogorov's estimate, from one type-`R₀` individual and for every `x ≥ 0`, `ℙ(⟨Z n, v⟩ / n > x | Z
n ≠ 0) → exp (-x / B)`, `B = u ⬝ᵥ F.hessianOne v / 2`. Here every `F.offspringMeasure R` is a
probability law, `F.meanMatrix` is irreducible with strictly positive left and right fixed vectors
`u` and `v` with `u ⬝ᵥ v = 1`, and some monomial of degree at least two has a positive coefficient.
-/
theorem tendsto_cond_dotProduct_div_gt (hM : F.meanMatrix.IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R₀ 1) n ω ≠ 0}]).real
        {ω | x < (fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ v / n}) atTop
      (𝓝 (Real.exp (-x / (u ⬝ᵥ F.hessianOne v / 2)))) :=
  tendsto_cond_dotProduct_div_gt_of_tendsto_integral _ R₀ (fun S ↦ (hv S).le)
    (half_pos (F.dotProduct_hessianOne_pos hu hv hnl))
    (iterate_genFun_offspringMeasure_zero_lt_one hM hu hv hum hvm huv hnl R₀)
    (fun _ ht ↦ tendsto_integral_cond_exp_neg_mul_dotProduct_div hM hu hv hum hvm huv hnl R₀
      ht.le) hx

/-- **Yaglom's limit law in every direction, Laplace form**: under the hypotheses of Kolmogorov's
estimate with a primitive mean matrix, from one type-`R₀` individual, for every direction `w ≥ 0`
and every `t ≥ 0`, `𝔼[exp (-t ⟨Z n, w⟩ / n) | Z n ≠ 0] → 1 / (1 + t ⟨u, w⟩ B)`,
`B = u ⬝ᵥ F.hessianOne v / 2`. Here every `F.offspringMeasure R` is a probability law,
`F.meanMatrix` has strictly positive left and right fixed vectors `u` and `v` with `u ⬝ᵥ v = 1`, and
some monomial of degree at least two has a positive coefficient. -/
theorem tendsto_integral_cond_exp_neg_mul_dotProduct_div_of_isPrimitive
    (hprim : F.meanMatrix.IsPrimitive) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V) {w : V → ℝ}
    (hw : ∀ S, 0 ≤ w S) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}])
      atTop (𝓝 (1 / (1 + t * (u ⬝ᵥ w) * (u ⬝ᵥ F.hessianOne v / 2)))) := by
  have hF : F.IsProbabilistic :=
    (MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff F).1 inferInstance
  have hB : 0 < u ⬝ᵥ F.hessianOne v / 2 := half_pos (F.dotProduct_hessianOne_pos hu hv hnl)
  have huw : 0 ≤ u ⬝ᵥ w := dotProduct_nonneg_of_nonneg (fun S ↦ (hu S).le) hw
  have hY := F.tendsto_mul_one_sub_iterate_evalReal_one_sub_of_isPrimitive hF hprim hu hv hum
    hvm huv hnl (Eventually.of_forall fun n S ↦ sub_nonneg.2 (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg ht (hw S)))
        (Nat.cast_nonneg n))))
    (tendsto_natCast_smul_one_sub_exp_neg_div t w)
  have e : ∀ n : ℕ, (1 - fun S ↦ 1 - Real.exp (-(t * w S) / n)) =
      fun S ↦ Real.exp (-(t * w S) / n) := fun n ↦ funext fun S ↦ sub_sub_cancel 1 _
  simp only [e] at hY
  have h := tendsto_integral_cond_exp_neg_mul_dotProduct_div_of_tendsto hprim.isIrreducible hu hv
    hum hvm huv hnl R₀ hw ht hY
  convert h using 2
  rw [dotProduct_smul, smul_eq_mul]
  have : 1 + t * (u ⬝ᵥ w) * (u ⬝ᵥ F.hessianOne v / 2) ≠ 0 := by positivity
  rw [eq_sub_iff_add_eq, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq this]

/-- **Yaglom's limit law in every direction**: under the hypotheses of Kolmogorov's estimate with a
primitive mean matrix, from one type-`R₀` individual, for a direction `w ≥ 0` with `⟨u, w⟩ > 0`, the
law of `⟨Z n, w⟩ / n` given `Z n ≠ 0` converges weakly to the exponential law of mean `⟨u, w⟩ B`,
`B = u ⬝ᵥ F.hessianOne v / 2`. Here every `F.offspringMeasure R` is a probability law,
`F.meanMatrix` has strictly positive left and right fixed vectors `u` and `v` with `u ⬝ᵥ v = 1`, and
some monomial of degree at least two has a positive coefficient. -/
theorem tendsto_cond_dotProduct_div_expMeasure_of_isPrimitive
    (hprim : F.meanMatrix.IsPrimitive) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V) {w : V → ℝ}
    (hw : ∀ S, 0 ≤ w S) (huw : 0 < u ⬝ᵥ w) (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) =
      ((offspringArrayLaw F.offspringMeasure)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}]).map
        (fun ω ↦ (fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n)) :
    Tendsto ν atTop
      (𝓝 (⟨expMeasure ((u ⬝ᵥ w) * (u ⬝ᵥ F.hessianOne v / 2))⁻¹, isProbabilityMeasure_expMeasure
        (inv_pos.2 (mul_pos huw (half_pos (F.dotProduct_hessianOne_pos hu hv hnl))))⟩ :
        ProbabilityMeasure ℝ)) :=
  tendsto_cond_dotProduct_div_expMeasure_of_tendsto_integral _ R₀ hw
    (mul_pos huw (half_pos (F.dotProduct_hessianOne_pos hu hv hnl)))
    (fun _ ht ↦ by
      simpa only [mul_assoc] using tendsto_integral_cond_exp_neg_mul_dotProduct_div_of_isPrimitive
        hprim hu hv hum hvm huv hnl R₀ hw ht.le) ν hν

/-- **Yaglom's limit law in every direction, tails**: under the hypotheses of Kolmogorov's estimate
with a primitive mean matrix, from one type-`R₀` individual, for a direction `w ≥ 0` with
`⟨u, w⟩ > 0` and every `x ≥ 0`, `ℙ(⟨Z n, w⟩ / n > x | Z n ≠ 0) → exp (-x / (⟨u, w⟩ B))`,
`B = u ⬝ᵥ F.hessianOne v / 2`. Here every `F.offspringMeasure R` is a probability law,
`F.meanMatrix` has strictly positive left and right fixed vectors `u` and `v` with `u ⬝ᵥ v = 1`, and
some monomial of degree at least two has a positive coefficient. -/
theorem tendsto_cond_dotProduct_div_gt_of_isPrimitive
    (hprim : F.meanMatrix.IsPrimitive) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V) {w : V → ℝ}
    (hw : ∀ S, 0 ≤ w S) (huw : 0 < u ⬝ᵥ w) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R₀ 1) n ω ≠ 0}]).real
        {ω | x < (fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n}) atTop
      (𝓝 (Real.exp (-x / ((u ⬝ᵥ w) * (u ⬝ᵥ F.hessianOne v / 2))))) :=
  tendsto_cond_dotProduct_div_gt_of_tendsto_integral _ R₀ hw
    (mul_pos huw (half_pos (F.dotProduct_hessianOne_pos hu hv hnl)))
    (iterate_genFun_offspringMeasure_zero_lt_one hprim.isIrreducible hu hv hum hvm huv hnl R₀)
    (fun _ ht ↦ by
      simpa only [mul_assoc] using tendsto_integral_cond_exp_neg_mul_dotProduct_div_of_isPrimitive
        hprim hu hv hum hvm huv hnl R₀ hw ht.le) hx

end Kolmogorov

end MultitypeGaltonWatson
