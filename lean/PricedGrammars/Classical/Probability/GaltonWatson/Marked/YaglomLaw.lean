/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovExpansion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Measure.Portmanteau
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KestenGenerations
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KestenStigumDirection
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovUniform
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.YaglomCore
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ZeroOne
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomDistribution
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomLimit
import PricedGrammars.Classical.Probability.LaplaceContinuity
import PricedGrammars.Classical.Probability.LaplaceContinuityPi

/-!
# Yaglom's theorem at countably many types

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` with countably many types,
offspring vectors of degree at most `bd`, a bounded Perron vector `v` of its mean kernel at
eigenvalue `1`, a Doeblin condition and a finishing floor — the hypotheses of Kolmogorov's
estimate `MarkedGaltonWatson.tendstoUniformly_mul_one_sub_iterate_weightedGenFun` — and `u` the
left fixed vector with `⟨u, v⟩ = 1`, this module proves Yaglom's theorem from one individual of
type `R`, given that generation `n` is nonempty (`Z_n ≠ 0`, `Z_n` the generation vector): for
bounded test functions `f ≥ 0` on the types, `⟨Z_n, f⟩ / n` converges in law to `W ⟨u, f⟩`,
jointly for finitely many `f`, with `W` exponential of mean `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`.

## Main results

All but `MarkedGaltonWatson.integral_cond_prod_pow_generationVector` are under the hypotheses of
Kolmogorov's estimate (bounded offspring counts, a bounded Perron vector at eigenvalue `1`, a
Doeblin condition, a finishing floor, `uM = u`, `⟨u, v⟩ = 1`).

* `MarkedGaltonWatson.tendsto_integral_cond_exp_neg_sum_generationVector_div_critical` —
  **the Laplace functional**: for bounded `f ≥ 0`,
  `𝔼[exp (−⟨Z_n, f⟩ / n) | Z_n ≠ 0] → 1 / (1 + B ⟨u, f⟩)`; no positivity of `⟨u, f⟩` is asked.
* `MarkedGaltonWatson.tendsto_integral_cond_generationVector_critical` — **the joint law**: for
  finitely many bounded `f i ≥ 0` and every bounded continuous `Φ`,
  `𝔼[Φ((⟨Z_n, f i⟩ / n)_i) | Z_n ≠ 0] → ∫ Φ(w (⟨u, f i⟩)_i) d(expMeasure B⁻¹)(w)`. With the
  `f i` the indicators of finitely many types, this is the convergence of the finite-dimensional
  laws of `Z_n / n` to those of `W u`.
* `MarkedGaltonWatson.tendsto_cond_sum_generationVector_div_expMeasure_critical` and
  `MarkedGaltonWatson.tendsto_cond_sum_generationVector_div_gt_critical` — for one bounded
  `f ≥ 0` with `⟨u, f⟩ > 0`: weak convergence of the law of `⟨Z_n, f⟩ / n` given `Z_n ≠ 0` to the
  exponential law of mean `B ⟨u, f⟩`, and the tails `ℙ(⟨Z_n, f⟩ / n > x | Z_n ≠ 0) →
  exp (−x / (B ⟨u, f⟩))` for `x ≥ 0`.
* `MarkedGaltonWatson.integral_cond_prod_pow_generationVector` — for every family of laws,
  `𝔼[Π_S s_S ^ Z_n(S) | Z_n ≠ 0] = (T^n(s) − T^n(0)) / (1 − T^n(0))` at `R`, `s ∈ [0, 1]^V`.
* `MarkedGaltonWatson.measureReal_generation_ne_empty_pos_critical` — `ℙ_R(Z_n ≠ 0) > 0` for
  every `n`, so that the conditioned laws are probability laws.

## Modeling decisions

* `Z_n` is `MarkedGaltonWatson.generationVector c n R`, and `⟨Z_n, f⟩` is the count-weighted sum
  `Z_n.sum fun S k => k * f S`; the conditioning is Mathlib's `ProbabilityTheory.cond` on the
  event that generation `n` of the tree from `R` is nonempty. The process at eigenvalue `1` dies
  out (`MarkedGaltonWatson.tendsto_iterate_weightedGenFun_of_radius_eq_one`), so conditioning on
  survival forever would condition on a null event; the conditioning is on survival to
  generation `n`.
* The Laplace limit is read from the generating-function limit
  `MarkedGaltonWatson.tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_tendsto` at the
  starts `exp (−f / n)`, divided by Kolmogorov's estimate; the laws follow by the continuity
  theorems for Laplace transforms on `[0, ∞)` and on the orthant
  (`MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg`,
  `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg`).
* The limit of the joint law is the image of `expMeasure B⁻¹` (mean `B`) under
  `w ↦ w • (⟨u, f i⟩)_i`; a test function with `⟨u, f⟩ = 0` has the point mass at `0` as its
  limit, which this form covers without a separate case.
* No irreducibility is assumed.

## Scope

* Only eigenvalue `1` (the critical case) is treated, from one individual.
* Test functions are bounded and nonnegative. The vector law is stated for finitely many test
  functions jointly (the finite-dimensional laws of `Z_n / n`); weak convergence of `Z_n / n` as
  a random element of `V → ℝ` with the product topology, and any convergence in a norm on the
  type space (such as `ℓ¹` weighted by `v`), are not stated here.
* Bounded offspring counts are assumed; no rate of convergence and no local limit theorem are
  stated.

## References

* A. M. Yaglom, *Certain limit theorems of the theory of branching random processes*, Doklady
  Akad. Nauk SSSR 56 (1947).
* A. Joffe and F. Spitzer, *On multitype branching processes with `ρ ≤ 1`*, J. Math. Anal. Appl.
  19 (1967), Thm. 3.1.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, §V.5.

## Tags

multitype branching process, countably many types, critical branching, Yaglom's theorem,
exponential limit law, Laplace transform
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  {μ : ∀ R, Measure (P R)} [∀ R, IsProbabilityMeasure (μ R)]

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- Every function of the generation vector is measurable (countably many types). -/
theorem measurable_comp_generationVector [Countable V] (hc : MeasurableChildren c) (n : ℕ)
    (R : V) {δ : Type*} [MeasurableSpace δ] (F : (V →₀ ℕ) → δ) :
    Measurable fun ω : Sample P => F (generationVector c n R ω) :=
  measurable_apply_of_measurableSet_eq (Z := id) measurable_id
    (fun j => filtration.le n _ (measurableSet_generationVector_eq hc n R j)) (F := fun j _ => F j)
    (fun _ => measurable_const)

/-- The exponential of a count-weighted sum is the product of the exponentials:
`exp (−⟨j, f⟩ / t) = Π_S exp (−f_S / t) ^ j_S`. -/
theorem exp_neg_sum_div_eq_prod (j : V →₀ ℕ) (f : V → ℝ) (t : ℝ) :
    Real.exp (-(j.sum fun S k => (k : ℝ) * f S) / t) =
      j.prod fun S k => Real.exp (-f S / t) ^ k := by
  rw [Finsupp.sum, Finsupp.prod, show -(∑ S ∈ j.support, (j S : ℝ) * f S) / t =
      ∑ S ∈ j.support, (j S : ℝ) * (-f S / t) by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring, Real.exp_sum]
  exact Finset.prod_congr rfl fun S _ => Real.exp_nat_mul _ _

/-- **The conditional generating function of generation `n`** (every family of laws): for
`s ∈ [0, 1]^V`, `𝔼[Π_S s_S ^ Z_n(S) | Z_n ≠ 0] = (T^n(s) − T^n(0)) / (1 − T^n(0))` at the root
type `R`, `Z_n` the generation vector and `T` the tree system. -/
theorem integral_cond_prod_pow_generationVector [Countable V] (hc : MeasurableChildren c)
    {s : V → ℝ} (hs0 : ∀ S, 0 ≤ s S) (hs1 : ∀ S, s S ≤ 1) (n : ℕ) (R : V) :
    ∫ ω, (generationVector c n R ω).prod (fun S k => s S ^ k)
        ∂(markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}] =
      (((weightedGenFun c μ 1)^[n] (fun S => ENNReal.ofReal (s S)) R).toReal -
        ((weightedGenFun c μ 1)^[n] 0 R).toReal) /
        (1 - ((weightedGenFun c μ 1)^[n] 0 R).toReal) := by
  set f : Sample P → ℝ := fun ω => (generationVector c n R ω).prod (fun S k => s S ^ k) with hf
  have hf01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1 := fun ω => finsuppProd_pow_mem_Icc hs0 hs1 _
  have hfm : Measurable f :=
    measurable_comp_generationVector hc n R fun j => j.prod fun S k => s S ^ k
  have hint : Integrable f (markArrayLaw μ) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf01 ω).1]; exact (hf01 ω).2)
  have hE : MeasurableSet {ω : Sample P | generation c n R ω = ∅} :=
    filtration.le n _ (measurableSet_generation_eq hc n R ∅)
  have hB : MeasurableSet {ω : Sample P | generation c n R ω ≠ ∅} := hE.compl
  have hall : ∫ ω, f ω ∂markArrayLaw μ =
      ((weightedGenFun c μ 1)^[n] (fun S => ENNReal.ofReal (s S)) R).toReal := by
    have h := lintegral_prod_weight_mul_prod_generation μ hc (w := 1)
      (fun _ => measurable_const) (fun S => ENNReal.ofReal (s S)) n R
    simp only [Pi.one_apply, Finset.prod_const_one, one_mul] at h
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (hf01 ω).1)
      hfm.aestronglyMeasurable, ← h]
    congr 1
    refine lintegral_congr fun ω => ?_
    rw [prod_generation_typeAt_eq_prod_generationVector (fun S => ENNReal.ofReal (s S)), hf]
    simp only
    rw [Finsupp.prod, Finsupp.prod, ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (hs0 S) _]
    exact Finset.prod_congr rfl fun S _ => ENNReal.ofReal_pow (hs0 S) _
  have hcompl : ∫ ω in {ω | generation c n R ω ≠ ∅}ᶜ, f ω ∂markArrayLaw μ =
      ((weightedGenFun c μ 1)^[n] 0 R).toReal := by
    have hc' : {ω : Sample P | generation c n R ω ≠ ∅}ᶜ = {ω | generation c n R ω = ∅} := by
      ext ω; simp
    have h1 : ∀ ω ∈ {ω : Sample P | generation c n R ω ≠ ∅}ᶜ, f ω = 1 := fun ω hω => by
      rw [hc'] at hω
      rw [hf]
      simp only
      rw [← prod_generation_typeAt_eq_prod_generationVector (fun S => s S),
        show generation c n R ω = ∅ from hω, Finset.prod_empty]
    rw [setIntegral_congr_fun hB.compl h1, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, hc', measure_generation_eq_empty μ hc]
  have hsplit := integral_add_compl hB hint
  rw [hall, hcompl] at hsplit
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    measureReal_generation_ne_empty (μ := μ) hc, smul_eq_mul, div_eq_inv_mul]
  congr 1
  linarith

section Critical

variable [Countable V] (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
  (Pv : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
  (hρ : Pv.radius = 1) {n₀ : ℕ} {c₀ : ℝ≥0∞} {𝔡 : PMF V}
  (hD : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).IsDoeblin n₀ c₀ 𝔡)
  (hfloor : ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧ ∀ R, q ≤ (weightedGenFun c μ 1)^[m] 0 R)
  {u : V → ℝ≥0∞}
  (hu : NonnegKernel.transpose (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)) • u = u)
  (huv : ∑' R, u R * Pv.vec R = 1)

include hc hbd hρ hD hfloor hu huv in
/-- **Survival to every generation has positive probability** under the hypotheses of Kolmogorov's
estimate for a marked branching process (countably many types, offspring vectors of degree at most
`bd`, a bounded Perron vector `v` of the mean kernel `M` at eigenvalue `1`, a Doeblin condition for
`M`, a finishing floor, and `u` with `uM = u` and `⟨u, v⟩ = 1`): `ℙ_R(generation n nonempty) > 0`
for every `n` and `R`. -/
theorem measureReal_generation_ne_empty_pos_critical (n : ℕ) (R : V) :
    0 < (markArrayLaw μ).real {ω | generation c n R ω ≠ ∅} := by
  have : Nonempty V := ⟨R⟩
  rw [measureReal_generation_ne_empty (μ := μ) hc]
  have hX := (tendstoUniformly_mul_one_sub_iterate_weightedGenFun hc hbd Pv hρ hD hfloor hu
    huv).tendsto_at R
  have hB := pos_tsum_mul_hessianOne hc hbd Pv hρ hD hfloor hu huv
  have hv : 0 < (Pv.vec R).toReal := ENNReal.toReal_pos (Pv.vec_pos R).ne' (Pv.vec_ne_top R)
  obtain ⟨m, hm, hnm⟩ := ((hX.eventually (lt_mem_nhds (div_pos hv hB))).and
    (eventually_ge_atTop n)).exists
  have hm' : 0 < 1 - ((weightedGenFun c μ 1)^[m] 0 R).toReal :=
    pos_of_mul_pos_right hm (Nat.cast_nonneg m)
  have hmono := ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (iterate_weightedGenFun_le_one m R))
    (monotone_iterate_weightedGenFun (c := c) (μ := μ) hnm R)
  linarith

include hc hbd hρ hD hfloor hu huv in
/-- **Yaglom's theorem, Laplace functional, at countably many types.** Under the hypotheses of
Kolmogorov's estimate for a marked branching process (countably many types, offspring vectors of
degree at most `bd`, a bounded Perron vector `v` of the mean kernel `M` at eigenvalue `1`, a Doeblin
condition for `M`, a finishing floor, and `u` with `uM = u` and `⟨u, v⟩ = 1`), for every bounded
test function `f ≥ 0` on the types and every root type `R`,
`𝔼[exp (−⟨Z_n, f⟩ / n) | Z_n ≠ 0] → 1 / (1 + B ⟨u, f⟩)`, with `Z_n` the generation vector,
`⟨Z_n, f⟩ = Σ_S Z_n(S) f(S)` and `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`, `𝔉` the tree system. -/
theorem tendsto_integral_cond_exp_neg_sum_generationVector_div_critical (R : V) {f : V → ℝ}
    (hf0 : ∀ S, 0 ≤ f S) {F : ℝ} (hfF : ∀ S, f S ≤ F) :
    Tendsto (fun n : ℕ => ∫ ω, Real.exp (-((generationVector c n R ω).sum
        fun S k => (k : ℝ) * f S) / n) ∂(markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]) atTop
      (𝓝 (1 / (1 + (∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2) *
        ∑' S, (u S).toReal * f S))) := by
  have : Nonempty V := ⟨R⟩
  set B := ∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2 with hBdef
  have hB : 0 < B := pos_tsum_mul_hessianOne hc hbd Pv hρ hD hfloor hu huv
  set cz := ∑' S, (u S).toReal * f S with hczdef
  have hcz : 0 ≤ cz := tsum_nonneg fun S => mul_nonneg ENNReal.toReal_nonneg (hf0 S)
  -- the starts `exp (−f / n)`
  set s : ℕ → V → ℝ := fun n S => Real.exp (-f S / n) with hs
  have hs0 : ∀ n S, 0 ≤ s n S := fun n S => (Real.exp_pos _).le
  have hs1 : ∀ n S, s n S ≤ 1 := fun n S =>
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hf0 S))
      (Nat.cast_nonneg n))
  have hsC : ∀ (n : ℕ) S, (n : ℝ) * (1 - s n S) ≤ F := fun n S => by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simpa using (hf0 S).trans (hfF S)
    · have hn : (0 : ℝ) < n := by exact_mod_cast h
      have h1 := Real.add_one_le_exp (-f S / n)
      have h2 : (n : ℝ) * (1 - s n S) ≤ f S := by
        have : (n : ℝ) * (-f S / n) = -f S := by field_simp
        simp only [hs]; nlinarith
      exact h2.trans (hfF S)
  have hz : ∀ S, Tendsto (fun n : ℕ => (n : ℝ) * (1 - s n S)) atTop (𝓝 (f S)) := fun S =>
    GaltonWatson.tendsto_natCast_mul_one_sub_exp_neg_div (f S)
  have hY := (tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_tendsto hc hbd Pv hρ hD
    hfloor hu huv hs0 hs1 hsC hz).tendsto_at R
  have hX := (tendstoUniformly_mul_one_sub_iterate_weightedGenFun hc hbd Pv hρ hD hfloor hu
    huv).tendsto_at R
  have hv : 0 < (Pv.vec R).toReal := ENNReal.toReal_pos (Pv.vec_pos R).ne' (Pv.vec_ne_top R)
  have hXv : (Pv.vec R).toReal / B ≠ 0 := (div_pos hv hB).ne'
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hY.div hX hXv)
  have e : 1 - cz / (1 + cz * B) * (Pv.vec R).toReal / ((Pv.vec R).toReal / B) =
      1 / (1 + B * cz) := by
    have : 1 + cz * B ≠ 0 := by positivity
    have : 1 + B * cz ≠ 0 := by positivity
    field_simp; ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [hX.eventually (lt_mem_nhds (div_pos hv hB)), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn1)
  have hden : 1 - ((weightedGenFun c μ 1)^[n] 0 R).toReal ≠ 0 := by
    intro h; rw [h, mul_zero] at hn; exact lt_irrefl _ hn
  have hint : ∀ ω : Sample P, Real.exp (-((generationVector c n R ω).sum
      fun S k => (k : ℝ) * f S) / n) = (generationVector c n R ω).prod fun S k => s n S ^ k :=
    fun ω => exp_neg_sum_div_eq_prod _ f n
  simp only [hint]
  rw [integral_cond_prod_pow_generationVector hc (hs0 n) (hs1 n) n R, Pi.div_apply]
  field_simp
  ring

include hc hbd hρ hD hfloor hu huv in
/-- **Yaglom's theorem, the joint law of finitely many test functions, at countably many types.**
Under the hypotheses of Kolmogorov's estimate for a marked branching process (countably many types,
offspring vectors of degree at most `bd`, a bounded Perron vector `v` of the mean kernel `M` at
eigenvalue `1`, a Doeblin condition for `M`, a finishing floor, and `u` with `uM = u` and
`⟨u, v⟩ = 1`), with `Z_n` the generation vector, for finitely many bounded test functions `f i ≥ 0`
on the types and every root type `R`, the law of the vector `(⟨Z_n, f i⟩ / n)_i` given `Z_n ≠ 0`
converges weakly to the law of `(W ⟨u, f i⟩)_i`, with `W` exponential of mean
`B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`, `𝔉` the tree system: for every bounded continuous `Φ`,
`𝔼[Φ((⟨Z_n, f i⟩ / n)_i) | Z_n ≠ 0] → ∫ Φ(w (⟨u, f i⟩)_i) d(expMeasure B⁻¹)(w)`. -/
theorem tendsto_integral_cond_generationVector_critical (R : V) {ι : Type*} [Finite ι]
    {f : ι → V → ℝ} (hf0 : ∀ i S, 0 ≤ f i S) {F : ℝ} (hfF : ∀ i S, f i S ≤ F)
    (Φ : BoundedContinuousFunction (ι → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, Φ (fun i => ((generationVector c n R ω).sum
        fun S k => (k : ℝ) * f i S) / n) ∂(markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}])
      atTop (𝓝 (∫ w, Φ (w • fun i => ∑' S, (u S).toReal * f i S)
        ∂(expMeasure (∑' S, (u S).toReal *
          hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2)⁻¹))) := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Nonempty V := ⟨R⟩
  set B := ∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2 with hBdef
  have hB : 0 < B := pos_tsum_mul_hessianOne hc hbd Pv hρ hD hfloor hu huv
  set a : ι → ℝ := fun i => ∑' S, (u S).toReal * f i S with ha
  have ha0 : 0 ≤ a := fun i => tsum_nonneg fun S => mul_nonneg ENNReal.toReal_nonneg (hf0 i S)
  obtain ⟨vlow, hvlow0, hvlow⟩ := Pv.lower
  have husum : ∑' S, u S ≠ ⊤ :=
    tsum_ne_top_of_tsum_mul_eq_one (ENNReal.coe_pos.2 hvlow0) hvlow huv
  have hursum : Summable fun S => (u S).toReal := ENNReal.summable_toReal husum
  -- the conditioned laws
  set X : ℕ → Sample P → ι → ℝ := fun n ω i =>
    ((generationVector c n R ω).sum fun S k => (k : ℝ) * f i S) / n with hXdef
  have hXm : ∀ n, Measurable (X n) := fun n =>
    measurable_comp_generationVector hc n R fun j i => (j.sum fun S k => (k : ℝ) * f i S) / n
  have hP : ∀ n, IsProbabilityMeasure ((markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]) :=
    fun n => cond_isProbabilityMeasure fun h => by
      have := measureReal_generation_ne_empty_pos_critical hc hbd Pv hρ hD hfloor hu huv n R
      rw [measureReal_def, h, ENNReal.toReal_zero] at this
      exact lt_irrefl _ this
  set ν : ℕ → ProbabilityMeasure (ι → ℝ) := fun n =>
    ⟨((markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]).map (X n),
      Measure.isProbabilityMeasure_map (hXm n).aemeasurable⟩ with hν
  have hexp : IsProbabilityMeasure (expMeasure B⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.2 hB)
  have hsm : Measurable fun x : ℝ => x • a := by fun_prop
  set ν₀ : ProbabilityMeasure (ι → ℝ) :=
    ⟨(expMeasure B⁻¹).map (fun x : ℝ => x • a), Measure.isProbabilityMeasure_map hsm.aemeasurable⟩
    with hν₀
  have hset : MeasurableSet {x : ι → ℝ | 0 ≤ x} :=
    (isClosed_le continuous_const continuous_id).measurableSet
  have hlaw : Tendsto ν atTop (𝓝 ν₀) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg
      (fun n => ?_) ?_ fun w hw => ?_
    · change ∀ᵐ x ∂(((markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]).map (X n)), 0 ≤ x
      rw [ae_map_iff (hXm n).aemeasurable hset]
      exact ae_of_all _ fun ω i =>
        div_nonneg (Finsupp.sum_mul_nonneg _ fun S => hf0 i S) (Nat.cast_nonneg n)
    · change ∀ᵐ x ∂((expMeasure B⁻¹).map fun x : ℝ => x • a), 0 ≤ x
      rw [ae_map_iff hsm.aemeasurable hset]
      filter_upwards [ae_nonneg_expMeasure B⁻¹] with x hx
      exact smul_nonneg hx ha0
    · set g : V → ℝ := fun S => ∑ i, w i * f i S with hg
      have hg0 : ∀ S, 0 ≤ g S := fun S =>
        Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hf0 i S)
      have hgF : ∀ S, g S ≤ ∑ i, w i * F := fun S =>
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfF i S) (hw i)
      have hwa : a ⬝ᵥ w = ∑' S, (u S).toReal * g S := by
        have hsum : ∀ i ∈ (Finset.univ : Finset ι),
            Summable fun S => (u S).toReal * (w i * f i S) := fun i _ =>
          Summable.of_nonneg_of_le (fun S => mul_nonneg ENNReal.toReal_nonneg
            (mul_nonneg (hw i) (hf0 i S))) (fun S => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hfF i S) (hw i)) ENNReal.toReal_nonneg)
            (hursum.mul_right _)
        simp only [dotProduct, hg, Finset.mul_sum]
        rw [Summable.tsum_finsetSum hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ha, ← tsum_mul_right]
        exact tsum_congr fun S => by ring
      have hl : ∫ x, Real.exp (-(w ⬝ᵥ x)) ∂((expMeasure B⁻¹).map fun x : ℝ => x • a) =
          1 / (1 + B * ∑' S, (u S).toReal * g S) := by
        rw [integral_map hsm.aemeasurable (by fun_prop)]
        have e : ∀ x : ℝ, -(w ⬝ᵥ x • a) = -(a ⬝ᵥ w) * x := fun x => by
          rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
          ring
        simp only [e]
        rw [integral_exp_neg_mul_expMeasure (inv_pos.2 hB) (dotProduct_nonneg_of_nonneg ha0 hw),
          hwa]
        have : 0 ≤ ∑' S, (u S).toReal * g S := tsum_nonneg fun S =>
          mul_nonneg ENNReal.toReal_nonneg (hg0 S)
        field_simp
      change Tendsto _ atTop
        (𝓝 (∫ x, Real.exp (-(w ⬝ᵥ x)) ∂((expMeasure B⁻¹).map fun x : ℝ => x • a)))
      rw [hl]
      refine (tendsto_integral_cond_exp_neg_sum_generationVector_div_critical hc hbd Pv hρ hD
        hfloor hu huv R hg0 hgF).congr fun n => ?_
      change _ = ∫ x, Real.exp (-(w ⬝ᵥ x))
        ∂(((markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]).map (X n))
      rw [integral_map (hXm n).aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [hXdef, hg, dotProduct, Finsupp.sum, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm, neg_div, Finset.sum_div]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => by ring
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlaw
  have h := hlaw Φ
  simp only [hν, hν₀, ProbabilityMeasure.coe_mk] at h
  rw [integral_map hsm.aemeasurable Φ.continuous.aestronglyMeasurable] at h
  refine h.congr fun n => ?_
  rw [integral_map (hXm n).aemeasurable Φ.continuous.aestronglyMeasurable]

include hc hbd hρ hD hfloor hu huv in
/-- **Yaglom's exponential law for one test function, at countably many types.** Under the
hypotheses of Kolmogorov's estimate for a marked branching process (countably many types, offspring
vectors of degree at most `bd`, a bounded Perron vector `v` of the mean kernel `M` at eigenvalue
`1`, a Doeblin condition for `M`, a finishing floor, and `u` with `uM = u` and `⟨u, v⟩ = 1`), with
`Z_n` the generation vector from a root of type `R`, for a bounded test function `f ≥ 0` with
`⟨u, f⟩ > 0`, the laws `ν n` of `⟨Z_n, f⟩ / n` given `Z_n ≠ 0` converge weakly to the exponential
law `ν₀` of mean `B ⟨u, f⟩`, `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`, `𝔉` the tree system (`ν₀` is Mathlib's
`ProbabilityTheory.expMeasure` at rate `(B ⟨u, f⟩)⁻¹`). -/
theorem tendsto_cond_sum_generationVector_div_expMeasure_critical (R : V) {f : V → ℝ}
    (hf0 : ∀ S, 0 ≤ f S) {F : ℝ} (hfF : ∀ S, f S ≤ F) (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n : ℕ, (ν n : Measure ℝ) = ((markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]).map
      fun ω => ((generationVector c n R ω).sum fun S k => (k : ℝ) * f S) / n)
    (ν₀ : ProbabilityMeasure ℝ)
    (hν₀ : (ν₀ : Measure ℝ) = expMeasure ((∑' S, (u S).toReal *
      hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2) * ∑' S, (u S).toReal * f S)⁻¹)
    (hpos : 0 < ∑' S, (u S).toReal * f S) :
    Tendsto ν atTop (𝓝 ν₀) := by
  have : Nonempty V := ⟨R⟩
  set B := ∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2 with hBdef
  have hB : 0 < B := pos_tsum_mul_hessianOne hc hbd Pv hρ hD hfloor hu huv
  set a := ∑' S, (u S).toReal * f S with ha
  have hr : 0 < (B * a)⁻¹ := inv_pos.2 (mul_pos hB hpos)
  have hXm : ∀ n : ℕ, Measurable fun ω : Sample P =>
      ((generationVector c n R ω).sum fun S k => (k : ℝ) * f S) / n := fun n =>
    measurable_comp_generationVector hc n R fun j => (j.sum fun S k => (k : ℝ) * f S) / n
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg
    (fun n => ?_) ?_ fun t ht => ?_
  · rw [hν n, ae_map_iff (hXm n).aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun ω =>
      div_nonneg (Finsupp.sum_mul_nonneg _ fun S => hf0 S) (Nat.cast_nonneg n)
  · rw [hν₀]; exact ae_nonneg_expMeasure _
  · rw [hν₀, integral_exp_neg_mul_expMeasure hr ht.le]
    have hlim := tendsto_integral_cond_exp_neg_sum_generationVector_div_critical hc hbd Pv hρ hD
      hfloor hu huv R (f := fun S => t * f S) (fun S => mul_nonneg ht.le (hf0 S))
      (fun S => mul_le_mul_of_nonneg_left (hfF S) ht.le)
    have e : 1 / (1 + B * ∑' S, (u S).toReal * (t * f S)) = (B * a)⁻¹ / ((B * a)⁻¹ + t) := by
      rw [show ∑' S, (u S).toReal * (t * f S) = t * a by
        rw [ha, ← tsum_mul_left]; exact tsum_congr fun S => by ring]
      have : B * a ≠ 0 := (mul_pos hB hpos).ne'
      field_simp
    rw [e] at hlim
    refine hlim.congr fun n => ?_
    rw [hν n, integral_map (hXm n).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    congr 1
    rw [Finsupp.sum, Finsupp.sum, neg_div, neg_mul, mul_div_assoc', Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun S _ => by ring

include hc hbd hρ hD hfloor hu huv in
/-- **Yaglom's exponential tail for one test function**: under the hypotheses of Kolmogorov's
estimate for a marked branching process (countably many types, offspring vectors of degree at most
`bd`, a bounded Perron vector `v` of the mean kernel `M` at eigenvalue `1`, a Doeblin condition for
`M`, a finishing floor, and `u` with `uM = u` and `⟨u, v⟩ = 1`), with `Z_n` the generation vector
from a root of type `R`, for a bounded test function `f ≥ 0` with `⟨u, f⟩ > 0` and every `x ≥ 0`,
`ℙ(⟨Z_n, f⟩ / n > x | Z_n ≠ 0) → exp (−x / (B ⟨u, f⟩))`, `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`, `𝔉` the tree
system. -/
theorem tendsto_cond_sum_generationVector_div_gt_critical (R : V) {f : V → ℝ}
    (hf0 : ∀ S, 0 ≤ f S) {F : ℝ} (hfF : ∀ S, f S ≤ F)
    (hpos : 0 < ∑' S, (u S).toReal * f S) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => ((markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]).real
        {ω | x < ((generationVector c n R ω).sum fun S k => (k : ℝ) * f S) / n}) atTop
      (𝓝 (Real.exp (-x / ((∑' S, (u S).toReal *
        hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2) * ∑' S, (u S).toReal * f S)))) := by
  have : Nonempty V := ⟨R⟩
  set B := ∑' S, (u S).toReal * hessianOne c μ (fun T => (Pv.vec T).toReal) S / 2 with hBdef
  have hB : 0 < B := pos_tsum_mul_hessianOne hc hbd Pv hρ hD hfloor hu huv
  set a := ∑' S, (u S).toReal * f S with ha
  have hr : 0 < (B * a)⁻¹ := inv_pos.2 (mul_pos hB hpos)
  have hXm : ∀ n : ℕ, Measurable fun ω : Sample P =>
      ((generationVector c n R ω).sum fun S k => (k : ℝ) * f S) / n := fun n =>
    measurable_comp_generationVector hc n R fun j => (j.sum fun S k => (k : ℝ) * f S) / n
  have hP : ∀ n, IsProbabilityMeasure ((markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]) :=
    fun n => cond_isProbabilityMeasure fun h => by
      have := measureReal_generation_ne_empty_pos_critical hc hbd Pv hρ hD hfloor hu huv n R
      rw [measureReal_def, h, ENNReal.toReal_zero] at this
      exact lt_irrefl _ this
  let ν : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨((markArrayLaw μ)[|{ω | generation c n R ω ≠ ∅}]).map
      (fun ω => ((generationVector c n R ω).sum fun S k => (k : ℝ) * f S) / n),
      Measure.isProbabilityMeasure_map (hXm n).aemeasurable⟩
  let ν₀ : ProbabilityMeasure ℝ := ⟨expMeasure (B * a)⁻¹, isProbabilityMeasure_expMeasure hr⟩
  have hconv : Tendsto ν atTop (𝓝 ν₀) :=
    tendsto_cond_sum_generationVector_div_expMeasure_critical hc hbd Pv hρ hD hfloor hu huv R
      hf0 hfF ν (fun _ => rfl) ν₀ rfl hpos
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hconv
    (E := Set.Ioi x) (by
      rw [frontier_Ioi]
      exact (ProbabilityMeasure.null_iff_toMeasure_null ν₀ {x}).2 (expMeasure_singleton _ _))
  have h' := NNReal.tendsto_coe.2 hlim
  simp only [← ProbabilityMeasure.measureReal_eq_coe_coeFn] at h'
  have h0 : (ν₀ : Measure ℝ).real (Set.Ioi x) = Real.exp (-x / (B * a)) := by
    change (expMeasure (B * a)⁻¹).real (Set.Ioi x) = _
    rw [measureReal_Ioi_expMeasure hr hx]
    congr 1
    field_simp
  rw [h0] at h'
  refine h'.congr fun n => ?_
  change (Measure.map _ _).real (Set.Ioi x) = _
  rw [map_measureReal_apply (hXm n) measurableSet_Ioi]
  rfl

end Critical

end MarkedGaltonWatson
