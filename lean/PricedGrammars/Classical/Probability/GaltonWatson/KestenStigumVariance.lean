/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.Variance
public import PricedGrammars.Classical.Probability.GaltonWatson.Process
import Mathlib.Probability.Independence.Integration
import PricedGrammars.Classical.Probability.GaltonWatson.RandomSum

/-!
# The Kesten–Stigum theorem under finite variance

For the single-type Galton–Watson process `Z n` of
`PricedGrammars/Classical/Probability/GaltonWatson/Process.lean`
with offspring law `p` of finite mean `m > 1` and finite second factorial moment
`w = ∑ k (k - 1) p k`, the martingale `W n = Z n / m ^ n` converges in `L²` to its almost-sure
limit `W`, the limit has mean `1` and variance `σ² / (m (m - 1))` with `σ² = w + m - m²` the
offspring variance, its Laplace transform `φ (t) = 𝔼[exp (-t W)]` solves `φ (m t) = f (φ t)`
for the offspring generating function `f`, and `W` vanishes exactly on extinction:
`ℙ(W = 0) = extinctionProb p` and `{W > 0} = {∀ n, Z n > 0}` up to a null set. This is the
finite-variance case of the Kesten–Stigum theorem.

Along the way the module proves Wald's second identity for a random sum with an independent
count and the `L²` martingale convergence theorem, and, at the level of the generating function,
that at mean `m > 1` the extinction probability is `< 1` and is the only fixed point in `[0, 1)`.

## Main results

Statements on the process take a probability measure `μ` on `ℕ` and `p : ℕ → ℝ` with
`μ.real {k} = p k`, the mean as `HasSum (fun k ↦ k * p k) m` and, where named, the second
factorial moment as `HasSum (fun k ↦ k * (k - 1) * p k) w`; `W` is
`filtration.limitProcess (fun n ω ↦ Z n ω / m ^ n) (offspringArrayLaw μ)`.

* `ProbabilityTheory.lintegral_sq_sum_range_add_eq_of_indepFun` — **Wald's second identity**:
  for independent `ℕ`-valued `X i` of common mean `a` and second moment `b` and a count `N`
  independent of them, `𝔼[(∑_{i < N} X i)²] + a² 𝔼[N] = b 𝔼[N] + a² 𝔼[N²]` in `ℝ≥0∞`.
* `MeasureTheory.Martingale.tendsto_eLpNorm_two_limitProcess` — **the `L²` martingale
  convergence theorem**: a real martingale on a finite measure space with `∫ (f n)² ≤ R` for all
  `n` converges in `L²` to `ℱ.limitProcess f μ`; with
  `MeasureTheory.Martingale.integral_sub_sq_eq` (orthogonal increments) and
  `MeasureTheory.tendsto_integral_sq_of_tendsto_eLpNorm_two`.
* `GaltonWatson.integral_sq_generationSize_div_succ`, `GaltonWatson.integral_sq_generationSize_div`,
  `GaltonWatson.integral_sq_generationSize_div_le` — (a) the second moments of `W n`:
  `𝔼[W (n + 1)²] = 𝔼[W n²] + σ² / m ^ (n + 2)`, the closed form
  `𝔼[W n²] = 1 + σ² (1 - m⁻ⁿ) / (m (m - 1))` and the bound `1 + σ² / (m (m - 1))` (`m > 1`).
* `GaltonWatson.tendsto_eLpNorm_generationSize_div_sub_limitProcess`,
  `GaltonWatson.integral_limitProcess_generationSize_div`,
  `GaltonWatson.variance_limitProcess_generationSize_div` — (b) at `m > 1` and finite `w`:
  `W n → W` in `L²`, `𝔼 W = 1` and `Var W = σ² / (m (m - 1))`.
* `GaltonWatson.integral_exp_neg_mul_generationSize_div`,
  `GaltonWatson.tendsto_integral_exp_neg_mul_generationSize_div`,
  `GaltonWatson.integral_exp_neg_mul_limitProcess_mul` — (c) for a finite mean `m > 0` (no
  second moment) and `t ≥ 0`: `𝔼[exp (-t W n)] = f^[n] (exp (-t / m ^ n))`, its limit
  `φ (t) = 𝔼[exp (-t W)]`, and `φ (m t) = f (φ t)`.
* `GaltonWatson.eq_extinctionProb_of_genFun_eq`, `GaltonWatson.extinctionProb_lt_one` — at a
  finite mean `m > 1`: a fixed point of `f` in `[0, 1)` is `extinctionProb p`, and
  `extinctionProb p < 1`.
* `GaltonWatson.measure_limitProcess_generationSize_div_eq_zero`,
  `GaltonWatson.setOf_limitProcess_generationSize_div_pos_ae_eq` — (d) at `m > 1` and finite
  `w`: `ℙ(W = 0) = extinctionProb p`, and `{W > 0}` is `{∀ n, Z n > 0}` up to a null set.

## Modeling decisions

* The process, its filtration by generations and its almost-sure limit are those of
  `PricedGrammars/Classical/Probability/GaltonWatson/Process.lean`; the limit `W` is Mathlib's
  `Filtration.limitProcess` of the martingale `Z n / m ^ n`, which is the almost-sure limit by
  `GaltonWatson.ae_tendsto_generationSize_div`.
* The second moment enters as the second factorial moment `w`, the convention of the
  generating-function layer; the raw second moment is `w + m` and the variance
  `σ² = w + m - m²` is written out in every statement (`GaltonWatson.hasSum_sub_sq_mul` shows it
  is the variance).
* `L²` convergence is `eLpNorm (W n - W) 2 → 0`; boundedness in `L²` is stated as
  `∫ (f n)² ≤ R` with each `f n` square-integrable.
* The Laplace transform is the real integral `∫ exp (-t W)`, used for `t ≥ 0` only.
* Events are sets of offspring arrays; "up to a null set" is `=ᵐ[offspringArrayLaw μ]`.
* The general results (Wald's second identity, the `L²` martingale theorem) are stated in
  Mathlib's namespaces, for `ℕ`-valued summands and real martingales indexed by `ℕ`.

## Scope

* This is the finite-variance case: the `L²` convergence and the variance of `W` need the second
  moment. The `L log L` criterion (`𝔼 W = 1` if and only if `∑ k log k p k < ∞`) and its converse
  (`W = 0` almost surely otherwise) are proved in
  `PricedGrammars/Classical/Probability/GaltonWatson/KestenStigum.lean`, sufficiency by truncation
  and the converse by the Laplace-transform analysis of the functional equation, without a second
  moment.
* The closed form and bound of (a), and (b) and (d), assume `m > 1`; for `m ≤ 1` the limit is
  not identified here.
* The law of `W` is described only through its first two moments, its Laplace transform and its mass
  at `0`; absolute continuity of `W` on `(0, ∞)`, the uniqueness of solutions of the functional
  equation, rates of convergence and the conditional limit laws are not stated.
* Wald's second identity assumes mutually independent summands and a count independent of the
  whole sequence; stopping-time counts are not covered.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, Chapter I.8.
* H. Kesten, B. P. Stigum, *A limit theorem for multidimensional Galton–Watson processes*,
  Ann. Math. Statist. 37 (1966).
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, Chapter I.6 and I.10.
* R. Lyons, R. Pemantle, Y. Peres, *Conceptual proofs of L log L criteria for mean behavior of
  branching processes*, Ann. Probab. 23 (1995).

## Tags

Galton–Watson process, Kesten–Stigum theorem, martingale convergence, Wald's identity
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Topology
open scoped ENNReal

/-- The diagonal of the square `range n × range n`, counted:
`∑_{i, j < n} (if i = j then u else v) + n v = n u + n² v`. -/
theorem Finset.sum_range_sum_range_ite_add {R : Type*} [CommSemiring R] (n : ℕ) (u v : R) :
    ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then u else v) + n * v = n * u + n ^ 2 * v := by
  have h : ∀ i ∈ range n, ∑ j ∈ range n, (if i = j then u else v) + v = u + n * v := by
    intro i hi
    have h1 : ∑ j ∈ range n, (if i = j then u else v) =
        ∑ j ∈ range n, ((if i = j then u else 0) + (if i = j then 0 else v)) :=
      sum_congr rfl fun j _ => by split_ifs <;> simp
    have h2 : ∑ j ∈ range n, (if i = j then 0 else v) + v = n * v := by
      have := sum_congr rfl fun j (_ : j ∈ range n) =>
        (show (if i = j then (0 : R) else v) + (if i = j then v else 0) = v by split_ifs <;> simp)
      rw [sum_add_distrib, sum_ite_eq, if_pos hi] at this
      rw [this, sum_const, card_range, nsmul_eq_mul]
    rw [h1, sum_add_distrib, sum_ite_eq, if_pos hi, add_assoc, h2]
  have := sum_congr rfl h
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, sum_const, card_range, nsmul_eq_mul] at this
  rw [this, sq]
  ring

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Wald's second identity** in `ℝ≥0∞`. Let `(X i)` be independent `ℕ`-valued variables with
common mean `a` and common second moment `b`, and let the count `N` be independent of the
sequence. Then `𝔼[(∑_{i < N} X i)²] + a² 𝔼[N] = b 𝔼[N] + a² 𝔼[N²]`. -/
theorem lintegral_sq_sum_range_add_eq_of_indepFun {X : ℕ → Ω → ℕ} (hX : ∀ i, Measurable (X i))
    (hXi : iIndepFun X P) {N : Ω → ℕ} (hN : Measurable N)
    (hind : IndepFun N (fun ω i => X i ω) P) {a b : ℝ≥0∞}
    (ha : ∀ i, ∫⁻ ω, (X i ω : ℝ≥0∞) ∂P = a) (hb : ∀ i, ∫⁻ ω, (X i ω : ℝ≥0∞) ^ 2 ∂P = b) :
    ∫⁻ ω, ((∑ i ∈ range (N ω), X i ω : ℕ) : ℝ≥0∞) ^ 2 ∂P + a ^ 2 * ∫⁻ ω, (N ω : ℝ≥0∞) ∂P =
      b * ∫⁻ ω, (N ω : ℝ≥0∞) ∂P + a ^ 2 * ∫⁻ ω, (N ω : ℝ≥0∞) ^ 2 ∂P := by
  have hYle : MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi ≤ mΩ :=
    (measurable_pi_lambda _ hX).comap_le
  have hXm : ∀ i, Measurable[MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi]
      fun ω => (X i ω : ℝ≥0∞) := fun i =>
    measurable_from_nat.comp fun s hs =>
      ⟨(fun f : ℕ → ℕ => f i) ⁻¹' s, measurable_pi_apply i hs, rfl⟩
  have hc : ∀ i, Measurable fun ω => (X i ω : ℝ≥0∞) := fun i => measurable_from_nat.comp (hX i)
  have hNm : Measurable fun ω => (N ω : ℝ≥0∞) := measurable_from_nat.comp hN
  set e : ℕ → ℕ → Ω → ℝ≥0∞ := fun i j ω => if i < N ω ∧ j < N ω then 1 else 0
  have he : ∀ i j, Measurable[MeasurableSpace.comap N inferInstance] (e i j) := fun i j =>
    (measurable_from_nat (f := fun n => if i < n ∧ j < n then (1 : ℝ≥0∞) else 0)).comp
      (comap_measurable N)
  have he' : ∀ i j, Measurable (e i j) := fun i j => (he i j).mono hN.comap_le le_rfl
  set d : ℕ → ℕ → ℝ≥0∞ := fun i j => if i = j then b else a ^ 2
  have hXX : ∀ i j, ∫⁻ ω, (X i ω : ℝ≥0∞) * X j ω ∂P = d i j := fun i j => by
    by_cases hij : i = j
    · subst hij
      simp only [d, if_pos rfl, ← hb i, sq]
    · simp only [d, if_neg hij]
      have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hc i) (hc j)
        ((hXi.indepFun hij).comp measurable_from_nat measurable_from_nat)
      simp only [Pi.mul_apply] at this
      rw [this, ha, ha, sq]
  have hsq : ∀ ω, ((∑ i ∈ range (N ω), X i ω : ℕ) : ℝ≥0∞) ^ 2 =
      ∑' i, ∑' j, e i j ω * ((X i ω : ℝ≥0∞) * X j ω) := fun ω => by
    rw [Nat.cast_sum, sq, sum_mul_sum, Finset.sum_range_eq_tsum_ite]
    refine tsum_congr fun i => ?_
    rw [Finset.sum_range_eq_tsum_ite]
    by_cases hi : i < N ω
    · simp only [if_pos hi]
      exact tsum_congr fun j => by by_cases hj : j < N ω <;> simp [e, hi, hj]
    · simp [e, hi]
  have hd : ∀ ω, ∑' i, ∑' j, e i j ω * d i j =
      ∑ i ∈ range (N ω), ∑ j ∈ range (N ω), d i j := fun ω => by
    rw [Finset.sum_range_eq_tsum_ite]
    refine tsum_congr fun i => ?_
    rw [Finset.sum_range_eq_tsum_ite]
    by_cases hi : i < N ω
    · simp only [if_pos hi]
      exact tsum_congr fun j => by by_cases hj : j < N ω <;> simp [e, hi, hj]
    · simp [e, hi]
  have hmeas : ∀ i j, Measurable (fun ω => e i j ω * ((X i ω : ℝ≥0∞) * X j ω)) := fun i j =>
    (he' i j).mul ((hc i).mul (hc j))
  have hint : ∫⁻ ω, ((∑ i ∈ range (N ω), X i ω : ℕ) : ℝ≥0∞) ^ 2 ∂P =
      ∫⁻ ω, ∑ i ∈ range (N ω), ∑ j ∈ range (N ω), d i j ∂P := by
    simp_rw [hsq, ← hd]
    rw [lintegral_tsum (f := fun i ω => ∑' j, e i j ω * ((X i ω : ℝ≥0∞) * X j ω))
        fun i => (Measurable.tsum fun j => hmeas i j).aemeasurable,
      lintegral_tsum (f := fun i ω => ∑' j, e i j ω * d i j)
        fun i => (Measurable.tsum fun j => (he' i j).mul_const _).aemeasurable]
    refine tsum_congr fun i => ?_
    rw [lintegral_tsum (f := fun j ω => e i j ω * ((X i ω : ℝ≥0∞) * X j ω))
        fun j => (hmeas i j).aemeasurable,
      lintegral_tsum (f := fun j ω => e i j ω * d i j)
        fun j => ((he' i j).mul_const _).aemeasurable]
    refine tsum_congr fun j => ?_
    have hm2 : Measurable[MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi]
        fun ω => (X i ω : ℝ≥0∞) * X j ω := (hXm i).mul (hXm j)
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hN.comap_le hYle
      hind (he i j) hm2, hXX, lintegral_mul_const _ (he' i j)]
  have hdm : Measurable fun ω => ∑ i ∈ range (N ω), ∑ j ∈ range (N ω), d i j :=
    (measurable_from_nat (f := fun n => ∑ i ∈ range n, ∑ j ∈ range n, d i j)).comp hN
  rw [hint, ← lintegral_const_mul _ hNm, ← lintegral_add_left hdm, ← lintegral_const_mul _ hNm,
    ← lintegral_const_mul _ (hNm.pow_const 2), ← lintegral_add_left (hNm.const_mul _)]
  refine lintegral_congr fun ω => ?_
  simp only [d]
  rw [mul_comm (a ^ 2), Finset.sum_range_sum_range_ite_add, mul_comm b, mul_comm (a ^ 2)]

end ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- The `L²` seminorm of a square-integrable real function is `√(∫ f²)`. -/
theorem MemLp.eLpNorm_two_eq_ofReal_sqrt {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal √(∫ ω, f ω ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  congr 2
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [Real.norm_eq_abs]
  · simp

variable {ℱ : Filtration ℕ m0} {f : ℕ → Ω → ℝ}

/-- **Orthogonal increments**: for a square-integrable real martingale on a finite measure
space and `k ≤ n`, `𝔼[(f n - f k)²] = 𝔼[(f n)²] - 𝔼[(f k)²]`. -/
theorem Martingale.integral_sub_sq_eq [IsFiniteMeasure μ] (hf : Martingale f ℱ μ)
    (hL2 : ∀ n, MemLp (f n) 2 μ) {k n : ℕ} (hkn : k ≤ n) :
    ∫ ω, (f n ω - f k ω) ^ 2 ∂μ = ∫ ω, f n ω ^ 2 ∂μ - ∫ ω, f k ω ^ 2 ∂μ := by
  have hint : Integrable (f k * f n) μ := (hL2 k).integrable_mul (hL2 n)
  have hprod : ∫ ω, f k ω * f n ω ∂μ = ∫ ω, f k ω ^ 2 ∂μ := by
    calc ∫ ω, f k ω * f n ω ∂μ = ∫ ω, (μ[f k * f n | ℱ k]) ω ∂μ :=
          (integral_condExp (ℱ.le k)).symm
      _ = ∫ ω, (f k * μ[f n | ℱ k]) ω ∂μ := integral_congr_ae
          (condExp_mul_of_stronglyMeasurable_left (hf.stronglyMeasurable k) hint (hf.integrable n))
      _ = ∫ ω, f k ω ^ 2 ∂μ := integral_congr_ae (by
          filter_upwards [hf.condExp_ae_eq hkn] with ω hω
          simp [hω, sq])
  have hexp : ∀ ω, (f n ω - f k ω) ^ 2 = f n ω ^ 2 - 2 * (f k ω * f n ω) + f k ω ^ 2 :=
    fun ω => by ring
  have i1 : Integrable (fun ω => f n ω ^ 2) μ := (hL2 n).integrable_sq
  have i2 : Integrable (fun ω => 2 * (f k ω * f n ω)) μ := hint.const_mul 2
  have i3 : Integrable (fun ω => f k ω ^ 2) μ := (hL2 k).integrable_sq
  simp_rw [hexp]
  rw [integral_add (f := fun ω => f n ω ^ 2 - 2 * (f k ω * f n ω)) (i1.sub i2) i3,
    integral_sub i1 i2, integral_const_mul, hprod]
  ring

/-- **The `L²` martingale convergence theorem**: a real martingale on a finite measure space
that is bounded in `L²` (each `f n` square-integrable, `∫ (f n)² ≤ R` for all `n`) converges in
`L²` to its almost-sure limit `ℱ.limitProcess f μ`, by orthogonal increments and Fatou's
lemma. -/
theorem Martingale.tendsto_eLpNorm_two_limitProcess [IsFiniteMeasure μ] (hf : Martingale f ℱ μ)
    (hL2 : ∀ n, MemLp (f n) 2 μ) {R : ℝ} (hbdd : ∀ n, ∫ ω, f n ω ^ 2 ∂μ ≤ R) :
    Tendsto (fun n => eLpNorm (f n - ℱ.limitProcess f μ) 2 μ) atTop (𝓝 0) := by
  set S : ℕ → ℝ := fun n => ∫ ω, f n ω ^ 2 ∂μ with hS
  have hmono : Monotone S := monotone_nat_of_le_succ fun n => by
    have h1 := hf.integral_sub_sq_eq hL2 n.le_succ
    have h0 : 0 ≤ ∫ ω, (f (n + 1) ω - f n ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    simp only [S]
    linarith
  have hlim : Tendsto S atTop (𝓝 (⨆ n, S n)) :=
    tendsto_atTop_ciSup hmono ⟨R, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩
  set L := ⨆ n, S n
  have hfin : ENNReal.ofReal √R * μ Set.univ ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))
  have hL1 : ∀ n, eLpNorm (f n) 1 μ ≤ (ENNReal.ofReal √R * μ Set.univ ^ (1 / 2 : ℝ)).toNNReal := by
    intro n
    rw [ENNReal.coe_toNNReal hfin]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (hL2 n).1).trans ?_
    rw [(hL2 n).eLpNorm_two_eq_ofReal_sqrt]
    norm_num
    gcongr
    exact hbdd n
  have hae := hf.submartingale.ae_tendsto_limitProcess hL1
  have hmeas : ∀ n, AEStronglyMeasurable (f n) μ := fun n => (hL2 n).1
  have hk : ∀ k, eLpNorm (f k - ℱ.limitProcess f μ) 2 μ ≤ ENNReal.ofReal √(L - S k) := by
    intro k
    rw [eLpNorm_sub_comm]
    have h1 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun n => (hmeas n).sub (hmeas k))
      (ℱ.limitProcess f μ - f k) (by filter_upwards [hae] with ω hω; exact hω.sub_const _)
    have h2 : Tendsto (fun n => eLpNorm (f n - f k) 2 μ) atTop
        (𝓝 (ENNReal.ofReal √(L - S k))) := by
      have : Tendsto (fun n => ENNReal.ofReal √(S n - S k)) atTop
          (𝓝 (ENNReal.ofReal √(L - S k))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          ((Real.continuous_sqrt.tendsto _).comp (hlim.sub_const _))
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [((hL2 n).sub (hL2 k)).eLpNorm_two_eq_ofReal_sqrt]
      simp only [Pi.sub_apply]
      rw [hf.integral_sub_sq_eq hL2 hn]
    rw [h2.liminf_eq] at h1
    exact h1
  have h0 : Tendsto (fun k => ENNReal.ofReal √(L - S k)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_sqrt.tendsto _).comp (hlim.const_sub L))
    simp only [sub_self, Real.sqrt_zero, ENNReal.ofReal_zero] at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hk

/-- The limit process of a process bounded in `L²` (`∫ (f n)² ≤ R` for all `n`) is
square-integrable. -/
theorem Filtration.memLp_limitProcess_of_integral_sq_le (hL2 : ∀ n, MemLp (f n) 2 μ) {R : ℝ}
    (hbdd : ∀ n, ∫ ω, f n ω ^ 2 ∂μ ≤ R) : MemLp (ℱ.limitProcess f μ) 2 μ :=
  Filtration.memLp_limitProcess_of_eLpNorm_bdd (R := (ENNReal.ofReal √R).toNNReal)
    (fun n => (hL2 n).1) fun n => by
      rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, (hL2 n).eLpNorm_two_eq_ofReal_sqrt]
      gcongr
      exact hbdd n

/-- Convergence in `L²` carries the second moments: if `g i → h` in `L²`, then
`∫ (g i)² → ∫ h²`. -/
theorem tendsto_integral_sq_of_tendsto_eLpNorm_two {ι : Type*} {l : Filter ι} {g : ι → Ω → ℝ}
    {h : Ω → ℝ} (hg : ∀ i, MemLp (g i) 2 μ) (hh : MemLp h 2 μ)
    (hgh : Tendsto (fun i => eLpNorm (g i - h) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, g i ω ^ 2 ∂μ) l (𝓝 (∫ ω, h ω ^ 2 ∂μ)) := by
  have h1 := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg h hh).2 hgh).norm
  have hn : ∀ {u : Ω → ℝ} (hu : MemLp u 2 μ), ‖hu.toLp u‖ ^ 2 = ∫ ω, u ω ^ 2 ∂μ := fun hu => by
    rw [Lp.norm_toLp, hu.eLpNorm_two_eq_ofReal_sqrt, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)]
  have h2 := h1.pow 2
  simp only [hn] at h2
  exact h2

end MeasureTheory

namespace GaltonWatson

open ProbabilityTheory

section Moments

variable {p : ℕ → ℝ}

/-- The variance of a law `p` on `ℕ` of mean `m` and second factorial moment `w`:
`∑ (k - m)² p k = w + m - m²`. -/
theorem hasSum_sub_sq_mul (hp1 : HasSum p 1) {m w : ℝ}
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) :
    HasSum (fun k : ℕ => ((k : ℝ) - m) ^ 2 * p k) (w + m - m ^ 2) := by
  have h := ((hw.add hm).sub (hm.mul_left (2 * m))).add (hp1.mul_left (m ^ 2))
  have e1 : (fun k : ℕ => ((k : ℝ) - m) ^ 2 * p k) = fun k : ℕ =>
      (k : ℝ) * (k - 1) * p k + k * p k - 2 * m * (k * p k) + m ^ 2 * p k :=
    funext fun k => by ring
  rw [e1, show w + m - m ^ 2 = w + m - 2 * m * m + m ^ 2 * 1 by ring]
  exact h

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

/-- The second moment of the offspring law: `∫⁻ k² ∂μ = w + m` for mean `m` and second
factorial moment `w`. -/
theorem lintegral_natCast_sq_eq_ofReal (hμ : ∀ k, μ.real {k} = p k) {m w : ℝ}
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) :
    ∫⁻ k, (k : ℝ≥0∞) ^ 2 ∂μ = ENNReal.ofReal (w + m) := by
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hs : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * p k) (w + m) := by
    convert hw.add hm using 1
    ext k
    ring
  rw [lintegral_countable', ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (sq_nonneg _) (hp k)) hs.summable]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow k.cast_nonneg, ENNReal.ofReal_natCast,
    ← hμ k, ofReal_measureReal]

/-- Every entry of the offspring array has second moment `∫⁻ k² ∂μ` (possibly `∞`). -/
theorem lintegral_sq_offspring (n i : ℕ) :
    ∫⁻ ω, (ω n i : ℝ≥0∞) ^ 2 ∂(offspringArrayLaw μ) = ∫⁻ k, (k : ℝ≥0∞) ^ 2 ∂μ := by
  rw [← lintegral_map (f := fun k : ℕ => (k : ℝ≥0∞) ^ 2) measurable_from_nat
    ((measurable_pi_apply i).comp (measurable_pi_apply n)), map_offspring]

/-- One generation of second moments in `ℝ≥0∞`, for every offspring law: with `M` and `V` the
first and second moments of `μ`, `𝔼[Z (n + 1)²] + M² 𝔼[Z n] = V 𝔼[Z n] + M² 𝔼[Z n²]` (Wald's
second identity on row `n` with the count `Z n`). -/
theorem lintegral_sq_generationSize_succ (n : ℕ) :
    ∫⁻ ω, (generationSize (n + 1) ω : ℝ≥0∞) ^ 2 ∂(offspringArrayLaw μ) +
        (∫⁻ k, (k : ℝ≥0∞) ∂μ) ^ 2 * ∫⁻ ω, (generationSize n ω : ℝ≥0∞) ∂(offspringArrayLaw μ) =
      (∫⁻ k, (k : ℝ≥0∞) ^ 2 ∂μ) * ∫⁻ ω, (generationSize n ω : ℝ≥0∞) ∂(offspringArrayLaw μ) +
        (∫⁻ k, (k : ℝ≥0∞) ∂μ) ^ 2 *
          ∫⁻ ω, (generationSize n ω : ℝ≥0∞) ^ 2 ∂(offspringArrayLaw μ) := by
  have h := lintegral_sq_sum_range_add_eq_of_indepFun (X := fun i ω => ω n i)
    (fun i => (measurable_pi_apply i).comp (measurable_pi_apply n)) (iIndepFun_offspring μ n)
    (measurable_generationSize n) (indepFun_generationSize_row μ n)
    (fun i => lintegral_offspring μ n i) (fun i => lintegral_sq_offspring μ n i)
  simp only [generationSize_succ]
  exact h

variable {μ}

/-- Under a finite mean and a finite second factorial moment, every generation size has a
finite second moment. -/
theorem lintegral_sq_generationSize_ne_top (hμ : ∀ k, μ.real {k} = p k) {m w : ℝ}
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (n : ℕ) :
    ∫⁻ ω, (generationSize n ω : ℝ≥0∞) ^ 2 ∂(offspringArrayLaw μ) ≠ ∞ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := lintegral_sq_generationSize_succ μ n
    rw [lintegral_natCast_sq_eq_ofReal μ hμ hm hw, lintegral_natCast_eq_ofReal μ hμ hm,
      lintegral_generationSize, lintegral_natCast_eq_ofReal μ hμ hm] at h
    intro htop
    rw [htop, top_add] at h
    exact (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness),
      ENNReal.mul_ne_top (by finiteness) ih⟩) h.symm

omit [IsProbabilityMeasure μ] in
/-- The second moment of a generation size as the real part of its lower integral. -/
theorem integral_sq_generationSize_eq_toReal (n : ℕ) :
    ∫ ω, (generationSize n ω : ℝ) ^ 2 ∂(offspringArrayLaw μ) =
      (∫⁻ ω, (generationSize n ω : ℝ≥0∞) ^ 2 ∂(offspringArrayLaw μ)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => (generationSize n ω : ℝ) ^ 2)
    (Eventually.of_forall fun ω => sq_nonneg _)
    ((measurable_from_nat.comp (measurable_generationSize n)).pow_const 2).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Under a finite mean and a finite second factorial moment, `Z n ^ 2` is integrable. -/
theorem integrable_sq_generationSize (hμ : ∀ k, μ.real {k} = p k) {m w : ℝ}
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (n : ℕ) :
    Integrable (fun ω => (generationSize n ω : ℝ) ^ 2) (offspringArrayLaw μ) := by
  have h := integrable_toReal_of_lintegral_ne_top
    ((measurable_from_nat.comp (measurable_generationSize n)).pow_const 2).aemeasurable
    (f := fun ω => (generationSize n ω : ℝ≥0∞) ^ 2) (μ := offspringArrayLaw μ)
    (lintegral_sq_generationSize_ne_top hμ hm hw n)
  simpa using h

/-- **The second-moment recursion**: under a finite mean `m` and a finite second factorial
moment `w`, `𝔼[Z (n + 1)²] = m² 𝔼[Z n²] + σ² m ^ n` with `σ² = w + m - m²` the offspring
variance. -/
theorem integral_sq_generationSize_succ (hμ : ∀ k, μ.real {k} = p k) {m w : ℝ}
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (n : ℕ) :
    ∫ ω, (generationSize (n + 1) ω : ℝ) ^ 2 ∂(offspringArrayLaw μ) =
      m ^ 2 * ∫ ω, (generationSize n ω : ℝ) ^ 2 ∂(offspringArrayLaw μ) +
        (w + m - m ^ 2) * m ^ n := by
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hm0 : 0 ≤ m := hm.nonneg fun k => mul_nonneg k.cast_nonneg (hp k)
  have hwm : 0 ≤ w + m := by
    have hs : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * p k) (w + m) := by
      convert hw.add hm using 1
      ext k
      ring
    exact hs.nonneg fun k => mul_nonneg (sq_nonneg _) (hp k)
  have h := congrArg ENNReal.toReal (lintegral_sq_generationSize_succ μ n)
  have hB := integral_generationSize μ hμ hm n
  rw [← setIntegral_univ, setIntegral_generationSize μ, Measure.restrict_univ] at hB
  rw [lintegral_natCast_sq_eq_ofReal μ hμ hm hw, lintegral_natCast_eq_ofReal μ hμ hm,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [lintegral_generationSize, lintegral_natCast_eq_ofReal μ hμ hm]; finiteness))
      (ENNReal.mul_ne_top (by finiteness) (lintegral_sq_generationSize_ne_top hμ hm hw n)),
    ENNReal.toReal_add (lintegral_sq_generationSize_ne_top hμ hm hw (n + 1))
      (ENNReal.mul_ne_top (by finiteness) (by
        rw [lintegral_generationSize, lintegral_natCast_eq_ofReal μ hμ hm]; finiteness)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hm0, ENNReal.toReal_ofReal hwm, hB] at h
  rw [integral_sq_generationSize_eq_toReal, integral_sq_generationSize_eq_toReal]
  linarith

end Moments

section SecondMoment

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {p : ℕ → ℝ} {m w : ℝ}

/-- **The second moments of `W n = Z n / m ^ n`** grow by `σ² / m ^ (n + 2)` per generation,
`σ² = w + m - m²`: `𝔼[W (n + 1)²] = 𝔼[W n²] + σ² / m ^ (n + 2)` (finite mean `m ≠ 0`, finite
second factorial moment `w`). -/
theorem integral_sq_generationSize_div_succ (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (hm0 : m ≠ 0) (n : ℕ) :
    ∫ ω, ((generationSize (n + 1) ω : ℝ) / m ^ (n + 1)) ^ 2 ∂(offspringArrayLaw μ) =
      ∫ ω, ((generationSize n ω : ℝ) / m ^ n) ^ 2 ∂(offspringArrayLaw μ) +
        (w + m - m ^ 2) / m ^ (n + 2) := by
  simp_rw [div_pow]
  rw [integral_div, integral_div, integral_sq_generationSize_succ hμ hm hw]
  field_simp
  ring

/-- The closed form of the second moments of `W n = Z n / m ^ n` at mean `m > 1`:
`𝔼[W n²] = 1 + σ² (1 - m⁻ⁿ) / (m (m - 1))`, `σ² = w + m - m²`. Here `w` is the finite second
factorial moment of the offspring law. -/
theorem integral_sq_generationSize_div (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (hm1 : 1 < m) (n : ℕ) :
    ∫ ω, ((generationSize n ω : ℝ) / m ^ n) ^ 2 ∂(offspringArrayLaw μ) =
      1 + (w + m - m ^ 2) * (1 - (m ^ n)⁻¹) / (m * (m - 1)) := by
  have hm0 : m ≠ 0 := by positivity
  have hm1' : m - 1 ≠ 0 := sub_ne_zero.2 hm1.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [integral_sq_generationSize_div_succ hμ hm hw hm0, ih]
    field_simp
    ring

/-- **`W n = Z n / m ^ n` is bounded in `L²`** at mean `m > 1` and finite second factorial
moment `w`: `𝔼[W n²] ≤ 1 + σ² / (m (m - 1))`, `σ² = w + m - m²`. -/
theorem integral_sq_generationSize_div_le (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (hm1 : 1 < m) (n : ℕ) :
    ∫ ω, ((generationSize n ω : ℝ) / m ^ n) ^ 2 ∂(offspringArrayLaw μ) ≤
      1 + (w + m - m ^ 2) / (m * (m - 1)) := by
  have hσ : 0 ≤ w + m - m ^ 2 :=
    (hasSum_sub_sq_mul (hasSum_of_measureReal_singleton_eq hμ) hm hw).nonneg
      fun k => mul_nonneg (sq_nonneg _) (hμ k ▸ measureReal_nonneg)
  have hd : 0 < m * (m - 1) := mul_pos (by linarith) (by linarith)
  rw [integral_sq_generationSize_div hμ hm hw hm1, mul_div_right_comm]
  gcongr
  exact mul_le_of_le_one_right (div_nonneg hσ hd.le)
    (sub_le_self _ (inv_nonneg.2 (pow_nonneg (by linarith) n)))

/-- Under a finite mean and a finite second factorial moment, `Z n / m ^ n` is
square-integrable. -/
theorem memLp_generationSize_div (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (n : ℕ) :
    MemLp (fun ω => (generationSize n ω : ℝ) / m ^ n) 2 (offspringArrayLaw μ) := by
  refine (memLp_two_iff_integrable_sq ((measurable_from_nat.comp
    (measurable_generationSize n)).div_const _).aestronglyMeasurable).2 ?_
  simp_rw [div_pow]
  exact (integrable_sq_generationSize hμ hm hw n).div_const _

end SecondMoment

section Limit

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {p : ℕ → ℝ} {m w : ℝ}

/-- **Kesten–Stigum under finite variance, convergence in `L²`**: at mean `m > 1` and finite
second factorial moment, `W n = Z n / m ^ n` converges in `L²` to its almost-sure limit
`W = filtration.limitProcess (fun n ω ↦ Z n ω / m ^ n) ℙ`. -/
theorem tendsto_eLpNorm_generationSize_div_sub_limitProcess (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (hm1 : 1 < m) :
    Tendsto (fun n => eLpNorm (fun ω => (generationSize n ω : ℝ) / m ^ n -
      filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
        (offspringArrayLaw μ) ω) 2 (offspringArrayLaw μ)) atTop (𝓝 0) :=
  (martingale_generationSize_div μ hμ hm (by linarith : (0 : ℝ) < m).ne'
    ).tendsto_eLpNorm_two_limitProcess (memLp_generationSize_div hμ hm hw)
    (integral_sq_generationSize_div_le hμ hm hw hm1)

/-- At mean `m > 1` and finite second factorial moment, the limit `W` of `Z n / m ^ n` is
square-integrable. -/
theorem memLp_limitProcess_generationSize_div (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (hm1 : 1 < m) :
    MemLp (filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ)) 2 (offspringArrayLaw μ) :=
  Filtration.memLp_limitProcess_of_integral_sq_le (ℱ := filtration)
    (memLp_generationSize_div hμ hm hw)
    (integral_sq_generationSize_div_le hμ hm hw hm1)

/-- **`𝔼 W = 1`**: at mean `m > 1` and finite second factorial moment, the limit `W` of
`Z n / m ^ n` has mean `1`. -/
theorem integral_limitProcess_generationSize_div (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (hm1 : 1 < m) :
    ∫ ω, filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) = 1 := by
  have hm0 : m ≠ 0 := (by linarith : (0 : ℝ) < m).ne'
  have hW := memLp_limitProcess_generationSize_div hμ hm hw hm1
  have h := tendsto_integral_of_L1' _ hW.1
    (Eventually.of_forall fun n => (memLp_generationSize_div hμ hm hw n).integrable one_le_two)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_generationSize_div_sub_limitProcess hμ hm hw hm1) (fun _ => zero_le)
      fun n => eLpNorm_le_eLpNorm_of_exponent_le one_le_two
        ((memLp_generationSize_div hμ hm hw n).1.sub hW.1))
  have h1 : ∀ n, ∫ ω, (generationSize n ω : ℝ) / m ^ n ∂(offspringArrayLaw μ) = 1 := fun n => by
    rw [integral_div, integral_generationSize μ hμ hm, div_self (pow_ne_zero n hm0)]
  simp only [h1] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The second moment of the limit `W` of `Z n / m ^ n`: `𝔼[W²] = 1 + σ² / (m (m - 1))`,
`σ² = w + m - m²`, at mean `m > 1` and finite second factorial moment `w`. -/
theorem integral_sq_limitProcess_generationSize_div (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (hm1 : 1 < m) :
    ∫ ω, filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ) ω ^ 2 ∂(offspringArrayLaw μ) = 1 + (w + m - m ^ 2) / (m * (m - 1)) := by
  have h := tendsto_integral_sq_of_tendsto_eLpNorm_two (memLp_generationSize_div hμ hm hw)
    (memLp_limitProcess_generationSize_div hμ hm hw hm1)
    (tendsto_eLpNorm_generationSize_div_sub_limitProcess hμ hm hw hm1)
  simp only [integral_sq_generationSize_div hμ hm hw hm1] at h
  have h2 : Tendsto (fun n : ℕ => 1 + (w + m - m ^ 2) * (1 - (m ^ n)⁻¹) / (m * (m - 1))) atTop
      (𝓝 (1 + (w + m - m ^ 2) * (1 - 0) / (m * (m - 1)))) :=
    ((((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hm1)).const_sub
      1).const_mul _).div_const _).const_add 1
  rw [sub_zero, mul_one] at h2
  exact tendsto_nhds_unique h h2

/-- **The variance of the limit `W` of `Z n / m ^ n`**: `Var W = σ² / (m (m - 1))`,
`σ² = w + m - m²` the offspring variance, at mean `m > 1` and finite second factorial moment `w`. -/
theorem variance_limitProcess_generationSize_div (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (hm1 : 1 < m) :
    variance (filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ)) (offspringArrayLaw μ) = (w + m - m ^ 2) / (m * (m - 1)) := by
  rw [variance_eq_sub (memLp_limitProcess_generationSize_div hμ hm hw hm1)]
  simp only [Pi.pow_apply]
  rw [integral_sq_limitProcess_generationSize_div hμ hm hw hm1,
    integral_limitProcess_generationSize_div hμ hm hw hm1]
  ring

end Limit

section FixedPoint

variable {p : ℕ → ℝ}

/-- A law on `ℕ` of mean `m > 1` puts mass on some `k ≥ 2`. -/
theorem exists_two_le_pos_of_one_lt (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {m : ℝ}
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m) : ∃ k, 2 ≤ k ∧ 0 < p k := by
  by_contra h
  push Not at h
  have hk : ∀ k : ℕ, k ≠ 1 → (k : ℝ) * p k = 0 := fun k hk1 => by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 0 := by omega
      simp
    · simp [le_antisymm (h k hk2) (hp k)]
  have h1 := (hasSum_single 1 hk).unique hm
  simp only [Nat.cast_one, one_mul] at h1
  have hp1le : p 1 ≤ 1 := by
    rw [← hp1.tsum_eq]
    exact hp1.summable.le_tsum 1 fun j _ => hp j
  linarith

/-- **The fixed points of the generating function at mean `m > 1`**: a fixed point in `[0, 1)` is
the extinction probability. With `genFun_extinctionProb` and `genFun_one`, the fixed points in
`[0, 1]` are exactly `extinctionProb p` and `1`. Here `p` is nonnegative and sums to one. -/
theorem eq_extinctionProb_of_genFun_eq (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {m : ℝ}
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (hft : genFun p t = t) : t = extinctionProb p := by
  set q := extinctionProb p
  have hq := extinctionProb_mem_Icc hp hp1
  have hqt : q ≤ t :=
    (isLeast_extinctionProb hp hp1).2 ⟨Set.Ico_subset_Icc_self ht, hft⟩
  have hG : ∀ s ∈ Set.Ico (0 : ℝ) 1, genFun p s = s →
      HasSum (fun k => p k * ∑ i ∈ range k, s ^ i) 1 := fun s hs hfs => by
    have h := one_sub_genFun_eq hp hp1 hm (Set.Ico_subset_Icc_self hs)
    rw [hfs] at h
    have h0 : 1 - s ≠ 0 := sub_ne_zero.2 (ne_of_gt hs.2)
    rw [← (mul_eq_left₀ h0).1 h.symm]
    exact (summable_mul_geom_sum hp hm (Set.Ico_subset_Icc_self hs)).hasSum
  refine le_antisymm ?_ hqt
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk2, hpk⟩ := exists_two_le_pos_of_one_lt hp hp1 hm hm1
  have hlt' := hasSum_lt (f := fun k => p k * ∑ i ∈ range k, q ^ i)
    (g := fun k => p k * ∑ i ∈ range k, t ^ i) (i := k)
    (fun j => mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => pow_le_pow_left₀ hq.1 hlt.le i) (hp j))
    (mul_lt_mul_of_pos_left (sum_lt_sum (fun i _ => pow_le_pow_left₀ hq.1 hlt.le i)
      ⟨1, mem_range.2 (by omega), by simpa using hlt⟩) hpk)
    (hG q ⟨hq.1, hqt.trans_lt ht.2⟩ (genFun_extinctionProb hp hp1)) (hG t ht hft)
  exact lt_irrefl _ hlt'

/-- **Survival at mean `m > 1`**: for a law of finite mean `m > 1`, the extinction
probability is `< 1`, by the intermediate value theorem below the slope `m` at `1`. -/
theorem extinctionProb_lt_one (hp : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) {m : ℝ}
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m) : extinctionProb p < 1 := by
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), 1 < (1 - genFun p s) / (1 - s) :=
    (tendsto_one_sub_genFun_div hp hp1 hm).eventually (lt_mem_nhds hm1)
  obtain ⟨s, h1, h2⟩ := (hev.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have hfs : genFun p s < s := by
    have := (one_lt_div (sub_pos.2 h2.2)).1 h1
    linarith
  have hcont : ContinuousOn (fun x => genFun p x - x) (Set.Icc 0 s) :=
    ((continuousOn_genFun hp hp1).mono (Set.Icc_subset_Icc le_rfl h2.2.le)).sub continuousOn_id
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' h2.1.le hcont
    (show (0 : ℝ) ∈ Set.Icc (genFun p s - s) (genFun p 0 - 0) from
      ⟨by linarith, by rw [genFun_zero, sub_zero]; exact hp 0⟩)
  have hq := (isLeast_extinctionProb hp hp1).2
    ⟨⟨ht.1, ht.2.trans h2.2.le⟩, by simp only at hft; linarith⟩
  linarith [ht.2, h2.2]

end FixedPoint

section Laplace

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {p : ℕ → ℝ} {m : ℝ}

/-- **The Laplace transform of `W n = Z n / m ^ n`**: for `m > 0` and `t ≥ 0`,
`𝔼[exp (-t W n)] = f^[n] (exp (-t / m ^ n))`, `f = genFun p`, `p` the offspring law. -/
theorem integral_exp_neg_mul_generationSize_div (hμ : ∀ k, μ.real {k} = p k) (hm0 : 0 < m)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ ω, Real.exp (-t * ((generationSize n ω : ℝ) / m ^ n)) ∂(offspringArrayLaw μ) =
      (genFun p)^[n] (Real.exp (-t / m ^ n)) := by
  have hs : Real.exp (-t / m ^ n) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) (pow_nonneg hm0.le n))⟩
  rw [← integral_pow_generationSize μ hμ hs n]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Under a finite mean `m > 0`, for `t ≥ 0` the Laplace transforms `𝔼[exp (-t W n)]` converge to
`𝔼[exp (-t W)]`, `W` the almost-sure limit of `W n = Z n / m ^ n` (dominated convergence). -/
theorem tendsto_integral_exp_neg_mul_generationSize_div (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ ω, Real.exp (-t * ((generationSize n ω : ℝ) / m ^ n))
      ∂(offspringArrayLaw μ)) atTop
      (𝓝 (∫ ω, Real.exp (-t * filtration.limitProcess
        (fun n ω => (generationSize n ω : ℝ) / m ^ n) (offspringArrayLaw μ) ω)
        ∂(offspringArrayLaw μ))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
    (integrable_const 1) (fun n => Eventually.of_forall fun ω => ?_) ?_
  · exact (Real.measurable_exp.comp (measurable_const.mul ((measurable_from_nat.comp
      (measurable_generationSize n)).div_const _))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg ht (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm0.le n))
  · filter_upwards [ae_tendsto_generationSize_div μ hμ hm hm0.ne'] with ω hω
    exact (Real.continuous_exp.tendsto _).comp (hω.const_mul (-t))

/-- **The functional equation of the Laplace transform** `φ (t) = 𝔼[exp (-t W)]` of the limit `W` of
`Z n / m ^ n`: under a finite mean `m > 0`, `φ (m t) = f (φ t)` for `t ≥ 0`, `f = genFun p`, `p` the
offspring law. -/
theorem integral_exp_neg_mul_limitProcess_mul (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-(m * t) * filtration.limitProcess
        (fun n ω => (generationSize n ω : ℝ) / m ^ n) (offspringArrayLaw μ) ω)
        ∂(offspringArrayLaw μ) =
      genFun p (∫ ω, Real.exp (-t * filtration.limitProcess
        (fun n ω => (generationSize n ω : ℝ) / m ^ n) (offspringArrayLaw μ) ω)
        ∂(offspringArrayLaw μ)) := by
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  have hmaps : Set.MapsTo (genFun p) (Set.Icc 0 1) (Set.Icc 0 1) := fun s hs =>
    genFun_mem_Icc hp hp1 hs
  have hs : ∀ n : ℕ, Real.exp (-t / m ^ n) ∈ Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) (pow_nonneg hm0.le n))⟩
  have hA := (tendsto_integral_exp_neg_mul_generationSize_div hμ hm hm0
    (mul_nonneg hm0.le ht)).comp (tendsto_add_atTop_nat 1)
  have hφ := tendsto_integral_exp_neg_mul_generationSize_div hμ hm hm0 ht
  have hmem : ∀ n : ℕ, ∫ ω, Real.exp (-t * ((generationSize n ω : ℝ) / m ^ n))
      ∂(offspringArrayLaw μ) ∈ Set.Icc (0 : ℝ) 1 := fun n => by
    rw [integral_exp_neg_mul_generationSize_div hμ hm0 ht n]
    exact hmaps.iterate n (hs n)
  have hlim := isClosed_Icc.mem_of_tendsto hφ (Eventually.of_forall hmem)
  have hC := ((continuousOn_genFun hp hp1) _ hlim).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hφ, Eventually.of_forall hmem⟩)
  refine tendsto_nhds_unique hA (hC.congr fun n => ?_)
  simp only [Function.comp_apply]
  rw [integral_exp_neg_mul_generationSize_div hμ hm0 ht,
    integral_exp_neg_mul_generationSize_div hμ hm0 (mul_nonneg hm0.le ht),
    Function.iterate_succ_apply']
  have e : -(m * t) / m ^ (n + 1) = -t / m ^ n := by
    rw [pow_succ]
    field_simp
  rw [e]

end Laplace

section Identification

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {p : ℕ → ℝ} {m w : ℝ}

/-- Under a finite mean `m > 0`, the limit `W` of `Z n / m ^ n` is almost surely nonnegative. -/
theorem ae_nonneg_limitProcess_generationSize_div (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) :
    ∀ᵐ ω ∂(offspringArrayLaw μ), 0 ≤ filtration.limitProcess
      (fun n ω => (generationSize n ω : ℝ) / m ^ n) (offspringArrayLaw μ) ω := by
  filter_upwards [ae_tendsto_generationSize_div μ hμ hm hm0.ne'] with ω hω
  exact ge_of_tendsto' hω fun n => div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm0.le n)

/-- Under a finite mean `m > 0`, the Laplace transform `𝔼[exp (-t W)]` tends to `ℙ(W = 0)` as
`t → ∞`. Here `W` is the limit of `Z n / m ^ n`. -/
theorem tendsto_integral_exp_neg_mul_limitProcess_atTop (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm0 : 0 < m) :
    Tendsto (fun t : ℝ => ∫ ω, Real.exp (-t * filtration.limitProcess
        (fun n ω => (generationSize n ω : ℝ) / m ^ n) (offspringArrayLaw μ) ω)
        ∂(offspringArrayLaw μ)) atTop
      (𝓝 ((offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (generationSize n ω : ℝ) / m ^ n) (offspringArrayLaw μ) ω = 0})) := by
  set W := filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
    (offspringArrayLaw μ)
  have hWm : Measurable W := Filtration.stronglyMeasurable_limit_process'.measurable
  have hZ : MeasurableSet {ω | W ω = 0} := hWm (measurableSet_singleton 0)
  have hW0 : ∀ᵐ ω ∂(offspringArrayLaw μ), 0 ≤ W ω :=
    ae_nonneg_limitProcess_generationSize_div hμ hm hm0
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

/-- **Kesten–Stigum under finite variance, the null set of the limit**: at mean `m > 1` and finite
second factorial moment, `ℙ(W = 0) = extinctionProb p`, as a fixed point of the generating function
other than `1`. Here `p` is the offspring law and `W` the limit of `Z n / m ^ n`. -/
theorem measure_limitProcess_generationSize_div_eq_zero (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (hm1 : 1 < m) :
    offspringArrayLaw μ {ω | filtration.limitProcess
      (fun n ω => (generationSize n ω : ℝ) / m ^ n) (offspringArrayLaw μ) ω = 0} =
      ENNReal.ofReal (extinctionProb p) := by
  have hm0 : 0 < m := by linarith
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  set W := filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
    (offspringArrayLaw μ)
  set ψ := (offspringArrayLaw μ).real {ω | W ω = 0}
  have hWm : Measurable W := Filtration.stronglyMeasurable_limit_process'.measurable
  have hψ : ψ ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hW0 : ∀ᵐ ω ∂(offspringArrayLaw μ), 0 ≤ W ω :=
    ae_nonneg_limitProcess_generationSize_div hμ hm hm0
  have hφ : ∀ t : ℝ, 0 ≤ t →
      ∫ ω, Real.exp (-t * W ω) ∂(offspringArrayLaw μ) ∈ Set.Icc (0 : ℝ) 1 := fun t ht => by
    refine ⟨integral_nonneg fun ω => (Real.exp_pos _).le, ?_⟩
    have hb := norm_integral_le_of_norm_le_const (μ := offspringArrayLaw μ) (C := 1)
      (f := fun ω => Real.exp (-t * W ω)) (by
        filter_upwards [hW0] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
        exact mul_nonneg ht hω)
    rw [probReal_univ, mul_one] at hb
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)
  have hT := tendsto_integral_exp_neg_mul_limitProcess_atTop hμ hm hm0
  have hA := hT.comp (tendsto_id.const_mul_atTop hm0)
  have hC := ((continuousOn_genFun hp hp1) _ hψ).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hT, (eventually_ge_atTop 0).mono fun t ht => hφ t ht⟩)
  have hfix : genFun p ψ = ψ := by
    refine tendsto_nhds_unique hC (hA.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact integral_exp_neg_mul_limitProcess_mul hμ hm hm0 ht
  have hψ1 : ψ < 1 := by
    refine lt_of_le_of_ne hψ.2 fun h1 => ?_
    have hZ : MeasurableSet {ω | W ω = 0} := hWm (measurableSet_singleton 0)
    have h1' : offspringArrayLaw μ {ω | W ω = 0} = 1 := by
      rw [← ofReal_measureReal]
      exact (congrArg ENNReal.ofReal h1).trans ENNReal.ofReal_one
    have hae : W =ᵐ[offspringArrayLaw μ] 0 := by
      rw [EventuallyEq, ae_iff]
      exact (prob_compl_eq_zero_iff hZ).2 h1'
    have h := integral_limitProcess_generationSize_div hμ hm hw hm1
    rw [integral_congr_ae hae] at h
    simp at h
  have hq := eq_extinctionProb_of_genFun_eq hp hp1 hm hm1 ⟨hψ.1, hψ1⟩ hfix
  rw [← ofReal_measureReal, ← hq]

/-- **Kesten–Stigum under finite variance, `{W > 0}` is survival**: at mean `m > 1` and finite
second factorial moment, the event `{W > 0}` equals the survival event `{∀ n, Z n > 0}` up to a null
set. Here `W` is the limit of `Z n / m ^ n`. -/
theorem setOf_limitProcess_generationSize_div_pos_ae_eq (hμ : ∀ k, μ.real {k} = p k)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m)
    (hw : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) w) (hm1 : 1 < m) :
    {ω | 0 < filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
      (offspringArrayLaw μ) ω} =ᵐ[offspringArrayLaw μ] {ω | ∀ n, 0 < generationSize n ω} := by
  have hm0 : 0 < m := by linarith
  set W := filtration.limitProcess (fun n ω => (generationSize n ω : ℝ) / m ^ n)
    (offspringArrayLaw μ)
  have hW0 : ∀ᵐ ω ∂(offspringArrayLaw μ), 0 ≤ W ω :=
    ae_nonneg_limitProcess_generationSize_div hμ hm hm0
  have hlim : ∀ᵐ ω ∂(offspringArrayLaw μ),
      Tendsto (fun n => (generationSize n ω : ℝ) / m ^ n) atTop (𝓝 (W ω)) :=
    ae_tendsto_generationSize_div μ hμ hm hm0.ne'
  have hE : MeasurableSet {ω | ∃ n, generationSize n ω = 0} := by
    rw [show {ω | ∃ n, generationSize n ω = 0} = ⋃ n, {ω | generationSize n ω = 0} by
      ext; simp]
    exact MeasurableSet.iUnion fun n => measurable_generationSize n (measurableSet_singleton 0)
  have hsub : {ω | ∃ n, generationSize n ω = 0} ≤ᵐ[offspringArrayLaw μ] {ω | W ω = 0} := by
    filter_upwards [hlim] with ω hω hex
    obtain ⟨n, hn⟩ := hex
    refine tendsto_nhds_unique hω (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with k hk
    have : generationSize k ω = 0 := monotone_setOf_generationSize_eq_zero hk hn
    simp [this]
  have heq := ae_eq_of_ae_subset_of_measure_ge hsub
    (by rw [measure_limitProcess_generationSize_div_eq_zero hμ hm hw hm1,
      measure_exists_generationSize_eq_zero μ hμ]) hE.nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [heq, hW0] with ω h1 h2
  have h1' : (∃ n, generationSize n ω = 0) ↔ W ω = 0 := Iff.of_eq h1
  refine propext ⟨?_, ?_⟩
  · intro hpos n
    change 0 < W ω at hpos
    by_contra hn
    exact hpos.ne' (h1'.1 ⟨n, Nat.eq_zero_of_not_pos hn⟩)
  · intro hall
    change ∀ n, 0 < generationSize n ω at hall
    change 0 < W ω
    refine lt_of_le_of_ne h2 fun h0 => ?_
    obtain ⟨n, hn⟩ := h1'.2 h0.symm
    exact (hall n).ne' hn

end Identification

end GaltonWatson
