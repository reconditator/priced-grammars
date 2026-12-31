/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The continuity theorem for Laplace transforms on `[0, ∞)`

A sequence of probability measures on `[0, ∞)` converges weakly to a probability measure `μ₀` as
soon as its Laplace transforms `t ↦ ∫ exp (-t x) dμ n` converge at every `t > 0` to the Laplace
transform of `μ₀`; conversely weak convergence gives convergence of the Laplace transforms. The
theorem is stated for laws on `ℝ≥0` and for laws on `ℝ` that give full mass to `[0, ∞)`, with the
convergence of the tails `μ n (x, ∞)` at every point `x` that is not an atom of `μ₀`. Elementary
bounds on the Laplace transform of a nonnegative real random variable are stated alongside.

## Main results

* `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul` — **the continuity
  theorem** on `ℝ≥0`: for probability measures `μ n`, `μ₀` on `ℝ≥0`, if
  `∫ exp (-t x) dμ n → ∫ exp (-t x) dμ₀` for every `t > 0`, then `μ n → μ₀` weakly.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_integral_exp_neg_mul` — the same as an
  equivalence.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg` and
  `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_integral_exp_neg_mul_of_ae_nonneg` — the
  same for probability measures on `ℝ` with `0 ≤ x` almost everywhere for every `μ n` and `μ₀`.
* `MeasureTheory.ProbabilityMeasure.tendsto_measure_Ioi_of_tendsto_integral_exp_neg_mul` — under
  the hypotheses on `ℝ`, `μ n (x, ∞) → μ₀ (x, ∞)` at every `x` with `μ₀ {x} = 0`.
* `MeasureTheory.isTightMeasureSet_range_of_tendsto_integral_exp_neg_mul` — tightness: a sequence
  of probability measures on `ℝ≥0` whose Laplace transforms converge at every `t > 0` to a limit
  `L` with `L t → 1` as `t → 0⁺` is tight (`L` need not be a Laplace transform).
* `MeasureTheory.mul_measureReal_Ioi_le_one_sub_integral_exp_neg_mul` — the tail bound
  `(1 - exp (-t R)) μ (R, ∞) ≤ 1 - ∫ exp (-t x) dμ` for a probability measure on `ℝ≥0`, `t ≥ 0`.
* Supporting statements: `MeasureTheory.exists_boundedContinuousFunction_exp_neg_mul`,
  `MeasureTheory.integrable_exp_neg_mul`, `MeasureTheory.tendsto_measureReal_Ioi_atTop` (the tail
  of a finite measure on `ℝ≥0` tends to `0`) and
  `MeasureTheory.tendsto_integral_exp_neg_mul_nhdsGT_zero` (the Laplace transform of a
  probability measure on `ℝ≥0` tends to `1` as `t → 0⁺`).
* `ProbabilityTheory.one_sub_integral_exp_neg_mul_le`,
  `ProbabilityTheory.mul_one_sub_integral_exp_neg_mul_le`,
  `ProbabilityTheory.integral_exp_neg_mul_lt_one` — for a real random variable `X ≥ 0` almost
  surely under a probability measure: `1 - 𝔼[exp (-t X)] ≤ t 𝔼 X` (`X` integrable, `t ≥ 0`),
  `l (1 - 𝔼[exp (-t X)]) ≤ 1 - 𝔼[exp (-l t X)]` (`X` almost everywhere measurable, `l ∈ [0, 1]`,
  `t ≥ 0`), and `𝔼[exp (-t X)] < 1` when `t > 0` and `X` is not almost surely `0`;
  `ProbabilityTheory.integrable_exp_neg_mul_of_ae_nonneg` is the integrability of `exp (-t X)` for
  `t ≥ 0`.

## Modeling decisions

* The core theorem is about `ProbabilityMeasure ℝ≥0` with the topology of weak convergence
  (convergence in distribution): `ℝ≥0` is Polish and proper, and `x ↦ exp (-t x)` is a bounded
  continuous function on it for every `t ≥ 0`. Laws on `ℝ` carried by `[0, ∞)` (the hypothesis
  `∀ᵐ x ∂μ, 0 ≤ x`) are reduced to it by pushing forward along `Real.toNNReal` and back along the
  coercion; for such laws both pushforwards are inverse to each other, so the two forms say the
  same thing.
* The Laplace transform at `t` is the Bochner integral `∫ x, Real.exp (-t * x) ∂μ`. Only `t > 0`
  is assumed; at `t = 0` both sides equal `1`.
* The bounds on a random variable `X : Ω → ℝ` are stated on its own probability space, with the
  Laplace transform `∫ ω, Real.exp (-t * X ω) ∂P` and nonnegativity as `0 ≤ᵐ[P] X`.
* The limit is assumed to be the Laplace transform of a given probability measure `μ₀`. The
  tightness statement only needs a limit function `L` with `L t → 1` as `t → 0⁺`.
* Sequences are indexed by `ℕ` with the filter `atTop`, as in Mathlib's Lévy continuity theorem
  `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun`.
* Tails are stated in the `ℝ≥0`-valued form `μ n (Ioi x)` of `MeasureTheory.ProbabilityMeasure`
  and the continuity point as `μ₀ {x} = 0`.

## Scope

* The existence half of the classical theorem — if the Laplace transforms converge to a function
  `L` with `L t → 1` as `t → 0⁺`, then `L` is the Laplace transform of a probability measure — is
  not stated; only the tightness it rests on is.
* Uniqueness of a law on `[0, ∞)` given its Laplace transform is not stated as a separate
  theorem (it follows from the continuity theorem applied to a constant sequence).
* Only sequences indexed by `ℕ`; general filters and nets are not covered. Only laws on the
  half-line in one dimension; multivariate Laplace transforms are not covered.
* Tails converge at non-atoms of the limit only; uniform convergence of the distribution
  functions for a continuous limit is not stated.

## Implementation notes

Tightness comes from the tail bound at a small `t > 0`; the limit is then identified by Mathlib's
`MeasureTheory.ProbabilityMeasure.tendsto_of_tight_of_separatesPoints`, applied to the star
subalgebra generated by the functions `x ↦ exp (-t x)`, `t ≥ 0`, whose elements are linear
combinations of such exponentials (they are closed under products) and which separates points.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd ed.,
  Wiley, 1971, chapter XIII, section 1, Theorem 2.

## Tags

Laplace transform, continuity theorem, weak convergence, convergence in distribution, tightness
-/

@[expose] public section

noncomputable section

open Filter Set Topology NNReal BoundedContinuousFunction
open scoped ENNReal

namespace MeasureTheory

/-- On `[0, ∞)`, `x ↦ exp (-t x)` is a bounded continuous function for `t ≥ 0`. -/
theorem exists_boundedContinuousFunction_exp_neg_mul {t : ℝ} (ht : 0 ≤ t) :
    ∃ f : ℝ≥0 →ᵇ ℝ, ⇑f = fun x : ℝ≥0 ↦ Real.exp (-t * x) := by
  refine ⟨.ofNormedAddCommGroup (fun x : ℝ≥0 ↦ Real.exp (-t * x)) (by fun_prop) 1
    fun x ↦ ?_, rfl⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have := mul_nonneg ht x.coe_nonneg
  linarith

/-- For `t ≥ 0`, `x ↦ exp (-t x)` is integrable for every finite measure on `[0, ∞)`. -/
theorem integrable_exp_neg_mul (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ≥0 ↦ Real.exp (-t * x)) μ := by
  obtain ⟨f, hf⟩ := exists_boundedContinuousFunction_exp_neg_mul ht
  exact hf ▸ f.integrable μ

/-- **The tail bound of a Laplace transform**: for a probability measure `μ` on `[0, ∞)`,
`t ≥ 0` and `R ≥ 0`, `(1 - exp (-t R)) μ (R, ∞) ≤ 1 - ∫ exp (-t x) dμ`. -/
theorem mul_measureReal_Ioi_le_one_sub_integral_exp_neg_mul (μ : Measure ℝ≥0)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) (R : ℝ≥0) :
    (1 - Real.exp (-t * R)) * μ.real (Ioi R) ≤ 1 - ∫ x, Real.exp (-t * x) ∂μ := by
  have hint := integrable_exp_neg_mul μ ht
  have h1 : 1 - ∫ x, Real.exp (-t * x) ∂μ = ∫ x, (1 - Real.exp (-t * x)) ∂μ := by
    rw [integral_sub (integrable_const 1) hint]
    simp
  rw [h1, mul_comm, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ioi]
  refine integral_mono ((integrable_const _).indicator measurableSet_Ioi)
    ((integrable_const 1).sub hint) fun x ↦ ?_
  by_cases hx : x ∈ Ioi R
  · rw [indicator_of_mem hx]
    have : (R : ℝ) ≤ x := le_of_lt (by exact_mod_cast hx)
    have : Real.exp (-t * x) ≤ Real.exp (-t * R) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  · rw [indicator_of_notMem hx]
    have : Real.exp (-t * x) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg ht x.coe_nonneg
      linarith)
    linarith

/-- The tail `μ (R, ∞)` of a finite measure on `[0, ∞)` tends to `0` as `R → ∞`. -/
theorem tendsto_measureReal_Ioi_atTop (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Tendsto (fun R : ℝ≥0 ↦ μ.real (Ioi R)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun R : ℝ≥0 ↦ Ioi R)
    (fun _ ↦ measurableSet_Ioi.nullMeasurableSet) (fun _ _ hab ↦ Ioi_subset_Ioi hab)
    ⟨0, measure_ne_top _ _⟩
  have he : (⋂ R : ℝ≥0, Ioi R) = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ lt_irrefl x (mem_iInter.1 hx x)
  rw [he, measure_empty] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- **Tightness from the Laplace transforms**: a sequence of probability measures on `[0, ∞)`
whose Laplace transforms converge at every `t > 0` to a limit `L` with `L t → 1` as `t → 0⁺`
is tight. -/
theorem isTightMeasureSet_range_of_tendsto_integral_exp_neg_mul {μ : ℕ → Measure ℝ≥0}
    [∀ n, IsProbabilityMeasure (μ n)] {L : ℝ → ℝ} (hL : Tendsto L (𝓝[>] 0) (𝓝 1))
    (h : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ ∫ x, Real.exp (-t * x) ∂(μ n)) atTop (𝓝 (L t))) :
    IsTightMeasureSet (Set.range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, -, hδpos, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  rw [ENNReal.ofReal_pos] at hδpos
  obtain ⟨t, ht1, ht⟩ : ∃ t, L t ∈ Metric.ball 1 (δ / 4) ∧ 0 < t :=
    ((hL.eventually (Metric.ball_mem_nhds 1 (by positivity))).and self_mem_nhdsWithin).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((h t ht).eventually (Metric.ball_mem_nhds (L t) (by positivity : 0 < δ / 4)))
  have hR1 : ∀ᶠ R : ℝ≥0 in atTop, Real.exp (-t * R) ≤ 1 / 2 := by
    have hlim : Tendsto (fun R : ℝ≥0 ↦ Real.exp (-t * R)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop ht)
      refine this.congr fun R ↦ ?_
      simp [neg_mul]
    exact hlim.eventually (ge_mem_nhds (by norm_num))
  have htail : ∀ n ∈ Finset.range N, ∀ᶠ R : ℝ≥0 in atTop, (μ n).real (Ioi R) ≤ δ :=
    fun n _ ↦ (tendsto_measureReal_Ioi_atTop (μ n)).eventually (ge_mem_nhds hδpos)
  obtain ⟨R, hRN, hR⟩ := (((eventually_all_finset _).2 htail).and hR1).exists
  refine ⟨Icc 0 R, isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hc : (Icc 0 R)ᶜ = Ioi R := by
    ext x
    simp [not_le]
  rw [hc, ← ofReal_measureReal]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hδε.le
  by_cases hn : n < N
  · exact hRN n (Finset.mem_range.2 hn)
  · have hb := mul_measureReal_Ioi_le_one_sub_integral_exp_neg_mul (μ n) ht.le R
    have hn' := hN n (not_lt.1 hn)
    rw [Real.dist_eq, abs_lt] at hn'
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht1
    have hm : 0 ≤ (μ n).real (Ioi R) := measureReal_nonneg
    nlinarith [mul_nonneg (sub_nonneg.2 hR) hm]

/-- The Laplace transform of a probability measure on `[0, ∞)` tends to `1` as `t → 0⁺`. -/
theorem tendsto_integral_exp_neg_mul_nhdsGT_zero (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] :
    Tendsto (fun t : ℝ ↦ ∫ x, Real.exp (-t * x) ∂μ) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[>] (0 : ℝ))
    (F := fun t (x : ℝ≥0) ↦ Real.exp (-t * x)) (f := fun x ↦ Real.exp (-0 * x)) (fun _ ↦ 1)
    (Eventually.of_forall fun t ↦ by fun_prop) ?_ (integrable_const 1) ?_
  · simpa using h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := mul_nonneg (le_of_lt ht) x.coe_nonneg
    linarith
  · exact ae_of_all _ fun x ↦
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t * x)).tendsto 0).mono_left
        nhdsWithin_le_nhds

namespace ProbabilityMeasure

/-- **The continuity theorem for Laplace transforms** on `[0, ∞)`: if the Laplace transforms of
probability measures `μ n` on `ℝ≥0` converge at every `t > 0` to the Laplace transform of a
probability measure `μ₀`, then `μ n → μ₀` weakly. -/
theorem tendsto_of_tendsto_integral_exp_neg_mul {μ : ℕ → ProbabilityMeasure ℝ≥0}
    {μ₀ : ProbabilityMeasure ℝ≥0}
    (h : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ ∫ x, Real.exp (-t * x) ∂(μ n : Measure ℝ≥0)) atTop
      (𝓝 (∫ x, Real.exp (-t * x) ∂(μ₀ : Measure ℝ≥0)))) :
    Tendsto μ atTop (𝓝 μ₀) := by
  have h_tight : IsTightMeasureSet {(μ n : Measure ℝ≥0) | n} :=
    isTightMeasureSet_range_of_tendsto_integral_exp_neg_mul
      (tendsto_integral_exp_neg_mul_nhdsGT_zero (μ₀ : Measure ℝ≥0)) h
  set S : Set (ℝ≥0 →ᵇ ℝ) := {f | ∃ t : ℝ, 0 ≤ t ∧ ⇑f = fun x : ℝ≥0 ↦ Real.exp (-t * x)}
    with hSdef
  have hS : ∀ f ∈ S ∪ star S, f ∈ S := by
    rintro f (hf | hf)
    · exact hf
    · obtain ⟨t, ht, hft⟩ := hf
      refine ⟨t, ht, funext fun x ↦ ?_⟩
      have := congrFun hft x
      simpa using this
  have hclosure : ∀ f ∈ Submonoid.closure (S ∪ star S), f ∈ S := by
    intro f hf
    induction hf using Submonoid.closure_induction with
    | mem f hf => exact hS f hf
    | one => exact ⟨0, le_rfl, funext fun x ↦ by simp⟩
    | mul f g _ _ hf hg =>
      obtain ⟨s, hs, hfs⟩ := hf
      obtain ⟨t, ht, hgt⟩ := hg
      refine ⟨s + t, add_nonneg hs ht, funext fun x ↦ ?_⟩
      rw [coe_mul, Pi.mul_apply, hfs, hgt, ← Real.exp_add]
      ring_nf
  have hmem : ∀ g ∈ StarAlgebra.adjoin ℝ S, Tendsto (fun n ↦ ∫ x, g x ∂(μ n : Measure ℝ≥0))
      atTop (𝓝 (∫ x, g x ∂(μ₀ : Measure ℝ≥0))) := by
    intro g hg
    have hg' : g ∈ Submodule.span ℝ (Submonoid.closure (S ∪ star S) : Set (ℝ≥0 →ᵇ ℝ)) := by
      rw [← Algebra.adjoin_eq_span]
      exact hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨t, ht, hft⟩ := hclosure f hf
      rcases ht.eq_or_lt with rfl | ht
      · simp [hft]
      · simpa [hft] using h t ht
    | zero => simp
    | add f g _ _ hf hg =>
      simpa [integral_add (f.integrable _) (g.integrable _)] using hf.add hg
    | smul c f _ hf => simpa [integral_const_mul] using hf.const_mul c
  refine tendsto_of_tight_of_separatesPoints ℝ h_tight (A := StarAlgebra.adjoin ℝ S) ?_ hmem
  intro x y hxy
  obtain ⟨f, hf⟩ := exists_boundedContinuousFunction_exp_neg_mul zero_le_one
  refine ⟨f, ⟨toContinuousMapStarₐ ℝ f, StarSubalgebra.mem_map.2
    ⟨f, StarAlgebra.subset_adjoin ℝ S ⟨1, zero_le_one, hf⟩, rfl⟩, rfl⟩, ?_⟩
  rw [hf]
  intro hxy'
  refine hxy (NNReal.coe_injective ?_)
  simpa using Real.exp_injective hxy'

/-- **The continuity theorem for Laplace transforms** on `[0, ∞)`, as an equivalence: probability
measures `μ n` on `ℝ≥0` converge weakly to `μ₀` if and only if their Laplace transforms converge
to that of `μ₀` at every `t > 0`. -/
theorem tendsto_iff_tendsto_integral_exp_neg_mul {μ : ℕ → ProbabilityMeasure ℝ≥0}
    {μ₀ : ProbabilityMeasure ℝ≥0} :
    Tendsto μ atTop (𝓝 μ₀) ↔
      ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ ∫ x, Real.exp (-t * x) ∂(μ n : Measure ℝ≥0)) atTop
        (𝓝 (∫ x, Real.exp (-t * x) ∂(μ₀ : Measure ℝ≥0))) := by
  refine ⟨fun hμ t ht ↦ ?_, tendsto_of_tendsto_integral_exp_neg_mul⟩
  obtain ⟨f, hf⟩ := exists_boundedContinuousFunction_exp_neg_mul ht.le
  simpa [hf] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ f

/-- **The continuity theorem for Laplace transforms** for laws on `ℝ` carried by `[0, ∞)`: if
probability measures `μ n` and `μ₀` on `ℝ` give full mass to `[0, ∞)` and the Laplace transforms
of the `μ n` converge to that of `μ₀` at every `t > 0`, then `μ n → μ₀` weakly. -/
theorem tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg {μ : ℕ → ProbabilityMeasure ℝ}
    {μ₀ : ProbabilityMeasure ℝ} (hμ : ∀ n, ∀ᵐ x ∂(μ n : Measure ℝ), 0 ≤ x)
    (hμ₀ : ∀ᵐ x ∂(μ₀ : Measure ℝ), 0 ≤ x)
    (h : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ ∫ x, Real.exp (-t * x) ∂(μ n : Measure ℝ)) atTop
      (𝓝 (∫ x, Real.exp (-t * x) ∂(μ₀ : Measure ℝ)))) :
    Tendsto μ atTop (𝓝 μ₀) := by
  have hm : Measurable Real.toNNReal := measurable_real_toNNReal
  have hback : ∀ ν : ProbabilityMeasure ℝ, (∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) →
      (ν.map hm.aemeasurable).map NNReal.continuous_coe.measurable.aemeasurable = ν := by
    intro ν hν
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map NNReal.continuous_coe.measurable hm]
    conv_rhs => rw [← Measure.map_id (μ := (ν : Measure ℝ))]
    refine Measure.map_congr ?_
    filter_upwards [hν] with x hx
    simp [Real.coe_toNNReal _ hx]
  have hlap : ∀ ν : ProbabilityMeasure ℝ, (∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) → ∀ t : ℝ,
      ∫ x, Real.exp (-t * x) ∂((ν.map hm.aemeasurable : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) =
        ∫ x, Real.exp (-t * x) ∂(ν : Measure ℝ) := by
    intro ν hν t
    rw [ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae ?_
    filter_upwards [hν] with x hx
    simp [Real.coe_toNNReal _ hx]
  have hlim := tendsto_of_tendsto_integral_exp_neg_mul (μ := fun n ↦ (μ n).map hm.aemeasurable)
    (μ₀ := μ₀.map hm.aemeasurable) fun t ht ↦ by
      simpa only [hlap _ (hμ _), hlap _ hμ₀] using h t ht
  have h2 := tendsto_map_of_tendsto_of_continuous _ _ hlim NNReal.continuous_coe
  simpa only [hback _ (hμ _), hback _ hμ₀] using h2

/-- **The continuity theorem for Laplace transforms** for laws on `ℝ` carried by `[0, ∞)`, as an
equivalence: for probability measures `μ n` and `μ₀` on `ℝ` giving full mass to `[0, ∞)`,
`μ n → μ₀` weakly if and only if the Laplace transforms converge at every `t > 0`. -/
theorem tendsto_iff_tendsto_integral_exp_neg_mul_of_ae_nonneg {μ : ℕ → ProbabilityMeasure ℝ}
    {μ₀ : ProbabilityMeasure ℝ} (hμ : ∀ n, ∀ᵐ x ∂(μ n : Measure ℝ), 0 ≤ x)
    (hμ₀ : ∀ᵐ x ∂(μ₀ : Measure ℝ), 0 ≤ x) :
    Tendsto μ atTop (𝓝 μ₀) ↔
      ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ ∫ x, Real.exp (-t * x) ∂(μ n : Measure ℝ)) atTop
        (𝓝 (∫ x, Real.exp (-t * x) ∂(μ₀ : Measure ℝ))) := by
  refine ⟨fun hlim t ht ↦ ?_, tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg hμ hμ₀⟩
  obtain ⟨f, hf⟩ := exists_boundedContinuousFunction_exp_neg_mul ht.le
  set g : ℝ →ᵇ ℝ := f.compContinuous ⟨Real.toNNReal, continuous_real_toNNReal⟩
  have hg : ∀ ν : ProbabilityMeasure ℝ, (∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) →
      ∫ x, g x ∂(ν : Measure ℝ) = ∫ x, Real.exp (-t * x) ∂(ν : Measure ℝ) := by
    intro ν hν
    refine integral_congr_ae ?_
    filter_upwards [hν] with x hx
    simp [g, hf, Real.coe_toNNReal _ hx]
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim g
  simpa only [hg _ (hμ _), hg _ hμ₀] using this

/-- **Convergence of the tails at continuity points**: under the hypotheses of
`MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg`,
`μ n (x, ∞) → μ₀ (x, ∞)` at every `x` with `μ₀ {x} = 0`. -/
theorem tendsto_measure_Ioi_of_tendsto_integral_exp_neg_mul {μ : ℕ → ProbabilityMeasure ℝ}
    {μ₀ : ProbabilityMeasure ℝ} (hμ : ∀ n, ∀ᵐ x ∂(μ n : Measure ℝ), 0 ≤ x)
    (hμ₀ : ∀ᵐ x ∂(μ₀ : Measure ℝ), 0 ≤ x)
    (h : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ ∫ x, Real.exp (-t * x) ∂(μ n : Measure ℝ)) atTop
      (𝓝 (∫ x, Real.exp (-t * x) ∂(μ₀ : Measure ℝ)))) {x : ℝ} (hx : μ₀ {x} = 0) :
    Tendsto (fun n ↦ μ n (Ioi x)) atTop (𝓝 (μ₀ (Ioi x))) :=
  tendsto_measure_of_null_frontier_of_tendsto
    (tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg hμ hμ₀ h) (by rwa [frontier_Ioi])

end ProbabilityMeasure

end MeasureTheory

/-! ### Elementary bounds on the Laplace transform of a nonnegative variable -/

namespace ProbabilityTheory

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ}

/-- For `t ≥ 0`, `exp (-t X)` is integrable when `X ≥ 0` almost surely. -/
theorem integrable_exp_neg_mul_of_ae_nonneg (hXm : AEMeasurable X P) (hX : 0 ≤ᵐ[P] X) {t : ℝ}
    (ht : 0 ≤ t) : Integrable (fun ω ↦ Real.exp (-t * X ω)) P :=
  (integrable_const (1 : ℝ)).mono'
    (Real.measurable_exp.comp_aemeasurable (hXm.const_mul (-t))).aestronglyMeasurable (by
      filter_upwards [hX] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
      exact mul_nonneg ht hω)

/-- **The Laplace transform lies above its tangent at `0`**: for an integrable `X ≥ 0` and
`t ≥ 0`, `1 - 𝔼[exp (-t X)] ≤ t 𝔼[X]`. -/
theorem one_sub_integral_exp_neg_mul_le (hXi : Integrable X P) (hX : 0 ≤ᵐ[P] X) {t : ℝ}
    (ht : 0 ≤ t) : 1 - ∫ ω, Real.exp (-t * X ω) ∂P ≤ t * ∫ ω, X ω ∂P := by
  have h : ∫ ω, (1 - t * X ω) ∂P ≤ ∫ ω, Real.exp (-t * X ω) ∂P :=
    integral_mono ((integrable_const 1).sub (hXi.const_mul t))
      (integrable_exp_neg_mul_of_ae_nonneg hXi.aemeasurable hX ht) fun ω ↦ by
        have := Real.add_one_le_exp (-t * X ω)
        simp only
        linarith
  rw [integral_sub (integrable_const 1) (hXi.const_mul t), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  linarith

/-- **`1 - 𝔼[exp (-t X)]` is concave in `t`**: for `X ≥ 0`, `0 ≤ l ≤ 1` and `t ≥ 0`,
`l (1 - 𝔼[exp (-t X)]) ≤ 1 - 𝔼[exp (-l t X)]`. -/
theorem mul_one_sub_integral_exp_neg_mul_le (hXm : AEMeasurable X P) (hX : 0 ≤ᵐ[P] X)
    {l t : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (ht : 0 ≤ t) :
    l * (1 - ∫ ω, Real.exp (-t * X ω) ∂P) ≤ 1 - ∫ ω, Real.exp (-(l * t) * X ω) ∂P := by
  have hi := integrable_exp_neg_mul_of_ae_nonneg hXm hX ht
  have h : ∫ ω, Real.exp (-(l * t) * X ω) ∂P ≤
      ∫ ω, (l * Real.exp (-t * X ω) + (1 - l)) ∂P :=
    integral_mono (integrable_exp_neg_mul_of_ae_nonneg hXm hX (mul_nonneg hl0 ht))
      ((hi.const_mul l).add (integrable_const _)) fun ω ↦ by
        have := convexOn_exp.2 (Set.mem_univ (-t * X ω)) (Set.mem_univ 0) hl0
          (by linarith : 0 ≤ 1 - l) (by ring)
        simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at this
        calc Real.exp (-(l * t) * X ω) = Real.exp (l * (-t * X ω)) := by ring_nf
          _ ≤ l * Real.exp (-t * X ω) + (1 - l) := this
  rw [integral_add (hi.const_mul l) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  nlinarith

/-- For `X ≥ 0` not almost surely `0` and `t > 0`, `𝔼[exp (-t X)] < 1`. -/
theorem integral_exp_neg_mul_lt_one (hXm : AEMeasurable X P) (hX : 0 ≤ᵐ[P] X) {t : ℝ}
    (ht : 0 < t) (h : ¬X =ᵐ[P] 0) : ∫ ω, Real.exp (-t * X ω) ∂P < 1 := by
  have hi := integrable_exp_neg_mul_of_ae_nonneg hXm hX ht.le
  refine lt_of_le_of_ne ?_ fun h1 ↦ h ?_
  · calc ∫ ω, Real.exp (-t * X ω) ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
          integral_mono_ae hi (integrable_const 1) (by
            filter_upwards [hX] with ω hω
            rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
            exact mul_nonneg ht.le hω)
      _ = 1 := by simp
  · have hint : ∫ ω, (1 - Real.exp (-t * X ω)) ∂P = 0 := by
      rw [integral_sub (integrable_const 1) hi, h1]
      simp
    have hnn : 0 ≤ᵐ[P] fun ω ↦ 1 - Real.exp (-t * X ω) := by
      filter_upwards [hX] with ω hω
      rw [Pi.zero_apply, sub_nonneg, Real.exp_le_one_iff, neg_mul, neg_nonpos]
      exact mul_nonneg ht.le hω
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 1).sub hi)).1 hint
    filter_upwards [hae] with ω hω
    rw [Pi.zero_apply, sub_eq_zero] at hω
    rcases mul_eq_zero.1 ((Real.exp_eq_one_iff _).1 hω.symm) with h0 | h0
    · linarith
    · exact h0

end ProbabilityTheory
