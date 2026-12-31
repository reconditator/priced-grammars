/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.SampleMaximum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The largest of `N` draws of a real variable with a power tail

Let `X` be a real function on a probability space with discrete events, and let `x ^ a P(X > x) → c`
as the real `x` tends to infinity, with `a, c > 0`. Then the largest value of
`X` over `N` independent draws, divided by `N ^ {1/a}`, converges in law to the Fréchet law of
shape `a` with constant `c`.

## Main definitions

* `ProbabilityTheory.realSampleMax` — the largest value of a real function over a sample.

## Main results

* `ProbabilityTheory.tendsto_cdf_realSampleMax` — the convergence of the distribution functions at
  every real point.

## Modeling decisions

* The largest value over the empty sample is `0`.
* Convergence in law is stated as convergence of the distribution functions at every real point,
  with the limit `ProbabilityTheory.cdf_frechetMeasure`.
* No sign of `X` is asked.

## Scope

* The tail is a power with a constant limit; no slowly varying factor is treated, and no rate is
  stated. For a function with values in the natural numbers see
  `ProbabilityTheory.tendsto_cdf_sampleMax`.

## References

* B. Gnedenko, *Sur la distribution limite du terme maximum d'une série aléatoire*, Ann. of Math.
  44 (1943), 423–453.

## Tags

extreme value, sample maximum, Fréchet law
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace ProbabilityTheory

/-- The largest value of `X` over a sample of size `N`; `0` for `N = 0`. -/
def realSampleMax {T : Type*} (X : T → ℝ) (N : ℕ) (ω : Fin N → T) : ℝ := ⨆ i, X (ω i)

/-- The largest value is at most `y ≥ 0` exactly when every value is. -/
theorem realSampleMax_le_iff {T : Type*} {X : T → ℝ} {N : ℕ} {ω : Fin N → T} {y : ℝ}
    (hy : 0 ≤ y) : realSampleMax X N ω ≤ y ↔ ∀ i, X (ω i) ≤ y :=
  ⟨fun h i => (le_ciSup (Set.finite_range _).bddAbove i).trans h, fun h => Real.iSup_le h hy⟩

variable {T : Type*} [MeasurableSpace T] [DiscreteMeasurableSpace T] (μ : Measure T)
  [IsProbabilityMeasure μ] (X : T → ℝ)

omit [IsProbabilityMeasure μ] in
/-- The largest of `N` draws is measurable. -/
theorem measurable_realSampleMax (N : ℕ) : Measurable (realSampleMax X N) :=
  Measurable.iSup fun i => (Measurable.of_discrete (f := X)).comp (measurable_pi_apply i)

/-- The largest of `N` independent draws is at most `y` with probability `(1 − μ (X > y)) ^ N`. Here
`0 ≤ y` and `μ` is a probability law. -/
theorem measureReal_realSampleMax_le {y : ℝ} (hy : 0 ≤ y) (N : ℕ) :
    (Measure.pi fun _ : Fin N => μ).real {ω | realSampleMax X N ω ≤ y} =
      (1 - μ.real {t | y < X t}) ^ N := by
  have h : {ω : Fin N → T | realSampleMax X N ω ≤ y} = Set.pi Set.univ fun _ => {t | X t ≤ y} := by
    ext ω; simp [realSampleMax_le_iff hy]
  have h2 : {t | X t ≤ y} = {t | y < X t}ᶜ := by ext t; simp
  rw [h, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def, h2,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete]

variable {a c : ℝ}

/-- Under a tail `c x ^ {−a}` the largest of `N` draws is at most `x N ^ {1/a}` with probability
tending to `exp (−c x ^ {−a})`. Here `a > 0`, `x > 0` and the draws are independent with the
probability law `μ`. -/
theorem tendsto_measureReal_realSampleMax_le (ha : 0 < a)
    (hc : Tendsto (fun x : ℝ => x ^ a * μ.real {t | x < X t}) atTop (𝓝 c)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N => μ).real
      {ω | realSampleMax X N ω ≤ x * (N : ℝ) ^ (1 / a)}) atTop
      (𝓝 (Real.exp (-(c * x ^ (-a))))) := by
  have hNa : Tendsto (fun N : ℕ => x * (N : ℝ) ^ (1 / a)) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hx
  have hmain : Tendsto (fun N : ℕ => (N : ℝ) * (-μ.real {t | x * (N : ℝ) ^ (1 / a) < X t})) atTop
      (𝓝 (-(c * x ^ (-a)))) := by
    refine ((hc.comp hNa).mul_const (x ^ (-a))).neg.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp_apply]
    rw [Real.mul_rpow hx.le (by positivity), ← Real.rpow_mul hN0.le, one_div_mul_cancel ha.ne',
      Real.rpow_one, Real.rpow_neg hx.le]
    have := (Real.rpow_pos_of_pos hx a).ne'
    field_simp
  refine (Real.tendsto_one_add_pow_exp_of_tendsto hmain).congr fun N => ?_
  rw [measureReal_realSampleMax_le μ X (by positivity)]
  ring

/-- Under a tail `c x ^ {−a}` with `c > 0` the largest of `N` draws is at most `0` with probability
tending to zero. Here `a > 0` and the draws are independent with the probability law `μ`. -/
theorem tendsto_measureReal_realSampleMax_le_zero (ha : 0 < a) (hc0 : 0 < c)
    (hc : Tendsto (fun x : ℝ => x ^ a * μ.real {t | x < X t}) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N => μ).real
      {ω | realSampleMax X N ω ≤ 0}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => Real.exp (-(c * x ^ (-a)))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 ha)).const_mul_atTop hc0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hxε, hx⟩ := ((hlim.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  have hx0 : (0 : ℝ) < x := hx
  filter_upwards [(tendsto_measureReal_realSampleMax_le μ X ha hc hx0).eventually
    (gt_mem_nhds hxε)] with N h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono fun ω (hω : realSampleMax X N ω ≤ 0) =>
    hω.trans (by positivity : 0 ≤ x * (N : ℝ) ^ (1 / a))).trans_lt h1

/-- **The largest of `N` draws of a real variable with a tail `c x ^ {−a}`, over `N ^ {1/a}`,
converges in law to the Fréchet law**: the distribution functions converge at every real `x`. Here
`a, c > 0` and the draws are independent with the probability law `μ`. -/
theorem tendsto_cdf_realSampleMax (ha : 0 < a) (hc0 : 0 < c)
    (hc : Tendsto (fun x : ℝ => x ^ a * μ.real {t | x < X t}) atTop (𝓝 c)) (x : ℝ) :
    Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N => μ).map
      fun ω => realSampleMax X N ω / (N : ℝ) ^ (1 / a)) x) atTop
      (𝓝 (cdf (frechetMeasure a c) x)) := by
  have hmeas : ∀ N : ℕ, Measurable fun ω : Fin N → T => realSampleMax X N ω / (N : ℝ) ^ (1 / a) :=
    fun N => (measurable_realSampleMax X N).div_const _
  have hcdf : ∀ N : ℕ, 0 < N → cdf ((Measure.pi fun _ : Fin N => μ).map
      fun ω => realSampleMax X N ω / (N : ℝ) ^ (1 / a)) x =
        (Measure.pi fun _ : Fin N => μ).real
          {ω | realSampleMax X N ω ≤ x * (N : ℝ) ^ (1 / a)} := fun N hN => by
    have := Measure.isProbabilityMeasure_map (μ := Measure.pi fun _ : Fin N => μ)
      (hmeas N).aemeasurable
    rw [cdf_eq_real, map_measureReal_apply (hmeas N) measurableSet_Iic]
    congr 1
    ext ω
    have h : (0 : ℝ) < (N : ℝ) ^ (1 / a) := by positivity
    exact div_le_iff₀ h
  rw [cdf_frechetMeasure ha hc0]
  split_ifs with hx
  · refine (tendsto_measureReal_realSampleMax_le μ X ha hc hx).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [hcdf N hN]
  · refine squeeze_zero' (Eventually.of_forall fun N => cdf_nonneg _ _) ?_
      (tendsto_measureReal_realSampleMax_le_zero μ X ha hc0 hc)
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [hcdf N hN]
    refine measureReal_mono fun ω (hω : realSampleMax X N ω ≤ x * (N : ℝ) ^ (1 / a)) =>
      show realSampleMax X N ω ≤ 0 from hω.trans ?_
    exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hx) (by positivity)

end ProbabilityTheory
