/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# A weak limit of point masses on the reals is a point mass

If a probability measure `μ` on `ℝ` is the limit of the point masses at reals `x_k` in the sense of
test functions — `φ(x_k) → ∫ φ dμ` for every bounded continuous `φ` — then `μ` is a point mass
`δ_{x₀}`. The test function `1/(1 + y²)`, of positive integral, keeps the `x_k` in a compact
interval from some index on; a convergent subsequence gives `x₀`; and two finite measures with the
same integrals of bounded continuous functions are equal.

## Main results

* `MeasureTheory.ProbabilityMeasure.exists_eq_dirac_of_tendsto_apply` — under the hypothesis
  above, `μ = δ_{x₀}` for some real `x₀`.

## Modeling decisions

* The convergence is stated through bounded continuous test functions, which is the topology of
  weak convergence on `MeasureTheory.ProbabilityMeasure ℝ`; no topology is invoked beyond the
  hypothesis itself.

## Scope

Real line only.

## Tags

weak convergence, Dirac measure, point mass, tightness
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace MeasureTheory.ProbabilityMeasure

/-- **A weak limit of point masses is a point mass**: if `φ(x_k) → ∫ φ dμ` for every bounded
continuous `φ : ℝ → ℝ`, then `μ` is the point mass at some real `x₀`. -/
theorem exists_eq_dirac_of_tendsto_apply (μ : ProbabilityMeasure ℝ) {x : ℕ → ℝ}
    (h : ∀ φ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun k => φ (x k)) atTop (𝓝 (∫ y, φ y ∂(μ : Measure ℝ)))) :
    ∃ x₀ : ℝ, (μ : Measure ℝ) = Measure.dirac x₀ := by
  -- the test function `1/(1 + y²)` has positive integral
  set ψ : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y : ℝ => 1 / (1 + y ^ 2))
    (continuous_const.div (by fun_prop) fun y => by positivity) 1 (fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
      nlinarith [sq_nonneg y]) with hψ
  have hψpos : ∀ y, 0 < ψ y := fun y => by
    change 0 < 1 / (1 + y ^ 2)
    positivity
  set c := ∫ y, ψ y ∂(μ : Measure ℝ) with hc
  have hc0 : 0 < c := by
    rw [hc, integral_pos_iff_support_of_nonneg (fun y => (hψpos y).le)
      (ψ.integrable (μ : Measure ℝ))]
    have : Function.support (fun y => ψ y) = Set.univ :=
      Set.eq_univ_of_forall fun y => (hψpos y).ne'
    rw [this, measure_univ]
    exact one_pos
  -- from some index on, the points lie in a compact interval
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h ψ).eventually (lt_mem_nhds (half_lt_self hc0)))
  set B := 1 + 2 / c
  have hx : ∀ n, x (n + N) ∈ Set.Icc (-B) B := fun n => by
    have h1 := hN (n + N) (by omega)
    change c / 2 < 1 / (1 + x (n + N) ^ 2) at h1
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 : x (n + N) ^ 2 < 2 / c := by
      rw [lt_div_iff₀ hc0]; nlinarith
    rw [Set.mem_Icc, ← abs_le]
    rcases le_or_gt |x (n + N)| 1 with h3 | h3
    · have : 0 ≤ 2 / c := by positivity
      linarith
    · have : |x (n + N)| ≤ x (n + N) ^ 2 := by
        rw [← sq_abs]; nlinarith
      linarith
  obtain ⟨x₀, -, σ, hσ, hlim⟩ := isCompact_Icc.tendsto_subseq hx
  refine ⟨x₀, ?_⟩
  -- every test function integrates to its value at `x₀`
  have key : ∀ φ : BoundedContinuousFunction ℝ ℝ, ∫ y, φ y ∂(μ : Measure ℝ) = φ x₀ := fun φ =>
    tendsto_nhds_unique ((h φ).comp ((tendsto_add_atTop_nat N).comp hσ.tendsto_atTop))
      ((φ.continuous.tendsto x₀).comp hlim)
  have e := FiniteMeasure.ext_of_forall_integral_eq (μ := μ.toFiniteMeasure)
    (ν := ProbabilityMeasure.toFiniteMeasure ⟨Measure.dirac x₀, inferInstance⟩) fun φ => by
      change ∫ y, φ y ∂(μ : Measure ℝ) = ∫ y, φ y ∂(Measure.dirac x₀)
      rw [key, integral_dirac]
  exact congrArg (fun m : FiniteMeasure ℝ => (m : Measure ℝ)) e

end MeasureTheory.ProbabilityMeasure
