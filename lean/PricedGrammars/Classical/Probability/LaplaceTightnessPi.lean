/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.MeasureTheory.Measure.Prokhorov
import PricedGrammars.Classical.Probability.LaplaceContinuityPi

/-!
# A limit law from the convergence of Laplace transforms on the orthant

Probability laws on `V → ℝ≥0`, `V` finite, are compared through the transforms
`∫ exp(-⟨w, x⟩) dν`, `w ≥ 0`. If they converge at every such `w` and the limit tends to one along
the diagonal as the weighting tends to zero, then the laws converge weakly to a probability law
with the limit as its transform.

## Main results

* `ProbabilityMeasure.exists_tendsto_of_tendsto_integral_exp_neg_dotProduct` — the continuity
  theorem for Laplace transforms on the orthant.

## Modeling decisions

* The value condition at zero is read along the constant weightings `t ↓ 0`.
* The weightings are nonnegative real vectors and the laws are on `V → ℝ≥0`.

## Scope

* Sequences of laws on a finite-dimensional orthant.

## Tags

Laplace transform, weak convergence, tightness
-/

@[expose] public section

open Filter
open scoped Topology Matrix NNReal

namespace MeasureTheory

/-- **Convergent Laplace transforms on the orthant give a limit law.** If the transforms of a
sequence of probability laws on `V → ℝ≥0` converge to `L w` at every weighting `w ≥ 0`, and
`L (t, …, t)` tends to one as `t` decreases to zero, then the laws converge weakly to a probability
law whose transform is `L`. -/
theorem ProbabilityMeasure.exists_tendsto_of_tendsto_integral_exp_neg_dotProduct
    {V : Type*} [Fintype V] (ν : ℕ → ProbabilityMeasure (V → ℝ≥0)) (L : (V → ℝ) → ℝ)
    (h : ∀ w : V → ℝ, 0 ≤ w → Tendsto (fun n => ∫ x, Real.exp (-(w ⬝ᵥ fun S => (x S : ℝ)))
      ∂(ν n : Measure (V → ℝ≥0))) atTop (𝓝 (L w)))
    (hL : Tendsto (fun t : ℝ => L fun _ => t) (𝓝[>] 0) (𝓝 1)) :
    ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0), Tendsto ν atTop (𝓝 μ₀) ∧ ∀ w : V → ℝ, 0 ≤ w →
      ∫ x, Real.exp (-(w ⬝ᵥ fun S => (x S : ℝ))) ∂(μ₀ : Measure (V → ℝ≥0)) = L w := by
  classical
  have ht : IsTightMeasureSet (Set.range fun n => (ν n : Measure (V → ℝ≥0))) := by
    refine isTightMeasureSet_range_of_tendsto_integral_exp_neg_mul_sum hL fun t ht => ?_
    refine (h (fun _ => t) fun _ => ht.le).congr fun n => ?_
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [dotProduct, ← Finset.mul_sum, neg_mul]
  have hc : IsCompact (closure (Set.range ν)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    convert ht using 1
    ext m
    simp
  obtain ⟨μ₀, -, hμ⟩ := hc.ultrafilter_le_nhds ((Ultrafilter.of atTop).map ν) (le_principal_iff.2
    (Filter.mem_of_superset Filter.range_mem_map subset_closure))
  have hμ₀ : ∀ w : V → ℝ, 0 ≤ w →
      ∫ x, Real.exp (-(w ⬝ᵥ fun S => (x S : ℝ))) ∂(μ₀ : Measure (V → ℝ≥0)) = L w := fun w hw => by
    obtain ⟨f, hf⟩ := exists_boundedContinuousFunction_exp_neg_dotProduct hw
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (show Tendsto ν ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) (𝓝 μ₀) from hμ) f
    rw [hf] at h1
    exact tendsto_nhds_unique h1 ((h w hw).mono_left (Ultrafilter.of_le atTop))
  refine ⟨μ₀, ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct fun w hw => ?_, hμ₀⟩
  rw [hμ₀ w hw]
  exact h w hw

end MeasureTheory
