/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.HasLaw
public import PricedGrammars.Classical.Probability.Expectation
import Mathlib.Probability.StrongLaw
import PricedGrammars.Classical.Probability.PMFIntegral

/-!
# The strong law of large numbers for a probability mass function, in `[0, ∞]`

For independent draws `W_0, W_1, …` from a probability mass function `p` on a countable
measurable space with measurable singletons and an observable `f : α → [0, ∞]`, finite at every
point and of finite expectation, almost surely the sample means `(Σ_{i<n} f(W_i))/n`, computed in
`[0, ∞]`, tend to the expectation `PMF.expect p f`. An observable of expectation zero vanishes at
almost every draw.

## Main results

* `PMF.ae_tendsto_sum_div_expect` — the strong law in `[0, ∞]`: `f` finite at every point,
  `PMF.expect p f < ∞`, the draws pairwise independent with law `p`.
* `PMF.ae_eq_zero_of_expect_eq_zero` — `PMF.expect p f = 0` gives `f(W) = 0` almost surely for a
  draw `W` with law `p`.

## Modeling decisions

* The sample means are formed in `[0, ∞]`, where the division by `n` is `ENNReal` division; at
  `n = 0` the mean is `0 / 0 = 0`, which no limit sees.
* The proof reads the real strong law (`ProbabilityTheory.strong_law_ae_real`) on `(f ·).toReal`,
  which is the observable itself because `f` is finite at every point.

## Scope

* Observables taking the value `∞` somewhere are not covered, nor infinite expectations.
* Only pairwise independence and identical laws are used; no rate is given.

## Tags

strong law of large numbers, probability mass function, sample mean
-/

@[expose] public section

namespace PMF

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The strong law of large numbers in `[0, ∞]`** for draws from a probability mass function:
for pairwise independent draws `W i` with law `p` and an observable `f` finite at every point and
of finite expectation, almost surely `(Σ_{i<n} f(W_i))/n → PMF.expect p f`. -/
theorem ae_tendsto_sum_div_expect (p : PMF α) (W : ℕ → Ω → α)
    (hlaw : ∀ i, HasLaw (W i) p.toMeasure P) (hindep : Pairwise fun i j => W i ⟂ᵢ[P] W j)
    (f : α → ℝ≥0∞) (hf : ∀ a, f a ≠ ⊤) (hfin : PMF.expect p f ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, f (W i ω)) / n) atTop
      (𝓝 (PMF.expect p f)) := by
  set g : α → ℝ := fun a => (f a).toReal with hg
  have hgm : Measurable g := Measurable.of_discrete
  have hgs : AEStronglyMeasurable g p.toMeasure := hgm.stronglyMeasurable.aestronglyMeasurable
  set X : ℕ → Ω → ℝ := fun i => g ∘ W i with hX
  have hidW : ∀ i, IdentDistrib (W i) (W 0) P P := fun i =>
    ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable, by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩
  have hint : Integrable (X 0) P := by
    have h0 : Integrable g p.toMeasure := PMF.integrable_toReal p f hfin
    rw [← (hlaw 0).map_eq] at h0
    exact (integrable_map_measure h0.1 (hlaw 0).aemeasurable).mp h0
  have hmean : P[X 0] = (PMF.expect p f).toReal := by
    rw [hX, (hlaw 0).integral_comp hgs]
    exact PMF.integral_toReal p f hfin
  have hSL := strong_law_ae_real X hint (fun i j hij => (hindep hij).comp hgm hgm)
    (fun i => (hidW i).comp hgm)
  rw [hmean] at hSL
  filter_upwards [hSL] with ω hω
  have hlim := ENNReal.tendsto_ofReal hω
  rw [ENNReal.ofReal_toReal hfin] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast]
  congr 1
  simp only [hX, hg, Function.comp_apply]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg]
  simp only [ENNReal.ofReal_toReal (hf _)]

/-- **An observable of expectation zero vanishes at almost every draw**. -/
theorem ae_eq_zero_of_expect_eq_zero (p : PMF α) {W : Ω → α} (hlaw : HasLaw W p.toMeasure P)
    {f : α → ℝ≥0∞} (h0 : PMF.expect p f = 0) : ∀ᵐ ω ∂P, f (W ω) = 0 := by
  have hp : ∀ a, f a ≠ 0 → p a = 0 := fun a ha =>
    (mul_eq_zero.mp (ENNReal.tsum_eq_zero.mp h0 a)).resolve_right ha
  have hae : ∀ᵐ a ∂p.toMeasure, f a = 0 := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff p (MeasurableSet.of_discrete)]
    rw [Set.disjoint_left]
    intro a ha hfa
    exact (p.mem_support_iff a).mp ha (hp a hfa)
  rw [← (hlaw).map_eq] at hae
  exact ae_of_ae_map hlaw.aemeasurable hae

end PMF
