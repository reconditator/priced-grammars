/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PricedGrammars.Classical.Probability.Expectation

/-!
# Integrals against a probability mass function

For a probability mass function `p` on a countable measurable space with measurable singletons,
the Lebesgue integral against `p.toMeasure` is the expectation `PMF.expect p f`; a finite
expectation makes the real observable `(f ·).toReal` integrable, makes `f` finite almost
everywhere, and identifies its Bochner integral with the real part of the expectation.

## Main results

* `PMF.lintegral_toMeasure` — `∫⁻ f ∂p.toMeasure = PMF.expect p f`.
* `PMF.integrable_toReal` — a finite expectation gives integrability of `(f ·).toReal`.
* `PMF.integral_toReal` — `∫ (f ·).toReal ∂p.toMeasure = (PMF.expect p f).toReal` when the
  expectation is finite.
* `PMF.ae_ne_top_of_expect_ne_top` — a finite expectation forces `f ≠ ⊤` almost everywhere.

## Modeling decisions

* Observables take values in `[0, ∞]`; `PMF.expect` is the `[0, ∞]`-valued sum
  `Σ' a, p a * f a` of the `PMF` layer.

## Scope

* Only nonnegative (`[0, ∞]`-valued) observables are treated; signed observables are not.

## Tags

probability mass function, expectation, Lebesgue integral, Bochner integral
-/

@[expose] public section

namespace PMF

open MeasureTheory ProbabilityTheory Filter in
open scoped ENNReal Matrix Topology in
/-- **A Lebesgue integral against `PMF.toMeasure` is the `PMF` expectation.** -/
theorem lintegral_toMeasure {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ENNReal) : ∫⁻ (a : α), f a ∂p.toMeasure =
    PMF.expect p f := by
  rw [lintegral_countable' f, expect_def]
  exact tsum_congr fun a => by
    rw [p.toMeasure_apply_singleton a (MeasurableSet.singleton a), mul_comm]

open MeasureTheory ProbabilityTheory Filter in
open scoped ENNReal Matrix Topology in
/-- **Integrability from a finite `ℝ≥0∞` expectation.** -/
theorem integrable_toReal {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (p : PMF α) (f : α → ENNReal) (h : PMF.expect p f ≠ ⊤) :
    MeasureTheory.Integrable (fun a ↦ (f a).toReal) p.toMeasure := by
  refine ⟨Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (le_trans (le_of_eq (lintegral_toMeasure p _)) ?_)
    (lt_top_iff_ne_top.mpr h)
  rw [expect_def, expect_def]
  refine ENNReal.tsum_le_tsum fun a => mul_le_mul_right ?_ _
  rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

open MeasureTheory ProbabilityTheory Filter in
open scoped ENNReal Matrix Topology in
/-- A finite expectation forces the observable to be finite almost everywhere:
an atom carrying positive mass cannot carry the value `⊤`. -/
theorem ae_ne_top_of_expect_ne_top {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ENNReal)
    (h : PMF.expect p f ≠ ⊤) : ∀ᵐ (a : α) ∂p.toMeasure, f a ≠ ⊤ := by
  have hz : ∀ a, f a = ⊤ → p a = 0 := by
    intro a ha
    by_contra hp
    refine h (top_le_iff.mp ?_)
    calc (⊤ : ℝ≥0∞) = p a * f a := by rw [ha, ENNReal.mul_top hp]
      _ ≤ PMF.expect p f := ENNReal.le_tsum a
  rw [ae_iff]
  have hset : {a | ¬ f a ≠ ⊤} = {a | f a = ⊤} := by
    ext a; simp
  rw [hset, p.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete, Set.disjoint_left]
  intro a ha hf
  exact ha (hz a hf)

open MeasureTheory ProbabilityTheory Filter in
open scoped ENNReal Matrix Topology in
/-- **The Bochner integral of a real observable is its `ℝ≥0∞` expectation**, read as a real number,
when that expectation is finite. -/
theorem integral_toReal {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (p : PMF α) (f : α → ENNReal) (h : PMF.expect p f ≠ ⊤) : ∫ (a : α), (f
    a).toReal ∂p.toMeasure = (PMF.expect p f).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun a => ENNReal.toReal_nonneg)
      Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable]
  congr 1
  rw [← lintegral_toMeasure p f]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_top_of_expect_ne_top p f h] with a ha
  exact ENNReal.ofReal_toReal ha

end PMF
