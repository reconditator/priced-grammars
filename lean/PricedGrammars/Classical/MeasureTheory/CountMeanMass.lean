/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# When an expected count is a probability

The mean of a count is at least the mass of the points counted at least once. This module says when
the two are equal.

## Main results

* `MeasureTheory.lintegral_natCast_eq_measure_pos_iff` — for a measure on a countable space
  whose points are measurable, and a count of finite mean, the mean equals the mass of the points
  counted at least once if and only if no point of positive mass is counted twice.

## Modeling decisions

* The mean is the lower integral of the count read in `ℝ≥0∞`, and it is assumed finite.

## Scope

The space is countable with measurable points; no other space is treated.

## Tags

count, mean, probability, lower integral
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

/-- **An expected count is the mass counted exactly when the count is at most one.** For a measure
on a countable space whose points are measurable and a count of finite mean, the mean equals the
mass of the points counted at least once if and only if no point of positive mass is counted twice.
-/
theorem lintegral_natCast_eq_measure_pos_iff {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) (f : α → ℕ)
    (hf : ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≠ ⊤) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂μ = μ {x | 0 < f x} ↔ ∀ x, μ {x} ≠ 0 → f x ≤ 1 := by
  have hm : MeasurableSet {x | 0 < f x} := (Set.to_countable _).measurableSet
  have hmeas : ∀ g : α → ℝ≥0∞, Measurable g := fun g t _ => (Set.to_countable _).measurableSet
  have hle : (fun x => ({x | 0 < f x}.indicator (fun _ => (1 : ℝ≥0∞)) x)) ≤ᵐ[μ]
      fun x => (f x : ℝ≥0∞) := ae_of_all _ fun x => by
    beta_reduce
    by_cases h : 0 < f x
    · rw [Set.indicator_of_mem (show x ∈ {x | 0 < f x} from h)]
      exact_mod_cast h
    · rw [Set.indicator_of_notMem (show x ∉ {x | 0 < f x} from h)]
      exact zero_le
  have h1 : ∫⁻ x, {x | 0 < f x}.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ = μ {x | 0 < f x} := by
    rw [lintegral_indicator hm, setLIntegral_one]
  rw [← h1]
  constructor
  · intro h x hx
    have hae := ae_eq_of_ae_le_of_lintegral_le hle (h ▸ hf) (hmeas _).aemeasurable h.le
    have hx' : ({x | 0 < f x}.indicator (fun _ => (1 : ℝ≥0∞)) x) = f x := by
      by_contra hne
      exact hx (measure_mono_null (Set.singleton_subset_iff.2 hne) hae)
    by_cases h0 : 0 < f x
    · rw [Set.indicator_of_mem (show x ∈ {x | 0 < f x} from h0)] at hx'
      exact_mod_cast hx'.ge
    · omega
  · intro h
    refine lintegral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine (measure_null_iff_singleton (Set.to_countable _)).2 fun x hx => ?_
    by_contra hne
    refine hx ?_
    have := h x hne
    by_cases h0 : 0 < f x
    · rw [Set.indicator_of_mem (show x ∈ {x | 0 < f x} from h0), show f x = 1 by omega,
        Nat.cast_one]
    · rw [Set.indicator_of_notMem (show x ∉ {x | 0 < f x} from h0), show f x = 0 by omega,
        Nat.cast_zero]

end MeasureTheory
