/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PricedGrammars.Classical.Analysis.LogAbelian

/-!
# The log-periodic Abelian theorem needs regularity: a bounded periodic counterexample

`Real.exists_abs_tsum_logPeriodic_sub_mul_log_le` gives, for `η` Lipschitz and periodic, Abel sums
of `η(log (j+1))/(j+1)` equal to `m · log (1 - z)⁻¹ + O(1)` on `[0, 1)`, with `m` the mean of `η`
over a period. Periodicity and boundedness alone do not give it. For every real `P` the
indicator `η` of the set `{log (j+1) + kP : j ∈ ℕ, k ∈ ℤ}` is periodic with period `P`, takes only
the values `0` and `1`, and vanishes off a countable set, so its mean over a period is `0`; yet
`η(log (j+1)) = 1` for every `j`, so its Abel sums are the harmonic Abel sums
`log (1 - z)⁻¹ + O(1)`, and they lie within no constant of `0 · log (1 - z)⁻¹`.

## Main results

* `Real.exists_periodic_not_abs_tsum_logPeriodic_sub_mul_log_le` — for every `P` a periodic
  `η` with values in `{0, 1}` and mean `0` over a period, `η(log (j+1)) = 1` at every `j`, whose
  Abel sums lie within `1` of `log (1 - z)⁻¹` and within no constant of `m · log (1 - z)⁻¹`, `m`
  its mean.

## Modeling decisions

* The mean over a period is `P⁻¹ ∫₀^P η`, as in `Real.exists_abs_tsum_logPeriodic_sub_mul_log_le`;
  the negated conclusion is that theorem's conclusion at this `η`.

## Scope

* The counterexample is an indicator of a countable set, discontinuous; it shows that
  boundedness and periodicity alone do not suffice, and says nothing about intermediate
  regularity classes (continuity, bounded variation).

## Tags

Abelian theorem, log-periodic, counterexample, periodic function, harmonic numbers
-/

@[expose] public section

noncomputable section

open Set intervalIntegral MeasureTheory

namespace Real

/-- **A bounded periodic factor does not give the log-periodic Abelian asymptotics.** For every
real `P` (a period `P > 0` is the case of interest) there is a function `η`, periodic with period
`P`, with values in `{0, 1}` and mean `P⁻¹ ∫₀^P η = 0` over a period, with `η(log (j+1)) = 1`
for every `j`: the Abel sums of `η(log (j+1))/(j+1)` lie within `1` of `log (1 - z)⁻¹` on
`[0, 1)`, and within no constant of `(P⁻¹ ∫₀^P η) · log (1 - z)⁻¹`. -/
theorem exists_periodic_not_abs_tsum_logPeriodic_sub_mul_log_le (P : ℝ) :
    ∃ η : ℝ → ℝ, Function.Periodic η P ∧ (∀ u, η u = 0 ∨ η u = 1) ∧
      P⁻¹ * (∫ u in (0 : ℝ)..P, η u) = 0 ∧ (∀ j : ℕ, η (Real.log ((j : ℝ) + 1)) = 1) ∧
      (∀ z, 0 ≤ z → z < 1 →
        |∑' j : ℕ, η (Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1)⁻¹ * z ^ j -
          Real.log (1 - z)⁻¹| ≤ 1) ∧
      ¬ ∃ C, ∀ z, 0 ≤ z → z < 1 →
        |∑' j : ℕ, η (Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1)⁻¹ * z ^ j -
          (P⁻¹ * ∫ u in (0 : ℝ)..P, η u) * Real.log (1 - z)⁻¹| ≤ C := by
  set A : Set ℝ := range fun x : ℕ × ℤ => Real.log ((x.1 : ℝ) + 1) + x.2 * P with hA
  set η : ℝ → ℝ := A.indicator 1 with hη
  have hmem : ∀ u, u + P ∈ A ↔ u ∈ A := fun u => by
    constructor
    · rintro ⟨⟨j, k⟩, hjk⟩
      exact ⟨⟨j, k - 1⟩, by push_cast at hjk ⊢; linarith⟩
    · rintro ⟨⟨j, k⟩, hjk⟩
      exact ⟨⟨j, k + 1⟩, by push_cast at hjk ⊢; linarith⟩
  have hper : Function.Periodic η P := fun u => by
    by_cases hu : u ∈ A
    · rw [hη, indicator_of_mem hu, indicator_of_mem ((hmem u).2 hu), Pi.one_apply,
        Pi.one_apply]
    · rw [hη, indicator_of_notMem hu, indicator_of_notMem fun h => hu ((hmem u).1 h)]
  have hval : ∀ u, η u = 0 ∨ η u = 1 := fun u => by
    by_cases hu : u ∈ A
    · right; rw [hη, indicator_of_mem hu, Pi.one_apply]
    · left; rw [hη, indicator_of_notMem hu]
  have hcount : A.Countable := countable_range _
  have hint : (∫ u in (0 : ℝ)..P, η u) = 0 := by
    refine integral_zero_ae ?_
    filter_upwards [hcount.ae_notMem volume] with u hu _
    rw [hη, indicator_of_notMem hu]
  have hone : ∀ j : ℕ, η (Real.log ((j : ℝ) + 1)) = 1 := fun j => by
    have hj : Real.log ((j : ℝ) + 1) ∈ A := ⟨(j, 0), by simp⟩
    rw [hη, indicator_of_mem hj, Pi.one_apply]
  have hterm : ∀ (z : ℝ) (j : ℕ), η (Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1)⁻¹ * z ^ j =
      ((j : ℝ) + 1)⁻¹ * z ^ j := fun z j => by rw [hone, one_mul]
  have hlog : ∀ z, 0 ≤ z → z < 1 →
      |∑' j : ℕ, η (Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1)⁻¹ * z ^ j -
        Real.log (1 - z)⁻¹| ≤ 1 := fun z hz0 hz1 => by
    simp_rw [hterm z]
    exact (abs_tsum_pow_div_sub_log_le hz0 hz1).2
  refine ⟨η, hper, hval, by rw [hint, mul_zero], hone, hlog, ?_⟩
  rintro ⟨C, hC⟩
  set t : ℝ := max (C + 2) 1 with ht
  have ht0 : 0 < t := lt_of_lt_of_le one_pos (le_max_right _ _)
  set z : ℝ := 1 - Real.exp (-t) with hz
  have hz0 : 0 ≤ z := by
    rw [hz, sub_nonneg]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hz1 : z < 1 := by
    rw [hz]
    linarith [Real.exp_pos (-t)]
  have hlz : Real.log (1 - z)⁻¹ = t := by
    rw [hz, sub_sub_cancel, ← Real.exp_neg, neg_neg, Real.log_exp]
  have h1 := hC z hz0 hz1
  have h2 := hlog z hz0 hz1
  rw [hint, mul_zero, zero_mul, sub_zero] at h1
  rw [hlz] at h2
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).1
  have h5 : C + 2 ≤ t := le_max_left _ _
  linarith

end Real
