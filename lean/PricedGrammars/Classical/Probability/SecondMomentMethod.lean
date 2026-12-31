/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The second-moment method

A nonnegative random variable whose mean is large against its second moment is nonzero with
probability bounded below (a Paley–Zygmund form).

## Main results

* `ProbabilityTheory.sq_div_four_mul_le_measureReal_ne_zero` — for a probability measure `ν`, a
  measurable, square-integrable, almost surely nonnegative `W` with `∫ W = m > 0` and
  `∫ W² ≤ C`: `m² / (4C) ≤ ν {W ≠ 0}`.

## Modeling decisions

* Real values and Bochner integrals, with `W ∈ L²(ν)` and measurability assumed; the bound is
  stated with `ν.real`.

## Scope

* Only this lower bound; the sharper Paley–Zygmund inequality `ν {W > θm} ≥ (1 − θ)² m²/E[W²]` is
  not stated here.

## Tags

second-moment method, Paley–Zygmund, probability of a nonzero value
-/

@[expose] public section

noncomputable section

open MeasureTheory

/-- **The second-moment method**: a nonnegative square-integrable `W` with mean `m > 0` and
second moment at most `C` is nonzero with probability at least `m² / (4C)`. -/
theorem ProbabilityTheory.sq_div_four_mul_le_measureReal_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {W : Ω → ℝ} (hWm : Measurable W)
    (hW : MemLp W 2 ν) (hnn : 0 ≤ᵐ[ν] W) {m C : ℝ} (hm : 0 < m) (h1 : ∫ ω, W ω ∂ν = m)
    (h2 : ∫ ω, W ω ^ 2 ∂ν ≤ C) : m ^ 2 / (4 * C) ≤ ν.real {ω | W ω ≠ 0} := by
  rcases le_or_gt C 0 with hC | hC
  · exact (div_nonpos_of_nonneg_of_nonpos (sq_nonneg m) (by linarith)).trans measureReal_nonneg
  set t := 2 * C / m with ht
  have htpos : 0 < t := by positivity
  have hS : MeasurableSet {ω | W ω ≠ 0} := hWm (measurableSet_singleton 0).compl
  have hpt : W ≤ᵐ[ν] fun ω => {ω | W ω ≠ 0}.indicator (fun _ => t) ω + W ω ^ 2 / t := by
    filter_upwards [hnn] with ω hω
    by_cases h0 : W ω = 0
    · simp [h0]
    · rw [Set.indicator_of_mem (show ω ∈ {ω | W ω ≠ 0} from h0)]
      rcases le_or_gt (W ω) t with hle | hlt
      · have : 0 ≤ W ω ^ 2 / t := by positivity
        linarith
      · have : W ω ≤ W ω ^ 2 / t := by
          rw [le_div_iff₀ htpos, sq]
          exact mul_le_mul_of_nonneg_left hlt.le hω
        linarith
  have hint2 : Integrable (fun ω => W ω ^ 2) ν := hW.integrable_sq
  have hle := integral_mono_ae (hW.integrable one_le_two)
    (((integrable_const t).indicator hS).add (hint2.div_const t)) hpt
  simp only [Pi.add_apply] at hle
  rw [integral_add ((integrable_const t).indicator hS) (hint2.div_const t),
    integral_indicator hS, setIntegral_const, integral_div, h1, smul_eq_mul] at hle
  have key : m ≤ t * ν.real {ω | W ω ≠ 0} + C / t := by
    have : (∫ ω, W ω ^ 2 ∂ν) / t ≤ C / t := div_le_div_of_nonneg_right h2 htpos.le
    rw [mul_comm] at hle
    linarith
  rw [div_le_iff₀ (by positivity)]
  rw [ht] at key
  have hCt : C / (2 * C / m) = m / 2 := by field_simp
  rw [hCt] at key
  have : m ^ 2 ≤ 4 * C * ν.real {ω | W ω ≠ 0} := by
    have h3 : m / 2 ≤ 2 * C / m * ν.real {ω | W ω ≠ 0} := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hm] at h3
    nlinarith
  linarith

end
