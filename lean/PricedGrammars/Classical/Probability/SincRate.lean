/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.NumberTheory.Harmonic.Bounds
import PricedGrammars.Classical.Probability.Integrals -- shake: keep (example)
import PricedGrammars.Classical.Probability.SincIntegral

/-!
# How badly `sinc` fails to be integrable

`PricedGrammars.Classical.Probability.SincIntegral` proves that `Real.sinc` is not Lebesgue
integrable on `(0, ∞)`. That is a qualitative statement: it says the total mass `∫₀^∞ |sinc|` is
infinite and nothing more. This file adds the whole-line statement and a logarithmic lower bound
on the partial integrals of `|sinc|`.

## Main results

* `Real.not_integrable_sinc` — `sinc` is not integrable on the whole line either, from the
  half-line statement `Real.not_integrableOn_sinc_Ioi`.
* `Real.log_le_integral_abs_sinc` — the **logarithmic rate**:
  `(1/36) * Real.log T ≤ ∫ x in 0..T, |Real.sinc x|` for every `T ≥ 2`. The divergence in
  `Real.not_integrableOn_sinc_Ioi` is therefore at least logarithmic.
* `Real.log_le_integral_abs_sinc_two_pi_mul` — along the progression `2Kπ`:
  `(√2/8) * log (K + 1) ≤ ∫₀^{2Kπ} |sinc|` for every `K : ℕ`.

## Modeling decisions

* `Real.sinc` is Mathlib's `sinc` (`sinc 0 = 1`), and the partial integrals are interval
  integrals `∫ x in 0..T` against Lebesgue measure.
* The bound for a real `T ≥ 2` is obtained from the progression `2Kπ` at `K = ⌊T/(2π)⌋`, using
  that `T ↦ ∫₀^T |sinc|` is monotone, together with `∫₀^1 |sinc| ≥ 4/9`
  (`Real.four_div_nine_le_integral_abs_sinc_zero_one`) to absorb the additive loss
  `log T ≤ log (2π) + log (K+1)`.
* The constant `1/36` is chosen for legibility from these crude ingredients; the statement's
  content is the *order*, not the constant.

## Scope

* Only a lower bound is proved. The constant `1/36` is far from the classical asymptotic
  `∫₀^T |sinc| ~ (2/π) log T`, which is not proved here; no upper bound is stated.
* The bound is stated for `T ≥ 2` only.
* The final `example` shows the absolute value cannot be dropped: `∫₀^T sinc` stays bounded,
  so no positive multiple of `log T` bounds it from below.

## References

* T. M. Apostol, *Mathematical Analysis*, 2nd ed., Addison-Wesley, 1974 (the chapter on the
  Lebesgue integral), for the non-integrability of `sin x / x`; the logarithmic lower bound is
  the elementary harmonic-series comparison.

## Tags

sinc, harmonic series, logarithmic divergence, Dirichlet integral
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace Real
/-! ### The whole-line statement -/

/-- **`sinc` is not Lebesgue integrable on the line.** Immediate from the half-line statement,
since an integrable function is integrable on every measurable set. -/
theorem not_integrable_sinc : ¬ Integrable Real.sinc := fun h =>
  not_integrableOn_sinc_Ioi h.integrableOn

/-! ### A positive lower bound near the origin -/

/-- On `[0, 1]` the sine is dominated by `|sinc|`, because dividing by `x ≤ 1` only increases a
nonnegative quantity. -/
theorem sin_le_abs_sinc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.sin x ≤ |Real.sinc x| := by
  rcases eq_or_lt_of_le h0 with h | hx
  · simp [← h]
  · rw [Real.sinc_of_ne_zero (ne_of_gt hx), abs_div, abs_of_pos hx]
    rcases le_or_gt (Real.sin x) 0 with hs | hs
    · exact le_trans hs (by positivity)
    · rw [le_div_iff₀ hx, abs_of_pos hs]
      nlinarith

/-- `∫₀^1 |sinc| ≥ 4/9`. The lower bound is `∫₀^1 sin = 1 − cos 1`, and `Real.cos_one_le` gives
`cos 1 ≤ 5/9`. -/
theorem four_div_nine_le_integral_abs_sinc_zero_one :
    (4 : ℝ) / 9 ≤ ∫ x in (0:ℝ)..1, |Real.sinc x| := by
  have hmono : (∫ x in (0:ℝ)..1, Real.sin x) ≤ ∫ x in (0:ℝ)..1, |Real.sinc x| := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable Real.continuous_sin _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro x hx
    exact sin_le_abs_sinc hx.1 hx.2
  rw [integral_sin, Real.cos_zero] at hmono
  have := Real.cos_one_le
  linarith

/-! ### The logarithmic rate -/

/-- The partial integrals along the progression `2Kπ` grow at least like `log (K+1)`: mathlib's
`log_add_one_le_harmonic` applied to the harmonic bound of `SincIntegral`. -/
theorem log_le_integral_abs_sinc_two_pi_mul (K : ℕ) :
    √2 / 8 * Real.log ((K : ℝ) + 1) ≤ ∫ x in (0:ℝ)..(2 * (K : ℝ) * π), |Real.sinc x| := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hcast : ((harmonic K : ℚ) : ℝ) = ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    push_cast
    rfl
  have hlog : Real.log ((K : ℝ) + 1) ≤ ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1) := by
    have h := log_add_one_le_harmonic K
    rw [hcast] at h
    simpa using h
  have hharm := harmonic_le_integral_abs_sinc K
  have : √2 / 8 * Real.log ((K : ℝ) + 1)
      ≤ √2 / 8 * (∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1)) := by
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

/-- **The logarithmic rate.** For every `T ≥ 2`, `(1/36) * Real.log T ≤ ∫ x in 0..T, |Real.sinc x|`;
in particular the divergence established by `not_integrableOn_sinc_Ioi` is at least logarithmic. The
constant is crude and is not optimized here. -/
theorem log_le_integral_abs_sinc {T : ℝ} (hT : 2 ≤ T) :
    (1 : ℝ) / 36 * Real.log T ≤ ∫ x in (0:ℝ)..T, |Real.sinc x| := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hT0 : (0 : ℝ) < T := by linarith
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2' : (4 : ℝ) / 9 ≤ √2 := by
    rw [show (4:ℝ)/9 = √((4/9 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[MeasureTheory.volume.restrict (Ioc (0:ℝ) T)]
      fun x => |Real.sinc x| := by
    filter_upwards with x
    exact abs_nonneg _
  have hint : IntervalIntegrable (fun x => |Real.sinc x|) MeasureTheory.volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  -- the near-origin mass
  have hnear : (4 : ℝ) / 9 ≤ ∫ x in (0:ℝ)..T, |Real.sinc x| := by
    refine le_trans four_div_nine_le_integral_abs_sinc_zero_one ?_
    exact intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by linarith) hnn hint
  -- the progression, at K = ⌊T / (2π)⌋
  set K : ℕ := ⌊T / (2 * π)⌋₊ with hKdef
  have hpi2 : (0 : ℝ) < 2 * π := by linarith
  have hfloor : (K : ℝ) ≤ T / (2 * π) := Nat.floor_le (by positivity)
  have hfloor' : T / (2 * π) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hKle : 2 * (K : ℝ) * π ≤ T := by
    rw [le_div_iff₀ hpi2] at hfloor
    linarith
  have hTlt : T < 2 * π * ((K : ℝ) + 1) := by
    rw [div_lt_iff₀ hpi2] at hfloor'
    linarith
  have hfar : √2 / 8 * Real.log ((K : ℝ) + 1) ≤ ∫ x in (0:ℝ)..T, |Real.sinc x| := by
    refine le_trans (log_le_integral_abs_sinc_two_pi_mul K) ?_
    exact intervalIntegral.integral_mono_interval le_rfl (by positivity) hKle hnn hint
  -- the additive loss `log T ≤ log (2π) + log (K+1)`
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hlogK : (0 : ℝ) ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by simp [le_add_iff_nonneg_left])
  have hlog2pi : Real.log (2 * π) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos hpi2
    linarith
  have hsplit : Real.log T ≤ 7 + Real.log ((K : ℝ) + 1) := by
    have h1 : Real.log T ≤ Real.log (2 * π * ((K : ℝ) + 1)) :=
      Real.log_le_log hT0 hTlt.le
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    linarith
  -- combine at half weight each
  nlinarith [hnear, hfar, hsplit, hlogK, hs2']

/-- **Sharpness of the absolute value.** Without it the statement is false: `∫₀^T sinc`
*converges* to `π/2` (`Real.tendsto_intervalIntegral_sinc`), so no positive multiple of `log T`
bounds it from below. The unsigned integral is the only one that grows. -/
example :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 2 ≤ T → c * Real.log T ≤ ∫ x in (0:ℝ)..T, Real.sinc x := by
  rintro ⟨c, hc, h⟩
  have hbdd : ∀ᶠ T : ℝ in atTop, (∫ x in (0:ℝ)..T, Real.sinc x) < π / 2 + 1 :=
    tendsto_intervalIntegral_sinc.eventually_lt_const (by linarith [Real.pi_pos])
  have hgrow : ∀ᶠ T : ℝ in atTop, π / 2 + 1 < c * Real.log T :=
    (Real.tendsto_log_atTop.const_mul_atTop hc).eventually_gt_atTop _
  obtain ⟨T, ⟨hT1, hT2⟩, hT3⟩ := ((hbdd.and hgrow).and (eventually_ge_atTop (2:ℝ))).exists
  exact absurd (h T hT3) (by linarith)

end Real
