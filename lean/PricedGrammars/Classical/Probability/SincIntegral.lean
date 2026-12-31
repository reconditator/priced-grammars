/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import PricedGrammars.Classical.Probability.Integrals

/-!
# `sinc` is not integrable, and the Dirichlet integral is a limit and nothing else

`PricedGrammars.Classical.Probability.Integrals` proves the improper Dirichlet integral
`∫₀^T sin x / x dx → π/2` as a limit (`Real.tendsto_intervalIntegral_sinc`). This file proves
that `sin x / x` is not Lebesgue integrable on `(0, ∞)`, so the Dirichlet integral is not a
Bochner integral over the half-line, and adds the even companion of the odd-function identity.

## Main results

* `Real.not_integrableOn_sinc_Ioi` — `¬ IntegrableOn Real.sinc (Set.Ioi 0)`; from the lower
  bound `Real.harmonic_le_integral_abs_sinc`,
  `(√2/8)·∑_{k<K} 1/(k+1) ≤ ∫₀^{2Kπ} |sinc|` for every `K`.
* `Real.integral_sinc_Ioi_eq_zero` — consequently `∫ x in Ioi 0, Real.sinc x = 0`, by Mathlib's
  convention for the integral of a non-integrable function. Stated next to the limit so that no
  reader mistakes one for the other.
* `Real.tendsto_intervalIntegral_sinc_symm` — the two-sided form `∫_{−T}^{T} sinc → π`.
* `intervalIntegral.integral_symm_eq_two_mul_of_even` — the even companion of
  `intervalIntegral.integral_symm_eq_zero_of_odd`: for `f` even and interval-integrable on
  `[-a, a]`, `∫_{−a}^{a} f = 2 ∫_0^a f`.

## Modeling decisions

* `Real.sinc` is Mathlib's `sinc`, with `sinc 0 = 1`; "integrable" is Lebesgue (Bochner)
  integrability for Lebesgue measure.
* The Dirichlet integral is the limit of interval integrals as `T → ∞`. The Bochner integral over
  `Ioi 0` is a different object, equal to the junk value `0` (`Real.integral_sinc_Ioi_eq_zero`),
  stated beside the limit.
* The divergence is witnessed along `2Kπ` by blocks `[2kπ + π/4, 2kπ + 3π/4]`, on which
  `|sin| ≥ √2/2`; the `example`s in the file show that evenness cannot be dropped from the
  symmetric-interval identity and that the window cannot be centred at a multiple of `2π`.

## Scope

* Non-integrability is qualitative here; the logarithmic rate of `∫₀^T |sinc|` is in
  `PricedGrammars.Classical.Probability.SincRate`.
* The value `π/2` of the Dirichlet integral is not proved here; it is imported from
  `PricedGrammars.Classical.Probability.Integrals`.

## References

* T. M. Apostol, *Mathematical Analysis*, 2nd ed., Addison-Wesley, 1974 (the chapter on the
  Lebesgue integral). The divergence of `∫ |sin x| / x` is the usual demonstration that the
  Dirichlet integral converges only conditionally.

## Tags

sinc, Dirichlet integral, integrability, improper integral
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

/-! ### The even companion of the odd-function identity -/

namespace intervalIntegral

/-- **An even interval-integrable function integrates over a symmetric interval to twice its
half-integral.** Companion to `intervalIntegral.integral_symm_eq_zero_of_odd`. -/
theorem integral_symm_eq_two_mul_of_even {f : ℝ → ℝ} {a : ℝ} (heven : ∀ x, f (-x) = f x)
    (hint : IntervalIntegrable f MeasureTheory.volume (-a) a) :
    ∫ x in (-a)..a, f x = 2 * ∫ x in (0:ℝ)..a, f x := by
  have h0 : (0 : ℝ) ∈ Set.uIcc (-a) a := by
    rcases le_total (0 : ℝ) a with ha | ha
    · exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, ha⟩)
    · exact Set.mem_uIcc.mpr (Or.inr ⟨ha, by linarith⟩)
  have hleft : IntervalIntegrable f MeasureTheory.volume (-a) 0 :=
    hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h0)
  have hright : IntervalIntegrable f MeasureTheory.volume 0 a :=
    hint.mono_set (Set.uIcc_subset_uIcc h0 Set.right_mem_uIcc)
  have hsplit : (∫ x in (-a)..0, f x) + ∫ x in (0:ℝ)..a, f x = ∫ x in (-a)..a, f x :=
    intervalIntegral.integral_add_adjacent_intervals hleft hright
  have hrefl : (∫ x in (-a)..0, f x) = ∫ x in (0:ℝ)..a, f x := by
    have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := a) f
    rw [neg_zero] at h
    simp only [heven] at h
    exact h.symm
  rw [← hsplit, hrefl]
  ring

/-- **Sharpness of evenness.** Dropping `heven` makes the statement false: the *odd* function
`sin` is interval-integrable everywhere, `∫_{−π}^{π} sin = 0`, and `2 ∫_0^{π} sin = 4`. -/
example :
    ¬ (∀ (f : ℝ → ℝ) (a : ℝ), IntervalIntegrable f MeasureTheory.volume (-a) a →
        ∫ x in (-a)..a, f x = 2 * ∫ x in (0:ℝ)..a, f x) := by
  intro h
  have h2 := h Real.sin Real.pi (Continuous.intervalIntegrable Real.continuous_sin _ _)
  rw [integral_sin, integral_sin, Real.cos_neg, Real.cos_pi, Real.cos_zero] at h2
  norm_num at h2

end intervalIntegral

namespace Real

/-! ### `sinc` is not integrable on the half-line -/

/-- On the block `[2kπ + π/4, 2kπ + 3π/4]` the sine is at least `√2/2` in absolute value. -/
theorem sqrt_two_div_two_le_abs_sin {k : ℕ} {x : ℝ}
    (h1 : 2 * (k : ℝ) * π + π / 4 ≤ x) (h2 : x ≤ 2 * (k : ℝ) * π + 3 * π / 4) :
    √2 / 2 ≤ |Real.sin x| := by
  have hpi := Real.pi_pos
  set t : ℝ := x - 2 * (k : ℝ) * π with htdef
  have ht1 : π / 4 ≤ t := by rw [htdef]; linarith
  have ht2 : t ≤ 3 * π / 4 := by rw [htdef]; linarith
  have hx : x = t + (k : ℝ) * (2 * π) := by rw [htdef]; ring
  have hsin : Real.sin x = Real.sin t := by
    rw [hx, Real.sin_add_nat_mul_two_pi]
  have hc : Real.sin t = Real.cos (π / 2 - t) := (Real.cos_pi_div_two_sub t).symm
  have habs : |π / 2 - t| ≤ π / 4 := by
    rw [abs_le]
    constructor <;> linarith
  have hge : Real.cos (π / 4) ≤ Real.cos |π / 2 - t| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs
  rw [Real.cos_abs, Real.cos_pi_div_four] at hge
  rw [hsin, hc]
  exact le_trans hge (le_abs_self _)

/-- **Sharpness of the window.** The bound is not free to slide: on the block *centred* at a
multiple of `2π`, namely `[2π − π/4, 2π + π/4]`, the sine vanishes at the centre, so no positive
constant bounds `|sin|` from below there. This is why the crest window `[π/4, 3π/4]` is used. -/
example :
    ¬ (∀ x : ℝ, 2 * π - π / 4 ≤ x → x ≤ 2 * π + π / 4 → √2 / 2 ≤ |Real.sin x|) := by
  intro h
  have hpi := Real.pi_pos
  have hs2 : (0:ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 := h (2 * π) (by linarith) (by linarith)
  rw [Real.sin_two_pi, abs_zero] at h2
  linarith

/-- The block lower bound: each block `[2kπ + π/4, 2kπ + 3π/4]` contributes at least
`√2/(4(2k+1))` to the integral of `|sinc|`. -/
theorem block_le_integral_abs_sinc (k : ℕ) :
    √2 / (4 * (2 * (k : ℝ) + 1))
      ≤ ∫ x in (2 * (k : ℝ) * π + π / 4)..(2 * (k : ℝ) * π + 3 * π / 4), |Real.sinc x| := by
  have hpi := Real.pi_pos
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hden : (0 : ℝ) < (2 * (k : ℝ) + 1) * π := by positivity
  have hab : 2 * (k : ℝ) * π + π / 4 ≤ 2 * (k : ℝ) * π + 3 * π / 4 := by linarith
  set c : ℝ := √2 / 2 / ((2 * (k : ℝ) + 1) * π) with hcdef
  have hlow : ∀ x ∈ Icc (2 * (k : ℝ) * π + π / 4) (2 * (k : ℝ) * π + 3 * π / 4),
      c ≤ |Real.sinc x| := by
    intro x hx
    have h1 : 2 * (k : ℝ) * π + π / 4 ≤ x := hx.1
    have h2 : x ≤ 2 * (k : ℝ) * π + 3 * π / 4 := hx.2
    have hx0 : (0 : ℝ) < x := by nlinarith
    have hxle : x ≤ (2 * (k : ℝ) + 1) * π := by nlinarith
    have hsin := sqrt_two_div_two_le_abs_sin h1 h2
    rw [Real.sinc_of_ne_zero (ne_of_gt hx0), abs_div, abs_of_pos hx0, hcdef]
    rw [div_le_div_iff₀ hden hx0]
    nlinarith [hsin, hx0, hxle, hs2]
  have hmono := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (μ := MeasureTheory.volume) (c := c))
    (Continuous.intervalIntegrable (by fun_prop) _ _) hlow
  rw [intervalIntegral.integral_const] at hmono
  refine le_trans (le_of_eq ?_) hmono
  rw [smul_eq_mul, hcdef]
  field_simp
  ring

/-- The partial integrals of `|sinc|` over `[0, 2Kπ]` dominate a multiple of the harmonic sum. -/
theorem harmonic_le_integral_abs_sinc (K : ℕ) :
    √2 / 8 * (∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1))
      ≤ ∫ x in (0:ℝ)..(2 * (K : ℝ) * π), |Real.sinc x| := by
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun x => |Real.sinc x|) MeasureTheory.volume u v :=
    fun u v => Continuous.intervalIntegrable (by fun_prop) _ _
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x : ℝ => |Real.sinc x|) (a := fun k : ℕ => 2 * (k : ℝ) * π) (n := K)
    (fun k _ => hint _ _)
  have hstep : ∀ k : ℕ, √2 / 8 * (1 / ((k : ℝ) + 1))
      ≤ ∫ x in (2 * (k : ℝ) * π)..(2 * ((k + 1 : ℕ) : ℝ) * π), |Real.sinc x| := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hblock := block_le_integral_abs_sinc k
    have hnest : (∫ x in (2 * (k : ℝ) * π + π / 4)..(2 * (k : ℝ) * π + 3 * π / 4), |Real.sinc x|)
        ≤ ∫ x in (2 * (k : ℝ) * π)..(2 * ((k + 1 : ℕ) : ℝ) * π), |Real.sinc x| := by
      refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) ?_ ?_ (hint _ _)
      · push_cast
        nlinarith
      · filter_upwards with x
        exact abs_nonneg _
    have hcmp : √2 / 8 * (1 / ((k : ℝ) + 1)) ≤ √2 / (4 * (2 * (k : ℝ) + 1)) := by
      rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hs2, hk0]
    linarith [hblock, hnest, hcmp]
  have hsum : √2 / 8 * (∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1))
      ≤ ∑ k ∈ Finset.range K, ∫ x in (2 * (k : ℝ) * π)..(2 * ((k + 1 : ℕ) : ℝ) * π),
          |Real.sinc x| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hstep k
  rw [hadj] at hsum
  simpa using hsum

/-- **`sinc` is not Lebesgue integrable on the half-line.** This is what forces the Dirichlet
integral to be stated as a limit. -/
theorem not_integrableOn_sinc_Ioi : ¬ IntegrableOn Real.sinc (Ioi (0:ℝ)) := by
  intro h
  have hpi := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have habs : IntegrableOn (fun x => |Real.sinc x|) (Ioi (0:ℝ)) := h.norm
  set M : ℝ := ∫ x in Ioi (0:ℝ), |Real.sinc x| with hM
  have hle : ∀ K : ℕ, (∫ x in (0:ℝ)..(2 * (K : ℝ) * π), |Real.sinc x|) ≤ M := by
    intro K
    have hK0 : (0 : ℝ) ≤ 2 * (K : ℝ) * π := by positivity
    rw [intervalIntegral.integral_of_le hK0, hM]
    refine setIntegral_mono_set habs (ae_of_all _ fun x => abs_nonneg _) ?_
    exact ae_of_all _ fun x hx => hx.1
  have hdiv : Tendsto (fun K : ℕ => √2 / 8 * (∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1)))
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨K, hK⟩ := (hdiv.eventually_gt_atTop M).exists
  exact absurd (le_trans (harmonic_le_integral_abs_sinc K) (hle K)) (not_le.mpr hK)

/-- **The Bochner integral of `sinc` over the half-line is `0`** — by Lean's convention for the
integral of a non-integrable function, not because the Dirichlet integral vanishes. The Dirichlet
integral is `Real.tendsto_intervalIntegral_sinc`, a limit of interval integrals, and
its value is `π/2`. -/
theorem integral_sinc_Ioi_eq_zero : ∫ x in Ioi (0:ℝ), Real.sinc x = 0 :=
  integral_undef not_integrableOn_sinc_Ioi

/-- **The junk value is not the Dirichlet value.** `π/2` is the limit of the interval integrals
(`Real.tendsto_intervalIntegral_sinc`); the Bochner integral over `Ioi 0` is `0`. Reading the
latter as "the Dirichlet integral" gives the wrong number, and this is the statement that says so.
-/
example : (∫ x in Ioi (0:ℝ), Real.sinc x) ≠ π / 2 := by
  rw [integral_sinc_Ioi_eq_zero]
  have := Real.pi_pos
  intro hc
  linarith

/-- **The two-sided Dirichlet integral.** -/
theorem tendsto_intervalIntegral_sinc_symm :
    Tendsto (fun T : ℝ => ∫ x in (-T)..T, Real.sinc x) atTop (𝓝 π) := by
  have hdouble : ∀ T : ℝ, (∫ x in (-T)..T, Real.sinc x) = 2 * ∫ x in (0:ℝ)..T, Real.sinc x := by
    intro T
    exact intervalIntegral.integral_symm_eq_two_mul_of_even (fun x => Real.sinc_neg x)
      (Continuous.intervalIntegrable Real.continuous_sinc _ _)
  have h := tendsto_intervalIntegral_sinc.const_mul (2 : ℝ)
  rw [show (2 : ℝ) * (π / 2) = π by ring] at h
  exact h.congr fun T => (hdouble T).symm

/-! ### A pointer on moment monotonicity

`MeasureTheory.Integrable.of_abs_rpow_le` and `MeasureTheory.Integrable.of_abs_pow_le` of
`PricedGrammars.Classical.Probability.Integrals` are the `|·|` forms of Mathlib's
integrability lemmas for powers of `‖·‖` of lower exponent; on `ℝ` the norm is the absolute value.
-/

end Real
