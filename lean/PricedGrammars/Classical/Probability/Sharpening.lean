/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PricedGrammars.Classical.Probability.EsseenSmoothing
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Fernique
import PricedGrammars.Classical.Probability.BerryEsseen

/-!
# Sharpening: the two integrals that gate the classical constants

`PricedGrammars.Classical.Probability.EsseenSmoothing` and
`PricedGrammars.Classical.Probability.BerryEsseen` state Esseen's smoothing inequality and
the Berry–Esseen theorem with explicit but non-classical constants. This file evaluates two
integrals exactly — the Gaussian second moment on the half-line and the squared Dirichlet integral
`∫₀^∞ (sin x / x)² = π/2`, hence the total mass `1` of the Fejér kernel — and restates Esseen's
inequality with the classical Fourier constant `2/π` and the Berry–Esseen theorem with the
constant `11`.

## Main results

* `ProbabilityTheory.integral_sq_mul_exp_neg_mul_sq_Ioi` — the **Gaussian second moment**
  `∫ x in Ioi 0, x²·exp (−b·x²) = (1/4)·√(π/b³)` for `0 < b`.
* `ProbabilityTheory.intervalIntegral_sq_mul_exp_le`,
  `ProbabilityTheory.intervalIntegral_sq_mul_exp_sixth_le` — the resulting bound on every
  initial segment `[0, T]`, `T ≥ 0`, for `c > 0`; at `c = 1/6` the bound is
  `(3/2)·√(6π)`, where `ProbabilityTheory.BerryEsseen.integral_sq_mul_exp_le` gives `37`.
* `ProbabilityTheory.integral_sin_sq_div_sq_Ioi` — `∫ x in Ioi 0, sin² x / x² = π/2`, as a
  Bochner integral; `Real.integral_sinc_sq_Ioi` and `Real.integral_sinc_sq` (value `π` on the
  line) are its `sinc` forms.
* `ProbabilityTheory.integral_fejerKernel_eq_one` — the Fejér kernel has total mass `1`, for
  every scale `T > 0`.
* `ProbabilityTheory.Esseen.abs_sub_le_of_smoothed_64_div_pi` — the anti-smoothing inequality
  `|F z − G z| ≤ 2B + (64/π)(m₀/T)`, for `F` monotone with values in `[0, 1]`, `G` with values in
  `[0, 1]` and Lipschitz constant `m₀ > 0`, `T > 0`, and a bound `B ≥ 0` on the Fejér-smoothed
  difference.
* `ProbabilityTheory.Esseen.abs_cdf_sub_le_esseen_64_div_pi`,
  `ProbabilityTheory.Esseen.kolmogorovDist_le_esseen_64_div_pi` — Esseen's inequality with
  Fourier constant `2/π` and smoothing constant `64/π`, for probability measures `μ`, `ν` on `ℝ`
  with integrable first moments, `T > 0`, and (in both) the distribution function of `ν`
  Lipschitz with constant `m₀ > 0`.
* `ProbabilityTheory.BerryEsseen.kolmogorovDist_le_of_charFun_gap_64_div_pi` — the composition step
  against the standard Gaussian, for a probability law `ν` with integrable first moment whose
  characteristic-function gap is bounded by `A·t³·exp (−c t²)` on `(0, T]`, with `A ≥ 0`, `c > 0`
  and `T > 0`.
* `ProbabilityTheory.BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_le_eleven` — Berry–Esseen with
  constant `11` for an independent, identically distributed sequence with mean `0`, variance `1`
  and integrable third absolute moment, `n ≠ 0`.
* `ProbabilityTheory.BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_sub_le_eleven` — the general form,
  mean `m`, variance `σ² > 0`, bound `11·ρ/(σ³√n)`, where `ρ` is the third central absolute moment.

## Modeling decisions

* The two integrals are Bochner integrals over `Ioi 0` with respect to Lebesgue measure; both
  integrands are absolutely integrable, unlike `sin x / x`
  (`PricedGrammars.Classical.Probability.SincIntegral`).
* Distances between laws are `ProbabilityTheory.kolmogorovDist`, the supremum distance of
  distribution functions; the reference law is Mathlib's `gaussianReal 0 1`.
* The Berry–Esseen hypotheses are the classical ones, written as `iIndepFun X P`, identical
  distribution of every `X i` with `X 0`, and integrability of `|X 0 − m|³`; the moments are
  given as equations on Bochner integrals.
* The `sinc` statements live in the `Real` namespace, the Fejér, Esseen and Berry–Esseen ones in
  `ProbabilityTheory`.

## Scope

* Only the Fourier constant reaches its classical value `2/π`. The smoothing constant `64/π ≈ 20.4`
  is `8/3` times the classical `24/π ≈ 7.64`; neither it nor the Berry–Esseen constant `11` is
  claimed optimal.
* This file evaluates the Gaussian moment for the second moment only; the general exponent is
  `Real.integral_rpow_mul_exp_neg_mul_sq_Ioi` of
  `PricedGrammars.Classical.Probability.Integrals`.
* The Berry–Esseen statements are for independent, identically distributed sequences; the
  non-identically distributed case is not stated.

## Implementation notes

The Gaussian second moment is obtained from an explicit antiderivative and Mathlib's Gaussian
integral on the half-line; the squared Dirichlet integral from the Laplace representation
`1/x² = ∫₀^∞ s·e^{−sx} ds` and an exchange of the order of integration.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.,
  Wiley, 1971, Chapter XVI (Esseen's smoothing inequality and the Berry–Esseen theorem).
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Chapter V.
* The second-moment formula is the case `s = 2` of
  `∫₀^∞ xˢ e^{−bx²} dx = Γ((s+1)/2)/(2 b^{(s+1)/2})`.

## Tags

Dirichlet integral, sinc, Gaussian moment, Fejér kernel, Esseen
-/

@[expose] public section

open scoped NNReal ENNReal

open MeasureTheory Set Real

namespace ProbabilityTheory

/-! ### The Gaussian second moment -/

/-- `x ↦ x²·exp (−b x²)` is integrable on the half-line for `b > 0`. -/
theorem integrableOn_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  change x ^ (2 : ℝ) * Real.exp (-b * x ^ 2) = x ^ 2 * Real.exp (-b * x ^ 2)
  rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **Sharpness of `0 < b`.** For `b ≤ 0` the integrand is not integrable on the half-line, so
the hypothesis of `integrableOn_sq_mul_exp_neg_mul_sq` cannot be dropped. -/
example {b : ℝ} (hb : b ≤ 0) :
    ¬ IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) (Set.Ioi 0) := by
  intro h
  have h1 : IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) (Set.Ioi 1) :=
    h.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-b * x ^ 2)) (Set.Ioi 1) := by
    refine Integrable.mono' h1 ((Continuous.aestronglyMeasurable (by fun_prop)).restrict) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx2 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos (-b * x ^ 2)]
  have hIoc : IntegrableOn (fun x : ℝ => Real.exp (-b * x ^ 2)) (Set.Ioc 0 1) :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have hunion : IntegrableOn (fun x : ℝ => Real.exp (-b * x ^ 2)) (Set.Ioi 0) := by
    have hset : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    rw [hset]
    exact hIoc.union hIoi
  have := integrableOn_Ioi_exp_neg_mul_sq_iff.mp hunion
  linarith

/-- The antiderivative behind the second-moment formula, for `b ≠ 0`. -/
theorem hasDerivAt_sq_mul_exp {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => -y / (2 * b) * Real.exp (-b * y ^ 2))
      (x ^ 2 * Real.exp (-b * x ^ 2) - 1 / (2 * b) * Real.exp (-b * x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y / (2 * b)) (-1 / (2 * b)) x := by
    simpa using ((hasDerivAt_neg x).div_const (2 * b))
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-b * y ^ 2))
      (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
    have hp : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-b * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (-b))
    simpa [mul_comm] using hp.exp
  have h := h1.mul h2
  refine h.congr_deriv ?_
  field_simp
  ring

/-- **The Gaussian second moment on the half-line.** The companion of Mathlib's zeroth moment
`integral_gaussian_Ioi`: `∫₀^∞ x²·exp (−b x²) dx = (1/4)·√(π/b³)` for `b > 0`. -/
theorem integral_sq_mul_exp_neg_mul_sq_Ioi {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) = 1 / 4 * √(π / b ^ 3) := by
  have hbne : b ≠ 0 := ne_of_gt hb
  have hg : IntegrableOn (fun x : ℝ => Real.exp (-b * x ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have hsq := integrableOn_sq_mul_exp_neg_mul_sq hb
  have hint : IntegrableOn
      (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2) - 1 / (2 * b) * Real.exp (-b * x ^ 2))
      (Ioi 0) := hsq.sub (hg.const_mul _)
  have htend : Filter.Tendsto (fun y : ℝ => -y / (2 * b) * Real.exp (-b * y ^ 2)) Filter.atTop
      (nhds 0) := by
    have hlim : Filter.Tendsto (fun y : ℝ => y * Real.exp (-b * y ^ 2)) Filter.atTop (nhds 0) := by
      have hmaj : Filter.Tendsto (fun y : ℝ => (b * y)⁻¹) Filter.atTop (nhds 0) :=
        Filter.Tendsto.comp tendsto_inv_atTop_zero (Filter.tendsto_id.const_mul_atTop hb)
      refine squeeze_zero' ?_ ?_ hmaj
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
        positivity
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
        have hby : (0 : ℝ) < b * y ^ 2 := by positivity
        have hexp : b * y ^ 2 ≤ Real.exp (b * y ^ 2) := by
          have := Real.add_one_le_exp (b * y ^ 2)
          linarith
        have hpos : (0 : ℝ) < Real.exp (b * y ^ 2) := Real.exp_pos _
        have hkey : Real.exp (-b * y ^ 2) ≤ (b * y ^ 2)⁻¹ := by
          rw [show -b * y ^ 2 = -(b * y ^ 2) by ring, Real.exp_neg]
          exact inv_anti₀ hby hexp
        calc y * Real.exp (-b * y ^ 2) ≤ y * (b * y ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hkey hy.le
          _ = (b * y)⁻¹ := by field_simp
    have := hlim.const_mul (-1 / (2 * b))
    rw [mul_zero] at this
    refine this.congr fun y => ?_
    field_simp
  have hzero : ∫ x in Ioi (0 : ℝ),
      (x ^ 2 * Real.exp (-b * x ^ 2) - 1 / (2 * b) * Real.exp (-b * x ^ 2)) = 0 := by
    have := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun y : ℝ => -y / (2 * b) * Real.exp (-b * y ^ 2))
      (f' := fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2) - 1 / (2 * b) * Real.exp (-b * x ^ 2))
      (fun x _ => hasDerivAt_sq_mul_exp hbne x) hint htend
    simpa using this
  rw [integral_sub hsq (hg.const_mul _), integral_const_mul, integral_gaussian_Ioi] at hzero
  have hval : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) = 1 / (2 * b) * (√(π / b) / 2) := by
    linarith
  rw [hval]
  have hb3 : √(π / b ^ 3) = √(π / b) / b := by
    have hpb : (0 : ℝ) ≤ π / b := by positivity
    rw [show π / b ^ 3 = (π / b) * (1 / b) ^ 2 by field_simp, Real.sqrt_mul hpb,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / b)]
    field_simp
  rw [hb3]
  field_simp
  ring

/-- The majorant integral of `ProbabilityTheory.BerryEsseen.integral_sq_mul_exp_le` over any initial
segment `[0, T]` is at most the exact half-line value `(1/4)·√(π/c³)`, for `c > 0` and `T ≥ 0`. -/
theorem intervalIntegral_sq_mul_exp_le {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0:ℝ)..T, t ^ 2 * Real.exp (-c * t ^ 2) ≤ 1 / 4 * √(π / c ^ 3) := by
  rw [intervalIntegral.integral_of_le hT, ← integral_sq_mul_exp_neg_mul_sq_Ioi hc]
  refine setIntegral_mono_set (integrableOn_sq_mul_exp_neg_mul_sq hc)
    (ae_of_all _ fun t => by positivity) ?_
  exact ae_of_all _ fun t ht => ht.1

/-- The instance at `c = 1/6`: the bound is the half-line value `(3/2)·√(6π) ≈ 6.512`, where
`ProbabilityTheory.BerryEsseen.integral_sq_mul_exp_le` gives `37`. -/
theorem intervalIntegral_sq_mul_exp_sixth_le {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0:ℝ)..T, t ^ 2 * Real.exp (-t ^ 2 / 6) ≤ 3 / 2 * √(6 * π) := by
  have hcongr : (fun t : ℝ => t ^ 2 * Real.exp (-(1 / 6 : ℝ) * t ^ 2))
      = fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2 / 6) := by
    funext t; congr 2; ring
  have h := intervalIntegral_sq_mul_exp_le (c := 1 / 6) (by norm_num) hT
  rw [show (fun t : ℝ => t ^ 2 * Real.exp (-(1 / 6 : ℝ) * t ^ 2))
      = fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2 / 6) from hcongr] at h
  refine h.trans (le_of_eq ?_)
  have hval : π / (1 / 6 : ℝ) ^ 3 = 36 * (6 * π) := by norm_num; ring
  rw [hval, show (36 : ℝ) * (6 * π) = 6 ^ 2 * (6 * π) by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)]
  ring

/-! ### The Dirichlet integral

The target is `∫ x in Ioi 0, (sin x / x)² = π/2`, an honest Bochner integral (unlike
`∫ sin x / x`, which converges only improperly), reached through the Laplace representation
`1/x² = ∫₀^∞ s·e^{−sx} ds` and an exchange of the order of integration.
-/

/-- A linear factor against a decaying exponential vanishes at infinity. -/
theorem tendsto_linear_mul_exp_neg_mul (c d : ℝ) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun u : ℝ => (c * u + d) * Real.exp (-u * x)) Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun u : ℝ => u * x) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_mul_const hx
  have h1 : Filter.Tendsto (fun v : ℝ => v * Real.exp (-v)) Filter.atTop (nhds 0) := by
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa using this
  have h2 : Filter.Tendsto (fun v : ℝ => Real.exp (-v)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h3 : Filter.Tendsto (fun v : ℝ => c / x * (v * Real.exp (-v)) + d * Real.exp (-v))
      Filter.atTop (nhds 0) := by
    have := (h1.const_mul (c / x)).add (h2.const_mul d)
    simpa using this
  have h4 := h3.comp hmul
  refine h4.congr fun u => ?_
  simp only [Function.comp_apply]
  rw [show -u * x = -(u * x) by ring]
  field_simp

/-- A bounded factor against a decaying exponential vanishes at infinity. -/
theorem tendsto_bdd_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ} {M : ℝ}
    (hg : ∀ y, |g y| ≤ M) :
    Filter.Tendsto (fun y : ℝ => g y * Real.exp (-s * y)) Filter.atTop (nhds 0) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hg 0)
  have hmaj : Filter.Tendsto (fun y : ℝ => M * Real.exp (-y * s)) Filter.atTop (nhds 0) := by
    have := tendsto_linear_mul_exp_neg_mul 0 M hs
    simpa using this
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -s * y = -y * s by ring]
  exact mul_le_mul_of_nonneg_right (hg y) (Real.exp_pos _).le

/-- The antiderivative behind the Laplace representation of `1/x²`, for `x ≠ 0`. -/
theorem hasDerivAt_laplace_kernel {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    HasDerivAt (fun v : ℝ => -(v * x + 1) * Real.exp (-v * x) / x ^ 2)
      (u * Real.exp (-u * x)) u := by
  have h1 : HasDerivAt (fun v : ℝ => -(v * x + 1)) (-x) u := by
    have h : HasDerivAt (fun v : ℝ => v * x + 1) x u := by
      simpa using ((hasDerivAt_id u).mul_const x).add_const (1 : ℝ)
    exact h.neg
  have h2 : HasDerivAt (fun v : ℝ => Real.exp (-v * x)) (Real.exp (-u * x) * -x) u := by
    have hp : HasDerivAt (fun v : ℝ => -v * x) (-x) u := by
      simpa using (hasDerivAt_neg u).mul_const x
    simpa using hp.exp
  have h := (h1.mul h2).div_const (x ^ 2)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- The Laplace antiderivative vanishes at infinity for `x > 0`. -/
theorem tendsto_laplace_kernel {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun v : ℝ => -(v * x + 1) * Real.exp (-v * x) / x ^ 2) Filter.atTop
      (nhds 0) := by
  have h := (tendsto_linear_mul_exp_neg_mul (-x) (-1) hx).div_const (x ^ 2)
  rw [zero_div] at h
  refine h.congr fun u => ?_
  ring

/-- `s ↦ s·e^{−sx}` is integrable on the half-line for `x > 0`. -/
theorem integrableOn_mul_exp_neg_mul {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => s * Real.exp (-s * x)) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg (a := 0) (l := 0) ?_
    (fun u _ => hasDerivAt_laplace_kernel (ne_of_gt hx) u) ?_ (tendsto_laplace_kernel hx)
  · exact ((hasDerivAt_laplace_kernel (ne_of_gt hx) 0).continuousAt).continuousWithinAt
  · intro u hu
    have hu0 : (0 : ℝ) < u := hu
    positivity

/-- **The Laplace representation of `1/x²`**: `∫₀^∞ s·e^{−sx} ds = 1/x²` for `x > 0`. -/
theorem integral_mul_exp_neg_mul_Ioi {x : ℝ} (hx : 0 < x) :
    ∫ s in Ioi (0:ℝ), s * Real.exp (-s * x) = 1 / x ^ 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
    (f := fun v : ℝ => -(v * x + 1) * Real.exp (-v * x) / x ^ 2)
    (f' := fun u : ℝ => u * Real.exp (-u * x))
    (fun u _ => hasDerivAt_laplace_kernel (ne_of_gt hx) u) (integrableOn_mul_exp_neg_mul hx)
    (tendsto_laplace_kernel hx)
  rw [h, show (-0 : ℝ) * x = 0 by ring, Real.exp_zero]
  field_simp
  ring

/-- `x ↦ sin²x·e^{−sx}` is integrable on the half-line for `s > 0`. -/
theorem integrableOn_sin_sq_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.sin x ^ 2 * Real.exp (-s * x)) (Ioi 0) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hs)
    ((Continuous.aestronglyMeasurable (by fun_prop)).restrict) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (sq_nonneg (Real.sin x))]
  have hsin : Real.sin x ^ 2 ≤ 1 := by nlinarith [Real.neg_one_le_sin x, Real.sin_le_one x]
  nlinarith [Real.exp_pos (-s * x)]

/-- The antiderivative behind the Laplace transform of `sin²`, for `s > 0`. -/
theorem hasDerivAt_sinSqLaplace {s : ℝ} (hs : 0 < s) (y : ℝ) :
    HasDerivAt (fun v : ℝ => (-Real.exp (-s * v) / s
        - Real.exp (-s * v) * (-s * Real.cos (2 * v) + 2 * Real.sin (2 * v)) / (s ^ 2 + 4)) / 2)
      (Real.sin y ^ 2 * Real.exp (-s * y)) y := by
  have hsne : s ≠ 0 := ne_of_gt hs
  have hs4 : (s : ℝ) ^ 2 + 4 ≠ 0 := by positivity
  have he : HasDerivAt (fun v : ℝ => Real.exp (-s * v)) (Real.exp (-s * y) * -s) y := by
    have hp : HasDerivAt (fun v : ℝ => -s * v) (-s) y := by
      simpa using (hasDerivAt_id y).const_mul (-s)
    simpa using hp.exp
  have hc : HasDerivAt (fun v : ℝ => Real.cos (2 * v)) (-Real.sin (2 * y) * 2) y := by
    have hp : HasDerivAt (fun v : ℝ => 2 * v) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    simpa using hp.cos
  have hsn : HasDerivAt (fun v : ℝ => Real.sin (2 * v)) (Real.cos (2 * y) * 2) y := by
    have hp : HasDerivAt (fun v : ℝ => 2 * v) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    simpa using hp.sin
  have hA : HasDerivAt (fun v : ℝ => -Real.exp (-s * v) / s) (Real.exp (-s * y)) y := by
    refine (he.neg.div_const s).congr_deriv ?_
    field_simp
  have hB : HasDerivAt
      (fun v : ℝ => Real.exp (-s * v) * (-s * Real.cos (2 * v) + 2 * Real.sin (2 * v))
        / (s ^ 2 + 4)) (Real.exp (-s * y) * Real.cos (2 * y)) y := by
    refine ((he.mul ((hc.const_mul (-s)).add (hsn.const_mul 2))).div_const (s ^ 2 + 4)).congr_deriv
      ?_
    simp only [Pi.add_apply]
    field_simp
    ring
  refine ((hA.sub hB).div_const 2).congr_deriv ?_
  have hcos : Real.cos (2 * y) = 1 - 2 * Real.sin y ^ 2 := Real.cos_two_mul_eq_one_sub y
  rw [hcos]
  ring

/-- **The Laplace transform of `sin²`**: `∫₀^∞ sin² x·e^{−sx} dx = 2/(s·(s² + 4))` for `s > 0`. -/
theorem integral_sin_sq_mul_exp_neg_mul_Ioi {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0:ℝ), Real.sin x ^ 2 * Real.exp (-s * x) = 2 / (s * (s ^ 2 + 4)) := by
  have hsne : s ≠ 0 := ne_of_gt hs
  have hs4 : (s : ℝ) ^ 2 + 4 ≠ 0 := by positivity
  have hlim : Filter.Tendsto (fun v : ℝ => (-Real.exp (-s * v) / s
      - Real.exp (-s * v) * (-s * Real.cos (2 * v) + 2 * Real.sin (2 * v)) / (s ^ 2 + 4)) / 2)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ => -Real.exp (-s * y) / s) Filter.atTop (nhds 0) := by
      have h0 := tendsto_bdd_mul_exp_neg_mul hs (g := fun _ : ℝ => (-1 : ℝ)) (M := 1)
        (fun _ => by norm_num)
      have h := h0.div_const s
      rw [zero_div] at h
      refine h.congr fun y => ?_
      ring
    have hb : ∀ y : ℝ, |(-s * Real.cos (2 * y) + 2 * Real.sin (2 * y))| ≤ |s| + 2 := by
      intro y
      have hcy := Real.abs_cos_le_one (2 * y)
      have hsy := Real.abs_sin_le_one (2 * y)
      calc |(-s * Real.cos (2 * y) + 2 * Real.sin (2 * y))|
          ≤ |(-s) * Real.cos (2 * y)| + |2 * Real.sin (2 * y)| := abs_add_le _ _
        _ = |s| * |Real.cos (2 * y)| + 2 * |Real.sin (2 * y)| := by
            rw [abs_mul, abs_mul, abs_neg]; norm_num
        _ ≤ |s| * 1 + 2 * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hcy (abs_nonneg s))
              (mul_le_mul_of_nonneg_left hsy (by norm_num))
        _ = |s| + 2 := by ring
    have h2 : Filter.Tendsto (fun y : ℝ => Real.exp (-s * y)
        * (-s * Real.cos (2 * y) + 2 * Real.sin (2 * y)) / (s ^ 2 + 4)) Filter.atTop (nhds 0) := by
      have h0 := tendsto_bdd_mul_exp_neg_mul hs
        (g := fun y : ℝ => -s * Real.cos (2 * y) + 2 * Real.sin (2 * y)) (M := |s| + 2) hb
      have h := h0.div_const (s ^ 2 + 4)
      rw [zero_div] at h
      refine h.congr fun y => ?_
      ring
    have h := (h1.sub h2).div_const 2
    rw [sub_zero, zero_div] at h
    exact h
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := 0)
    (f := fun v : ℝ => (-Real.exp (-s * v) / s
      - Real.exp (-s * v) * (-s * Real.cos (2 * v) + 2 * Real.sin (2 * v)) / (s ^ 2 + 4)) / 2)
    (f' := fun x : ℝ => Real.sin x ^ 2 * Real.exp (-s * x))
    (fun y _ => hasDerivAt_sinSqLaplace hs y) (integrableOn_sin_sq_mul_exp_neg_mul hs) hlim
  rw [h, show (-s : ℝ) * 0 = 0 by ring, Real.exp_zero, show (2 : ℝ) * 0 = 0 by ring,
    Real.cos_zero, Real.sin_zero]
  field_simp
  ring

/-- The squared sinc is dominated by `2·(1 + x²)⁻¹` at `x > 0`. -/
theorem sin_sq_div_sq_le {x : ℝ} (hx : 0 < x) :
    Real.sin x ^ 2 / x ^ 2 ≤ 2 * (1 + x ^ 2)⁻¹ := by
  have hx2 : (0 : ℝ) < x ^ 2 := by positivity
  have hb : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [show (2 : ℝ) * (1 + x ^ 2)⁻¹ = 2 / (1 + x ^ 2) by rw [div_eq_mul_inv],
    div_le_div_iff₀ hx2 hb]
  rcases le_or_gt 1 x with h1 | h1
  · have hone : Real.sin x ^ 2 ≤ 1 := by
      nlinarith [Real.neg_one_le_sin x, Real.sin_le_one x]
    nlinarith
  · have hsx : Real.sin x ^ 2 ≤ x ^ 2 := by
      have h : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
      have h2 := mul_self_le_mul_self (abs_nonneg (Real.sin x)) h
      rwa [abs_mul_abs_self, abs_mul_abs_self, ← sq, ← sq] at h2
    have hx21 : x ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsx hb.le,
      mul_le_mul_of_nonneg_left hx21 hx2.le]

/-- The squared sinc is integrable on the half-line. -/
theorem integrableOn_sin_sq_div_sq :
    IntegrableOn (fun x : ℝ => Real.sin x ^ 2 / x ^ 2) (Ioi 0) := by
  refine Integrable.mono' (g := fun x : ℝ => 2 * (1 + x ^ 2)⁻¹)
    (integrable_inv_one_add_sq.const_mul 2).integrableOn ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    positivity
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.sin x ^ 2 / x ^ 2)]
    exact sin_sq_div_sq_le hx0

/-- `∫ s in Ioi 0, 2/(s²+4) = π/2`, by the arctangent. -/
theorem integral_two_div_sq_add_four_Ioi :
    ∫ s in Ioi (0:ℝ), 2 / (s ^ 2 + 4) = π / 2 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun v : ℝ => Real.arctan (v / 2)) (2 / (y ^ 2 + 4)) y := by
    intro y
    have h1 : HasDerivAt (fun v : ℝ => v / 2) (1 / 2) y := by
      simpa using (hasDerivAt_id y).div_const 2
    have h := (Real.hasDerivAt_arctan (y / 2)).comp y h1
    refine h.congr_deriv ?_
    have h4 : (y : ℝ) ^ 2 + 4 ≠ 0 := by positivity
    field_simp
    ring
  have hint : IntegrableOn (fun s : ℝ => 2 / (s ^ 2 + 4)) (Ioi 0) := by
    have hcont : Continuous fun s : ℝ => 2 / (s ^ 2 + 4) :=
      continuous_const.div (by fun_prop) fun s => by positivity
    refine Integrable.mono' (g := fun s : ℝ => 2 * (1 + s ^ 2)⁻¹)
      (integrable_inv_one_add_sq.const_mul 2).integrableOn
      (hcont.aestronglyMeasurable.restrict) ?_
    filter_upwards with s
    have hb : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have hc : (0 : ℝ) < s ^ 2 + 4 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 / (s ^ 2 + 4)),
      show (2 : ℝ) * (1 + s ^ 2)⁻¹ = 2 / (1 + s ^ 2) by rw [div_eq_mul_inv],
      div_le_div_iff₀ hc hb]
    nlinarith
  have hlim : Filter.Tendsto (fun v : ℝ => Real.arctan (v / 2)) Filter.atTop (nhds (π / 2)) := by
    have hdiv : Filter.Tendsto (fun s : ℝ => s / 2) Filter.atTop Filter.atTop := by
      simpa using Filter.tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (m := π / 2)
    (f := fun v : ℝ => Real.arctan (v / 2)) (f' := fun s : ℝ => 2 / (s ^ 2 + 4))
    (fun y _ => hd y) hint hlim
  rw [h]
  norm_num

/-- **The Dirichlet integral**, in its absolutely convergent squared form. This is the evaluation
that gates the classical constants of Esseen's inequality. -/
theorem integral_sin_sq_div_sq_Ioi :
    ∫ x in Ioi (0:ℝ), Real.sin x ^ 2 / x ^ 2 = π / 2 := by
  set μ : Measure ℝ := volume.restrict (Ioi (0:ℝ)) with hμ
  set F : ℝ → ℝ → ℝ := fun x s => Real.sin x ^ 2 * (s * Real.exp (-s * x)) with hF
  have hmeas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    refine Continuous.aestronglyMeasurable ?_
    rw [hF]
    unfold Function.uncurry
    fun_prop
  have hslice : ∀ᵐ x ∂μ, Integrable (fun s => F x s) μ := by
    rw [hμ, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    exact (integrableOn_mul_exp_neg_mul hx).const_mul _
  have hnorm : ∀ᵐ x ∂μ, (∫ s, ‖F x s‖ ∂μ) = Real.sin x ^ 2 / x ^ 2 := by
    rw [hμ, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx0 : (0 : ℝ) < x := hx
    have hcongr : (∫ s in Ioi (0:ℝ), ‖Real.sin x ^ 2 * (s * Real.exp (-s * x))‖)
        = ∫ s in Ioi (0:ℝ), Real.sin x ^ 2 * (s * Real.exp (-s * x)) :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs => by
        have hs0 : (0 : ℝ) < s := hs
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change (∫ s in Ioi (0:ℝ), ‖Real.sin x ^ 2 * (s * Real.exp (-s * x))‖) = _
    rw [hcongr, integral_const_mul, integral_mul_exp_neg_mul_Ioi hx0]
    ring
  have hnormint : Integrable (fun x => ∫ s, ‖F x s‖ ∂μ) μ := by
    refine (integrableOn_sin_sq_div_sq).congr ?_
    filter_upwards [hnorm] with x hx
    rw [hx]
  have hprod : Integrable (Function.uncurry F) (μ.prod μ) :=
    (MeasureTheory.integrable_prod_iff hmeas).mpr ⟨hslice, hnormint⟩
  have hswap := MeasureTheory.integral_integral_swap hprod
  -- the left-hand iterated integral is the target
  have hL : (∫ x, ∫ s, F x s ∂μ ∂μ) = ∫ x in Ioi (0:ℝ), Real.sin x ^ 2 / x ^ 2 := by
    have hpt : ∀ x ∈ Ioi (0:ℝ), (∫ s, F x s ∂μ) = Real.sin x ^ 2 / x ^ 2 := by
      intro x hx
      have hx0 : (0 : ℝ) < x := hx
      change (∫ s in Ioi (0:ℝ), Real.sin x ^ 2 * (s * Real.exp (-s * x))) = _
      rw [integral_const_mul, integral_mul_exp_neg_mul_Ioi hx0]
      ring
    change (∫ x in Ioi (0:ℝ), ∫ s, F x s ∂μ) = _
    exact setIntegral_congr_fun measurableSet_Ioi hpt
  -- the right-hand one is the arctangent integral
  have hR : (∫ s, ∫ x, F x s ∂μ ∂μ) = ∫ s in Ioi (0:ℝ), 2 / (s ^ 2 + 4) := by
    have hpt : ∀ s ∈ Ioi (0:ℝ), (∫ x, F x s ∂μ) = 2 / (s ^ 2 + 4) := by
      intro s hs
      have hs0 : (0 : ℝ) < s := hs
      have hcongr : (∫ x in Ioi (0:ℝ), Real.sin x ^ 2 * (s * Real.exp (-s * x)))
          = ∫ x in Ioi (0:ℝ), s * (Real.sin x ^ 2 * Real.exp (-s * x)) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
      change (∫ x in Ioi (0:ℝ), Real.sin x ^ 2 * (s * Real.exp (-s * x))) = _
      rw [hcongr, integral_const_mul, integral_sin_sq_mul_exp_neg_mul_Ioi hs0]
      have h4 : (s : ℝ) ^ 2 + 4 ≠ 0 := by positivity
      field_simp
    change (∫ s in Ioi (0:ℝ), ∫ x, F x s ∂μ) = _
    exact setIntegral_congr_fun measurableSet_Ioi hpt
  rw [← hL, hswap, hR, integral_two_div_sq_add_four_Ioi]

/-! ### The exact Fejér mass -/

end ProbabilityTheory

namespace Real

open ProbabilityTheory


/-- The squared sinc is Lebesgue integrable, by comparison with the Fejér kernel at scale `2`. -/
theorem integrable_sinc_sq : Integrable (fun u : ℝ => Real.sinc u ^ 2) := by
  have hpi := Real.pi_pos
  have h := (integrable_fejerKernel (show (0:ℝ) < 2 by norm_num)).const_mul π
  refine h.congr ?_
  filter_upwards with u
  rw [fejerKernel, show (2 : ℝ) * u / 2 = u by ring]
  field_simp

/-- The squared sinc over the half-line: the Dirichlet integral. -/
theorem integral_sinc_sq_Ioi : ∫ u in Ioi (0:ℝ), Real.sinc u ^ 2 = π / 2 := by
  rw [← integral_sin_sq_div_sq_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  rw [Real.sinc_of_ne_zero (ne_of_gt hu0), div_pow]

/-- The squared sinc over the whole line. -/
theorem integral_sinc_sq : ∫ u : ℝ, Real.sinc u ^ 2 = π := by
  have hIic : ∫ u in Iic (0:ℝ), Real.sinc u ^ 2 = ∫ u in Ioi (0:ℝ), Real.sinc u ^ 2 := by
    have h := integral_comp_neg_Ioi (0:ℝ) (fun u : ℝ => Real.sinc u ^ 2)
    rw [neg_zero] at h
    rw [← h]
    exact (setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [Real.sinc_neg]).symm
  have h := intervalIntegral.integral_Iic_add_Ioi (f := fun u : ℝ => Real.sinc u ^ 2) (b := 0)
    integrable_sinc_sq.integrableOn integrable_sinc_sq.integrableOn
  rw [hIic, integral_sinc_sq_Ioi] at h
  linarith

end Real

namespace ProbabilityTheory

/-- **The Fejér kernel has total mass `1`** at every scale `T > 0`. Compare the lower bound `9/4π`
of `ProbabilityTheory.integral_fejerKernel_ge`, which is the form used in
`PricedGrammars.Classical.Probability.EsseenSmoothing`. -/
theorem integral_fejerKernel_eq_one {T : ℝ} (hT : 0 < T) : ∫ u, fejerKernel T u = 1 := by
  have hpi := Real.pi_pos
  have hfun : (fun u : ℝ => fejerKernel T u)
      = fun u : ℝ => T / (2 * π) * Real.sinc (T / 2 * u) ^ 2 := by
    funext u
    rw [fejerKernel, show T * u / 2 = T / 2 * u by ring]
  rw [hfun, integral_const_mul,
    Measure.integral_comp_mul_left (fun v : ℝ => Real.sinc v ^ 2) (T / 2), integral_sinc_sq,
    smul_eq_mul, abs_of_pos (by positivity : (0:ℝ) < (T / 2)⁻¹), inv_div,
    show (2 : ℝ) / T * π = 2 * π / T by ring, div_mul_div_comm,
    show T * (2 * π) = 2 * π * T by ring]
  exact div_self (by positivity)

/-! ### Esseen's inequality with the classical Fourier constant

With the exact Fejér mass the anti-smoothing inequality holds with `2` in place of `8π/9`, and
the composed Fourier constant is the classical `2/π`. The smoothing constant is `64/π ≈ 20.4`,
`8/3` times the classical `24/π ≈ 7.64`: the window's linear term is bounded by its extreme
`2m₀a` rather than integrated against the kernel's odd symmetry, and this file does not sharpen
that step.
-/

namespace Esseen

/-- **Esseen's anti-smoothing inequality, with the exact kernel mass.** The constant `2` is the
classical one; `ProbabilityTheory.Esseen.abs_sub_le_of_smoothed_256_div_9` has `8π/9 ≈ 2.79`. Here
`F` is nondecreasing with values in `[0, 1]`, `G` has values in `[0, 1]` and Lipschitz constant
`m₀ > 0`, `T > 0`, and `B ≥ 0` bounds the absolute value of the difference `F − G` smoothed by the
Fejér kernel at scale `T`. -/
theorem abs_sub_le_of_smoothed_64_div_pi {F G : ℝ → ℝ} {m₀ T B : ℝ}
    (hFmono : Monotone F) (hF0 : ∀ z, 0 ≤ F z) (hF1 : ∀ z, F z ≤ 1)
    (hG0 : ∀ z, 0 ≤ G z) (hG1 : ∀ z, G z ≤ 1)
    (hGlip : ∀ z₁ z₂ : ℝ, |G z₁ - G z₂| ≤ m₀ * |z₁ - z₂|)
    (hm₀ : 0 < m₀) (hT : 0 < T) (hB : 0 ≤ B)
    (hsm : ∀ z : ℝ, |∫ y, (F y - G y) * fejerKernel T (z - y)| ≤ B) (z : ℝ) :
    |F z - G z| ≤ 2 * B + 64 / π * (m₀ / T) := by
  classical
  have hpi := Real.pi_pos
  have hbdd : BddAbove (Set.range fun w : ℝ => |F w - G w|) := by
    refine ⟨1, ?_⟩
    rintro r ⟨w, rfl⟩
    rw [abs_le]
    constructor <;> [linarith [hF0 w, hG1 w]; linarith [hF1 w, hG0 w]]
  set D : ℝ := ⨆ w : ℝ, |F w - G w| with hDdef
  have hDle : ∀ w : ℝ, |F w - G w| ≤ D := fun w => le_ciSup hbdd w
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hDle 0)
  have hGcont : Continuous G := by
    refine LipschitzWith.continuous (K := Real.toNNReal m₀) ?_
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal m₀ hm₀.le]
    exact hGlip x y
  have hHmeas : Measurable (fun y : ℝ => F y - G y) := hFmono.measurable.sub hGcont.measurable
  have hmass : (∫ u, fejerKernel T u) = 1 := integral_fejerKernel_eq_one hT
  have hcpos : (0 : ℝ) < ∫ u, fejerKernel T u := by rw [hmass]; norm_num
  have key : D * (∫ u, fejerKernel T u) / 2 ≤ B + 32 * m₀ / (π * T) := by
    rcases eq_or_lt_of_le hD0 with hD0' | hDpos
    · rw [← hD0', zero_mul, zero_div]
      have hnn : (0 : ℝ) ≤ 32 * m₀ / (π * T) := by positivity
      linarith
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set a : ℝ := D / (4 * m₀) with hadef
    have hapos : 0 < a := by positivity
    have h2m : 2 * m₀ * a = D / 2 := by
      rw [hadef]; field_simp; ring
    obtain ⟨ε, hεpos, hεD, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ D / 2
        ∧ ε * (∫ u, fejerKernel T u) ≤ δ := by
      refine ⟨min (D / 2) (δ / (∫ u, fejerKernel T u)), lt_min (by linarith) (by positivity),
        min_le_left _ _, ?_⟩
      have h := min_le_right (D / 2) (δ / (∫ u, fejerKernel T u))
      calc min (D / 2) (δ / (∫ u, fejerKernel T u)) * (∫ u, fejerKernel T u)
          ≤ (δ / (∫ u, fejerKernel T u)) * (∫ u, fejerKernel T u) :=
            mul_le_mul_of_nonneg_right h hcpos.le
        _ = δ := by field_simp
    obtain ⟨x₀, hx₀⟩ : ∃ w : ℝ, D - ε < |F w - G w| := by
      refine exists_lt_of_lt_ciSup ?_
      rw [← hDdef]
      linarith
    set lam : ℝ := D / 2 - ε with hlamdef
    have hlam0 : 0 ≤ lam := by rw [hlamdef]; linarith
    have hlamD : lam ≤ D := by rw [hlamdef]; linarith
    have main : ∃ zz : ℝ, ∃ g : ℝ → ℝ,
        AEStronglyMeasurable g MeasureTheory.volume ∧ (∀ v, |g v| ≤ D) ∧
        (∀ v ∈ Ioo (-a) a, lam ≤ g v) ∧
        (∫ v, g v * fejerKernel T v) ≤ |∫ y, (F y - G y) * fejerKernel T (zz - y)| := by
      rcases le_or_gt 0 (F x₀ - G x₀) with hsign | hsign
      · refine ⟨x₀ + a, fun v => F (x₀ + a - v) - G (x₀ + a - v), ?_, ?_, ?_, ?_⟩
        · exact (hHmeas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        · intro v; exact hDle _
        · intro v hv
          have hy : x₀ ≤ x₀ + a - v := by simp only [mem_Ioo] at hv; linarith [hv.2]
          have hFy : F x₀ ≤ F (x₀ + a - v) := hFmono hy
          have hGy : G (x₀ + a - v) - G x₀ ≤ m₀ * (a - v) := by
            have h := hGlip (x₀ + a - v) x₀
            have habs : |x₀ + a - v - x₀| = a - v := by
              simp only [mem_Ioo] at hv
              rw [show x₀ + a - v - x₀ = a - v by ring, abs_of_nonneg (by linarith [hv.2])]
            rw [habs] at h
            linarith [abs_le.mp h |>.2]
          have hbig : D - ε < F x₀ - G x₀ := by rwa [abs_of_nonneg hsign] at hx₀
          have hav : a - v ≤ 2 * a := by simp only [mem_Ioo] at hv; linarith [hv.1]
          have hm : m₀ * (a - v) ≤ m₀ * (2 * a) := mul_le_mul_of_nonneg_left hav hm₀.le
          rw [hlamdef]
          nlinarith
        · have hsub := Esseen.integral_comp_const_sub
            (fun y : ℝ => (F y - G y) * fejerKernel T (x₀ + a - y)) (x₀ + a)
          simp only [sub_sub_cancel] at hsub
          rw [hsub]
          exact le_abs_self _
      · refine ⟨x₀ - a, fun v => -(F (x₀ - a - v) - G (x₀ - a - v)), ?_, ?_, ?_, ?_⟩
        · exact ((hHmeas.comp (measurable_const.sub measurable_id)).neg).aestronglyMeasurable
        · intro v; rw [abs_neg]; exact hDle _
        · intro v hv
          have hy : x₀ - a - v ≤ x₀ := by simp only [mem_Ioo] at hv; linarith [hv.1]
          have hFy : F (x₀ - a - v) ≤ F x₀ := hFmono hy
          have hGy : G x₀ - G (x₀ - a - v) ≤ m₀ * (a + v) := by
            have h := hGlip x₀ (x₀ - a - v)
            have habs : |x₀ - (x₀ - a - v)| = a + v := by
              simp only [mem_Ioo] at hv
              rw [show x₀ - (x₀ - a - v) = a + v by ring, abs_of_nonneg (by linarith [hv.1])]
            rw [habs] at h
            linarith [abs_le.mp h |>.2]
          have hbig : D - ε < -(F x₀ - G x₀) := by rwa [abs_of_neg hsign] at hx₀
          have hav : a + v ≤ 2 * a := by simp only [mem_Ioo] at hv; linarith [hv.2]
          have hm : m₀ * (a + v) ≤ m₀ * (2 * a) := mul_le_mul_of_nonneg_left hav hm₀.le
          rw [hlamdef]
          nlinarith
        · have hsub := Esseen.integral_comp_const_sub
            (fun y : ℝ => (F y - G y) * fejerKernel T (x₀ - a - y)) (x₀ - a)
          simp only [sub_sub_cancel] at hsub
          have hneg : ∫ v, -((F (x₀ - a - v) - G (x₀ - a - v)) * fejerKernel T v)
              = -∫ v, (F (x₀ - a - v) - G (x₀ - a - v)) * fejerKernel T v := integral_neg _
          simp only [neg_mul]
          rw [hneg, hsub]
          exact neg_le_abs _
    obtain ⟨zz, g, hgm, hgb, hgl, hgle⟩ := main
    have hlow := Esseen.le_integral_mul_fejerKernel hT hapos hlam0 hlamD hgm hgb hgl
    have hB' : ∫ v, g v * fejerKernel T v ≤ B := le_trans hgle (hsm zz)
    have hQterm : 2 * D * (4 / (π * T * a)) = 32 * m₀ / (π * T) := by
      rw [hadef]
      field_simp
      ring
    rw [hQterm] at hlow
    have hlamc : lam * (∫ u, fejerKernel T u)
        = D * (∫ u, fejerKernel T u) / 2 - ε * (∫ u, fejerKernel T u) := by
      rw [hlamdef]; ring
    rw [hlamc] at hlow
    linarith
  have hfinal : D ≤ 2 * B + 64 / π * (m₀ / T) := by
    rw [hmass, mul_one] at key
    have harith : 2 * (32 * m₀ / (π * T)) = 64 / π * (m₀ / T) := by
      field_simp
      ring
    linarith [key, harith]
  exact le_trans (hDle z) hfinal

/-- **Esseen's inequality with the classical Fourier constant `2/π`.** Here `μ` and `ν` are
probability measures on `ℝ` with integrable first moments, the distribution function of `ν` is
Lipschitz with constant `m₀ > 0`, and `T > 0`. -/
theorem abs_cdf_sub_le_esseen_64_div_pi {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h1μ : Integrable (fun x : ℝ => x) μ) (h1ν : Integrable (fun x : ℝ => x) ν)
    {m₀ T : ℝ} (hm₀ : 0 < m₀) (hT : 0 < T)
    (hlip : ∀ z₁ z₂ : ℝ, |ν.real (Iic z₁) - ν.real (Iic z₂)| ≤ m₀ * |z₁ - z₂|) (z : ℝ) :
    |μ.real (Iic z) - ν.real (Iic z)|
      ≤ 2 / π * (∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t) + 64 / π * (m₀ / T) := by
  have hpi := Real.pi_pos
  have hI := integral_norm_charFun_sub_div_nonneg μ ν hT
  have hB : (0:ℝ) ≤ (1 / π) * ∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t := by positivity
  have h := abs_sub_le_of_smoothed_64_div_pi (F := fun y => μ.real (Iic y))
    (G := fun y => ν.real (Iic y))
    (fun _ _ hab => measureReal_mono (Iic_subset_Iic.mpr hab)) (fun _ => measureReal_nonneg)
    (fun _ => measureReal_le_one) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
    hlip hm₀ hT hB (fun w => abs_integral_sub_mul_fejerKernel_le h1μ h1ν hT w) z
  have harith : 2 * ((1 / π) * ∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t)
      = 2 / π * ∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t := by
    field_simp
  rwa [harith] at h

/-- **Esseen's inequality in Kolmogorov distance, with the classical Fourier constant.** Here `μ`
and `ν` are probability measures on `ℝ` with integrable first moments, the distribution function of
`ν` is Lipschitz with constant `m₀ > 0`, and `T > 0`. -/
theorem kolmogorovDist_le_esseen_64_div_pi {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h1μ : Integrable (fun x : ℝ => x) μ)
    (h1ν : Integrable (fun x : ℝ => x) ν) {m₀ T : ℝ} (hm₀ : 0 < m₀) (hT : 0 < T)
    (hlip : ∀ z₁ z₂ : ℝ, |ν.real (Iic z₁) - ν.real (Iic z₂)| ≤ m₀ * |z₁ - z₂|) :
    kolmogorovDist μ ν
      ≤ 2 / π * (∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t) + 64 / π * (m₀ / T) :=
  kolmogorovDist_le fun z => abs_cdf_sub_le_esseen_64_div_pi h1μ h1ν hm₀ hT hlip z

end Esseen

/-! ### Berry–Esseen with the sharpened constants -/

namespace BerryEsseen

/-- **The composition step, with the exact Fejér mass and the exact Gaussian second moment.** The
Fourier constant is the classical `2/π` and the majorant integral is evaluated exactly. Here `ν` is
a probability law on `ℝ` with integrable first moment, and its characteristic function differs from
that of the standard Gaussian by at most `A·t³·exp (−c t²)` on `(0, T]`, with `A ≥ 0`, `c > 0` and
`T > 0`. -/
theorem kolmogorovDist_le_of_charFun_gap_64_div_pi {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h1ν : Integrable (fun x : ℝ => x) ν) {A T c : ℝ} (hA : 0 ≤ A) (hT : 0 < T) (hc : 0 < c)
    (hgap : ∀ t : ℝ, 0 < t → t ≤ T →
      ‖charFun ν t - charFun (gaussianReal 0 1) t‖ ≤ A * (t ^ 3 * Real.exp (-c * t ^ 2))) :
    kolmogorovDist ν (gaussianReal 0 1)
      ≤ 2 / π * (1 / 4 * √(π / c ^ 3) * A) + 64 / π * ((√(2 * π))⁻¹ / T) := by
  have hpi := Real.pi_pos
  have h1g : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    ProbabilityTheory.IsGaussian.integrable_fun_id
  have hm₀ : (0 : ℝ) < (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
    have : (0 : ℝ) < 2 * π * ((1 : ℝ≥0) : ℝ) := by positivity
    positivity
  have hlip : ∀ z₁ z₂ : ℝ, |(gaussianReal 0 1).real (Iic z₁) - (gaussianReal 0 1).real (Iic z₂)|
      ≤ (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * |z₁ - z₂| :=
    fun z₁ z₂ => abs_gaussianReal_cdf_sub_le (by norm_num) z₁ z₂
  have hE := Esseen.kolmogorovDist_le_esseen_64_div_pi h1ν h1g hm₀ hT hlip
  refine hE.trans ?_
  have hcoe : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ = (√(2 * π))⁻¹ := by norm_num
  rw [hcoe]
  have hint : ∫ t in (0:ℝ)..T, ‖charFun ν t - charFun (gaussianReal 0 1) t‖ / t
      ≤ 1 / 4 * √(π / c ^ 3) * A := by
    have hmono : ∫ t in (0:ℝ)..T, ‖charFun ν t - charFun (gaussianReal 0 1) t‖ / t
        ≤ ∫ t in (0:ℝ)..T, A * (t ^ 2 * Real.exp (-c * t ^ 2)) := by
      refine intervalIntegral.integral_mono_on hT.le
        (Esseen.intervalIntegrable_norm_charFun_sub_div h1ν h1g hT)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      rintro t ⟨ht0, htT⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simp
      · rw [div_le_iff₀ ht0']
        calc ‖charFun ν t - charFun (gaussianReal 0 1) t‖
            ≤ A * (t ^ 3 * Real.exp (-c * t ^ 2)) := hgap t ht0' htT
          _ = A * (t ^ 2 * Real.exp (-c * t ^ 2)) * t := by ring
    have hval : ∫ t in (0:ℝ)..T, A * (t ^ 2 * Real.exp (-c * t ^ 2))
        ≤ 1 / 4 * √(π / c ^ 3) * A := by
      rw [intervalIntegral.integral_const_mul]
      have h := intervalIntegral_sq_mul_exp_le hc hT.le
      nlinarith [h]
    linarith
  have hnn : (0 : ℝ) ≤ 2 / π := by positivity
  nlinarith [hint, hnn]

/-- **The Berry–Esseen theorem with the sharpened constant `11`.** Here `P` is a probability law,
the `X i` are independent and identically distributed with mean `0` and variance `1`, `|X 0|³` is
integrable and `n ≠ 0`;
`ProbabilityTheory.BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_le_twentyEight` has `28`. -/
theorem kolmogorovDist_inv_sqrt_mul_sum_le_eleven
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h3 : Integrable (fun ω => |X 0 ω| ^ 3) P)
    (hm1 : ∫ ω, X 0 ω ∂P = 0) (hm2 : ∫ ω, X 0 ω ^ 2 ∂P = 1)
    {n : ℕ} (hn : n ≠ 0) :
    kolmogorovDist (P.map fun ω => (√n)⁻¹ * ∑ k ∈ Finset.range n, X k ω)
        (gaussianReal 0 1)
      ≤ 11 * (∫ ω, |X 0 ω| ^ 3 ∂P) / √n := by
  have hpi := Real.pi_pos
  have hX0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  set μ : Measure ℝ := P.map (X 0) with hμdef
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hX0
  have hint3 : Integrable (fun x : ℝ => |x| ^ 3) μ := by
    rw [hμdef, integrable_map_measure (by fun_prop) hX0]
    exact h3
  have hI1 : ∫ x, x ∂μ = 0 := by
    rw [hμdef, integral_map hX0 (by fun_prop)]
    exact hm1
  have hI2 : ∫ x, x ^ 2 ∂μ = 1 := by
    rw [hμdef, integral_map hX0 (by fun_prop)]
    exact hm2
  have hI3 : ∫ x, |x| ^ 3 ∂μ = ∫ ω, |X 0 ω| ^ 3 ∂P := by
    rw [hμdef, integral_map hX0 (by fun_prop)]
  set ρ : ℝ := ∫ ω, |X 0 ω| ^ 3 ∂P with hρdef
  have hρ1 : 1 ≤ ρ := by
    rw [← hI3]
    exact one_le_integral_abs_cube hint3 hI2
  have hρ0 : (0 : ℝ) < ρ := by linarith
  set ν : Measure ℝ := P.map (fun ω => (√n)⁻¹ * ∑ k ∈ Finset.range n, X k ω) with hνdef
  have hSm : AEMeasurable (fun ω => (√n)⁻¹ * ∑ k ∈ Finset.range n, X k ω) P :=
    .const_mul (Finset.aemeasurable_fun_sum _ fun _ _ => (hident _).aemeasurable_fst) _
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hSm
  have hX0int : Integrable (X 0) P := by
    have hidμ : Integrable (fun x : ℝ => x) μ := integrable_id_of_integrable_abs_cube hint3
    rw [hμdef, integrable_map_measure (by fun_prop) hX0] at hidμ
    exact hidμ
  have h1ν : Integrable (fun x : ℝ => x) ν := by
    rw [hνdef, integrable_map_measure (by fun_prop) hSm]
    exact (integrable_finsetSum (Finset.range n)
      fun k _ => ((hident k).integrable_iff).mpr hX0int).const_mul _
  have htriv : ∀ c : ℝ, 1 ≤ c → kolmogorovDist ν (gaussianReal 0 1) ≤ c := by
    intro c hc
    refine kolmogorovDist_le fun z => ?_
    rw [abs_le]
    constructor
    · linarith [measureReal_nonneg (μ := ν) (s := Iic z),
        measureReal_le_one (μ := gaussianReal 0 1) (s := Iic z)]
    · linarith [measureReal_nonneg (μ := gaussianReal 0 1) (s := Iic z),
        measureReal_le_one (μ := ν) (s := Iic z)]
  rcases lt_or_ge n 2 with hsmall | hbig
  · interval_cases n
    · exact absurd rfl hn
    · refine htriv _ ?_
      rw [Nat.cast_one, Real.sqrt_one, div_one]
      linarith
  have hnR : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  set T : ℝ := √(n : ℝ) / ρ with hTdef
  have hT : 0 < T := div_pos hsn hρ0
  have hA : (0 : ℝ) ≤ ρ / (2 * √(n : ℝ)) := by positivity
  have hgap : ∀ t : ℝ, 0 < t → t ≤ T →
      ‖charFun ν t - charFun (gaussianReal 0 1) t‖
        ≤ ρ / (2 * √(n : ℝ)) * (t ^ 3 * Real.exp (-(1 / 6 : ℝ) * t ^ 2)) := by
    intro t ht0 htT
    have hchar : charFun ν t = charFun μ ((√(n : ℝ))⁻¹ * t) ^ n := by
      rw [hνdef, hμdef]
      exact charFun_inv_sqrt_mul_sum hindep hident
    have hwin : |t| * (∫ x, |x| ^ 3 ∂μ) ≤ √(n : ℝ) := by
      rw [hI3, abs_of_pos ht0]
      rw [hTdef, le_div_iff₀ hρ0] at htT
      linarith
    have h := norm_charFun_pow_sub_gaussian_le_of_mul_le_sqrt hint3 hI1 hI2 hbig hwin
    rw [hI3, abs_of_pos ht0] at h
    rw [hchar, charFun_stdGaussian, show -(1 / 6 : ℝ) * t ^ 2 = -t ^ 2 / 6 by ring]
    exact h
  refine (kolmogorovDist_le_of_charFun_gap_64_div_pi h1ν hA hT
    (by norm_num : (0:ℝ) < 1 / 6) hgap).trans ?_
  -- the numerical collection
  have hpi314 : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi315 : π < 3.15 := Real.pi_lt_d2
  have hroot : √(π / (1 / 6 : ℝ) ^ 3) = 6 * √(6 * π) := by
    rw [show π / (1 / 6 : ℝ) ^ 3 = 6 ^ 2 * (6 * π) by norm_num; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)]
  have hs6pi : √(6 * π) ≤ 22 / 5 := by
    rw [show (22 : ℝ) / 5 = √((22 / 5) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hspos : (0 : ℝ) < √(2 * π) := by positivity
  have hs2pi : (5 : ℝ) / 2 ≤ √(2 * π) := by
    rw [show (5 : ℝ) / 2 = √((5 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hinv : (√(2 * π))⁻¹ ≤ 2 / 5 := by
    have h1 : (√(2 * π))⁻¹ * √(2 * π) = 1 := inv_mul_cancel₀ (ne_of_gt hspos)
    have h2 : (0 : ℝ) < (√(2 * π))⁻¹ := by positivity
    nlinarith [hs2pi, h1, h2]
  have hinv0 : (0 : ℝ) < (√(2 * π))⁻¹ := by positivity
  have hdiv : (√(2 * π))⁻¹ / T = (√(2 * π))⁻¹ * ρ / √(n : ℝ) := by
    rw [hTdef]
    field_simp
  rw [hroot, hdiv]
  have hq : (0 : ℝ) < ρ / √(n : ℝ) := div_pos hρ0 hsn
  have hs6nn : (0 : ℝ) ≤ √(6 * π) := Real.sqrt_nonneg _
  have hnum : 3 / (2 * π) * √(6 * π) + 64 / π * (√(2 * π))⁻¹ ≤ 11 := by
    have hA1 : 3 / (2 * π) * √(6 * π) ≤ 3 / (2 * 3.14) * (22 / 5) := by
      have h1 : 3 / (2 * π) ≤ 3 / (2 * 3.14) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      nlinarith [hs6pi, hs6nn]
    have hA2 : 64 / π * (√(2 * π))⁻¹ ≤ 64 / 3.14 * (2 / 5) := by
      have h1 : 64 / π ≤ 64 / 3.14 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      nlinarith [hinv, hinv0]
    nlinarith [hA1, hA2]
  calc 2 / π * (1 / 4 * (6 * √(6 * π)) * (ρ / (2 * √(n : ℝ))))
        + 64 / π * ((√(2 * π))⁻¹ * ρ / √(n : ℝ))
      = (3 / (2 * π) * √(6 * π) + 64 / π * (√(2 * π))⁻¹) * (ρ / √(n : ℝ)) := by
        field_simp
        ring
    _ ≤ 11 * (ρ / √(n : ℝ)) := mul_le_mul_of_nonneg_right hnum hq.le
    _ = 11 * ρ / √(n : ℝ) := by ring

end BerryEsseen

/-! ### The general, non-standardized Berry–Esseen theorem -/

namespace BerryEsseen

/-- A third absolute moment dominates the first, on the underlying space, for a finite measure. -/
theorem integrable_of_integrable_abs_cube_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h3 : Integrable (fun ω => |f ω| ^ 3) P) : Integrable f P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h3) hf ?_
  filter_upwards with ω
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  have hb := abs_nonneg (f ω)
  have hb3 : (0 : ℝ) ≤ |f ω| ^ 3 := by positivity
  rcases le_or_gt |f ω| 1 with h | h
  · linarith
  · have h1 : |f ω| ≤ |f ω| ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr h.le))
        (by linarith : (0 : ℝ) ≤ |f ω| + 1)]
    linarith

/-- A third absolute moment dominates the second, on the underlying space, for a finite measure. -/
theorem integrable_sq_of_integrable_abs_cube_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (h3 : Integrable (fun ω => |f ω| ^ 3) P) : Integrable (fun ω => f ω ^ 2) P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h3) (hf.pow 2) ?_
  filter_upwards with ω
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_pow]
  have hb := abs_nonneg (f ω)
  have hb3 : (0 : ℝ) ≤ |f ω| ^ 3 := by positivity
  rcases le_or_gt |f ω| 1 with h | h
  · nlinarith
  · have h1 : |f ω| ^ 2 ≤ |f ω| ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hb hb) (sub_nonneg.mpr h.le)]
    linarith

/-- **The Berry–Esseen theorem, general form.** For an i.i.d. sequence with mean `m`, variance
`σ² > 0` and finite third central absolute moment `ρ`, the law of `(σ√n)⁻¹·(∑_{k<n} X k − n·m)` is
within `11·ρ/(σ³√n)` of the standard Gaussian in Kolmogorov distance. -/
theorem kolmogorovDist_inv_sqrt_mul_sum_sub_le_eleven
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {m σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h3 : Integrable (fun ω => |X 0 ω - m| ^ 3) P)
    (hm1 : ∫ ω, X 0 ω ∂P = m) (hm2 : ∫ ω, (X 0 ω - m) ^ 2 ∂P = σ ^ 2)
    {n : ℕ} (hn : n ≠ 0) :
    kolmogorovDist
        (P.map fun ω => (σ * √n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * m)) (gaussianReal 0 1)
      ≤ 11 * (∫ ω, |X 0 ω - m| ^ 3 ∂P) / (σ ^ 3 * √n) := by
  have hσne : σ ≠ 0 := ne_of_gt hσ
  have hg : Measurable fun x : ℝ => (x - m) / σ := by fun_prop
  have hX0meas : AEStronglyMeasurable (X 0) P := (hident 0).aestronglyMeasurable_fst
  have hcm : AEStronglyMeasurable (fun ω => X 0 ω - m) P := hX0meas.sub aestronglyMeasurable_const
  have hX0int : Integrable (fun ω => X 0 ω - m) P := integrable_of_integrable_abs_cube_comp hcm h3
  have hX0int' : Integrable (X 0) P := by
    refine (hX0int.add (integrable_const m)).congr ?_
    filter_upwards with ω
    simp only [Pi.add_apply]
    ring
  have hsq : Integrable (fun ω => (X 0 ω - m) ^ 2) P :=
    integrable_sq_of_integrable_abs_cube_comp hcm h3
  -- the standardized sequence
  have hYindep : iIndepFun (fun k ω => (X k ω - m) / σ) P :=
    hindep.comp (fun _ : ℕ => fun x : ℝ => (x - m) / σ) fun _ => hg
  have hYident : ∀ i, IdentDistrib (fun ω => (X i ω - m) / σ) (fun ω => (X 0 ω - m) / σ) P P :=
    fun i => (hident i).comp hg
  have habs : ∀ ω, |(X 0 ω - m) / σ| ^ 3 = (σ ^ 3)⁻¹ * |X 0 ω - m| ^ 3 := by
    intro ω
    rw [abs_div, abs_of_pos hσ, div_pow]
    field_simp
  have hY3 : Integrable (fun ω => |(X 0 ω - m) / σ| ^ 3) P := by
    refine (h3.const_mul (σ ^ 3)⁻¹).congr ?_
    filter_upwards with ω
    rw [habs ω]
  have hYm1 : ∫ ω, (X 0 ω - m) / σ ∂P = 0 := by
    rw [integral_div, integral_sub hX0int' (integrable_const m), integral_const, probReal_univ,
      smul_eq_mul, one_mul, hm1, sub_self, zero_div]
  have hYm2 : ∫ ω, ((X 0 ω - m) / σ) ^ 2 ∂P = 1 := by
    have hfun : (fun ω => ((X 0 ω - m) / σ) ^ 2) = fun ω => (σ ^ 2)⁻¹ * (X 0 ω - m) ^ 2 := by
      funext ω
      rw [div_pow]
      field_simp
    rw [hfun, integral_const_mul, hm2]
    field_simp
  have hY3val : ∫ ω, |(X 0 ω - m) / σ| ^ 3 ∂P = (∫ ω, |X 0 ω - m| ^ 3 ∂P) / σ ^ 3 := by
    have hfun : (fun ω => |(X 0 ω - m) / σ| ^ 3) = fun ω => (σ ^ 3)⁻¹ * |X 0 ω - m| ^ 3 := by
      funext ω
      exact habs ω
    rw [hfun, integral_const_mul]
    field_simp
  -- the two normalized sums agree
  have hmap : (P.map fun ω => (σ * √n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * m))
      = P.map fun ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (X k ω - m) / σ := by
    congr 1
    funext ω
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
  rw [hmap]
  refine (kolmogorovDist_inv_sqrt_mul_sum_le_eleven hYindep hYident hY3 hYm1 hYm2 hn).trans ?_
  rw [hY3val]
  have hs3 : (σ : ℝ) ^ 3 ≠ 0 := by positivity
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (n : ℝ)) with h0 | hpos
  · rw [← h0]
    simp
  · refine le_of_eq ?_
    field_simp

end BerryEsseen

end ProbabilityTheory
