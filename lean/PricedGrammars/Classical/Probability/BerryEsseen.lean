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

/-!
# The Berry–Esseen theorem, with an explicit constant

For an i.i.d. sequence of real random variables with mean `0`, variance `1` and finite third
absolute moment `ρ = E|X|³`, the distribution function of the normalized sum
`S n = (√n)⁻¹ · ∑_{k<n} X k` differs from the standard normal one by at most `C·ρ/√n`, uniformly
in the argument. This file proves that with the **explicit constant `C = 28`**.

## Main results

* `ProbabilityTheory.BerryEsseen.norm_charFun_sub_taylor_le` — the quantitative second-order
  Taylor bound for the characteristic function of a probability law on `ℝ` with finite third
  absolute moment, with `|t|³·ρ/6` on the right.
* `ProbabilityTheory.BerryEsseen.abs_gaussianReal_cdf_sub_le` — the distribution function of
  `gaussianReal m v` (`v ≠ 0`) is Lipschitz with constant `(√(2πv))⁻¹`.
* `ProbabilityTheory.BerryEsseen.one_le_integral_abs_cube` — Lyapunov at the bottom: a law with
  unit second moment and finite third absolute moment has `ρ ≥ 1`.
* `ProbabilityTheory.BerryEsseen.norm_charFun_pow_sub_gaussian_le_of_mul_le_sqrt` — for a law with
  mean `0`, variance `1`, finite `ρ`, and `2 ≤ n`, the characteristic-function gap of the
  normalized sum against the standard Gaussian is at most `ρ/(2√n)·|t|³·exp (−t²/6)` on the
  window `|t|·ρ ≤ √n`.
* `ProbabilityTheory.BerryEsseen.kolmogorovDist_le_of_charFun_gap_256_div_9` — the composition:
  a probability law with a first moment whose characteristic-function gap is at most
  `A·t³·exp (−t²/6)` for `t ∈ (0, T]` (`0 ≤ A`, `0 < T`) is within
  `(8/9)·37·A + (256/9)·(√(2π))⁻¹/T` of the standard Gaussian in Kolmogorov distance.
* `ProbabilityTheory.BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_le_twentyEight` —
  **the Berry–Esseen theorem**: for an i.i.d. sequence with mean `0`, variance `1`, finite third
  absolute moment and `n ≠ 0`, `kolmogorovDist (law of S n) (gaussianReal 0 1) ≤ 28·ρ/√n`.

## Modeling decisions

* Hypotheses are stated on the underlying probability space (`P[X 0] = 0`, `P[X 0 ^ 2] = 1`,
  `Integrable (fun ω => |X 0 ω| ^ 3) P`, independence `iIndepFun X P`, identical distribution of
  each `X i` with `X 0`) rather than on the law; the law of a summand is `P.map (X 0)` and the law
  of the normalized sum is the pushforward of `P`.
* The conclusion is a bound on `ProbabilityTheory.kolmogorovDist`, the supremum of the gap
  between the two distribution functions — the standard Berry–Esseen conclusion.
* `n ≠ 0` is required: at `n = 0` the normalizing factor `(√0)⁻¹` is `0` in Lean, the law is a
  point mass, and the right-hand side `C·ρ/√0` is `0`, so the statement would be false.

## Scope

* **The constant.** `C = 28` is far from optimal: much smaller constants are known in the
  literature (Shevtsova, in the References). The loss splits into three named
  places, each recorded at the statement that incurs it:
  - the smoothing inequality used here carries `8/9` and `256/9` in place of the classical `2/π` and
    `24/π` — see `PricedGrammars.Classical.Probability.EsseenSmoothing`, whose slack has two
    sources: the Fejér kernel's mass is bounded below by `9/4π` rather than evaluated at `1`, and
    the window's linear term is bounded by its extreme rather than integrated against the kernel's
    odd symmetry;
  - the majorant `t²·exp (−t²/6) ≤ 6·exp (−t²/12)` and the crude Gaussian bound
    `6·√(12π) ≤ 37` (`ProbabilityTheory.BerryEsseen.integral_sq_mul_exp_le`);
  - the window is taken at `|t| ≤ √n/ρ` rather than at the classical `4√n/(3ρ)`, and the
    power-modulus bound `‖φ(u)‖ ≤ exp (−u²/3)` is used in place of a sharper one.
  None of the three affects the **rate** `ρ/√n`. Sharper constants (`21/4`) are proved in
  `PricedGrammars.Classical.Probability.EsseenSharpened`.
* Only identically distributed independent summands are covered; a finite third absolute moment is
  assumed.
* The bound is an upper bound in Kolmogorov distance only; no lower bound is claimed.

## References

* A. C. Berry, *The accuracy of the Gaussian approximation to the sum of independent variates*,
  Trans. Amer. Math. Soc. **49** (1941), 122–136.
* C.-G. Esseen, *Fourier analysis of distribution functions*, Acta Math. **77** (1945), 1–125.
* I. G. Shevtsova, *On the absolute constants in the Berry–Esseen type inequalities*, Doklady
  Mathematics **89** (2014), 378–381.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.,
  Wiley, 1971, Ch. XVI §5.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Ch. V.

## Tags

Berry-Esseen, central limit theorem, rate of convergence, Kolmogorov distance
-/

@[expose] public section

open scoped NNReal ENNReal

open MeasureTheory Set Real Complex

namespace ProbabilityTheory

namespace BerryEsseen

open Esseen

/-! ### The Taylor ladder on the unit circle -/

/-- The derivative of `t ↦ it` as a map `ℝ → ℂ`. -/
theorem hasDerivAt_mulI (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I x := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I

/-- Rung `0`, the bound `2`. -/
theorem norm_expI_sub_one_le_two (x : ℝ) : ‖Complex.exp (x * Complex.I) - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I, norm_one]
  norm_num

/-- The derivative of the first-order remainder. -/
theorem hasDerivAt_rem_one (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) - 1 - s * Complex.I)
      (Complex.I * (Complex.exp (t * Complex.I) - 1)) t := by
  have h : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) - 1 - s * Complex.I)
      (Complex.I * Complex.exp (t * Complex.I) - Complex.I) t :=
    ((hasDerivAt_expI t).sub_const 1).sub (hasDerivAt_mulI t)
  exact h.congr_deriv (by ring)

/-- Rung `1`, the bound `x ^ 2 / 2`, on the nonnegative half-line. -/
theorem norm_expI_sub_one_sub_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I‖ ≤ x ^ 2 / 2 := by
  have h := norm_le_integral_of_hasDerivAt (b := fun t : ℝ => t) hasDerivAt_rem_one
    (by fun_prop) (by simp) continuous_id (fun t ht => norm_expI_sub_one_le_of_nonneg ht) hx
  simpa using h

/-- Rung `1`, the bound `2 * x`, on the nonnegative half-line. -/
theorem norm_expI_sub_one_sub_le_two_mul_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (x * Complex.I) - 1 - x * Complex.I‖ ≤ 2 * x := by
  have h := norm_le_integral_of_hasDerivAt (b := fun _ : ℝ => (2 : ℝ)) hasDerivAt_rem_one
    (by fun_prop) (by simp) continuous_const (fun t _ => norm_expI_sub_one_le_two t) hx
  simpa [mul_comm] using h

/-- The derivative of the second-order remainder. -/
theorem hasDerivAt_rem_two (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) - 1 - s * Complex.I + (s : ℂ) ^ 2 / 2)
      (Complex.I * (Complex.exp (t * Complex.I) - 1 - t * Complex.I)) t := by
  have h2 : HasDerivAt (fun s : ℝ => ((s : ℂ) ^ 2 / 2)) (t : ℂ) t := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).pow 2).div_const 2
    exact h.congr_deriv (by simp)
  have h3 : HasDerivAt
      (fun s : ℝ => Complex.exp (s * Complex.I) - 1 - s * Complex.I + (s : ℂ) ^ 2 / 2)
      (Complex.I * Complex.exp (t * Complex.I) - Complex.I + (t : ℂ)) t :=
    (((hasDerivAt_expI t).sub_const 1).sub (hasDerivAt_mulI t)).add h2
  exact h3.congr_deriv (by linear_combination (t : ℂ) * Complex.I_sq)

/-- Rung `2`, the bound `x ^ 3 / 6`, on the nonnegative half-line. -/
theorem norm_expI_taylor_two_le_cube_div_six_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (x * Complex.I) - (1 + x * Complex.I - (x : ℂ) ^ 2 / 2)‖ ≤ x ^ 3 / 6 := by
  have h := norm_le_integral_of_hasDerivAt (b := fun t : ℝ => t ^ 2 / 2) hasDerivAt_rem_two
    (by fun_prop) (by simp) (by fun_prop)
    (fun t ht => norm_expI_sub_one_sub_le_of_nonneg ht) hx
  have hcalc : ∫ t in (0 : ℝ)..x, t ^ 2 / 2 = x ^ 3 / 6 := by
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
    ring
  rw [hcalc] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ring

/-- Rung `2`, the bound `x ^ 2`, on the nonnegative half-line. -/
theorem norm_expI_taylor_two_le_sq_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (x * Complex.I) - (1 + x * Complex.I - (x : ℂ) ^ 2 / 2)‖ ≤ x ^ 2 := by
  have h := norm_le_integral_of_hasDerivAt (b := fun t : ℝ => 2 * t) hasDerivAt_rem_two
    (by fun_prop) (by simp) (by fun_prop)
    (fun t ht => norm_expI_sub_one_sub_le_two_mul_of_nonneg ht) hx
  have hcalc : ∫ t in (0 : ℝ)..x, 2 * t = x ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hcalc] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ring

/-- The second-order remainder at `−x` is the conjugate of the one at `x`. -/
theorem norm_rem_two_neg (x : ℝ) :
    ‖Complex.exp ((-x : ℝ) * Complex.I) - (1 + (-x : ℝ) * Complex.I - ((-x : ℝ) : ℂ) ^ 2 / 2)‖
      = ‖Complex.exp ((x : ℝ) * Complex.I)
          - (1 + (x : ℝ) * Complex.I - ((x : ℝ) : ℂ) ^ 2 / 2)‖ := by
  rw [expI_neg, show ((starRingEnd ℂ) (Complex.exp ((x : ℝ) * Complex.I)) -
        (1 + ((-x : ℝ) : ℂ) * Complex.I - ((-x : ℝ) : ℂ) ^ 2 / 2))
      = (starRingEnd ℂ) (Complex.exp ((x : ℝ) * Complex.I) -
        (1 + (x : ℝ) * Complex.I - ((x : ℝ) : ℂ) ^ 2 / 2)) by
    push_cast
    simp only [map_sub, map_add, map_mul, map_div₀, map_pow, map_one, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    ring]
  exact RCLike.norm_conj _

/-- Rung `2`, the bound `|x| ^ 3 / 6`, for every real `x`. -/
theorem norm_expI_taylor_two_le_abs_cube_div_six (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - (1 + x * Complex.I - (x : ℂ) ^ 2 / 2)‖ ≤ |x| ^ 3 / 6 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact norm_expI_taylor_two_le_cube_div_six_of_nonneg hx
  · have hx' : (0 : ℝ) ≤ -x := by linarith
    have h := norm_expI_taylor_two_le_cube_div_six_of_nonneg hx'
    rw [norm_rem_two_neg x] at h
    rw [abs_of_neg hx]
    exact h

/-- Rung `2`, the bound `x ^ 2`, for every real `x`. -/
theorem norm_expI_taylor_two_le_sq (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - (1 + x * Complex.I - (x : ℂ) ^ 2 / 2)‖ ≤ x ^ 2 := by
  rcases le_or_gt 0 x with hx | hx
  · exact norm_expI_taylor_two_le_sq_of_nonneg hx
  · have hx' : (0 : ℝ) ≤ -x := by linarith
    have h := norm_expI_taylor_two_le_sq_of_nonneg hx'
    rw [norm_rem_two_neg x] at h
    calc ‖Complex.exp ((x : ℝ) * Complex.I) - (1 + (x : ℝ) * Complex.I - ((x : ℝ) : ℂ) ^ 2 / 2)‖
        ≤ (-x) ^ 2 := h
      _ = x ^ 2 := by ring

/-! ### Integrating the top rung against a probability measure -/

/-- For a finite measure, a third absolute moment dominates the first. -/
theorem integrable_id_of_integrable_abs_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h3 : Integrable (fun x : ℝ => |x| ^ 3) μ) : Integrable (fun x : ℝ => x) μ := by
  have hg : Integrable (fun x : ℝ => 1 + |x| ^ 3) μ := (integrable_const (1 : ℝ)).add h3
  refine Integrable.mono' hg (by fun_prop) ?_
  filter_upwards with x
  have hb := abs_nonneg x
  rw [Real.norm_eq_abs]
  have hb3 : (0 : ℝ) ≤ |x| ^ 3 := by positivity
  rcases le_or_gt |x| 1 with hx | hx
  · linarith
  · have h1 : |x| ≤ |x| ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hx.le))
        (by linarith : (0 : ℝ) ≤ |x| + 1)]
    linarith

/-- For a finite measure, a third absolute moment dominates the second. -/
theorem integrable_sq_id_of_integrable_abs_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h3 : Integrable (fun x : ℝ => |x| ^ 3) μ) : Integrable (fun x : ℝ => x ^ 2) μ := by
  have hg : Integrable (fun x : ℝ => 1 + |x| ^ 3) μ := (integrable_const (1 : ℝ)).add h3
  refine Integrable.mono' hg (by fun_prop) ?_
  filter_upwards with x
  have hb := abs_nonneg x
  rw [Real.norm_eq_abs, abs_pow]
  have hb3 : (0 : ℝ) ≤ |x| ^ 3 := by positivity
  rcases le_or_gt |x| 1 with hx | hx
  · have hsq : |x| ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hb]
    linarith
  · have h1 : |x| ^ 2 ≤ |x| ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hb hb) (sub_nonneg.mpr hx.le)]
    linarith

/-- The second-order Taylor polynomial is integrable against a finite measure with two moments. -/
theorem integrable_taylor_poly {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h1 : Integrable (fun x : ℝ => x) μ) (h2 : Integrable (fun x : ℝ => x ^ 2) μ) (t : ℝ) :
    Integrable (fun x : ℝ =>
      (1 : ℂ) + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2) μ := by
  have hA : Integrable (fun x : ℝ => ((t * x : ℝ) : ℂ) * Complex.I) μ :=
    (MeasureTheory.Integrable.ofReal (h1.const_mul t)).mul_const _
  have hB : Integrable (fun x : ℝ => ((t * x : ℝ) : ℂ) ^ 2 / 2) μ := by
    have hr : Integrable (fun x : ℝ => (t * x : ℝ) ^ 2) μ := by
      simpa [mul_pow] using h2.const_mul (t ^ 2)
    simpa [Complex.ofReal_pow] using (MeasureTheory.Integrable.ofReal hr).div_const (2 : ℂ)
  have hAB : Integrable (fun x : ℝ => (1 : ℂ) + ((t * x : ℝ) : ℂ) * Complex.I) μ :=
    (integrable_const _).add hA
  exact hAB.sub hB

/-- The second-order Taylor polynomial of `charFun` at the origin, integrated. -/
theorem integral_taylor_poly {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x : ℝ => x) μ) (h2 : Integrable (fun x : ℝ => x ^ 2) μ) (t : ℝ) :
    ∫ x, ((1 : ℂ) + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2) ∂μ
      = 1 + (t : ℂ) * ((∫ x, x ∂μ : ℝ) : ℂ) * Complex.I
        - (t : ℂ) ^ 2 * ((∫ x, x ^ 2 ∂μ : ℝ) : ℂ) / 2 := by
  have hA : Integrable (fun x : ℝ => ((t * x : ℝ) : ℂ) * Complex.I) μ :=
    (MeasureTheory.Integrable.ofReal (h1.const_mul t)).mul_const _
  have hB : Integrable (fun x : ℝ => ((t * x : ℝ) : ℂ) ^ 2 / 2) μ := by
    have hr : Integrable (fun x : ℝ => (t * x : ℝ) ^ 2) μ := by
      simpa [mul_pow] using h2.const_mul (t ^ 2)
    simpa [Complex.ofReal_pow] using (MeasureTheory.Integrable.ofReal hr).div_const (2 : ℂ)
  have hAB : Integrable (fun x : ℝ => (1 : ℂ) + ((t * x : ℝ) : ℂ) * Complex.I) μ :=
    (integrable_const _).add hA
  have e2 : ∫ x, ((t * x : ℝ) : ℂ) * Complex.I ∂μ
      = (t : ℂ) * ((∫ x, x ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [integral_mul_const]
    congr 1
    rw [integral_complex_ofReal, integral_const_mul]
    push_cast
    ring
  have e3 : ∫ x, ((t * x : ℝ) : ℂ) ^ 2 / 2 ∂μ
      = (t : ℂ) ^ 2 * ((∫ x, x ^ 2 ∂μ : ℝ) : ℂ) / 2 := by
    rw [integral_div]
    congr 1
    have hfun : (fun x : ℝ => ((t * x : ℝ) : ℂ) ^ 2) = fun x : ℝ => (((t * x) ^ 2 : ℝ) : ℂ) := by
      funext x
      push_cast
      ring
    rw [hfun, integral_complex_ofReal]
    have hsq : ∫ x, (t * x) ^ 2 ∂μ = t ^ 2 * ∫ x, x ^ 2 ∂μ := by
      simp_rw [mul_pow]
      rw [integral_const_mul]
    rw [hsq]
    push_cast
    ring
  rw [integral_sub hAB hB, integral_add (integrable_const (1 : ℂ)) hA, e2, e3, integral_const]
  simp

/-- **The quantitative second-order Taylor bound for a characteristic function**, with the third
absolute moment on the right. This is what converts a limit law into a rate. -/
theorem norm_charFun_sub_taylor_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h3 : Integrable (fun x : ℝ => |x| ^ 3) μ) (t : ℝ) :
    ‖charFun μ t - (1 + (t : ℂ) * ((∫ x, x ∂μ : ℝ) : ℂ) * Complex.I
        - (t : ℂ) ^ 2 * ((∫ x, x ^ 2 ∂μ : ℝ) : ℂ) / 2)‖
      ≤ |t| ^ 3 * (∫ x, |x| ^ 3 ∂μ) / 6 := by
  have h1 := integrable_id_of_integrable_abs_cube h3
  have h2 := integrable_sq_id_of_integrable_abs_cube h3
  have hpoly := integrable_taylor_poly h1 h2 t
  rw [charFun_apply_real, ← integral_taylor_poly h1 h2 t,
    ← integral_sub (integrable_expI t) hpoly]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb : ∀ x : ℝ,
      ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
        - ((1 : ℂ) + ((t * x : ℝ) : ℂ) * Complex.I - ((t * x : ℝ) : ℂ) ^ 2 / 2)‖
      ≤ |t| ^ 3 * |x| ^ 3 / 6 := by
    intro x
    have hc : (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    have h := norm_expI_taylor_two_le_abs_cube_div_six (t * x)
    rw [abs_mul, mul_pow] at h
    exact h
  refine le_trans (integral_mono ((integrable_expI t).sub hpoly).norm
    ((h3.const_mul (|t| ^ 3)).div_const 6) hb) ?_
  rw [integral_div, integral_const_mul]

/-! ### The Gaussian side -/

/-- The Gaussian density is bounded by its value at the mean. -/
theorem gaussianPDFReal_le (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m v x ≤ (√(2 * π * v))⁻¹ := by
  rw [gaussianPDFReal]
  have hexp : rexp (-(x - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hnum : -(x - m) ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
    have hden : (0 : ℝ) ≤ 2 * (v : ℝ) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum hden
  have hc : (0 : ℝ) ≤ (√(2 * π * v))⁻¹ := by positivity
  nlinarith

/-- **The Gaussian distribution function is Lipschitz** with constant `(√(2πv))⁻¹` at a variance
`v ≠ 0`; this is the `m₀` that Esseen's inequality takes for the Gaussian. -/
theorem abs_gaussianReal_cdf_sub_le {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (z₁ z₂ : ℝ) :
    |(gaussianReal m v).real (Iic z₁) - (gaussianReal m v).real (Iic z₂)|
      ≤ (√(2 * π * v))⁻¹ * |z₁ - z₂| := by
  have hc : (0 : ℝ) ≤ (√(2 * π * v))⁻¹ := by positivity
  have step : ∀ w₁ w₂ : ℝ, w₁ ≤ w₂ →
      (gaussianReal m v).real (Iic w₂) - (gaussianReal m v).real (Iic w₁)
        ≤ (√(2 * π * v))⁻¹ * (w₂ - w₁) := by
    intro w₁ w₂ hw
    have hunion : Iic w₂ = Iic w₁ ∪ Ioc w₁ w₂ := (Iic_union_Ioc_eq_Iic hw).symm
    have hdisj : Disjoint (Iic w₁) (Ioc w₁ w₂) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [mem_Iic] at hx
      simp only [mem_Ioc] at hx'
      linarith [hx'.1]
    have hadd : (gaussianReal m v).real (Iic w₂)
        = (gaussianReal m v).real (Iic w₁) + (gaussianReal m v).real (Ioc w₁ w₂) := by
      rw [hunion]
      exact measureReal_union hdisj measurableSet_Ioc
    have hInt : (gaussianReal m v).real (Ioc w₁ w₂) ≤ (√(2 * π * v))⁻¹ * (w₂ - w₁) := by
      have hval : (gaussianReal m v) (Ioc w₁ w₂)
          = ENNReal.ofReal (∫ x in Ioc w₁ w₂, gaussianPDFReal m v x) :=
        gaussianReal_apply_eq_integral m hv _
      have hnn : 0 ≤ ∫ x in Ioc w₁ w₂, gaussianPDFReal m v x :=
        setIntegral_nonneg measurableSet_Ioc fun x _ => gaussianPDFReal_nonneg m v x
      have hle : ∫ x in Ioc w₁ w₂, gaussianPDFReal m v x
          ≤ (√(2 * π * v))⁻¹ * (w₂ - w₁) := by
        have hfin : MeasureTheory.volume (Ioc w₁ w₂) ≠ ∞ := by
          rw [Real.volume_Ioc]
          exact ENNReal.ofReal_ne_top
        have hconst : IntegrableOn (fun _ : ℝ => (√(2 * π * (v : ℝ)))⁻¹) (Ioc w₁ w₂) :=
          integrableOn_const hfin
        have hmono : ∫ x in Ioc w₁ w₂, gaussianPDFReal m v x
            ≤ ∫ _x in Ioc w₁ w₂, (√(2 * π * v))⁻¹ := by
          refine setIntegral_mono_on (integrable_gaussianPDFReal m v).restrict
            hconst measurableSet_Ioc ?_
          intro x _
          exact gaussianPDFReal_le m v x
        rw [setIntegral_const, Real.volume_real_Ioc] at hmono
        calc ∫ x in Ioc w₁ w₂, gaussianPDFReal m v x
            ≤ max (w₂ - w₁) 0 * (√(2 * π * v))⁻¹ := by simpa [smul_eq_mul] using hmono
          _ = (√(2 * π * v))⁻¹ * (w₂ - w₁) := by
              rw [max_eq_left (by linarith)]
              ring
      rw [Measure.real, hval, ENNReal.toReal_ofReal hnn]
      exact hle
    linarith
  rcases le_total z₁ z₂ with h | h
  · have hstep := step z₁ z₂ h
    have hmono : (gaussianReal m v).real (Iic z₁) ≤ (gaussianReal m v).real (Iic z₂) :=
      measureReal_mono (Iic_subset_Iic.mpr h)
    calc |(gaussianReal m v).real (Iic z₁) - (gaussianReal m v).real (Iic z₂)|
        = (gaussianReal m v).real (Iic z₂) - (gaussianReal m v).real (Iic z₁) := by
          rw [abs_of_nonpos (by linarith)]; ring
      _ ≤ (√(2 * π * v))⁻¹ * (z₂ - z₁) := hstep
      _ = (√(2 * π * v))⁻¹ * |z₁ - z₂| := by
          rw [abs_of_nonpos (show z₁ - z₂ ≤ 0 by linarith)]; ring
  · have hstep := step z₂ z₁ h
    have hmono : (gaussianReal m v).real (Iic z₂) ≤ (gaussianReal m v).real (Iic z₁) :=
      measureReal_mono (Iic_subset_Iic.mpr h)
    calc |(gaussianReal m v).real (Iic z₁) - (gaussianReal m v).real (Iic z₂)|
        = (gaussianReal m v).real (Iic z₁) - (gaussianReal m v).real (Iic z₂) := by
          rw [abs_of_nonneg (by linarith)]
      _ ≤ (√(2 * π * v))⁻¹ * (z₁ - z₂) := hstep
      _ = (√(2 * π * v))⁻¹ * |z₁ - z₂| := by
          rw [abs_of_nonneg (show (0 : ℝ) ≤ z₁ - z₂ by linarith)]

/-! ### Three elementary estimates -/

/-- **Lyapunov at the bottom.** A law with unit second moment has third absolute moment at least
`1`. The pointwise engine is `|x|³ − (3/2)x² + 1/2 = (|x| − 1)²(|x| + 1/2) ≥ 0`. -/
theorem one_le_integral_abs_cube {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h3 : Integrable (fun x : ℝ => |x| ^ 3) μ) (hm2 : ∫ x, x ^ 2 ∂μ = 1) :
    1 ≤ ∫ x, |x| ^ 3 ∂μ := by
  have h2 := integrable_sq_id_of_integrable_abs_cube h3
  have hptw : ∀ x : ℝ, 3 / 2 * x ^ 2 - 1 / 2 ≤ |x| ^ 3 := by
    intro x
    have hs0 : (0 : ℝ) ≤ |x| := abs_nonneg x
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith [mul_nonneg (sq_nonneg (|x| - 1)) (by linarith : (0 : ℝ) ≤ |x| + 1 / 2)]
  have hint : Integrable (fun x : ℝ => 3 / 2 * x ^ 2 - 1 / 2) μ :=
    (h2.const_mul _).sub (integrable_const _)
  have hmono := integral_mono hint h3 hptw
  rw [integral_sub (h2.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    hm2, probReal_univ, smul_eq_mul] at hmono
  linarith

/-- **The power difference bound.** If `z` and `w` both have norm at most `M`, the difference of
their `(n+1)`-st powers is at most `(n+1)·M^n·‖z − w‖`. -/
theorem norm_pow_succ_sub_pow_succ_le {z w : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ∀ n : ℕ, ‖z ^ (n + 1) - w ^ (n + 1)‖ ≤ (n + 1 : ℝ) * M ^ n * ‖z - w‖ := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg z) hz
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : z ^ (n + 2) - w ^ (n + 2)
        = z * (z ^ (n + 1) - w ^ (n + 1)) + (z - w) * w ^ (n + 1) := by ring
    have hwpow : ‖w‖ ^ (n + 1) ≤ M ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg w) hw _
    have hMn : (0 : ℝ) ≤ M ^ n := pow_nonneg hM0 n
    have hd : (0 : ℝ) ≤ ‖z - w‖ := norm_nonneg _
    calc ‖z ^ (n + 2) - w ^ (n + 2)‖
        = ‖z * (z ^ (n + 1) - w ^ (n + 1)) + (z - w) * w ^ (n + 1)‖ := by rw [hsplit]
      _ ≤ ‖z * (z ^ (n + 1) - w ^ (n + 1))‖ + ‖(z - w) * w ^ (n + 1)‖ := norm_add_le _ _
      _ = ‖z‖ * ‖z ^ (n + 1) - w ^ (n + 1)‖ + ‖z - w‖ * ‖w‖ ^ (n + 1) := by
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ M * ((n + 1 : ℝ) * M ^ n * ‖z - w‖) + ‖z - w‖ * M ^ (n + 1) := by
          have h1 : ‖z‖ * ‖z ^ (n + 1) - w ^ (n + 1)‖ ≤ M * ((n + 1 : ℝ) * M ^ n * ‖z - w‖) :=
            mul_le_mul hz ih (norm_nonneg _) hM0
          have h2 : ‖z - w‖ * ‖w‖ ^ (n + 1) ≤ ‖z - w‖ * M ^ (n + 1) :=
            mul_le_mul_of_nonneg_left hwpow hd
          linarith
      _ = ((n + 1 : ℕ) + 1 : ℝ) * M ^ (n + 1) * ‖z - w‖ := by push_cast; ring

/-- `y ≤ exp (y/2)` on the nonnegative half-line, from `1 + x ≤ exp x` squared. -/
theorem le_exp_half {y : ℝ} (hy : 0 ≤ y) : y ≤ Real.exp (y / 2) := by
  have h4 : 1 + y / 4 ≤ Real.exp (y / 4) := by
    have := Real.add_one_le_exp (y / 4)
    linarith
  have hpos : (0 : ℝ) ≤ 1 + y / 4 := by linarith
  have hsq : (1 + y / 4) ^ 2 ≤ Real.exp (y / 4) ^ 2 := pow_le_pow_left₀ hpos h4 2
  have hexp : Real.exp (y / 4) ^ 2 = Real.exp (y / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp] at hsq
  nlinarith [sq_nonneg (1 - y / 4)]

/-- The Gaussian majorant of the Fourier integrand: `t²·exp (−t²/6) ≤ 6·exp (−t²/12)`. -/
theorem sq_mul_exp_le (t : ℝ) :
    t ^ 2 * Real.exp (-t ^ 2 / 6) ≤ 6 * Real.exp (-t ^ 2 / 12) := by
  have hy : (0 : ℝ) ≤ t ^ 2 / 6 := by positivity
  have hle : t ^ 2 / 6 ≤ Real.exp (t ^ 2 / 12) := by
    have h := le_exp_half hy
    rwa [show t ^ 2 / 6 / 2 = t ^ 2 / 12 by ring] at h
  have h1 : Real.exp (t ^ 2 / 12) * Real.exp (-t ^ 2 / 6) = Real.exp (-t ^ 2 / 12) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos : (0 : ℝ) < Real.exp (-t ^ 2 / 6) := Real.exp_pos _
  have hkey : t ^ 2 / 6 * Real.exp (-t ^ 2 / 6) ≤ Real.exp (t ^ 2 / 12) * Real.exp (-t ^ 2 / 6) :=
    mul_le_mul_of_nonneg_right hle hpos.le
  calc t ^ 2 * Real.exp (-t ^ 2 / 6) = 6 * (t ^ 2 / 6 * Real.exp (-t ^ 2 / 6)) := by ring
    _ ≤ 6 * (Real.exp (t ^ 2 / 12) * Real.exp (-t ^ 2 / 6)) := by linarith
    _ = 6 * Real.exp (-t ^ 2 / 12) := by rw [h1]

/-- **The Fourier term's Gaussian budget.** The integral of `t²·exp (−t²/6)` over any initial
segment is at most `37`. The exact value of the full integral is `(3/2)·√(6π) ≈ 6.512` — supplied
in `PricedGrammars.Classical.Probability.Sharpening` — and the bound proved here instead
routes through the majorant `6·exp (−t²/12)` and `6√(12π) ≤ 37`, one of the three named sources of
slack in the constant. -/
theorem integral_sq_mul_exp_le {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0:ℝ)..T, t ^ 2 * Real.exp (-t ^ 2 / 6) ≤ 37 := by
  have hcongr : (fun t : ℝ => Real.exp (-(1 / 12 : ℝ) * t ^ 2))
      = fun t : ℝ => Real.exp (-t ^ 2 / 12) := by
    funext t; congr 1; ring
  have hgauss : Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 12)) := by
    rw [← hcongr]
    exact integrable_exp_neg_mul_sq (by norm_num)
  have hmaj : ∫ t in (0:ℝ)..T, t ^ 2 * Real.exp (-t ^ 2 / 6)
      ≤ ∫ t in (0:ℝ)..T, 6 * Real.exp (-t ^ 2 / 12) :=
    intervalIntegral.integral_mono_on hT (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t _ => sq_mul_exp_le t)
  have hval : ∫ t : ℝ, Real.exp (-t ^ 2 / 12) = √(12 * π) := by
    rw [← hcongr, integral_gaussian]
    congr 1
    rw [div_div_eq_mul_div]
    ring
  have hfull : ∫ t in (0:ℝ)..T, 6 * Real.exp (-t ^ 2 / 12) ≤ 6 * √(12 * π) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT]
    have hle : ∫ t in Ioc (0:ℝ) T, Real.exp (-t ^ 2 / 12) ≤ ∫ t, Real.exp (-t ^ 2 / 12) :=
      setIntegral_le_integral hgauss (ae_of_all _ fun t => (Real.exp_pos _).le)
    rw [hval] at hle
    linarith
  have hnum : 6 * √(12 * π) ≤ 37 := by
    have hpi : π < 3.15 := Real.pi_lt_d2
    have hb : 12 * π ≤ (37 / 6 : ℝ) ^ 2 := by nlinarith
    have h1 : √(12 * π) ≤ 37 / 6 := by
      have h := Real.sqrt_le_sqrt hb
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 37 / 6)] at h
    linarith
  linarith

/-! ### The characteristic-function gap of the normalized sum -/

/-- The characteristic function of the standard Gaussian. -/
theorem charFun_stdGaussian (t : ℝ) :
    charFun (gaussianReal 0 1) t = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
  rw [charFun_gaussianReal]
  congr 1
  push_cast
  ring

/-- The Taylor bound in the centred, unit-variance case. -/
theorem norm_charFun_sub_quad_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h3 : Integrable (fun x : ℝ => |x| ^ 3) μ)
    (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1) (t : ℝ) :
    ‖charFun μ t - (1 - (t : ℂ) ^ 2 / 2)‖ ≤ |t| ^ 3 * (∫ x, |x| ^ 3 ∂μ) / 6 := by
  have h := norm_charFun_sub_taylor_le h3 t
  rw [hm1, hm2] at h
  have heq : ((1 : ℂ) + (t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I
      - (t : ℂ) ^ 2 * ((1 : ℝ) : ℂ) / 2) = 1 - (t : ℂ) ^ 2 / 2 := by
    push_cast
    ring
  rwa [heq] at h

/-- The quadratic and the Gaussian characteristic function agree to fourth order at the origin: for
`|u| ≤ 1` they differ by at most `u⁴/4`. -/
theorem norm_quad_sub_exp_le_of_abs_le_one {u : ℝ} (hu : |u| ≤ 1) :
    ‖(1 - (u : ℂ) ^ 2 / 2) - Complex.exp (-(u : ℂ) ^ 2 / 2)‖ ≤ u ^ 4 / 4 := by
  have hcast : (-(u : ℂ) ^ 2 / 2) = ((-u ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hcast2 : ((1 : ℂ) - (u : ℂ) ^ 2 / 2) = ((1 - u ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, hcast2, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [abs_nonneg u, sq_abs u]
  have hx : |(-u ^ 2 / 2 : ℝ)| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg u)]
    simp only [Nat.abs_ofNat]
    linarith
  have h := Real.abs_exp_sub_one_sub_id_le hx
  have hrw : (1 - u ^ 2 / 2 : ℝ) - Real.exp (-u ^ 2 / 2)
      = -(Real.exp (-u ^ 2 / 2) - 1 - (-u ^ 2 / 2)) := by ring
  rw [hrw, abs_neg]
  calc |Real.exp (-u ^ 2 / 2) - 1 - -u ^ 2 / 2| ≤ (-u ^ 2 / 2) ^ 2 := h
    _ = u ^ 4 / 4 := by ring

/-- **The characteristic-function gap of the normalized sum**, on the window `|t|·ρ ≤ √n`. The
factor `exp (−t²/6)` is what makes the Fourier term of Esseen's inequality converge, and the factor
`ρ/(2√n)` is where the rate comes from. Here `μ` is a probability law with mean `0`, variance `1`
and finite third absolute moment `ρ`, and `n ≥ 2`. -/
theorem norm_charFun_pow_sub_gaussian_le_of_mul_le_sqrt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h3 : Integrable (fun x : ℝ => |x| ^ 3) μ)
    (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1)
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : |t| * (∫ x, |x| ^ 3 ∂μ) ≤ √n) :
    ‖charFun μ ((√n)⁻¹ * t) ^ n - Complex.exp (-(t : ℂ) ^ 2 / 2)‖
      ≤ (∫ x, |x| ^ 3 ∂μ) / (2 * √n) * (|t| ^ 3 * Real.exp (-t ^ 2 / 6)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  set ρ : ℝ := ∫ x, |x| ^ 3 ∂μ with hρdef
  have hρ1 : 1 ≤ ρ := one_le_integral_abs_cube h3 hm2
  have hρ0 : 0 < ρ := by linarith
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hsn : (0 : ℝ) < √((m + 2 : ℕ) : ℝ) := by
    refine Real.sqrt_pos.mpr ?_
    rw [hcast]
    positivity
  have hne : √((m + 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hsn
  have hsqsq : √((m + 2 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 2 := by
    rw [Real.sq_sqrt (by rw [hcast]; positivity), hcast]
  set u : ℝ := (√((m + 2 : ℕ) : ℝ))⁻¹ * t with hudef
  have hu2 : ((m : ℝ) + 2) * u ^ 2 = t ^ 2 := by
    rw [hudef, mul_pow, ← hsqsq]
    field_simp
  have habsu : |u| = |t| / √((m + 2 : ℕ) : ℝ) := by
    rw [hudef, abs_mul, abs_inv, abs_of_pos hsn]
    ring
  have hwin : ρ * |u| ≤ 1 := by
    rw [habsu, ← mul_div_assoc, div_le_one hsn]
    calc ρ * |t| = |t| * ρ := by ring
      _ ≤ _ := ht
  have hu1 : |u| ≤ 1 := by nlinarith [abs_nonneg u]
  have hu2le : u ^ 2 ≤ 1 := by nlinarith [abs_nonneg u, sq_abs u]
  have habs3 : |u| ^ 3 = |u| * u ^ 2 := by
    rw [← sq_abs u]
    ring
  have hcube3 : (0 : ℝ) ≤ |u| ^ 3 := by positivity
  -- the pointwise gap at the rescaled frequency
  have hTay := norm_charFun_sub_quad_le h3 hm1 hm2 u
  rw [← hρdef] at hTay
  have hExp := norm_quad_sub_exp_le_of_abs_le_one hu1
  have hgap : ‖charFun μ u - Complex.exp (-(u : ℂ) ^ 2 / 2)‖ ≤ ρ * |u| ^ 3 / 2 := by
    have hsplit : charFun μ u - Complex.exp (-(u : ℂ) ^ 2 / 2)
        = (charFun μ u - (1 - (u : ℂ) ^ 2 / 2))
          + ((1 - (u : ℂ) ^ 2 / 2) - Complex.exp (-(u : ℂ) ^ 2 / 2)) := by ring
    have hu4 : u ^ 4 = |u| ^ 3 * |u| := by
      have habs4 : |u| ^ 4 = u ^ 4 := by
        rw [← abs_pow]
        exact abs_of_nonneg (by positivity)
      rw [← habs4]
      ring
    have h4 : u ^ 4 / 4 ≤ ρ * |u| ^ 3 / 4 := by
      rw [hu4]
      nlinarith [hcube3, hu1, hρ1]
    calc ‖charFun μ u - Complex.exp (-(u : ℂ) ^ 2 / 2)‖
        ≤ ‖charFun μ u - (1 - (u : ℂ) ^ 2 / 2)‖
          + ‖(1 - (u : ℂ) ^ 2 / 2) - Complex.exp (-(u : ℂ) ^ 2 / 2)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ |u| ^ 3 * ρ / 6 + u ^ 4 / 4 := add_le_add hTay hExp
      _ ≤ |u| ^ 3 * ρ / 6 + ρ * |u| ^ 3 / 4 := by linarith
      _ ≤ ρ * |u| ^ 3 / 2 := by nlinarith [mul_nonneg hρ0.le hcube3]
  -- the modulus bounds
  have hmodw : ‖Complex.exp (-(u : ℂ) ^ 2 / 2)‖ ≤ Real.exp (-u ^ 2 / 3) := by
    have hc : (-(u : ℂ) ^ 2 / 2) = ((-u ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  have hmodz : ‖charFun μ u‖ ≤ Real.exp (-u ^ 2 / 3) := by
    have hq : ‖(1 : ℂ) - (u : ℂ) ^ 2 / 2‖ = |1 - u ^ 2 / 2| := by
      rw [show ((1 : ℂ) - (u : ℂ) ^ 2 / 2) = ((1 - u ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    have hqv : |1 - u ^ 2 / 2| = 1 - u ^ 2 / 2 := abs_of_nonneg (by linarith)
    have hsmall : |u| ^ 3 * ρ / 6 ≤ u ^ 2 / 6 := by
      rw [habs3]
      nlinarith [mul_le_mul_of_nonneg_right hwin (sq_nonneg u)]
    have hlin : (1 : ℝ) - u ^ 2 / 3 ≤ Real.exp (-u ^ 2 / 3) := by
      have := Real.add_one_le_exp (-u ^ 2 / 3)
      linarith
    have htri : ‖charFun μ u‖
        ≤ ‖(1 : ℂ) - (u : ℂ) ^ 2 / 2‖ + ‖charFun μ u - (1 - (u : ℂ) ^ 2 / 2)‖ := by
      have h := norm_add_le ((1 : ℂ) - (u : ℂ) ^ 2 / 2)
        (charFun μ u - (1 - (u : ℂ) ^ 2 / 2))
      simpa using h
    calc ‖charFun μ u‖ ≤ (1 - u ^ 2 / 2) + u ^ 2 / 6 := by
          rw [hq, hqv] at htri; linarith [hTay, hsmall]
      _ = 1 - u ^ 2 / 3 := by ring
      _ ≤ Real.exp (-u ^ 2 / 3) := hlin
  -- the power bound
  have hpow := norm_pow_succ_sub_pow_succ_le hmodz hmodw (m + 1)
  have hwpow : Complex.exp (-(u : ℂ) ^ 2 / 2) ^ (m + 1 + 1) = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hc : (((((m : ℝ) + 2) * u ^ 2 : ℝ)) : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by
      rw [hu2]
    push_cast at hc ⊢
    linear_combination (-(1 : ℂ) / 2) * hc
  rw [hwpow] at hpow
  have hcastm : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
  rw [hcastm] at hpow
  have hMpow : Real.exp (-u ^ 2 / 3) ^ (m + 1) ≤ Real.exp (-t ^ 2 / 6) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, ← hu2]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    nlinarith [mul_nonneg hm0 (sq_nonneg u), sq_nonneg u]
  have hcube : ((m : ℝ) + 2) * |u| ^ 3 = |t| ^ 3 / √((m + 2 : ℕ) : ℝ) := by
    rw [habsu, div_pow, ← hsqsq]
    field_simp
  have hkey : ((m : ℝ) + 2) * Real.exp (-t ^ 2 / 6) * (ρ * |u| ^ 3 / 2)
      = ρ / (2 * √((m + 2 : ℕ) : ℝ)) * (|t| ^ 3 * Real.exp (-t ^ 2 / 6)) := by
    calc ((m : ℝ) + 2) * Real.exp (-t ^ 2 / 6) * (ρ * |u| ^ 3 / 2)
        = (Real.exp (-t ^ 2 / 6) * ρ / 2) * (((m : ℝ) + 2) * |u| ^ 3) := by ring
      _ = (Real.exp (-t ^ 2 / 6) * ρ / 2) * (|t| ^ 3 / √((m + 2 : ℕ) : ℝ)) := by rw [hcube]
      _ = ρ / (2 * √((m + 2 : ℕ) : ℝ)) * (|t| ^ 3 * Real.exp (-t ^ 2 / 6)) := by
          field_simp
  refine hpow.trans ?_
  rw [← hkey]
  have hc1 : (0 : ℝ) ≤ (m : ℝ) + 2 := by positivity
  have hstep1 : ((m : ℝ) + 2) * Real.exp (-u ^ 2 / 3) ^ (m + 1)
      ≤ ((m : ℝ) + 2) * Real.exp (-t ^ 2 / 6) := mul_le_mul_of_nonneg_left hMpow hc1
  exact mul_le_mul hstep1 hgap (norm_nonneg _) (by positivity)

/-! ### The composition -/

/-- **The composition step.** A probability law on `ℝ` with a first moment whose
characteristic-function gap against the standard Gaussian obeys `A·t³·exp (−t²/6)` on `(0, T]` is
within `(8/9)·37·A + (256/9)·(√(2π))⁻¹/T` of the standard Gaussian in Kolmogorov distance. Here
`A ≥ 0` and `T > 0`. -/
theorem kolmogorovDist_le_of_charFun_gap_256_div_9 {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h1ν : Integrable (fun x : ℝ => x) ν) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 < T)
    (hgap : ∀ t : ℝ, 0 < t → t ≤ T →
      ‖charFun ν t - charFun (gaussianReal 0 1) t‖ ≤ A * (t ^ 3 * Real.exp (-t ^ 2 / 6))) :
    kolmogorovDist ν (gaussianReal 0 1)
      ≤ 8 / 9 * (37 * A) + 256 / 9 * ((√(2 * π))⁻¹ / T) := by
  have hpi := Real.pi_pos
  have h1g : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    ProbabilityTheory.IsGaussian.integrable_fun_id
  have hm₀ : (0 : ℝ) < (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
    have : (0 : ℝ) < 2 * π * ((1 : ℝ≥0) : ℝ) := by positivity
    positivity
  have hlip : ∀ z₁ z₂ : ℝ, |(gaussianReal 0 1).real (Iic z₁) - (gaussianReal 0 1).real (Iic z₂)|
      ≤ (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * |z₁ - z₂| :=
    fun z₁ z₂ => abs_gaussianReal_cdf_sub_le (by norm_num) z₁ z₂
  have hE := Esseen.kolmogorovDist_le_esseen_256_div_9 h1ν h1g hm₀ hT hlip
  refine hE.trans ?_
  have hcoe : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ = (√(2 * π))⁻¹ := by norm_num
  rw [hcoe]
  have hint : ∫ t in (0:ℝ)..T, ‖charFun ν t - charFun (gaussianReal 0 1) t‖ / t ≤ 37 * A := by
    have hmono : ∫ t in (0:ℝ)..T, ‖charFun ν t - charFun (gaussianReal 0 1) t‖ / t
        ≤ ∫ t in (0:ℝ)..T, A * (t ^ 2 * Real.exp (-t ^ 2 / 6)) := by
      refine intervalIntegral.integral_mono_on hT.le
        (Esseen.intervalIntegrable_norm_charFun_sub_div h1ν h1g hT)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      rintro t ⟨ht0, htT⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simp
      · rw [div_le_iff₀ ht0']
        have h := hgap t ht0' htT
        calc ‖charFun ν t - charFun (gaussianReal 0 1) t‖
            ≤ A * (t ^ 3 * Real.exp (-t ^ 2 / 6)) := h
          _ = A * (t ^ 2 * Real.exp (-t ^ 2 / 6)) * t := by ring
    have hval : ∫ t in (0:ℝ)..T, A * (t ^ 2 * Real.exp (-t ^ 2 / 6)) ≤ 37 * A := by
      rw [intervalIntegral.integral_const_mul]
      have := integral_sq_mul_exp_le hT.le
      nlinarith [this]
    linarith
  have hnn : (0 : ℝ) ≤ 8 / 9 := by norm_num
  nlinarith [hint, hnn]

/-! ### The Berry–Esseen theorem -/

/-- **The Berry–Esseen theorem, with the explicit constant `28`.** For an i.i.d. sequence of real
random variables with mean `0`, variance `1` and finite third absolute moment `ρ`, the law of the
normalized sum `(√n)⁻¹·∑_{k<n} X k` is within `28·ρ/√n` of the standard Gaussian in Kolmogorov
distance.

The constant is far from the best known one (Shevtsova); the loss is documented in the module
docstring and is entirely in explicit, non-asymptotic places. The rate `ρ/√n` is the classical
one. -/
theorem kolmogorovDist_inv_sqrt_mul_sum_le_twentyEight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h3 : Integrable (fun ω => |X 0 ω| ^ 3) P)
    (hm1 : ∫ ω, X 0 ω ∂P = 0) (hm2 : ∫ ω, X 0 ω ^ 2 ∂P = 1)
    {n : ℕ} (hn : n ≠ 0) :
    kolmogorovDist (P.map fun ω => (√n)⁻¹ * ∑ k ∈ Finset.range n, X k ω)
        (gaussianReal 0 1)
      ≤ 28 * (∫ ω, |X 0 ω| ^ 3 ∂P) / √n := by
  have hpi := Real.pi_pos
  have hX0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  -- the law of a single summand, and the transfer of the three moment hypotheses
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
  -- the law of the normalized sum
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
  -- the small-`n` cases are vacuous: `28ρ ≥ 28 ≥ 1` and the distance never exceeds `1`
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
  · -- `n = 1`
    interval_cases n
    · exact absurd rfl hn
    · refine htriv _ ?_
      rw [Nat.cast_one, Real.sqrt_one, div_one]
      linarith
  -- the main case, `n ≥ 2`
  have hnR : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hsn : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  set T : ℝ := √(n : ℝ) / ρ with hTdef
  have hT : 0 < T := div_pos hsn hρ0
  have hA : (0 : ℝ) ≤ ρ / (2 * √(n : ℝ)) := by positivity
  -- the characteristic-function gap on the window
  have hgap : ∀ t : ℝ, 0 < t → t ≤ T →
      ‖charFun ν t - charFun (gaussianReal 0 1) t‖
        ≤ ρ / (2 * √(n : ℝ)) * (t ^ 3 * Real.exp (-t ^ 2 / 6)) := by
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
    rw [hchar, charFun_stdGaussian]
    exact h
  refine (kolmogorovDist_le_of_charFun_gap_256_div_9 h1ν hA hT hgap).trans ?_
  -- the numerical collection
  have hs2pi : (5 : ℝ) / 2 ≤ √(2 * π) := by
    rw [show (5 : ℝ) / 2 = √((5 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_d2])
  have hspos : (0 : ℝ) < √(2 * π) := by positivity
  have hinv : (√(2 * π))⁻¹ ≤ 2 / 5 := by
    have h1 : (√(2 * π))⁻¹ * √(2 * π) = 1 := inv_mul_cancel₀ (ne_of_gt hspos)
    have h2 : (0 : ℝ) < (√(2 * π))⁻¹ := by positivity
    nlinarith [hs2pi, h1, h2]
  have hdiv : (√(2 * π))⁻¹ / T = (√(2 * π))⁻¹ * ρ / √(n : ℝ) := by
    rw [hTdef]
    field_simp
  rw [hdiv]
  have hq : (0 : ℝ) < ρ / √(n : ℝ) := div_pos hρ0 hsn
  have hnum : 148 / 9 + 256 / 9 * (√(2 * π))⁻¹ ≤ 28 := by nlinarith [hinv]
  calc 8 / 9 * (37 * (ρ / (2 * √(n : ℝ)))) + 256 / 9 * ((√(2 * π))⁻¹ * ρ / √(n : ℝ))
      = (148 / 9 + 256 / 9 * (√(2 * π))⁻¹) * (ρ / √(n : ℝ)) := by
        field_simp
        ring
    _ ≤ 28 * (ρ / √(n : ℝ)) := mul_le_mul_of_nonneg_right hnum hq.le
    _ = 28 * ρ / √(n : ℝ) := by ring

end BerryEsseen

end ProbabilityTheory
