/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PricedGrammars.Classical.Probability.EsseenSmoothing
import Mathlib.Analysis.Real.Pi.Bounds -- shake: keep (example)
import PricedGrammars.Classical.Probability.EsseenSharpened
import PricedGrammars.Classical.Probability.Sharpening

/-!
# The improper Dirichlet integral, the general Gaussian moment, and three generalizations

This module proves the improper Dirichlet integral `∫₀^T sin x / x dx → π/2` as a limit of interval
integrals, evaluates the Gaussian moment `∫₀^∞ x^s e^{−b x²} dx` for every real `s > −1` and
`b > 0`, and records three general forms of known facts: the odd-function identity on a centred
interval, Esseen's inequality with a `LipschitzWith` hypothesis, and moment monotonicity on a
finite measure. It imports `PricedGrammars.Classical.Probability.EsseenSharpened`,
because the `LipschitzWith` restatement is of a theorem proved there.

## Main definitions

* `Real.dirichletAux` — the boundary term `y ↦ −sin(y/2)·sinc(y/2)` of the integration by parts for
  the Dirichlet integrand, written through `Real.sinc` so that it is continuous at the origin rather
  than merely removable-singular there.
* `Real.dirichletDeriv` — its derivative `x ↦ −sinc x + ½·sinc(x/2)²`, again in a form that is
  continuous at `0`.

## Main results

* `Real.tendsto_intervalIntegral_sinc` and
  `Real.tendsto_intervalIntegral_sin_div` — **the improper Dirichlet integral**,
  `∫₀^T sin x / x dx → π/2` as `T → ∞`. This is a limit statement: `sin x / x` is classically
  *not* Lebesgue integrable on `(0, ∞)` (not proved here), so its Bochner integral over `Ioi 0` is
  the junk value `0` and cannot carry this fact.
* `Real.integral_rpow_mul_exp_neg_mul_sq_Ioi` — **the general Gaussian moment**
  `∫ x in Ioi 0, x ^ s · exp (−b x²) = Γ((s+1)/2) / (2 · b^((s+1)/2))` for `−1 < s`, `0 < b`.
* `intervalIntegral.integral_symm_eq_zero_of_odd` — an odd `f : ℝ → ℝ` has interval integral `0`
  over `[−a, a]`, with no integrability hypothesis; the general form of
  `ProbabilityTheory.Esseen.integral_id_mul_fejerKernel_uIoc`.
* `ProbabilityTheory.Esseen.kolmogorovDist_le_esseen_24_div_pi_of_lipschitzWith` — Esseen's
  inequality for two probability measures on `ℝ` with integrable identity, `0 < m₀`, `0 < T`, and
  the Lipschitz hypothesis on the distribution function of `ν` bundled as
  `LipschitzWith (Real.toNNReal m₀)`.
* `MeasureTheory.Integrable.of_abs_rpow_le` (and `MeasureTheory.Integrable.of_abs_pow_le`) —
  `Integrable |f|^p → Integrable |f|^q` for `0 ≤ q ≤ p`, `f` a.e.-strongly measurable, against a
  finite measure.

## Modeling decisions

* **Which integrals are Bochner and which are limits.** Everything written `∫ … in Ioi 0, …` is a
  Bochner integral of an integrable function. The Dirichlet statement is the only limit of integrals
  in the file (beside it, `Real.tendsto_dirichletAux_atTop` is the limit of the boundary term),
  stated as `Filter.Tendsto (fun T => ∫ x in (0:ℝ)..T, …) atTop (𝓝 (π/2))` over *interval*
  integrals, each a Bochner integral over a bounded interval. The absolutely convergent squared form
  `∫ x in Ioi 0, (sin x / x)² = π/2` is `Real.integral_sinc_sq_Ioi` in
  `PricedGrammars.Classical.Probability.Sharpening`; the limit here is the classical
  statement, derived from it.
* `sin x / x` is read as `Real.sinc x` in the `sinc` form; the `sin x / x` form uses Lean's
  `sin 0 / 0 = 0`, which changes the integrand at one point and so no interval integral.
* The bundled Esseen statement is the same inequality as
  `ProbabilityTheory.Esseen.kolmogorovDist_le_esseen_24_div_pi`; `LipschitzWith (Real.toNNReal m₀)`
  and the unbundled `|F z₁ − F z₂| ≤ m₀·|z₁ − z₂|` are interderivable for `0 < m₀`; the bundled
  statement is obtained as a corollary of the unbundled theorem, and no statement here derives
  the unbundled one from it.

## Scope

* The Gaussian moment is proved for `−1 < s` only; at `s = −1` the integrand is not integrable
  (an `example` in the file shows it), so the formula has no content there.
* The odd-function identity is for intervals centred at the origin; over the half-window `(0, 1)`
  the instance `v ↦ v · k_1(v)` has a strictly positive integral (an `example` shows it).
* Moment monotonicity needs a finite measure and `0 ≤ q`; no infinite-measure version is claimed.
* No rate of convergence is given for the Dirichlet limit.

## Implementation notes

* The integration by parts is carried on the *continuous* representatives `Real.sinc x` and
  `Real.sinc (x/2)^2` rather than on `sin x / x` and `(1 − cos x)/x²`, so that no integrand has a
  removable singularity and the fundamental theorem of calculus applies on the closed interval.

## References

* The Dirichlet integral is due to Dirichlet (1829); the reduction to `∫₀^∞ (sin u/u)² du` by one
  integration by parts is classical.
* T. M. Apostol, *Mathematical Analysis*, 2nd ed., Addison-Wesley, 1974 (the Dirichlet integral,
  the Gamma function and the Gaussian moments).
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Ch. 3 (`L^p` spaces; the
  inclusions on a finite measure).

## Tags

Dirichlet integral, sinc, Gaussian moment, Gamma function, improper integral
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Real

/-! ### The improper Dirichlet integral

The parts identity is `∫₀^T sinc = ∫₀^{T/2} sinc² + sin(T/2)·sinc(T/2)`, obtained from the
antiderivative `y ↦ −sin(y/2)·sinc(y/2)`, which is continuous everywhere and equals
`−(1 − cos y)/y` away from the origin.
-/

/-- The continuous boundary term of the parts identity for the Dirichlet integral: it equals
`−(1 − cos y)/y` away from the origin, and `0` at the origin, which is its limit there. -/
def dirichletAux (y : ℝ) : ℝ := -(Real.sin (y / 2) * Real.sinc (y / 2))

/-- The derivative of `dirichletAux`, written in a form continuous at the origin: it equals
`−sin x / x + (1 − cos x)/x²` away from the origin. -/
def dirichletDeriv (x : ℝ) : ℝ := -Real.sinc x + 1 / 2 * Real.sinc (x / 2) ^ 2

/-- `dirichletAux` is continuous everywhere, the removable singularity at the origin included:
it is written through `Real.sinc`, which is continuous. -/
@[fun_prop]
theorem continuous_dirichletAux : Continuous dirichletAux := by
  unfold dirichletAux
  exact ((Real.continuous_sin.comp (continuous_id.div_const 2)).mul
    (Real.continuous_sinc.comp (continuous_id.div_const 2))).neg

/-- `dirichletDeriv` is continuous everywhere, for the same reason as `continuous_dirichletAux`:
both `sinc` terms are continuous at the origin. -/
@[fun_prop]
theorem continuous_dirichletDeriv : Continuous dirichletDeriv := by
  unfold dirichletDeriv
  exact (Real.continuous_sinc.neg).add
    (((Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2).const_mul _)

/-- The antiderivative vanishes at the origin, which is what makes it the *right* antiderivative
for the improper integral: no boundary term is left behind at `0`. -/
theorem dirichletAux_zero : dirichletAux 0 = 0 := by
  simp [dirichletAux]

/-- Away from the origin `dirichletAux` is `−(1 − cos y)/y`. -/
theorem dirichletAux_eq {y : ℝ} (hy : y ≠ 0) : dirichletAux y = -(1 - Real.cos y) / y := by
  have hy2 : y / 2 ≠ 0 := by simpa using hy
  have hcos : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (y / 2)
    rwa [show 2 * (y / 2) = y by ring] at h
  rw [dirichletAux, Real.sinc_of_ne_zero hy2, hcos]
  field_simp
  ring

/-- Away from the origin the derivative is `−sin x / x + (1 − cos x)/x²`. -/
theorem dirichletDeriv_eq {x : ℝ} (hx : x ≠ 0) :
    dirichletDeriv x = -(Real.sin x / x) + (1 - Real.cos x) / x ^ 2 := by
  have hx2 : x / 2 ≠ 0 := by simpa using hx
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (x / 2)
    rwa [show 2 * (x / 2) = x by ring] at h
  rw [dirichletDeriv, Real.sinc_of_ne_zero hx, Real.sinc_of_ne_zero hx2, hcos]
  field_simp
  ring

/-- Away from the origin, `dirichletDeriv` really is the derivative of `dirichletAux`, via the
closed form `−(1 − cos y)/y`. -/
theorem hasDerivAt_dirichletAux {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt dirichletAux (dirichletDeriv x) x := by
  have hd : HasDerivAt (fun y : ℝ => -(1 - Real.cos y) / y) (dirichletDeriv x) x := by
    have hc : HasDerivAt (fun y : ℝ => 1 - Real.cos y) (Real.sin x) x := by
      simpa using (Real.hasDerivAt_cos x).const_sub 1
    have h1 : HasDerivAt (fun y : ℝ => -(1 - Real.cos y)) (-Real.sin x) x := hc.neg
    have h := h1.div (hasDerivAt_id' (x := x)) hx
    refine h.congr_deriv ?_
    rw [dirichletDeriv_eq hx]
    field_simp
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy using dirichletAux_eq hy

/-- **The parts identity.** `∫₀^T sinc = ∫₀^T (1/2)·sinc(x/2)² dx − dirichletAux T` for `T ≥ 0`. -/
theorem intervalIntegral_sinc_eq {T : ℝ} (hT : 0 ≤ T) :
    (∫ x in (0:ℝ)..T, Real.sinc x)
      = (∫ x in (0:ℝ)..T, 1 / 2 * Real.sinc (x / 2) ^ 2) - dirichletAux T := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := dirichletAux)
    (f' := dirichletDeriv) hT (continuous_dirichletAux.continuousOn)
    (fun x hx => (hasDerivAt_dirichletAux (ne_of_gt hx.1)).hasDerivWithinAt)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [dirichletAux_zero, sub_zero] at hftc
  have hsplit : (∫ x in (0:ℝ)..T, dirichletDeriv x)
      = -(∫ x in (0:ℝ)..T, Real.sinc x) + ∫ x in (0:ℝ)..T, 1 / 2 * Real.sinc (x / 2) ^ 2 := by
    rw [show (fun x : ℝ => dirichletDeriv x)
        = fun x : ℝ => -Real.sinc x + 1 / 2 * Real.sinc (x / 2) ^ 2 from rfl,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_neg]
  rw [hsplit] at hftc
  linarith

/-- The half-scale rescaling: `∫₀^T (1/2)·sinc(x/2)² dx = ∫₀^{T/2} sinc²`. -/
theorem intervalIntegral_half_sinc_half_sq (T : ℝ) :
    (∫ x in (0:ℝ)..T, 1 / 2 * Real.sinc (x / 2) ^ 2)
      = ∫ u in (0:ℝ)..(T / 2), Real.sinc u ^ 2 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (f := fun u : ℝ => Real.sinc u ^ 2)
      (two_ne_zero), zero_div, smul_eq_mul]
  ring

/-- The boundary term of the parts identity vanishes at infinity. -/
theorem tendsto_dirichletAux_atTop : Tendsto dirichletAux atTop (𝓝 0) := by
  have hmaj : Tendsto (fun T : ℝ => 2 / T) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.const_mul (2 : ℝ)
    rw [mul_zero] at h
    simpa [div_eq_mul_inv] using h
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hT2 : T / 2 ≠ 0 := by positivity
  rw [Real.norm_eq_abs, dirichletAux, abs_neg, abs_mul, Real.sinc_of_ne_zero hT2]
  have hs : |Real.sin (T / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hq : |Real.sin (T / 2) / (T / 2)| = |Real.sin (T / 2)| / (T / 2) := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < T / 2)]
  rw [hq]
  have hpos : (0 : ℝ) < T / 2 := by positivity
  have h1 : |Real.sin (T / 2)| * (|Real.sin (T / 2)| / (T / 2)) ≤ 1 * (1 / (T / 2)) := by
    refine mul_le_mul hs ?_ (by positivity) (by norm_num)
    exact div_le_div_of_nonneg_right hs hpos.le
  calc |Real.sin (T / 2)| * (|Real.sin (T / 2)| / (T / 2)) ≤ 1 * (1 / (T / 2)) := h1
    _ = 2 / T := by field_simp

/-- **The improper Dirichlet integral, `sinc` form.** -/
theorem tendsto_intervalIntegral_sinc :
    Tendsto (fun T : ℝ => ∫ x in (0:ℝ)..T, Real.sinc x) atTop (𝓝 (π / 2)) := by
  have hhalf : Tendsto (fun T : ℝ => T / 2) atTop atTop := by
    simpa using Filter.tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)
  have hsq : Tendsto (fun T : ℝ => ∫ u in (0:ℝ)..(T / 2), Real.sinc u ^ 2) atTop
      (𝓝 (∫ u in Ioi (0:ℝ), Real.sinc u ^ 2)) :=
    intervalIntegral_tendsto_integral_Ioi 0 integrable_sinc_sq.integrableOn hhalf
  rw [integral_sinc_sq_Ioi] at hsq
  have hmain : Tendsto (fun T : ℝ => (∫ u in (0:ℝ)..(T / 2), Real.sinc u ^ 2) - dirichletAux T)
      atTop (𝓝 (π / 2 - 0)) := hsq.sub tendsto_dirichletAux_atTop
  rw [sub_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [← intervalIntegral_half_sinc_half_sq T, ← intervalIntegral_sinc_eq hT]

/-- **The improper Dirichlet integral.** The partial integrals of `sin x / x` converge to `π/2`.

This is a limit, not a Bochner integral: `sin x / x` is classically not Lebesgue integrable on
`(0, ∞)` (not proved here). -/
theorem tendsto_intervalIntegral_sin_div :
    Tendsto (fun T : ℝ => ∫ x in (0:ℝ)..T, Real.sin x / x) atTop (𝓝 (π / 2)) := by
  have hae : ∀ᵐ x : ℝ, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  refine tendsto_intervalIntegral_sinc.congr fun T => ?_
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with x hx _
  exact Real.sinc_of_ne_zero hx

/-! ### The general Gaussian moment

The *linear*-exponent Gamma integral
(`Real.integral_rpow_mul_exp_neg_mul_Ioi : ∫ t in Ioi 0, t ^ (a − 1) · exp (−(r·t)) =
(1/r)^a · Γ a`) becomes the Gaussian moment under the substitution `t = x²`.
-/

/-- Squaring maps the positive half-line onto itself. -/
theorem image_sq_Ioi_zero : (fun x : ℝ => x ^ 2) '' (Ioi (0:ℝ)) = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : (0:ℝ) < x := hx
    exact pow_pos hx0 2
  · intro ht
    have ht0 : (0:ℝ) < t := ht
    exact ⟨√t, Real.sqrt_pos.mpr ht0, Real.sq_sqrt ht0.le⟩

/-- Squaring is injective on the positive half-line. -/
theorem injOn_sq_Ioi_zero : InjOn (fun x : ℝ => x ^ 2) (Ioi (0:ℝ)) := by
  intro a ha b hb hab
  have ha0 : (0:ℝ) < a := ha
  have hb0 : (0:ℝ) < b := hb
  have hsq : a ^ 2 = b ^ 2 := hab
  have h1 : (a - b) * (a + b) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp h1 with h | h
  · linarith
  · linarith

/-- **The general Gaussian moment.** For `−1 < s` and `0 < b`,
`∫ x in Ioi 0, x ^ s · exp (−b x²) = Γ((s+1)/2) / (2 · b^((s+1)/2))`.

At `s = 0` this is the half-line Gaussian integral `√(π/b)/2`. -/
theorem integral_rpow_mul_exp_neg_mul_sq_Ioi {b s : ℝ} (hb : 0 < b) (hs : -1 < s) :
    ∫ x in Ioi (0:ℝ), x ^ s * Real.exp (-b * x ^ 2)
      = Real.Gamma ((s + 1) / 2) / (2 * b ^ ((s + 1) / 2)) := by
  set a : ℝ := (s + 1) / 2 with hadef
  have ha : 0 < a := by rw [hadef]; linarith
  have hbne : b ^ a ≠ 0 := by positivity
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0:ℝ)) (f := fun x : ℝ => x ^ 2) (f' := fun x : ℝ => 2 * x)
    measurableSet_Ioi
    (fun x _ => by
      have hd : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact hd.hasDerivWithinAt)
    injOn_sq_Ioi_zero (fun t : ℝ => t ^ (a - 1) * Real.exp (-(b * t)))
  rw [image_sq_Ioi_zero, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb] at hchange
  have hrw : ∀ x ∈ Ioi (0:ℝ),
      |2 * x| • ((x ^ 2 : ℝ) ^ (a - 1) * Real.exp (-(b * x ^ 2)))
        = 2 * (x ^ s * Real.exp (-b * x ^ 2)) := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    have hpow : ((x ^ 2 : ℝ)) ^ (a - 1) = x ^ (s - 1) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
      congr 1
      rw [hadef]
      push_cast
      ring
    have hsplit : x * x ^ (s - 1) = x ^ s := by
      nth_rewrite 1 [show x = x ^ (1:ℝ) from (Real.rpow_one x).symm]
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    rw [smul_eq_mul, abs_of_pos (by linarith), hpow,
      show -(b * x ^ 2) = -b * x ^ 2 by ring, ← hsplit]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrw, integral_const_mul] at hchange
  have hval : ∫ x in Ioi (0:ℝ), x ^ s * Real.exp (-b * x ^ 2)
      = (1 / b) ^ a * Real.Gamma a / 2 := by linarith
  rw [hval, one_div, Real.inv_rpow hb.le]
  field_simp

/-- **Sharpness of `−1 < s`.** At `s = −1` the integrand is not integrable on the half-line, so
`integral_rpow_mul_exp_neg_mul_sq_Ioi` has no content there — its Bochner integral would be the
junk value `0`, not the divergent one. -/
example {b : ℝ} (hb : 0 < b) :
    ¬ IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ) * Real.exp (-b * x ^ 2)) (Set.Ioi 0) := by
  intro h
  have hE : (0:ℝ) < Real.exp (-b) := Real.exp_pos _
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ) * Real.exp (-b * x ^ 2)) (Set.Ioo 0 1) :=
    h.mono Set.Ioo_subset_Ioi_self le_rfl
  have hcont : ContinuousOn (fun x : ℝ => Real.exp (-b) * x ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id ?_)
    intro x hx
    exact Or.inl (ne_of_gt hx.1)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-b) * x ^ (-1 : ℝ))
      (MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) 1)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-b) * x ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    refine MeasureTheory.Integrable.mono' h1 hmeas ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    have hx0 : (0:ℝ) < x := hx.1
    have hx1 : x < 1 := hx.2
    have hxinv : (0:ℝ) < x ^ (-1 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hexp : Real.exp (-b) ≤ Real.exp (-b * x ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_left hx2 hb.le]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc Real.exp (-b) * x ^ (-1 : ℝ) ≤ Real.exp (-b * x ^ 2) * x ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right hexp hxinv.le
      _ = x ^ (-1 : ℝ) * Real.exp (-b * x ^ 2) := by ring
  have h3 : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    refine (h2.const_mul (Real.exp (-b))⁻¹).congr ?_
    filter_upwards with x
    field_simp
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at h3
  linarith

end Real

/-! ### The general odd-function identity -/

namespace intervalIntegral

/-- **An odd function integrates to zero over an interval centred at the origin.** No
integrability hypothesis is taken.

`ProbabilityTheory.Esseen.integral_id_mul_fejerKernel_uIoc` is the instance this library
uses. -/
theorem integral_symm_eq_zero_of_odd {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) (a : ℝ) :
    ∫ x in (-a)..a, f x = 0 := by
  have hcomp : (∫ x in (-a)..a, f (-x)) = ∫ x in (-a)..a, f x := by
    simp
  have hneg : (∫ x in (-a)..a, f (-x)) = -∫ x in (-a)..a, f x := by
    rw [intervalIntegral.integral_congr (g := fun x : ℝ => -f x) (fun x _ => hodd x),
      intervalIntegral.integral_neg]
  rw [hcomp] at hneg
  linarith

end intervalIntegral

namespace ProbabilityTheory

/-- **Sharpness of the centred window.** The identity is about a window centred at the origin,
and genuinely so: over the half-window `(0, 1)` the same integrand has a strictly positive
integral, because `v ↦ v · k_1(v)` is positive there. -/
example : ¬ ((∫ v in (0:ℝ)..1, v * fejerKernel 1 v) = 0) := by
  have hpos : 0 < ∫ v in (0:ℝ)..1, v * fejerKernel 1 v := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ (by norm_num)
    intro v hv
    have hpi := Real.pi_pos
    have hv0 : (0:ℝ) < v := hv.1
    have hhalf : (0 : ℝ) < v / 2 := by linarith
    have hlt : v / 2 < π := by linarith [Real.pi_gt_three, hv.2]
    have hsin : 0 < Real.sin (v / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf hlt
    have hsinc : 0 < Real.sinc (v / 2) := by
      rw [Real.sinc_of_ne_zero (ne_of_gt hhalf)]
      positivity
    have hk : 0 < fejerKernel 1 v := by
      rw [fejerKernel, show (1 : ℝ) * v / 2 = v / 2 by ring]
      positivity
    positivity
  linarith

/-! ### Esseen's inequality with a bundled `LipschitzWith` hypothesis -/

namespace Esseen

/-- **Esseen's inequality, classical form, with the Lipschitz hypothesis bundled.**

The hypothesis is `LipschitzWith (Real.toNNReal m₀) F_ν` instead of the unbundled
`∀ z₁ z₂, |F ν z₁ − F ν z₂| ≤ m₀·|z₁ − z₂|` of
`ProbabilityTheory.Esseen.kolmogorovDist_le_esseen_24_div_pi`, of which it is a corollary: for
`0 < m₀` the bundled hypothesis gives the unbundled one. Here `μ` and `ν` are probability laws on
`ℝ` with integrable identity, `0 < m₀`, `0 < T`, and `F_ν` is the distribution function of `ν`. -/
theorem kolmogorovDist_le_esseen_24_div_pi_of_lipschitzWith {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h1μ : Integrable (fun x : ℝ => x) μ)
    (h1ν : Integrable (fun x : ℝ => x) ν) {m₀ T : ℝ} (hm₀ : 0 < m₀) (hT : 0 < T)
    (hlip : LipschitzWith (Real.toNNReal m₀) fun z : ℝ => ν.real (Iic z)) :
    kolmogorovDist μ ν
      ≤ 2 / π * (∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t) + 24 / π * (m₀ / T) := by
  refine kolmogorovDist_le_esseen_24_div_pi h1μ h1ν hm₀ hT ?_
  intro z₁ z₂
  have h := hlip.dist_le_mul z₁ z₂
  rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal m₀ hm₀.le] at h

end Esseen

end ProbabilityTheory

/-! ### Moment monotonicity on a finite measure -/

namespace MeasureTheory

/-- **A higher absolute moment dominates a lower one, on a finite measure.** For `0 ≤ q ≤ p`,
integrability of `|f|^p` gives integrability of `|f|^q`; the pointwise engine is
`|y|^q ≤ 1 + |y|^p`, which splits at `|y| = 1`. -/
theorem Integrable.of_abs_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p)
    (hf : AEStronglyMeasurable f μ) (h : Integrable (fun x => |f x| ^ p) μ) :
    Integrable (fun x => |f x| ^ q) μ := by
  have hmeas : AEStronglyMeasurable (fun x => |f x| ^ q) μ :=
    (hf.aemeasurable.abs.pow_const q).aestronglyMeasurable
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h) hmeas ?_
  filter_upwards with x
  simp only [Pi.add_apply]
  have hb : (0:ℝ) ≤ |f x| := abs_nonneg _
  have hbq : (0:ℝ) ≤ |f x| ^ q := Real.rpow_nonneg hb q
  have hbp : (0:ℝ) ≤ |f x| ^ p := Real.rpow_nonneg hb p
  rw [Real.norm_eq_abs, abs_of_nonneg hbq]
  rcases le_or_gt |f x| 1 with hx | hx
  · have : |f x| ^ q ≤ 1 := Real.rpow_le_one hb hx hq
    linarith
  · have : |f x| ^ q ≤ |f x| ^ p := Real.rpow_le_rpow_of_exponent_le hx.le hqp
    linarith

/-- The natural-exponent form of `MeasureTheory.Integrable.of_abs_rpow_le`. -/
theorem Integrable.of_abs_pow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hf : AEStronglyMeasurable f μ) (h : Integrable (fun x => |f x| ^ n) μ) :
    Integrable (fun x => |f x| ^ m) μ := by
  have hcast : ∀ (k : ℕ) (y : ℝ), 0 ≤ y → y ^ (k : ℝ) = y ^ k := fun k y _ => by
    rw [Real.rpow_natCast]
  have hn : Integrable (fun x => |f x| ^ ((n : ℕ) : ℝ)) μ := by
    refine h.congr ?_
    filter_upwards with x
    rw [hcast n _ (abs_nonneg _)]
  have hgen := Integrable.of_abs_rpow_le (p := (n : ℝ)) (q := (m : ℝ))
    (by positivity) (by exact_mod_cast hmn) hf hn
  refine hgen.congr ?_
  filter_upwards with x
  rw [hcast m _ (abs_nonneg _)]

end MeasureTheory

end
