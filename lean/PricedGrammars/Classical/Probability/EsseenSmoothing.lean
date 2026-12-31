/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import PricedGrammars.Classical.Probability.FejerKernel
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Esseen's smoothing inequality

Two distribution functions that are close *after* smoothing against the Fejér kernel of
`PricedGrammars.Classical.Probability.FejerKernel` are close before smoothing too, provided one of
them is Lipschitz. Combining that with the identity expressing a Fejér-smoothed difference of
distribution functions as a windowed integral of the difference of characteristic functions gives
**Esseen's inequality**: for probability measures `μ`, `ν` on `ℝ` with first moments, `ν` having an
`m₀`-Lipschitz distribution function, `0 < m₀` and `0 < T`,



    `sup_z |F_μ(z) − F_ν(z)| ≤ (8/9)·∫₀ᵀ ‖charFun μ t − charFun ν t‖/t dt + (256/9)·m₀/T`.

This is the standard route from a characteristic-function estimate to a Kolmogorov-distance
estimate, and the analytic step of the Berry–Esseen bounds in
`PricedGrammars.Classical.Probability.BerryEsseen`.

## Main definitions

* `ProbabilityTheory.Esseen.cosSeg`, `ProbabilityTheory.Esseen.sinSeg` — the oriented segment
  integral `∫₀ˣ cos (t·(y − z)) dy` and its closed form `(sin (t·(x − z)) + sin (t·z))/t`.
* `ProbabilityTheory.Esseen.fejerKernelSeg` — the kernel's oriented segment integral
  `∫₀ˣ k_T(y − z) dy`.
* `ProbabilityTheory.kolmogorovDist` — the Kolmogorov distance between two probability
  measures on `ℝ`, the supremum of the gap between their distribution functions.

## Main results

* `ProbabilityTheory.Esseen.abs_sub_le_of_smoothed_256_div_9` — the **anti-smoothing half**: a
  monotone `F` and an `m₀`-Lipschitz `G` (`0 < m₀`), both valued in `[0, 1]`, differ by at most
  `(8π/9)·B + (256/9)·m₀/T` at every point if `0 < T`, `0 ≤ B` and every Fejér-smoothed difference
  `∫ (F − G)(y)·k_T(z − y) dy` is bounded by `B` in absolute value.
* `ProbabilityTheory.Esseen.abs_integral_sub_mul_fejerKernel_le` — the **Fourier half**: for
  probability measures with integrable identity and `0 < T`, the smoothed difference of the
  distribution functions is at most `(1/π)·∫₀ᵀ ‖charFun μ t − charFun ν t‖/t dt`.
* `ProbabilityTheory.Esseen.abs_cdf_sub_le_esseen_256_div_9` — the composed inequality, pointwise.
* `ProbabilityTheory.Esseen.kolmogorovDist_le_esseen_256_div_9` — the composed inequality, as a
  bound on the Kolmogorov distance.
* `ProbabilityTheory.Esseen.intervalIntegrable_norm_charFun_sub_div` — under first moments and for
  `0 < T`, the integrand `‖charFun μ t − charFun ν t‖/t` is interval integrable on `[0, T]`, because
  `‖charFun μ t − charFun ν t‖ ≤ |t|·(m₁ + m₁')`; so the right-hand side is a genuine integral and
  not the junk value `0` of a non-integrable function.

## Modeling decisions

* The distribution function of `μ` is `fun y => μ.real (Set.Iic y)`, the right-continuous
  convention; `μ`, `ν` are probability measures on `ℝ`, and "first moments" is the hypothesis
  `Integrable (fun x => x)`.
* The Lipschitz hypothesis on the distribution function of `ν` is unbundled,
  `∀ z₁ z₂, |F z₁ − F z₂| ≤ m₀·|z₁ − z₂|` with `0 < m₀`; a `LipschitzWith` form of the
  classical-constant version is in `PricedGrammars.Classical.Probability.Integrals`.
* `ProbabilityTheory.kolmogorovDist` is a real supremum (`⨆` over `ℝ`); the gap family is bounded
  for probability measures (`ProbabilityTheory.bddAbove_cdf_gap`), so the supremum is a genuine one
  there. For measures where the family is unbounded it is the junk value of `⨆`.
* The segment integral is carried in the closed form `sinSeg`, the quotient
  `(sin (t·(x − z)) + sin (t·z))/t`, which is bounded by `|x − z| + |z|` uniformly in `t`. The
  classical `1/t` singularity at the origin therefore never appears: the first-moment hypotheses
  replace the principal-value truncation of the textbook argument.

## Scope

* **The constants are not the classical ones.** The composed constants proved here are `8/9 ≈ 0.889`
  and `256/9 ≈ 28.4`; the classical values are `2/π ≈ 0.637` and `24/π ≈ 7.64`. The `1/π` of the
  Fourier half is the classical constant; all of the slack sits in the anti-smoothing half, in two
  deliberate crudenesses — the kernel's mass is bounded below by `9/4π`
  (`ProbabilityTheory.integral_fejerKernel_ge`) instead of evaluated at its true value `1`
  (`ProbabilityTheory.integral_fejerKernel_eq_one`), and the window's linear term `m₀·(a − v)` is
  bounded by its extreme `2·m₀·a` instead of being integrated against the kernel's odd symmetry.
  Neither affects the `1/T` order of the second term. The classical constants are proved in
  `PricedGrammars.Classical.Probability.EsseenSharpened`.
* First moments of both measures are assumed throughout the Fourier half; the textbook version
  without moment hypotheses (by principal-value truncation) is not proved here.
* The inequality is one-sided: an upper bound on the Kolmogorov distance; no lower bound and no
  optimality of the constants is claimed.

## References

* C.-G. Esseen, *Fourier analysis of distribution functions*, Acta Math. **77** (1945), 1–125.
* A. C. Berry, *The accuracy of the Gaussian approximation to the sum of independent variates*,
  Trans. Amer. Math. Soc. **49** (1941), 122–136.
* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, §26.

## Tags

Esseen, smoothing inequality, Kolmogorov distance, characteristic function
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace ProbabilityTheory

namespace Esseen

/-! ### The complex exponential on the imaginary axis -/

/-- The derivative of `t ↦ e^{it}` as a map `ℝ → ℂ`. -/
theorem hasDerivAt_expI (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.I * Complex.exp (x * Complex.I)) x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I
  simpa [mul_comm] using h.cexp

/-- `e^{i(−x)}` is the conjugate of `e^{ix}`. -/
theorem expI_neg (x : ℝ) :
    Complex.exp ((-x : ℝ) * Complex.I) = (starRingEnd ℂ) (Complex.exp ((x : ℝ) * Complex.I)) := by
  rw [← Complex.exp_conj]
  norm_num

/-- If `f` vanishes at `0` and has derivative `i·g` everywhere, with `g` continuous and `‖g t‖`
dominated for every `t ≥ 0` by a continuous `b`, then `‖f x‖ ≤ ∫₀ˣ b` for `x ≥ 0`. -/
theorem norm_le_integral_of_hasDerivAt {f g : ℝ → ℂ} {b : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (Complex.I * g t) t) (hg : Continuous g) (h0 : f 0 = 0)
    (hb : Continuous b) (hle : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ b t) {x : ℝ} (hx : 0 ≤ x) :
    ‖f x‖ ≤ ∫ t in (0 : ℝ)..x, b t := by
  have hint : IntervalIntegrable (fun t : ℝ => Complex.I * g t) MeasureTheory.volume 0 x :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hfx : f x = ∫ t in (0 : ℝ)..x, Complex.I * g t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) hint, h0, sub_zero]
  rw [hfx]
  refine intervalIntegral.norm_integral_le_of_norm_le hx ?_ (hb.intervalIntegrable _ _)
  filter_upwards with t ht
  rw [norm_mul, Complex.norm_I, one_mul]
  exact hle t (le_of_lt ht.1)

/-- `‖e^{ix} − 1‖ ≤ x` for `x ≥ 0`. -/
theorem norm_expI_sub_one_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (x * Complex.I) - 1‖ ≤ x := by
  have h := norm_le_integral_of_hasDerivAt (f := fun t : ℝ => Complex.exp (t * Complex.I) - 1)
    (g := fun t : ℝ => Complex.exp (t * Complex.I)) (b := fun _ => (1 : ℝ))
    (fun t => (hasDerivAt_expI t).sub_const 1) (by fun_prop) (by simp) continuous_const
    (fun t _ => le_of_eq (Complex.norm_exp_ofReal_mul_I t)) hx
  simpa using h

/-- `‖e^{ix} − 1‖ ≤ |x|` for every real `x`. -/
theorem norm_expI_sub_one_le_abs (x : ℝ) : ‖Complex.exp ((x : ℝ) * Complex.I) - 1‖ ≤ |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact norm_expI_sub_one_le_of_nonneg hx
  · rw [abs_of_neg hx]
    have h := norm_expI_sub_one_le_of_nonneg (x := -x) (by linarith)
    rwa [expI_neg, show (starRingEnd ℂ) (Complex.exp ((x : ℝ) * Complex.I)) - 1
      = (starRingEnd ℂ) (Complex.exp ((x : ℝ) * Complex.I) - 1) by simp, RCLike.norm_conj] at h

/-- The exponential integrand of `charFun` is integrable against any finite measure. -/
theorem integrable_expI {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
  filter_upwards with x
  have h : ((t : ℂ) * (x : ℂ)) = ((t * x : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-! ### Two elementary rearrangements -/

/-- Reflection–translation invariance of the Lebesgue integral on `ℝ`. -/
theorem integral_comp_const_sub (f : ℝ → ℝ) (d : ℝ) : ∫ x : ℝ, f (d - x) = ∫ x : ℝ, f x := by
  have h1 : ∫ x : ℝ, f (d + -x) = ∫ x : ℝ, f (d + x) :=
    MeasureTheory.integral_neg_eq_self (fun x : ℝ => f (d + x)) MeasureTheory.volume
  have h2 : ∫ x : ℝ, f (d + x) = ∫ x : ℝ, f x :=
    MeasureTheory.integral_add_left_eq_self (f := f) d
  simpa [sub_eq_add_neg] using h1.trans h2

/-- The complement of the smoothing window. -/
theorem compl_Ioo_eq (a : ℝ) : (Ioo (-a) a)ᶜ = {v : ℝ | a ≤ |v|} := by
  ext v
  simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt, mem_ofPred_eq, le_abs]
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linarith)

/-! ### The anti-smoothing half -/

/-- If `g` is bounded by `Δ` in absolute value and bounded below by `lam` on the window `(−a, a)`,
its integral against the Fejér kernel is at least `lam·∫k_T − 8Δ/(πTa)`. Here `0 < T`, `0 < a` and
`0 ≤ lam ≤ Δ`. -/
theorem le_integral_mul_fejerKernel {T a Δ lam : ℝ} (hT : 0 < T) (ha : 0 < a)
    (hlam0 : 0 ≤ lam) (hlamΔ : lam ≤ Δ) {g : ℝ → ℝ}
    (hgm : AEStronglyMeasurable g MeasureTheory.volume) (hgb : ∀ v, |g v| ≤ Δ)
    (hgl : ∀ v ∈ Ioo (-a) a, lam ≤ g v) :
    lam * (∫ u, fejerKernel T u) - 2 * Δ * (4 / (π * T * a))
      ≤ ∫ v, g v * fejerKernel T v := by
  have hΔ0 : 0 ≤ Δ := le_trans hlam0 hlamΔ
  have hk := integrable_fejerKernel hT
  have hkn := fejerKernel_nonneg hT.le
  have hgk : Integrable (fun v => g v * fejerKernel T v) := by
    refine Integrable.mono' (hk.const_mul Δ)
      (hgm.mul (continuous_fejerKernel T).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkn v)]
    exact mul_le_mul_of_nonneg_right (hgb v) (hkn v)
  have hms : MeasurableSet (Ioo (-a) a) := measurableSet_Ioo
  set Q : ℝ := ∫ v in (Ioo (-a) a)ᶜ, fejerKernel T v with hQdef
  set P : ℝ := ∫ v in Ioo (-a) a, fejerKernel T v with hPdef
  have hsplitk : P + Q = ∫ u, fejerKernel T u := integral_add_compl hms hk
  have hQnonneg : 0 ≤ Q := setIntegral_nonneg hms.compl fun v _ => hkn v
  have hQle : Q ≤ 4 / (π * T * a) := by
    rw [hQdef, compl_Ioo_eq a]
    exact integral_fejerKernel_tail_le hT ha
  have hsplitg : (∫ v in Ioo (-a) a, g v * fejerKernel T v)
      + ∫ v in (Ioo (-a) a)ᶜ, g v * fejerKernel T v
      = ∫ v, g v * fejerKernel T v := integral_add_compl hms hgk
  have hin : lam * P ≤ ∫ v in Ioo (-a) a, g v * fejerKernel T v := by
    have hmono : ∫ v in Ioo (-a) a, lam * fejerKernel T v
        ≤ ∫ v in Ioo (-a) a, g v * fejerKernel T v := by
      refine setIntegral_mono_on (hk.const_mul lam).integrableOn hgk.integrableOn hms ?_
      intro v hv
      exact mul_le_mul_of_nonneg_right (hgl v hv) (hkn v)
    rwa [integral_const_mul] at hmono
  have hout : -(Δ * Q) ≤ ∫ v in (Ioo (-a) a)ᶜ, g v * fejerKernel T v := by
    have hmono : ∫ v in (Ioo (-a) a)ᶜ, (-Δ) * fejerKernel T v
        ≤ ∫ v in (Ioo (-a) a)ᶜ, g v * fejerKernel T v := by
      refine setIntegral_mono_on ((hk.const_mul (-Δ)).integrableOn) hgk.integrableOn hms.compl ?_
      intro v _
      refine mul_le_mul_of_nonneg_right ?_ (hkn v)
      linarith [abs_le.mp (hgb v) |>.1]
    rwa [integral_const_mul, neg_mul, ← hQdef] at hmono
  have hPQ : lam * P = lam * (∫ u, fejerKernel T u) - lam * Q := by
    rw [← hsplitk]; ring
  have hQΔ : Δ * Q ≤ Δ * (4 / (π * T * a)) := mul_le_mul_of_nonneg_left hQle hΔ0
  have hlamQ : lam * Q ≤ Δ * (4 / (π * T * a)) :=
    le_trans (mul_le_mul_of_nonneg_right hlamΔ hQnonneg) hQΔ
  linarith [hsplitg, hin, hout, hPQ]

/-- **Esseen's anti-smoothing inequality.** A monotone `F` and an `m₀`-Lipschitz `G`, both valued in
`[0, 1]`, cannot differ by more than `(8π/9)·B + (256/9)·m₀/T` at any point, if every Fejér-smoothed
difference at scale `T` is bounded by `B`. Here `0 < m₀`, `0 < T` and `0 ≤ B`. -/
theorem abs_sub_le_of_smoothed_256_div_9 {F G : ℝ → ℝ} {m₀ T B : ℝ}
    (hFmono : Monotone F) (hF0 : ∀ z, 0 ≤ F z) (hF1 : ∀ z, F z ≤ 1)
    (hG0 : ∀ z, 0 ≤ G z) (hG1 : ∀ z, G z ≤ 1)
    (hGlip : ∀ z₁ z₂ : ℝ, |G z₁ - G z₂| ≤ m₀ * |z₁ - z₂|)
    (hm₀ : 0 < m₀) (hT : 0 < T) (hB : 0 ≤ B)
    (hsm : ∀ z : ℝ, |∫ y, (F y - G y) * fejerKernel T (z - y)| ≤ B) (z : ℝ) :
    |F z - G z| ≤ (8 * π / 9) * B + 256 / 9 * (m₀ / T) := by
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
  have hc := integral_fejerKernel_ge hT
  have hcpos : (0 : ℝ) < ∫ u, fejerKernel T u := lt_of_lt_of_le (by positivity) hc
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
        · have hsub := integral_comp_const_sub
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
        · have hsub := integral_comp_const_sub
            (fun y : ℝ => (F y - G y) * fejerKernel T (x₀ - a - y)) (x₀ - a)
          simp only [sub_sub_cancel] at hsub
          have hneg : ∫ v, -((F (x₀ - a - v) - G (x₀ - a - v)) * fejerKernel T v)
              = -∫ v, (F (x₀ - a - v) - G (x₀ - a - v)) * fejerKernel T v := integral_neg _
          simp only [neg_mul]
          rw [hneg, hsub]
          exact neg_le_abs _
    obtain ⟨zz, g, hgm, hgb, hgl, hgle⟩ := main
    have hlow := le_integral_mul_fejerKernel hT hapos hlam0 hlamD hgm hgb hgl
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
  have hfinal : D ≤ (8 * π / 9) * B + 256 / 9 * (m₀ / T) := by
    have h1 : D * (9 / (4 * π)) / 2 ≤ D * (∫ u, fejerKernel T u) / 2 := by
      have := mul_le_mul_of_nonneg_left hc hD0
      linarith
    have h2 : D * (9 / (4 * π)) / 2 ≤ B + 32 * m₀ / (π * T) := le_trans h1 key
    have h3 : D * (9 / (8 * π)) ≤ B + 32 * m₀ / (π * T) := by
      calc D * (9 / (8 * π)) = D * (9 / (4 * π)) / 2 := by ring
        _ ≤ _ := h2
    have h4 : D ≤ (8 * π / 9) * (B + 32 * m₀ / (π * T)) := by
      have hp : (0 : ℝ) < 8 * π / 9 := by positivity
      have hmul := mul_le_mul_of_nonneg_left h3 hp.le
      calc D = (8 * π / 9) * (D * (9 / (8 * π))) := by field_simp
        _ ≤ (8 * π / 9) * (B + 32 * m₀ / (π * T)) := hmul
    calc D ≤ (8 * π / 9) * (B + 32 * m₀ / (π * T)) := h4
      _ = (8 * π / 9) * B + 256 / 9 * (m₀ / T) := by field_simp; ring
  exact le_trans (hDle z) hfinal

/-! ### The cosine window of the kernel -/

/-- The antiderivative behind the cosine window. Here `T ≠ 0` and `v ≠ 0`. -/
theorem hasDerivAt_cosWindow {T v : ℝ} (hT : T ≠ 0) (hv : v ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 - s / T) * (Real.sin (s * v) / v) - Real.cos (s * v) / (T * v ^ 2))
      ((1 - t / T) * Real.cos (t * v)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s / T) (-(1 / T)) t := by
    simpa using ((hasDerivAt_id t).div_const T).const_sub 1
  have h2 : HasDerivAt (fun s : ℝ => Real.sin (s * v)) (Real.cos (t * v) * v) t := by
    simpa using ((hasDerivAt_id t).mul_const v).sin
  have h3 : HasDerivAt (fun s : ℝ => Real.cos (s * v)) (-Real.sin (t * v) * v) t := by
    simpa using ((hasDerivAt_id t).mul_const v).cos
  have h := (h1.mul (h2.div_const v)).sub (h3.div_const (T * v ^ 2))
  have heq : -(1 / T) * (Real.sin (t * v) / v) + (1 - t / T) * (Real.cos (t * v) * v / v)
      - -Real.sin (t * v) * v / (T * v ^ 2) = (1 - t / T) * Real.cos (t * v) := by
    field_simp
    ring
  rw [heq] at h
  exact h

/-- The window integral of a cosine, away from the origin. Here `T ≠ 0`. -/
theorem integral_cos_window {T v : ℝ} (hT : T ≠ 0) (hv : v ≠ 0) :
    ∫ t in (0:ℝ)..T, (1 - t / T) * Real.cos (t * v) = (1 - Real.cos (T * v)) / (T * v ^ 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_cosWindow hT hv t)
    ((Continuous.intervalIntegrable (by fun_prop) _ _))]
  field_simp
  simp only [mul_zero, Real.sin_zero, Real.cos_zero]
  ring

/-- The window integral at the origin. Here `T ≠ 0`. -/
theorem integral_cos_window_zero {T : ℝ} (hT : T ≠ 0) :
    ∫ t in (0:ℝ)..T, (1 - t / T) * Real.cos (t * 0) = T / 2 := by
  have h : ∀ t : ℝ, (1 - t / T) * Real.cos (t * 0) = 1 - t / T := by
    intro t; simp
  simp_rw [h]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_id.div_const T), intervalIntegral.integral_div,
    integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one, sub_zero]
  field_simp
  ring

/-- **The cosine window of the Fejér kernel.** Nothing here is singular at `v = 0`. Here `0 < T`. -/
theorem fejerKernel_eq_integral_cos {T : ℝ} (hT : 0 < T) (v : ℝ) :
    fejerKernel T v = (1 / π) * ∫ t in (0:ℝ)..T, (1 - t / T) * Real.cos (t * v) := by
  have hpi := Real.pi_pos
  rcases eq_or_ne v 0 with rfl | hv
  · rw [integral_cos_window_zero (ne_of_gt hT), fejerKernel,
      show T * 0 / 2 = (0:ℝ) by ring, Real.sinc_zero]
    field_simp
  · rw [integral_cos_window (ne_of_gt hT) hv]
    have hs : T * v / 2 ≠ 0 := by
      simp [ne_of_gt hT, hv]
    have hcos : Real.cos (T * v) = 1 - 2 * Real.sin (T * v / 2) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (T * v / 2)
      rwa [show 2 * (T * v / 2) = T * v by ring] at h
    rw [fejerKernel, Real.sinc_of_ne_zero hs, hcos]
    field_simp
    ring

/-! ### The oriented segment integrals -/

/-- The oriented segment integral of the shifted cosine, `∫₀ˣ cos (t·(y − z)) dy`. -/
def cosSeg (t z x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, Real.cos (t * (y - z))

/-- The closed form of `cosSeg`. Division by `t` is Lean's total division, so this is defined —
and bounded, by `ProbabilityTheory.Esseen.abs_sinSeg_le` — at `t = 0` as well. JUNK VALUE: `0` at
`t = 0`, where `cosSeg` is `x`. -/
def sinSeg (t z x : ℝ) : ℝ := (Real.sin (t * (x - z)) + Real.sin (t * z)) / t

/-- Away from `t = 0` the segment integral is the closed form. -/
theorem cosSeg_eq_sinSeg {t : ℝ} (ht : t ≠ 0) (z x : ℝ) : cosSeg t z x = sinSeg t z x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun w : ℝ => Real.sin (t * (w - z)) / t)
      (Real.cos (t * (y - z))) y := by
    intro y
    have h1 : HasDerivAt (fun w : ℝ => t * (w - z)) t y := by
      simpa using ((hasDerivAt_id y).sub_const z).const_mul t
    have h2 := h1.sin.div_const t
    have heq : Real.cos (t * (y - z)) * t / t = Real.cos (t * (y - z)) := by
      field_simp
    rwa [heq] at h2
  rw [cosSeg, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (Continuous.intervalIntegrable (by fun_prop) _ _), sinSeg]
  simp only [zero_sub, mul_neg, Real.sin_neg]
  ring

/-- The uniform bound that replaces the classical principal-value truncation. -/
theorem abs_sinSeg_le (t z x : ℝ) : |sinSeg t z x| ≤ |x - z| + |z| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [sinSeg, div_zero, abs_zero]
    positivity
  · rw [sinSeg, abs_div, div_le_iff₀ (abs_pos.mpr ht)]
    calc |Real.sin (t * (x - z)) + Real.sin (t * z)|
        ≤ |Real.sin (t * (x - z))| + |Real.sin (t * z)| := abs_add_le _ _
      _ ≤ |t * (x - z)| + |t * z| := add_le_add Real.abs_sin_le_abs Real.abs_sin_le_abs
      _ = (|x - z| + |z|) * |t| := by rw [abs_mul, abs_mul]; ring

/-- `sinSeg` is jointly measurable in the frequency and the endpoint. -/
theorem measurable_sinSeg (z : ℝ) : Measurable (fun p : ℝ × ℝ => sinSeg p.1 z p.2) := by
  unfold sinSeg
  fun_prop

/-! ### The kernel's segment integral, in the cosine window -/

/-- Exchange of the window integral with a finite measure. Here `0 < T`. -/
theorem integral_fejerKernel_swap {T : ℝ} (hT : 0 < T) (z : ℝ) (ν : Measure ℝ)
    [IsFiniteMeasure ν] :
    ∫ t in (0:ℝ)..T, (1 - t / T) * ∫ y, Real.cos (t * (y - z)) ∂ν
      = ∫ y, π * fejerKernel T (y - z) ∂ν := by
  have hpi := Real.pi_pos
  have hb1 : Integrable (fun t : ℝ => 1 + |t| / T) (volume.restrict (uIoc 0 T)) := by
    rw [Set.uIoc_of_le hT.le]
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have hint : Integrable (Function.uncurry fun t y : ℝ => (1 - t / T) * Real.cos (t * (y - z)))
      ((volume.restrict (uIoc 0 T)).prod ν) := by
    refine (hb1.comp_fst ν).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with p
    have h1 : |1 - p.1 / T| ≤ 1 + |p.1| / T := by
      calc |1 - p.1 / T| ≤ |(1:ℝ)| + |p.1 / T| := abs_sub _ _
        _ = 1 + |p.1| / T := by rw [abs_one, abs_div, abs_of_pos hT]
    have h2 : |Real.cos (p.1 * (p.2 - z))| ≤ 1 := Real.abs_cos_le_one _
    have h3 : ‖Function.uncurry (fun t y : ℝ => (1 - t / T) * Real.cos (t * (y - z))) p‖
        = |1 - p.1 / T| * |Real.cos (p.1 * (p.2 - z))| := by
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
    rw [h3]
    nlinarith [abs_nonneg (1 - p.1 / T), abs_nonneg (Real.cos (p.1 * (p.2 - z)))]
  have hswap := intervalIntegral_integral_swap hint
  simp_rw [← integral_const_mul]
  rw [hswap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change (∫ x in (0:ℝ)..T, (1 - x / T) * Real.cos (x * (y - z))) = π * fejerKernel T (y - z)
  rw [fejerKernel_eq_integral_cos hT (y - z), ← mul_assoc, mul_one_div, div_self (ne_of_gt hpi),
    one_mul]

/-- The kernel's oriented segment integral `∫₀ˣ k_T(y − z) dy`, the object the smoothed
difference of distribution functions is built from. -/
def fejerKernelSeg (T z x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, fejerKernel T (y - z)

/-- The kernel's segment integral, carried into the cosine window. Here `0 < T`. -/
theorem pi_mul_fejerKernelSeg {T : ℝ} (hT : 0 < T) (z x : ℝ) :
    π * fejerKernelSeg T z x = ∫ t in (0:ℝ)..T, (1 - t / T) * cosSeg t z x := by
  rcases le_or_gt 0 x with hx | hx
  · have := Real.isFiniteMeasure_restrict_Ioc 0 x
    have h := integral_fejerKernel_swap hT z (volume.restrict (Ioc (0:ℝ) x))
    simp_rw [cosSeg, intervalIntegral.integral_of_le hx]
    rw [fejerKernelSeg, intervalIntegral.integral_of_le hx, ← integral_const_mul]
    exact h.symm
  · have := Real.isFiniteMeasure_restrict_Ioc x 0
    have hx' : x ≤ 0 := hx.le
    have h := integral_fejerKernel_swap hT z (volume.restrict (Ioc x (0:ℝ)))
    simp_rw [cosSeg, intervalIntegral.integral_of_ge hx', mul_neg]
    rw [fejerKernelSeg, intervalIntegral.integral_of_ge hx', mul_neg, ← integral_const_mul,
      intervalIntegral.integral_neg, h]

/-- The segment integral of the kernel, in closed form under the window. Here `0 < T`. -/
theorem fejerKernelSeg_eq {T : ℝ} (hT : 0 < T) (z x : ℝ) :
    fejerKernelSeg T z x = (1 / π) * ∫ t in (0:ℝ)..T, (1 - t / T) * sinSeg t z x := by
  have hpi := Real.pi_pos
  have hcongr : ∫ t in (0:ℝ)..T, (1 - t / T) * cosSeg t z x
      = ∫ t in (0:ℝ)..T, (1 - t / T) * sinSeg t z x := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hT.le] at ht
    rw [cosSeg_eq_sinSeg (ne_of_gt ht.1) z x]
  rw [← hcongr, ← pi_mul_fejerKernelSeg hT z x, ← mul_assoc, one_div,
    inv_mul_cancel₀ (ne_of_gt hpi), one_mul]

/-! ### The exchange against the measure -/

/-- The segment integral against a measure with a first moment, in the cosine window. Here `μ` is a
probability law and `0 < T`. -/
theorem integral_fejerKernelSeg_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x : ℝ => x) μ) {T : ℝ} (hT : 0 < T) (z : ℝ) :
    ∫ x, fejerKernelSeg T z x ∂μ
      = (1 / π) * ∫ t in (0:ℝ)..T, (1 - t / T) * ∫ x, sinSeg t z x ∂μ := by
  have hpi := Real.pi_pos
  have hmom : Integrable (fun x : ℝ => |x - z| + |z|) μ :=
    ((h1.sub (integrable_const z)).abs).add (integrable_const _)
  have hb1 : Integrable (fun t : ℝ => 1 + |t| / T) (volume.restrict (uIoc 0 T)) := by
    rw [Set.uIoc_of_le hT.le]
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have hint : Integrable (Function.uncurry fun t x : ℝ => (1 - t / T) * sinSeg t z x)
      ((volume.restrict (uIoc 0 T)).prod μ) := by
    refine (hb1.mul_prod hmom).mono' ?_ ?_
    · exact ((measurable_const.sub (measurable_fst.div_const T)).mul
        (measurable_sinSeg z)).aestronglyMeasurable
    · filter_upwards with p
      have h1' : |1 - p.1 / T| ≤ 1 + |p.1| / T := by
        calc |1 - p.1 / T| ≤ |(1:ℝ)| + |p.1 / T| := abs_sub _ _
          _ = 1 + |p.1| / T := by rw [abs_one, abs_div, abs_of_pos hT]
      have h2 : |sinSeg p.1 z p.2| ≤ |p.2 - z| + |z| := abs_sinSeg_le _ _ _
      have h3 : ‖Function.uncurry (fun t x : ℝ => (1 - t / T) * sinSeg t z x) p‖
          = |1 - p.1 / T| * |sinSeg p.1 z p.2| := by
        rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
      rw [h3]
      exact mul_le_mul h1' h2 (abs_nonneg _) (by positivity)
  have hswap := intervalIntegral_integral_swap hint
  have hstep : ∫ x, fejerKernelSeg T z x ∂μ
      = (1 / π) * ∫ x, (∫ t in (0:ℝ)..T, (1 - t / T) * sinSeg t z x) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => fejerKernelSeg_eq hT z x)
  rw [hstep, ← hswap]
  congr 1
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  rw [integral_const_mul]

/-! ### The distribution function against the kernel -/

/-- The smoothed distribution function, rewritten as an integral of the kernel's tail against the
measure. Here `μ` is a probability law and `0 < T`. -/
theorem integral_cdf_mul_fejerKernel {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 < T)
    (z : ℝ) :
    ∫ y, μ.real (Iic y) * fejerKernel T (y - z)
      = ∫ x, (∫ y in Ioi x, fejerKernel T (y - z)) ∂μ := by
  have hk : Integrable (fun y : ℝ => fejerKernel T (y - z)) :=
    (integrable_fejerKernel hT).comp_sub_right z
  have hknn : ∀ y : ℝ, 0 ≤ fejerKernel T (y - z) := fun y => fejerKernel_nonneg hT.le _
  set f : ℝ × ℝ → ℝ := fun p => Set.indicator {q : ℝ × ℝ | q.1 ≤ q.2}
    (fun q => fejerKernel T (q.2 - z)) p with hf
  have hmeas : Measurable f := by
    refine Measurable.indicator ?_ (measurableSet_le measurable_fst measurable_snd)
    exact (continuous_fejerKernel T).measurable.comp (measurable_snd.sub_const z)
  have hslice : ∀ x : ℝ,
      (fun y => f (x, y)) = Set.indicator (Ici x) (fun y => fejerKernel T (y - z)) := by
    intro x
    funext y
    simp [hf, Set.indicator_apply, Set.mem_Ici]
  have hinner : ∀ x : ℝ, ∫ y, f (x, y) = ∫ y in Ioi x, fejerKernel T (y - z) := by
    intro x
    rw [hslice x, MeasureTheory.integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hfnn : ∀ p : ℝ × ℝ, 0 ≤ f p := fun p => Set.indicator_nonneg (fun q _ => hknn q.2) p
  have hint : Integrable f (μ.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards with x
      rw [hslice x]
      exact hk.indicator measurableSet_Ici
    · have hb : ∀ x : ℝ, ∫ y, ‖f (x, y)‖ = ∫ y in Ioi x, fejerKernel T (y - z) := by
        intro x
        rw [← hinner x]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        change ‖f (x, y)‖ = f (x, y)
        rw [Real.norm_eq_abs, abs_of_nonneg (hfnn (x, y))]
      refine Integrable.mono' (integrable_const (∫ u, fejerKernel T u)) ?_ ?_
      · exact (hmeas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs, hb x, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
          (fun y _ => hknn y))]
        calc ∫ y in Ioi x, fejerKernel T (y - z)
            ≤ ∫ y, fejerKernel T (y - z) := setIntegral_le_integral hk (ae_of_all _ hknn)
          _ = ∫ u, fejerKernel T u := integral_sub_right_eq_self _ z
  have hswap := MeasureTheory.integral_integral_swap (μ := μ) (ν := (volume : Measure ℝ))
    (f := fun x y => f (x, y)) hint
  have hL : ∫ x, (∫ y in Ioi x, fejerKernel T (y - z)) ∂μ = ∫ x, (∫ y, f (x, y)) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => (hinner x).symm)
  have hR : ∫ y, μ.real (Iic y) * fejerKernel T (y - z) = ∫ y, (∫ x, f (x, y) ∂μ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hsl : (fun x => f (x, y)) = Set.indicator (Iic y) (fun _ => fejerKernel T (y - z)) := by
      funext x
      simp [hf, Set.indicator_apply, Set.mem_Iic]
    change μ.real (Iic y) * fejerKernel T (y - z) = ∫ x, f (x, y) ∂μ
    rw [hsl, MeasureTheory.integral_indicator_const _ measurableSet_Iic, smul_eq_mul]
  rw [hL, hR, hswap]

/-- The kernel's tail, up to the segment integral, does not depend on where it starts. Here `0 < T`.
-/
theorem integral_fejerKernel_Ioi_sub {T : ℝ} (hT : 0 < T) (z x : ℝ) :
    ∫ y in Ioi x, fejerKernel T (y - z)
      = (∫ y in Ioi (0:ℝ), fejerKernel T (y - z)) - fejerKernelSeg T z x := by
  have hk : Integrable (fun y : ℝ => fejerKernel T (y - z)) :=
    (integrable_fejerKernel hT).comp_sub_right z
  have hdisj : ∀ a b : ℝ, Disjoint (Ioc a b) (Ioi b) := by
    intro a b
    rw [Set.disjoint_left]
    intro u hu hu'
    exact absurd hu.2 (not_le.mpr hu')
  rcases le_or_gt 0 x with hx | hx
  · have hunion : ∫ y in Ioi (0:ℝ), fejerKernel T (y - z)
        = (∫ y in Ioc (0:ℝ) x, fejerKernel T (y - z)) + ∫ y in Ioi x, fejerKernel T (y - z) := by
      rw [← setIntegral_union (hdisj 0 x) measurableSet_Ioi hk.integrableOn hk.integrableOn,
        Set.Ioc_union_Ioi_eq_Ioi hx]
    rw [fejerKernelSeg, intervalIntegral.integral_of_le hx, hunion]
    ring
  · have hx' : x ≤ 0 := hx.le
    have hunion : ∫ y in Ioi x, fejerKernel T (y - z)
        = (∫ y in Ioc x (0:ℝ), fejerKernel T (y - z)) + ∫ y in Ioi (0:ℝ), fejerKernel T (y - z) :=
      by
      rw [← setIntegral_union (hdisj x 0) measurableSet_Ioi hk.integrableOn hk.integrableOn,
        Set.Ioc_union_Ioi_eq_Ioi hx']
    rw [fejerKernelSeg, intervalIntegral.integral_of_ge hx', hunion]
    ring

/-- The kernel's segment integral is continuous in its endpoint. Here `0 < T`. -/
theorem continuous_fejerKernelSeg {T : ℝ} (hT : 0 < T) (z : ℝ) :
    Continuous (fejerKernelSeg T z) :=
  intervalIntegral.continuous_primitive
    (fun _ _ => ((integrable_fejerKernel hT).comp_sub_right z).intervalIntegrable) 0

/-- The kernel's segment integral is bounded by the kernel's total mass. Here `0 < T`. -/
theorem abs_fejerKernelSeg_le {T : ℝ} (hT : 0 < T) (z x : ℝ) :
    |fejerKernelSeg T z x| ≤ ∫ u, fejerKernel T u := by
  have hk : Integrable (fun y : ℝ => fejerKernel T (y - z)) :=
    (integrable_fejerKernel hT).comp_sub_right z
  have hknn : ∀ y : ℝ, 0 ≤ fejerKernel T (y - z) := fun y => fejerKernel_nonneg hT.le _
  have hle : ∀ a b : ℝ, ∫ y in Ioc a b, fejerKernel T (y - z) ≤ ∫ u, fejerKernel T u := by
    intro a b
    calc ∫ y in Ioc a b, fejerKernel T (y - z) ≤ ∫ y, fejerKernel T (y - z) :=
          setIntegral_le_integral hk (ae_of_all _ hknn)
      _ = ∫ u, fejerKernel T u := integral_sub_right_eq_self _ z
  have hnn : ∀ a b : ℝ, 0 ≤ ∫ y in Ioc a b, fejerKernel T (y - z) := fun a b =>
    setIntegral_nonneg measurableSet_Ioc (fun y _ => hknn y)
  rcases le_or_gt 0 x with hx | hx
  · rw [fejerKernelSeg, intervalIntegral.integral_of_le hx, abs_of_nonneg (hnn 0 x)]
    exact hle 0 x
  · rw [fejerKernelSeg, intervalIntegral.integral_of_ge hx.le, abs_neg, abs_of_nonneg (hnn x 0)]
    exact hle x 0

/-- The kernel's segment integral is integrable against a probability measure. Here `0 < T`. -/
theorem integrable_fejerKernelSeg {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 < T)
    (z : ℝ) : Integrable (fun x => fejerKernelSeg T z x) μ := by
  refine Integrable.mono' (integrable_const (∫ u, fejerKernel T u))
    (continuous_fejerKernelSeg hT z).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact abs_fejerKernelSeg_le hT z x

/-- The smoothed distribution function is a Lebesgue-integrable function of the smoothing variable.
Here `μ` is a probability law and `0 < T`. -/
theorem integrable_cdf_mul_fejerKernel {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : ℝ}
    (hT : 0 < T) (z : ℝ) : Integrable (fun y => μ.real (Iic y) * fejerKernel T (y - z)) := by
  have hk : Integrable (fun y : ℝ => fejerKernel T (y - z)) :=
    (integrable_fejerKernel hT).comp_sub_right z
  have hmono : Monotone (fun y : ℝ => μ.real (Iic y)) :=
    fun _ _ hab => measureReal_mono (Iic_subset_Iic.mpr hab)
  refine Integrable.mono' hk ?_ ?_
  · exact (hmono.measurable.mul ((continuous_fejerKernel T).measurable.comp
      (measurable_id.sub_const z))).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg (fejerKernel_nonneg hT.le _)]
    have h1 : μ.real (Iic y) ≤ 1 := measureReal_le_one
    nlinarith [fejerKernel_nonneg hT.le (y - z)]

/-- The kernel's tail against a probability measure. Here `0 < T`. -/
theorem integral_tail_eq {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {T : ℝ} (hT : 0 < T) (z : ℝ) :
    ∫ x, (∫ y in Ioi x, fejerKernel T (y - z)) ∂ρ
      = (∫ y in Ioi (0:ℝ), fejerKernel T (y - z)) - ∫ x, fejerKernelSeg T z x ∂ρ := by
  have hcong : ∫ x, (∫ y in Ioi x, fejerKernel T (y - z)) ∂ρ
      = ∫ x, ((∫ y in Ioi (0:ℝ), fejerKernel T (y - z)) - fejerKernelSeg T z x) ∂ρ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => integral_fejerKernel_Ioi_sub hT z x)
  rw [hcong, integral_sub (integrable_const _) (integrable_fejerKernelSeg hT z), integral_const,
    probReal_univ, one_smul]

/-- The smoothed difference of two distribution functions, as a difference of segment integrals. The
kernel's own tail mass cancels: it is the same constant for both measures. Here both measures are
probability laws and `0 < T`. -/
theorem integral_cdf_sub_mul_fejerKernel {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : ℝ} (hT : 0 < T) (z : ℝ) :
    ∫ y, (μ.real (Iic y) - ν.real (Iic y)) * fejerKernel T (y - z)
      = (∫ x, fejerKernelSeg T z x ∂ν) - ∫ x, fejerKernelSeg T z x ∂μ := by
  have hsub : ∀ y : ℝ, (μ.real (Iic y) - ν.real (Iic y)) * fejerKernel T (y - z)
      = μ.real (Iic y) * fejerKernel T (y - z)
        - ν.real (Iic y) * fejerKernel T (y - z) := fun y => by ring
  simp_rw [hsub]
  rw [integral_sub (integrable_cdf_mul_fejerKernel hT z) (integrable_cdf_mul_fejerKernel hT z),
    integral_cdf_mul_fejerKernel hT z, integral_cdf_mul_fejerKernel hT z, integral_tail_eq hT z,
    integral_tail_eq hT z]
  ring

/-! ### The segment integral against the measure is a shifted characteristic function -/

/-- The imaginary part commutes with the Bochner integral. Here `f` is integrable. -/
theorem im_integral {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ := by
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hf]
  rfl

/-- The shifted sine is integrable against a probability measure. -/
theorem integrable_sin_shift (μ : Measure ℝ) [IsProbabilityMeasure μ] (t z : ℝ) :
    Integrable (fun x : ℝ => Real.sin (t * (x - z))) μ := by
  refine Integrable.mono' (integrable_const 1) (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

/-- The measure-side integral of the shifted sine is the imaginary part of a rotated
characteristic function. -/
theorem integral_sin_shift (μ : Measure ℝ) [IsProbabilityMeasure μ] (t z : ℝ) :
    ∫ x, Real.sin (t * (x - z)) ∂μ
      = (Complex.exp (((-(t * z) : ℝ) : ℂ) * Complex.I) * charFun μ t).im := by
  rw [charFun_apply_real, ← MeasureTheory.integral_const_mul,
    im_integral (by
      refine Integrable.mono' (integrable_const 1) (by fun_prop) ?_
      filter_upwards with x
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, ← Complex.ofReal_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul])]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change Real.sin (t * (x - z)) = (Complex.exp (((-(t * z) : ℝ) : ℂ) * Complex.I)
    * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).im
  have hx : Complex.exp (((-(t * z) : ℝ) : ℂ) * Complex.I)
      * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
      = Complex.exp (((t * (x - z) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [hx, Complex.exp_ofReal_mul_I_im]

/-- The segment integral against a probability measure, in terms of the characteristic
function. -/
theorem integral_sinSeg (μ : Measure ℝ) [IsProbabilityMeasure μ] (t z : ℝ) :
    ∫ x, sinSeg t z x ∂μ
      = ((Complex.exp (((-(t * z) : ℝ) : ℂ) * Complex.I) * charFun μ t).im
          + Real.sin (t * z)) / t := by
  simp_rw [sinSeg]
  rw [MeasureTheory.integral_div, integral_add (integrable_sin_shift μ t z) (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_sin_shift]

/-- The `sin (t·z)` constant cancels: both measures are probability measures. -/
theorem integral_sinSeg_sub (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t z : ℝ) :
    (∫ x, sinSeg t z x ∂μ) - (∫ x, sinSeg t z x ∂ν)
      = (Complex.exp (((-(t * z) : ℝ) : ℂ) * Complex.I)
          * (charFun μ t - charFun ν t)).im / t := by
  rw [integral_sinSeg, integral_sinSeg, mul_sub, Complex.sub_im, div_sub_div_same]
  ring_nf

/-- The difference of segment integrals is bounded by the characteristic-function gap. Here `0 < t`,
and both measures are probability laws. -/
theorem abs_integral_sinSeg_sub_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) (z : ℝ) :
    |(∫ x, sinSeg t z x ∂μ) - (∫ x, sinSeg t z x ∂ν)| ≤ ‖charFun μ t - charFun ν t‖ / t := by
  rw [integral_sinSeg_sub, abs_div, abs_of_pos ht]
  gcongr
  calc |(Complex.exp (((-(t * z) : ℝ) : ℂ) * Complex.I) * (charFun μ t - charFun ν t)).im|
      ≤ ‖Complex.exp (((-(t * z) : ℝ) : ℂ) * Complex.I) * (charFun μ t - charFun ν t)‖ :=
        Complex.abs_im_le_norm _
    _ = ‖charFun μ t - charFun ν t‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### The right-hand side is a genuine integral -/

/-- The characteristic function's first-order flatness at the origin. Here `μ` is a probability law
with a first moment. -/
theorem norm_charFun_sub_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x : ℝ => x) μ) (t : ℝ) :
    ‖charFun μ t - 1‖ ≤ |t| * ∫ x, |x| ∂μ := by
  have habs : Integrable (fun x : ℝ => |x|) μ := h1.abs
  have he := integrable_expI (μ := μ) t
  have hd : charFun μ t - 1 = ∫ x, (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) - 1) ∂μ := by
    rw [integral_sub he (integrable_const 1), integral_const, probReal_univ, one_smul,
      charFun_apply_real]
  rw [hd]
  calc ‖∫ x, (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) - 1) ∂μ‖
      ≤ ∫ x, ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) - 1‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, |t| * |x| ∂μ := by
        refine integral_mono (he.sub (integrable_const 1)).norm (habs.const_mul _) fun x => ?_
        rw [← Complex.ofReal_mul, ← abs_mul]
        exact norm_expI_sub_one_le_abs (t * x)
    _ = |t| * ∫ x, |x| ∂μ := integral_const_mul _ _

/-- The characteristic-function gap is `O(|t|)` at the origin. Here `μ` and `ν` are probability laws
with first moments. -/
theorem norm_charFun_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h1μ : Integrable (fun x : ℝ => x) μ) (h1ν : Integrable (fun x : ℝ => x) ν) (t : ℝ) :
    ‖charFun μ t - charFun ν t‖ ≤ |t| * ((∫ x, |x| ∂μ) + ∫ x, |x| ∂ν) := by
  have h : charFun μ t - charFun ν t = (charFun μ t - 1) - (charFun ν t - 1) := by ring
  rw [h]
  calc ‖(charFun μ t - 1) - (charFun ν t - 1)‖
      ≤ ‖charFun μ t - 1‖ + ‖charFun ν t - 1‖ := norm_sub_le _ _
    _ ≤ |t| * (∫ x, |x| ∂μ) + |t| * ∫ x, |x| ∂ν :=
        add_le_add (norm_charFun_sub_one_le h1μ t) (norm_charFun_sub_one_le h1ν t)
    _ = |t| * ((∫ x, |x| ∂μ) + ∫ x, |x| ∂ν) := by ring

/-- **The right-hand side of Esseen's inequality is a genuine integral.** An interval integral of a
non-integrable function is `0`, so a bound against it would otherwise be vacuous. Here `μ` and `ν`
are probability laws with first moments and `0 < T`. -/
theorem intervalIntegrable_norm_charFun_sub_div {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h1μ : Integrable (fun x : ℝ => x) μ)
    (h1ν : Integrable (fun x : ℝ => x) ν) {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable (fun t => ‖charFun μ t - charFun ν t‖ / t) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  refine Measure.integrableOn_of_bounded (M := (∫ x, |x| ∂μ) + ∫ x, |x| ∂ν) ?_ ?_ ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · exact (((measurable_charFun.sub measurable_charFun).norm).div
      measurable_id).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    have ht0 : 0 < t := ht.1
    have hb := norm_charFun_sub_le h1μ h1ν t
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0,
      abs_of_nonneg (norm_nonneg (charFun μ t - charFun ν t)), div_le_iff₀ ht0]
    calc ‖charFun μ t - charFun ν t‖ ≤ |t| * ((∫ x, |x| ∂μ) + ∫ x, |x| ∂ν) := hb
      _ = ((∫ x, |x| ∂μ) + ∫ x, |x| ∂ν) * t := by rw [abs_of_pos ht0]; ring

/-! ### The window integral of the segment integrals -/

/-- The first-moment dominating function. Here the measure is a probability law with a first moment.
-/
theorem integrable_abs_shift (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h1 : Integrable (fun x : ℝ => x) ρ) (z : ℝ) :
    Integrable (fun x : ℝ => |x - z| + |z|) ρ :=
  ((h1.sub (integrable_const z)).abs).add (integrable_const _)

/-- The segment integral is integrable against a measure with a first moment. Here the measure is a
probability law. -/
theorem integrable_sinSeg (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h1 : Integrable (fun x : ℝ => x) ρ) (t z : ℝ) : Integrable (fun x => sinSeg t z x) ρ := by
  refine Integrable.mono' (g := fun x : ℝ => |x - z| + |z|) (integrable_abs_shift ρ h1 z) ?_ ?_
  · exact ((measurable_sinSeg z).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    exact abs_sinSeg_le t z x

/-- For a law `ρ` with a first moment, the average of the segment integral is at most `∫ (|x − z| +
|z|) dρ` in absolute value, uniformly in `t`. -/
theorem abs_integral_sinSeg_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h1 : Integrable (fun x : ℝ => x) ρ) (t z : ℝ) :
    |∫ x, sinSeg t z x ∂ρ| ≤ ∫ x, (|x - z| + |z|) ∂ρ := by
  calc |∫ x, sinSeg t z x ∂ρ| ≤ ∫ x, |sinSeg t z x| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (|x - z| + |z|) ∂ρ :=
        integral_mono (integrable_sinSeg ρ h1 t z).abs (integrable_abs_shift ρ h1 z)
          (fun x => abs_sinSeg_le t z x)

/-- The windowed segment integral is interval integrable on `[0, T]`. Here the measure is a
probability law with a first moment and `0 < T`. -/
theorem intervalIntegrable_window_sinSeg (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h1 : Integrable (fun x : ℝ => x) ρ) {T : ℝ} (hT : 0 < T) (z : ℝ) :
    IntervalIntegrable (fun t => (1 - t / T) * ∫ x, sinSeg t z x ∂ρ) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  refine Measure.integrableOn_of_bounded (M := ∫ x, (|x - z| + |z|) ∂ρ) ?_ ?_ ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((measurable_sinSeg z).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    have h1' : |1 - t / T| ≤ 1 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have : t / T ≤ 1 := (div_le_one hT).mpr ht.2
        linarith
      · have : 0 ≤ t / T := le_of_lt (div_pos ht.1 hT)
        linarith
    rw [Real.norm_eq_abs, abs_mul]
    calc |1 - t / T| * |∫ x, sinSeg t z x ∂ρ| ≤ 1 * ∫ x, (|x - z| + |z|) ∂ρ :=
          mul_le_mul h1' (abs_integral_sinSeg_le ρ h1 t z) (abs_nonneg _) zero_le_one
      _ = ∫ x, (|x - z| + |z|) ∂ρ := one_mul _

/-! ### The Fourier half of Esseen's inequality -/

/-- **The Fourier half.** The Fejér-smoothed difference of two distribution functions is controlled
by the windowed integral of the difference of their characteristic functions, with the classical
constant `1/π`. Here `μ` and `ν` are probability laws with first moments and `0 < T`. -/
theorem abs_integral_sub_mul_fejerKernel_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h1μ : Integrable (fun x : ℝ => x) μ)
    (h1ν : Integrable (fun x : ℝ => x) ν) {T : ℝ} (hT : 0 < T) (z : ℝ) :
    |∫ y, (μ.real (Iic y) - ν.real (Iic y)) * fejerKernel T (z - y)|
      ≤ (1 / π) * ∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t := by
  have hpi := Real.pi_pos
  have hflip : ∫ y, (μ.real (Iic y) - ν.real (Iic y)) * fejerKernel T (z - y)
      = ∫ y, (μ.real (Iic y) - ν.real (Iic y)) * fejerKernel T (y - z) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by
      change (μ.real (Iic y) - ν.real (Iic y)) * fejerKernel T (z - y)
        = (μ.real (Iic y) - ν.real (Iic y)) * fejerKernel T (y - z)
      rw [show z - y = -(y - z) by ring, fejerKernel_neg])
  rw [hflip, integral_cdf_sub_mul_fejerKernel hT z, integral_fejerKernelSeg_eq h1ν hT z,
    integral_fejerKernelSeg_eq h1μ hT z, ← mul_sub,
    ← intervalIntegral.integral_sub (intervalIntegrable_window_sinSeg ν h1ν hT z)
      (intervalIntegrable_window_sinSeg μ h1μ hT z), abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / π)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hT.le ?_
    (intervalIntegrable_norm_charFun_sub_div h1μ h1ν hT)
  filter_upwards with t ht
  have ht0 : 0 < t := ht.1
  have hw : |1 - t / T| ≤ 1 := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : t / T ≤ 1 := (div_le_one hT).mpr ht.2
      linarith
    · have : 0 ≤ t / T := le_of_lt (div_pos ht0 hT)
      linarith
  have hgap : |(∫ x, sinSeg t z x ∂ν) - (∫ x, sinSeg t z x ∂μ)|
      ≤ ‖charFun μ t - charFun ν t‖ / t := by
    rw [abs_sub_comm]
    exact abs_integral_sinSeg_sub_le μ ν ht0 z
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  calc |1 - t / T| * |(∫ x, sinSeg t z x ∂ν) - (∫ x, sinSeg t z x ∂μ)|
      ≤ 1 * (‖charFun μ t - charFun ν t‖ / t) :=
        mul_le_mul hw hgap (abs_nonneg _) zero_le_one
    _ = ‖charFun μ t - charFun ν t‖ / t := one_mul _

/-! ### The composed inequality -/

/-- The window integral is nonnegative. Here `0 < T`. -/
theorem integral_norm_charFun_sub_div_nonneg (μ ν : Measure ℝ) {T : ℝ} (hT : 0 < T) :
    0 ≤ ∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t :=
  intervalIntegral.integral_nonneg hT.le fun _ hu => div_nonneg (norm_nonneg _) hu.1

/-- **Esseen's inequality.** For probability measures `μ` and `ν` on `ℝ` with first moments, `ν`
having an `m₀`-Lipschitz distribution function, the distribution functions differ at every point by
at most `(8/9)·∫₀ᵀ ‖charFun μ t − charFun ν t‖/t dt + (256/9)·m₀/T`. The constants are the ones the
proof actually delivers; the classical values are `2/π` and `24/π`. Here `0 < m₀` and `0 < T`. -/
theorem abs_cdf_sub_le_esseen_256_div_9 {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h1μ : Integrable (fun x : ℝ => x) μ) (h1ν : Integrable (fun x : ℝ => x) ν)
    {m₀ T : ℝ} (hm₀ : 0 < m₀) (hT : 0 < T)
    (hlip : ∀ z₁ z₂ : ℝ, |ν.real (Iic z₁) - ν.real (Iic z₂)| ≤ m₀ * |z₁ - z₂|) (z : ℝ) :
    |μ.real (Iic z) - ν.real (Iic z)|
      ≤ 8 / 9 * (∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t) + 256 / 9 * (m₀ / T) := by
  have hpi := Real.pi_pos
  have hI := integral_norm_charFun_sub_div_nonneg μ ν hT
  have hB : (0:ℝ) ≤ (1 / π) * ∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t := by positivity
  have h := abs_sub_le_of_smoothed_256_div_9 (F := fun y => μ.real (Iic y))
    (G := fun y => ν.real (Iic y))
    (fun _ _ hab => measureReal_mono (Iic_subset_Iic.mpr hab)) (fun _ => measureReal_nonneg)
    (fun _ => measureReal_le_one) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
    hlip hm₀ hT hB (fun w => abs_integral_sub_mul_fejerKernel_le h1μ h1ν hT w) z
  have harith : 8 * π / 9 * ((1 / π) * ∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t)
      = 8 / 9 * ∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t := by
    field_simp
  rwa [harith] at h

end Esseen

/-! ### The Kolmogorov distance -/

/-- The **Kolmogorov distance** between two probability measures on `ℝ`: the supremum over `z` of
the gap between their distribution functions. -/
def kolmogorovDist (μ ν : Measure ℝ) : ℝ :=
  ⨆ z : ℝ, |μ.real (Iic z) - ν.real (Iic z)|

/-- The distribution-function gap is a bounded family, so its supremum is a genuine one. Here `μ`
and `ν` are probability measures. -/
theorem bddAbove_cdf_gap (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (Set.range fun z : ℝ => |μ.real (Iic z) - ν.real (Iic z)|) := by
  refine ⟨1, ?_⟩
  rintro r ⟨z, rfl⟩
  rw [abs_le]
  constructor
  · linarith [measureReal_nonneg (μ := μ) (s := Iic z),
      measureReal_le_one (μ := ν) (s := Iic z)]
  · linarith [measureReal_nonneg (μ := ν) (s := Iic z),
      measureReal_le_one (μ := μ) (s := Iic z)]

/-- Every pointwise gap is at most the Kolmogorov distance. Here `μ` and `ν` are probability
measures. -/
theorem le_kolmogorovDist {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (z : ℝ) : |μ.real (Iic z) - ν.real (Iic z)| ≤ kolmogorovDist μ ν :=
  le_ciSup (bddAbove_cdf_gap μ ν) z

/-- The Kolmogorov distance is nonnegative. Here `μ` and `ν` are probability measures. -/
theorem kolmogorovDist_nonneg {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : 0 ≤ kolmogorovDist μ ν :=
  le_trans (abs_nonneg _) (le_kolmogorovDist 0)

/-- A uniform pointwise bound bounds the Kolmogorov distance. -/
theorem kolmogorovDist_le {μ ν : Measure ℝ} {c : ℝ}
    (h : ∀ z, |μ.real (Iic z) - ν.real (Iic z)| ≤ c) : kolmogorovDist μ ν ≤ c :=
  ciSup_le h

namespace Esseen

/-- **Esseen's inequality, in Kolmogorov distance**: for probability measures `μ`, `ν` with first
moments, `ν` with an `m₀`-Lipschitz distribution function, and `T > 0`, the distance is at most
`(8/9)·∫₀ᵀ ‖φ_μ(t) − φ_ν(t)‖/t dt + (256/9)·m₀/T`. -/
theorem kolmogorovDist_le_esseen_256_div_9 {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h1μ : Integrable (fun x : ℝ => x) μ)
    (h1ν : Integrable (fun x : ℝ => x) ν) {m₀ T : ℝ} (hm₀ : 0 < m₀) (hT : 0 < T)
    (hlip : ∀ z₁ z₂ : ℝ, |ν.real (Iic z₁) - ν.real (Iic z₂)| ≤ m₀ * |z₁ - z₂|) :
    kolmogorovDist μ ν
      ≤ 8 / 9 * (∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t) + 256 / 9 * (m₀ / T) :=
  kolmogorovDist_le fun z => abs_cdf_sub_le_esseen_256_div_9 h1μ h1ν hm₀ hT hlip z

end Esseen

end ProbabilityTheory

end
