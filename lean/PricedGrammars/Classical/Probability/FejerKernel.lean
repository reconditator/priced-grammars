/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Fejér smoothing kernel on the line

Esseen's inequality compares two distribution functions through a *window* on their
characteristic functions. The window is produced by a kernel whose Fourier transform is supported
in `[−T, T]`; the classical choice, and the one used here, is the Fejér kernel at scale `T`,

    `k_T(u) = (T / 2π) · sinc (T·u/2) ²  =  (1 − cos (T·u)) / (π·T·u²)`.

This file defines the kernel and proves the real-variable facts about it that Esseen's inequality
uses: nonnegativity, evenness, continuity, integrability, a lower bound on the total mass and an
upper bound on the tails, for every scale `T > 0`. The Fourier side is in
`PricedGrammars.Classical.Probability.EsseenSmoothing`.

## Main definitions

* `ProbabilityTheory.fejerKernel` — the kernel `k_T` above, written through `Real.sinc` so that
  nothing is singular at `u = 0`.

## Main results

* `ProbabilityTheory.fejerKernel_nonneg`, `ProbabilityTheory.fejerKernel_neg` — it is nonnegative
  and even.
* `ProbabilityTheory.integrable_fejerKernel` — it is Lebesgue integrable, by domination against
  `C · (1 + u²)⁻¹` with `C = T/2π + 2/πT`.
* `ProbabilityTheory.integral_fejerKernel_ge` — its total mass is at least `9/4π`.
* `ProbabilityTheory.integral_fejerKernel_tail_le` — on `|u| ≥ a` it carries mass at most
  `4/(π·T·a)`, for every `a > 0`.

## Modeling decisions

* The kernel is a real function of the scale `T` and the point `u`, defined for every real `T`; the
  facts are stated under `0 < T` (nonnegativity under `0 ≤ T`, evenness and continuity for every
  `T`); positive scales are the only ones the smoothing argument uses.
* The definition goes through `Real.sinc` (with `sinc 0 = 1`), so the kernel is continuous and
  takes the value `T/2π` at `u = 0`; the closed form `(1 − cos (T·u)) / (π·T·u²)` above is the
  same function away from `u = 0` and is recorded as orientation only, not as a lemma.
* Mass is Lebesgue measure on `ℝ`, integrals are Bochner integrals of a real function, and the
  tail is the closed set `{u | a ≤ |u|}`.

## Scope

* The exact total mass `∫ k_T = 1` is not proved in this file, which proves only the lower bound
  `9/4π`; the exact value is `ProbabilityTheory.integral_fejerKernel_eq_one` in
  `PricedGrammars.Classical.Probability.Sharpening`.
* The Fourier transform of `k_T` (the triangular window on `[−T, T]`) is not computed in this file;
  it is the classical fact behind the kernel's role, used on the Fourier side in
  `PricedGrammars.Classical.Probability.EsseenSmoothing`.
* The tail bound is one-sided (an upper bound) and its constant `4/π` is not optimised.

## Implementation notes

* The exact total mass of `k_T` is `1`, an evaluation that needs the Dirichlet integral. Only a
  *lower* bound on the mass is needed, and `sinc² ≥ 1 − s²/3` on `|s| ≤ 3/2` (from
  `Real.sin_ge_sub_cube`) gives one by integrating a quadratic. The constant `9/4π ≈ 0.716` produced
  this way is not sharp; it is one of the two sources of the non-classical constants in
  `PricedGrammars.Classical.Probability.EsseenSmoothing`.

## References

* C.-G. Esseen, *Fourier analysis of distribution functions*, Acta Math. **77** (1945), 1–125.
* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, §26.

## Tags

Fejér kernel, sinc, approximate identity, smoothing
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Real

/-! ### Three facts about `Real.sinc` -/

/-- `sinc s ² · s ² = sin s ² ≤ 1`. -/
theorem sinc_sq_mul_sq_le_one (s : ℝ) : Real.sinc s ^ 2 * s ^ 2 ≤ 1 := by
  rcases eq_or_ne s 0 with hs | hs
  · simp [hs]
  · rw [Real.sinc_of_ne_zero hs, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs)]
    exact Real.sin_sq_le_one s

/-- `sinc` is bounded by `1` in absolute value, hence its square is bounded by `1`. -/
theorem sinc_sq_le_one (s : ℝ) : Real.sinc s ^ 2 ≤ 1 := by
  have h := Real.abs_sinc_le_one s
  nlinarith [abs_nonneg (Real.sinc s), sq_abs (Real.sinc s)]

/-- A quadratic lower bound for `sinc ²` on `|s| ≤ 3/2`, from the cubic bound `Real.sin_ge_sub_cube`
for `sin`. -/
theorem one_sub_sq_div_three_le_sinc_sq {s : ℝ} (hs : |s| ≤ 3 / 2) :
    1 - s ^ 2 / 3 ≤ Real.sinc s ^ 2 := by
  have key : ∀ r : ℝ, 0 ≤ r → r ≤ 3 / 2 → 1 - r ^ 2 / 3 ≤ Real.sinc r ^ 2 := by
    intro r hr0 hr
    rcases eq_or_lt_of_le hr0 with hr0' | hr0'
    · simp [← hr0']
    · have hsin : r - r ^ 3 / 6 ≤ Real.sin r := Real.sin_ge_sub_cube hr0
      have hlow : 1 - r ^ 2 / 6 ≤ Real.sinc r := by
        rw [Real.sinc_of_ne_zero (ne_of_gt hr0'), le_div_iff₀ hr0']
        nlinarith
      have hpos : (0 : ℝ) ≤ 1 - r ^ 2 / 6 := by nlinarith
      nlinarith
  rcases le_or_gt 0 s with hs0 | hs0
  · exact key s hs0 (by rwa [abs_of_nonneg hs0] at hs)
  · have h := key (-s) (by linarith) (by rw [abs_of_neg hs0] at hs; linarith)
    rw [Real.sinc_neg] at h
    simpa using h

end Real

namespace ProbabilityTheory

/-! ### The kernel -/

/-- The **Fejér kernel at scale `T`** on the line: `k_T(u) = (T/2π) · sinc (T·u/2) ²`. Its Fourier
transform is classically the triangular window supported in `[−T, T]` (not proved in this file),
which is what makes it the smoothing kernel of Esseen's inequality. -/
def fejerKernel (T u : ℝ) : ℝ := T / (2 * π) * Real.sinc (T * u / 2) ^ 2

/-- The kernel is nonnegative. Here `0 ≤ T`. -/
theorem fejerKernel_nonneg {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : 0 ≤ fejerKernel T u :=
  mul_nonneg (div_nonneg hT (by positivity)) (sq_nonneg _)

/-- The kernel is even. -/
theorem fejerKernel_neg (T u : ℝ) : fejerKernel T (-u) = fejerKernel T u := by
  have h : T * -u / 2 = -(T * u / 2) := by ring
  rw [fejerKernel, fejerKernel, h, Real.sinc_neg]

/-- The kernel is continuous. -/
@[fun_prop]
theorem continuous_fejerKernel (T : ℝ) : Continuous (fejerKernel T) := by
  unfold fejerKernel
  fun_prop

/-- The kernel is bounded by its value at the origin, `T/2π`. Here `0 < T`. -/
theorem fejerKernel_le {T : ℝ} (hT : 0 < T) (u : ℝ) : fejerKernel T u ≤ T / (2 * π) := by
  have hc : (0 : ℝ) < T / (2 * π) := by positivity
  calc fejerKernel T u = T / (2 * π) * Real.sinc (T * u / 2) ^ 2 := rfl
    _ ≤ T / (2 * π) * 1 := mul_le_mul_of_nonneg_left (Real.sinc_sq_le_one _) hc.le
    _ = T / (2 * π) := by ring

/-- The kernel's second-moment density is bounded: `k_T(u)·u² ≤ 2/πT`. Here `0 < T`. -/
theorem fejerKernel_mul_sq_le {T : ℝ} (hT : 0 < T) (u : ℝ) :
    fejerKernel T u * u ^ 2 ≤ 2 / (π * T) := by
  have hs := Real.sinc_sq_mul_sq_le_one (T * u / 2)
  have hT2 : (0 : ℝ) < T ^ 2 := by positivity
  have hkey : Real.sinc (T * u / 2) ^ 2 * u ^ 2 ≤ 4 / T ^ 2 := by
    rw [le_div_iff₀ hT2]
    nlinarith [sq_nonneg (Real.sinc (T * u / 2)), sq_nonneg u]
  have hc : (0 : ℝ) < T / (2 * π) := by positivity
  calc fejerKernel T u * u ^ 2 = T / (2 * π) * (Real.sinc (T * u / 2) ^ 2 * u ^ 2) := by
        rw [fejerKernel]; ring
    _ ≤ T / (2 * π) * (4 / T ^ 2) := mul_le_mul_of_nonneg_left hkey hc.le
    _ = 2 / (π * T) := by field_simp; ring

/-- The domination that makes the kernel integrable. Here `0 < T`. -/
theorem fejerKernel_le_inv_one_add_sq {T : ℝ} (hT : 0 < T) (u : ℝ) :
    fejerKernel T u ≤ (T / (2 * π) + 2 / (π * T)) * (1 + u ^ 2)⁻¹ := by
  have h1 := fejerKernel_le hT u
  have h2 := fejerKernel_mul_sq_le hT u
  have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
  have hsum : fejerKernel T u * (1 + u ^ 2) ≤ T / (2 * π) + 2 / (π * T) := by nlinarith
  calc fejerKernel T u = fejerKernel T u * (1 + u ^ 2) * (1 + u ^ 2)⁻¹ := by field_simp
    _ ≤ (T / (2 * π) + 2 / (π * T)) * (1 + u ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hsum (by positivity)

/-- The kernel is Lebesgue integrable. Here `0 < T`. -/
theorem integrable_fejerKernel {T : ℝ} (hT : 0 < T) : Integrable (fejerKernel T) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (T / (2 * π) + 2 / (π * T)))
    (continuous_fejerKernel T).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (fejerKernel_nonneg hT.le u)]
  exact fejerKernel_le_inv_one_add_sq hT u

/-! ### Total mass, from below -/

/-- The kernel carries at least `9/4π` of mass. Its exact mass is `1`; only a lower bound is needed,
and this one avoids the Dirichlet integral. Here `0 < T`. -/
theorem integral_fejerKernel_ge {T : ℝ} (hT : 0 < T) : 9 / (4 * π) ≤ ∫ u, fejerKernel T u := by
  have hTne : T ≠ 0 := ne_of_gt hT
  have hwin : (-(3 / T) : ℝ) ≤ 3 / T := by
    have : (0 : ℝ) < 3 / T := by positivity
    linarith
  have hlow : ∀ u ∈ Icc (-(3 / T)) (3 / T),
      T / (2 * π) * (1 - (T * u / 2) ^ 2 / 3) ≤ fejerKernel T u := by
    intro u hu
    have habs : |T * u / 2| ≤ 3 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hT, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      have h1 : |u| ≤ 3 / T := abs_le.mpr ⟨hu.1, hu.2⟩
      have : T * |u| ≤ 3 := by
        calc T * |u| ≤ T * (3 / T) := mul_le_mul_of_nonneg_left h1 hT.le
          _ = 3 := by field_simp
      linarith
    have hsinc := Real.one_sub_sq_div_three_le_sinc_sq habs
    have hc : (0 : ℝ) < T / (2 * π) := by positivity
    calc T / (2 * π) * (1 - (T * u / 2) ^ 2 / 3)
        ≤ T / (2 * π) * Real.sinc (T * u / 2) ^ 2 := mul_le_mul_of_nonneg_left hsinc hc.le
      _ = fejerKernel T u := rfl
  have hpoly : ∫ u in (-(3 / T))..(3 / T), T / (2 * π) * (1 - (T * u / 2) ^ 2 / 3)
      = 9 / (4 * π) := by
    have hrw : ∀ u : ℝ, T / (2 * π) * (1 - (T * u / 2) ^ 2 / 3)
        = T / (2 * π) - T ^ 3 / (24 * π) * u ^ 2 := by
      intro u
      field_simp
      ring
    simp_rw [hrw]
    have hint1 : IntervalIntegrable (fun _ : ℝ => T / (2 * π)) MeasureTheory.volume
        (-(3 / T)) (3 / T) := intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun u : ℝ => T ^ 3 / (24 * π) * u ^ 2) MeasureTheory.volume
        (-(3 / T)) (3 / T) := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
    have hpi : π ≠ 0 := ne_of_gt Real.pi_pos
    simp only [smul_eq_mul]
    push_cast
    field_simp
    ring
  have hmono : ∫ u in (-(3 / T))..(3 / T), T / (2 * π) * (1 - (T * u / 2) ^ 2 / 3)
      ≤ ∫ u in (-(3 / T))..(3 / T), fejerKernel T u := by
    refine intervalIntegral.integral_mono_on hwin ?_ ?_ hlow
    · exact (continuous_const.mul (by fun_prop)).intervalIntegrable _ _
    · exact (continuous_fejerKernel T).intervalIntegrable _ _
  have hset : ∫ u in (-(3 / T))..(3 / T), fejerKernel T u
      = ∫ u in Ioc (-(3 / T)) (3 / T), fejerKernel T u := intervalIntegral.integral_of_le hwin
  have hle : ∫ u in Ioc (-(3 / T)) (3 / T), fejerKernel T u ≤ ∫ u, fejerKernel T u :=
    setIntegral_le_integral (integrable_fejerKernel hT) (ae_of_all _ (fejerKernel_nonneg hT.le))
  rw [hpoly] at hmono
  rw [hset] at hmono
  linarith

/-! ### The tail, from above -/

/-- The kernel's mass on `(a, ∞)`. Here `0 < T` and `0 < a`. -/
theorem integral_fejerKernel_Ioi_le {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi a, fejerKernel T u ≤ 2 / (π * T * a) := by
  have hrpow : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hdom : ∀ u ∈ Ioi a, fejerKernel T u ≤ 2 / (π * T) * u ^ (-2 : ℝ) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := lt_trans ha hu
    have hsq : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
      rw [Real.rpow_neg hu0.le, ← Real.rpow_natCast u 2]
      norm_num
    rw [hsq]
    have hu2 : (0 : ℝ) < u ^ 2 := by positivity
    have h := (le_div_iff₀ hu2).mpr (fejerKernel_mul_sq_le hT u)
    rwa [div_eq_mul_inv] at h
  have hstep : ∫ u in Ioi a, fejerKernel T u ≤ ∫ u in Ioi a, 2 / (π * T) * u ^ (-2 : ℝ) :=
    setIntegral_mono_on ((integrable_fejerKernel hT).integrableOn) (hrpow.const_mul _)
      measurableSet_Ioi hdom
  have hval : ∫ u in Ioi a, 2 / (π * T) * u ^ (-2 : ℝ) = 2 / (π * T * a) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha]
    have he : (-2 + 1 : ℝ) = -1 := by norm_num
    rw [he, Real.rpow_neg_one]
    field_simp
  linarith [hstep, hval.le, hval.ge]

/-- The kernel's mass on `(−∞, −a]`. Here `0 < T` and `0 < a`. -/
theorem integral_fejerKernel_Iic_le {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    ∫ u in Iic (-a), fejerKernel T u ≤ 2 / (π * T * a) := by
  have h : ∫ u in Ioi a, fejerKernel T (-u) = ∫ u in Iic (-a), fejerKernel T u :=
    integral_comp_neg_Ioi a (fejerKernel T)
  have h2 : ∫ u in Ioi a, fejerKernel T (-u) = ∫ u in Ioi a, fejerKernel T u :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => fejerKernel_neg T u
  rw [← h, h2]
  exact integral_fejerKernel_Ioi_le hT ha

/-- The kernel's mass outside the window `|u| < a`. Here `0 < T` and `0 < a`. -/
theorem integral_fejerKernel_tail_le {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    ∫ u in {u : ℝ | a ≤ |u|}, fejerKernel T u ≤ 4 / (π * T * a) := by
  have hset : {u : ℝ | a ≤ |u|} = Iic (-a) ∪ Ici a := by
    ext u
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Iic (-a)) (Ici a) := by
    rw [Set.disjoint_left]
    intro u hu hu'
    simp only [mem_Iic] at hu
    simp only [mem_Ici] at hu'
    linarith
  rw [hset, setIntegral_union hdisj measurableSet_Ici
    ((integrable_fejerKernel hT).integrableOn) ((integrable_fejerKernel hT).integrableOn)]
  have hIci : ∫ u in Ici a, fejerKernel T u = ∫ u in Ioi a, fejerKernel T u :=
    integral_Ici_eq_integral_Ioi
  rw [hIci]
  have h1 := integral_fejerKernel_Iic_le hT ha
  have h2 := integral_fejerKernel_Ioi_le hT ha
  have hsplit : (4 : ℝ) / (π * T * a) = 2 / (π * T * a) + 2 / (π * T * a) := by ring
  rw [hsplit]
  linarith

end ProbabilityTheory

end
