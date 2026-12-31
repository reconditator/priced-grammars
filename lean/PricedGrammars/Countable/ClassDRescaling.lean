/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Countable.ClassDSizeTail
import PricedGrammars.Classical.Probability.ExponentialScaling

/-!
# The pairing constant under a rescaled Perron pair

For a row function `Q` on a countable skeleton, a right vector `v` and a left vector `u`, the
constant `B = ⟨u, sq(v)⟩ = Σ_T u_T sq(v)(T)` (`CountableSkeleton.pairMean` is `sq`) is read again
when `v` is replaced by `c·v` and `u` by `c⁻¹·u` for a factor `0 < c < ∞`: the pairing `⟨u, v⟩` is
unchanged, `B` becomes `c·B`, and the constants of the class-D limits at `ρ_pf = 1` do not change —
Kolmogorov's `v_R/B`, Yaglom's Laplace constant `B⟨u, f⟩` and exponential limit `W⟨u, f_i⟩` with
`W` exponential of mean `B`, and the size-tail constant `v_R √(Σ_T u_T/(πB))`.

## Main results

* `CountableSkeleton.tsum_mul_pairMean_rescale` — at any row function, any vectors and any
  factor `0 < c < ∞`: `B` scales by `c`, the pairing is unchanged, and the four limit constants
  above are unchanged.

## Modeling decisions

* The vectors are any `V → [0, ∞]`; at a class-D law they are the chosen bounded Perron vector
  `v^pf` and left Perron vector `u^pf`, where the sum defining `B` is
  `CountableSkeleton.IsClassD.halfVariance`. The limit constants are written as the class-D limit
  theorems write them, through `ENNReal.toReal`; the exponential limit is compared through the
  integral of an arbitrary function against `expMeasure B⁻¹`, `B` read in `ℝ`.

## Scope

* A statement about the constants only: it does not restate the limit theorems.

## Tags

class D, Perron vector, normalisation, Kolmogorov, Yaglom, size tail
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The pairing constant under a rescaled pair**: replacing `v` by `c·v` and `u` by `c⁻¹·u`,
`0 < c < ∞`, reads `B = Σ_T u_T sq(v)(T)` as `c·B`; it keeps the constants `v_R/B`, `B⟨u, f⟩`
and `v_R √(Σ_T u_T/(πB))`, the pairing `⟨u, v⟩`, and the law of `W⟨u, f_i⟩` (`W` exponential of
mean `B`, any index type of test functions). -/
theorem tsum_mul_pairMean_rescale (Q : ∀ R, G.Production R → ℝ≥0∞) (u v : V → ℝ≥0∞)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    ∑' T, (c⁻¹ • u) T * G.pairMean Q (c • v) T = c * ∑' T, u T * G.pairMean Q v T ∧
    (∀ R, ((c • v) R).toReal / (∑' T, (c⁻¹ • u) T * G.pairMean Q (c • v) T).toReal =
      (v R).toReal / (∑' T, u T * G.pairMean Q v T).toReal) ∧
    (∀ f : V → ℝ, (∑' T, (c⁻¹ • u) T * G.pairMean Q (c • v) T).toReal *
        ∑' S, ((c⁻¹ • u) S).toReal * f S =
      (∑' T, u T * G.pairMean Q v T).toReal * ∑' S, (u S).toReal * f S) ∧
    (∀ R, ((c • v) R).toReal * √((∑' T, (c⁻¹ • u) T).toReal /
        (Real.pi * (∑' T, (c⁻¹ • u) T * G.pairMean Q (c • v) T).toReal)) =
      (v R).toReal * √((∑' T, u T).toReal / (Real.pi * (∑' T, u T * G.pairMean Q v T).toReal))) ∧
    ∑' T, (c⁻¹ • u) T * (c • v) T = ∑' T, u T * v T ∧
    ∀ (ι : Type*) (f : ι → V → ℝ) (Φ : (ι → ℝ) → ℝ),
      ∫ w, Φ (w • fun i => ∑' S, ((c⁻¹ • u) S).toReal * f i S)
          ∂expMeasure (∑' T, (c⁻¹ • u) T * G.pairMean Q (c • v) T).toReal⁻¹ =
        ∫ w, Φ (w • fun i => ∑' S, (u S).toReal * f i S)
          ∂expMeasure (∑' T, u T * G.pairMean Q v T).toReal⁻¹ := by
  set B := ∑' T, u T * G.pairMean Q v T with hBdef
  have hB : ∑' T, (c⁻¹ • u) T * G.pairMean Q (c • v) T = c * B := by
    have h : ∀ T, (c⁻¹ • u) T * G.pairMean Q (c • v) T = c * (u T * G.pairMean Q v T) := by
      intro T
      rw [pairMean_smul, Pi.smul_apply, smul_eq_mul, pow_two]
      calc c⁻¹ * u T * (c * c * G.pairMean Q v T)
          = (c⁻¹ * c) * c * (u T * G.pairMean Q v T) := by ring
        _ = c * (u T * G.pairMean Q v T) := by rw [ENNReal.inv_mul_cancel hc0 hct, one_mul]
    simp_rw [h]
    rw [ENNReal.tsum_mul_left]
  have hc : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  have hu : ∀ S, ((c⁻¹ • u) S).toReal = c.toReal⁻¹ * (u S).toReal := fun S => by
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hv : ∀ R, ((c • v) R).toReal = c.toReal * (v R).toReal := fun R => by
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  have hBr : (c * B).toReal = c.toReal * B.toReal := ENNReal.toReal_mul
  have hsum : ∀ g : V → ℝ, ∑' S, ((c⁻¹ • u) S).toReal * g S =
      c.toReal⁻¹ * ∑' S, (u S).toReal * g S := fun g => by
    simp_rw [hu, mul_assoc]
    exact tsum_mul_left
  refine ⟨hB, fun R => ?_, fun f => ?_, fun R => ?_, ?_, fun ι f Φ => ?_⟩
  · rw [hB, hv, hBr, mul_div_mul_left _ _ hc.ne']
  · rw [hB, hBr, hsum]
    field_simp
  · have hU : (∑' T, (c⁻¹ • u) T).toReal = c.toReal⁻¹ * (∑' T, u T).toReal := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [ENNReal.tsum_mul_left, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [hB, hBr, hU, hv]
    have hsq : c.toReal⁻¹ * (∑' T, u T).toReal / (Real.pi * (c.toReal * B.toReal)) =
        (c.toReal⁻¹) ^ 2 * ((∑' T, u T).toReal / (Real.pi * B.toReal)) := by
      field_simp
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  · refine tsum_congr fun T => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    calc c⁻¹ * u T * (c * v T) = (c⁻¹ * c) * (u T * v T) := by ring
      _ = u T * v T := by rw [ENNReal.inv_mul_cancel hc0 hct, one_mul]
  · rw [hB, hBr]
    have ha : (fun i => ∑' S, ((c⁻¹ • u) S).toReal * f i S) =
        c.toReal⁻¹ • fun i => ∑' S, (u S).toReal * f i S := by
      funext i
      rw [hsum (f i), Pi.smul_apply, smul_eq_mul]
    simp_rw [ha, smul_smul]
    rcases (ENNReal.toReal_nonneg (a := B)).lt_or_eq with hBp | hB0
    · have hk : 0 < c.toReal⁻¹ := inv_pos.mpr hc
      have hr : 0 < (c.toReal * B.toReal)⁻¹ := inv_pos.mpr (mul_pos hc hBp)
      simp_rw [mul_comm _ c.toReal⁻¹]
      rw [integral_comp_const_mul_expMeasure hk hr
        (fun w => Φ (w • fun i => ∑' S, (u S).toReal * f i S))]
      congr 2
      field_simp
    · rw [← hB0, mul_zero, inv_zero, expMeasure_zero, integral_zero_measure,
        integral_zero_measure]

end CountableSkeleton

end PricedGrammars
