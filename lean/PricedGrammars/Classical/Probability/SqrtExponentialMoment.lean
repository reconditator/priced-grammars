/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.Basic
import PricedGrammars.Classical.Probability.McDiarmid

/-!
# Moment generating functions from a stretched-exponential moment

A nonnegative bounded variable with a stretched-exponential moment `𝔼[e^{θ√Y}] ≤ M` has a
sub-Gaussian moment generating function on a window of `t` that shrinks with the bound `T`, with a
constant that does not depend on `T`. The proof rests on three scalar bounds comparing
polynomials of `x` with `e^{θ√x}`.

## Main results

* `Real.le_two_div_sq_mul_exp_sqrt`, `Real.sq_mul_exp_half_sqrt_le`, `Real.sub_min_le_exp_sqrt` —
  scalar bounds: `x ≤ (2/θ²)e^{θ√x}`, `y²e^{(θ/2)√y} ≤ (384/θ⁴)e^{θ√y}`, and the part of `x ≥ 0`
  above a level `T ≥ 0` is at most `(8/θ²)e^{θ√x}e^{-(θ/2)√T}` (all for `θ > 0`; the first two for
  `x ≥ 0` and `y ≥ 0`).
* `ProbabilityTheory.mgf_sub_integral_le_exp_sq_of_sqrt` — a variable `0 ≤ Y ≤ T` (`T ≥ 1`) with
  mean at most `a` and `𝔼[e^{θ√Y}] ≤ M` has, at `|t| ≤ θ/(2√T)`, an integrable centred
  exponential moment and centred moment generating function at most
  `exp(e^{θa/2}(384/θ⁴ + a²)·M·t²)`.

## Modeling decisions

* **Bounded variables.** The variable is assumed almost surely in `[0, T]`, so every exponential
  moment exists; the stretched-exponential moment enters only through the constant `M`.

## Scope

Only nonnegative variables bounded by `T ≥ 1`, and only on the window `|t| ≤ θ/(2√T)`; no
unbounded variable and no tail bound are stated. The constant is explicit and not sharp.

## Tags

moment generating function, sub-Gaussian, stretched exponential moment
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Real

/-- A nonnegative number `x` is at most `(2/θ²)·e^{θ√x}`, for `θ > 0`. -/
theorem le_two_div_sq_mul_exp_sqrt {x θ : ℝ} (hx : (0 : ℝ) ≤ x) (hθ : (0 : ℝ) < θ) : x ≤ (2 : ℝ) / θ
    ^ (2 : ℕ) * Real.exp (θ * √x) := by
  have h := Real.pow_div_factorial_le_exp (θ * √x) (by positivity) 2
  have hs : √x ^ 2 = x := Real.sq_sqrt hx
  simp only [Nat.factorial_two, Nat.cast_ofNat, mul_pow, hs] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- `y²·e^{(θ/2)√y} ≤ (384/θ⁴)·e^{θ√y}` for `y ≥ 0` and `θ > 0`. -/
theorem sq_mul_exp_half_sqrt_le {y θ : ℝ} (hy : (0 : ℝ) ≤ y) (hθ : (0 : ℝ) < θ) : y ^ (2 : ℕ) *
    Real.exp (θ / (2 : ℝ) * √y) ≤ (384 : ℝ) / θ ^ (4 : ℕ) * Real.exp (θ * √y) := by
  have h := Real.pow_div_factorial_le_exp (θ / 2 * √y) (by positivity) 4
  have hs : √y ^ 4 = y ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hy]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf, mul_pow, hs, div_le_iff₀ (by norm_num)] at h
  have he : Real.exp (θ * √y) = Real.exp (θ / 2 * √y) * Real.exp (θ / 2 * √y) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  have hpos := Real.exp_pos (θ / 2 * √y)
  have hθ4 : 0 < θ ^ 4 := by positivity
  have h2 : y ^ 2 ≤ 384 / θ ^ 4 * Real.exp (θ / 2 * √y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ4]
    nlinarith
  calc y ^ 2 * Real.exp (θ / 2 * √y)
      ≤ 384 / θ ^ 4 * Real.exp (θ / 2 * √y) * Real.exp (θ / 2 * √y) :=
        mul_le_mul_of_nonneg_right h2 hpos.le
    _ = _ := by ring

/-- The part of `x ≥ 0` above a level `T ≥ 0` is at most `(8/θ²)·e^{θ√x}·e^{-(θ/2)√T}`, for `θ > 0`.
-/
theorem sub_min_le_exp_sqrt {x T θ : ℝ} (hx : (0 : ℝ) ≤ x) (hT : (0 : ℝ) ≤ T) (hθ : (0 : ℝ) < θ) : x
    - Min.min x T ≤ (8 : ℝ) / θ ^ (2 : ℕ) * Real.exp (θ * √x) * Real.exp (-(θ / (2 : ℝ) * √T)) := by
  rcases le_total x T with h | h
  · rw [min_eq_left h, sub_self]; positivity
  · rw [min_eq_right h]
    have h1 := le_two_div_sq_mul_exp_sqrt hx (half_pos hθ)
    have h2 : Real.exp (θ / 2 * √x) ≤ Real.exp (θ * √x) * Real.exp (-(θ / 2 * √T)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := Real.sqrt_le_sqrt h
      nlinarith
    have h3 : 2 / (θ / 2) ^ 2 = 8 / θ ^ 2 := by field_simp; norm_num
    rw [h3] at h1
    calc x - T ≤ x := by linarith
      _ ≤ 8 / θ ^ 2 * Real.exp (θ / 2 * √x) := h1
      _ ≤ 8 / θ ^ 2 * (Real.exp (θ * √x) * Real.exp (-(θ / 2 * √T))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

end Real

namespace ProbabilityTheory

/-- **A sub-Gaussian bound for a bounded variable with a stretched-exponential moment.** For a
variable `0 ≤ Y ≤ T` (`T ≥ 1`, `θ > 0`) with mean at most `a` and `𝔼[e^{θ√Y}] ≤ M`, at every
`|t| ≤ θ/(2√T)` the centred variable has an integrable exponential moment and moment generating
function at most `exp(e^{θa/2}(384/θ⁴ + a²)·M·t²)`; the constant does not depend on `T`. -/
theorem mgf_sub_integral_le_exp_sq_of_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : AEMeasurable Y μ) {T θ a M : ℝ} (hT : (1 : ℝ) ≤ T) (hθ : (0 : ℝ) < θ)
    (h0 : ∀ᵐ (ω : Ω) ∂μ, (0 : ℝ) ≤ Y ω) (hYT : ∀ᵐ (ω : Ω) ∂μ, Y ω ≤ T) (hm : ∫ (ω : Ω), Y ω ∂μ ≤ a)
    (hM : ∫ (ω : Ω), Real.exp (θ * √(Y ω)) ∂μ ≤ M) {t : ℝ} (ht : |t| ≤ θ / ((2 : ℝ) * √T)) :
    MeasureTheory.Integrable (fun ω ↦ Real.exp (t * (Y ω - ∫ (ω : Ω), Y ω ∂μ))) μ ∧
    ProbabilityTheory.mgf (fun ω ↦ Y ω - ∫ (ω : Ω), Y ω ∂μ) μ t ≤ Real.exp (Real.exp (θ * a / (2 :
    ℝ)) * ((384 : ℝ) / θ ^ (4 : ℕ) + a ^ (2 : ℕ)) * M * t ^ (2 : ℕ)) := by
  set m := ∫ ω, Y ω ∂μ with hmdef
  have hYint : Integrable Y μ := by
    refine Integrable.of_bound hY.aestronglyMeasurable T ?_
    filter_upwards [h0, hYT] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2
  have hm0 : 0 ≤ m := integral_nonneg_of_ae h0
  have ha : 0 ≤ a := hm0.trans hm
  have hsT : 1 ≤ √T := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hT
  have hsT0 : 0 < √T := by linarith
  have htT : |t| * √T ≤ θ / 2 := by
    rw [le_div_iff₀ (by positivity)] at ht
    nlinarith
  have hexpY : Integrable (fun ω => Real.exp (θ * √(Y ω))) μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (θ * √T)) ?_
    filter_upwards [hYT] with ω h2
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) hθ.le
  have hxint : Integrable (fun ω => t * (Y ω - m)) μ :=
    (hYint.sub (integrable_const m)).const_mul t
  have hexpint : Integrable (fun ω => Real.exp (t * (Y ω - m))) μ := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (|t| * (T + m))) ?_
    filter_upwards [h0, hYT] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc t * (Y ω - m) ≤ |t * (Y ω - m)| := le_abs_self _
      _ = |t| * |Y ω - m| := abs_mul _ _
      _ ≤ |t| * (T + m) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]; constructor <;> linarith
  refine ⟨hexpint, ?_⟩
  set C := Real.exp (θ * a / 2) * (384 / θ ^ 4 + a ^ 2) with hC
  have hC0 : 0 ≤ C := by positivity
  -- the pointwise bound `e^x ≤ 1 + x + t² C e^{θ√Y}`
  have hpt : ∀ᵐ ω ∂μ, Real.exp (t * (Y ω - m)) ≤
      1 + t * (Y ω - m) + t ^ 2 * C * Real.exp (θ * √(Y ω)) := by
    filter_upwards [h0, hYT] with ω h1 h2
    set y := Y ω
    refine (Real.exp_le_one_add_add_sq_mul_exp_abs _).trans ?_
    have hsy : √y * √y = y := Real.mul_self_sqrt h1
    have hsy0 : 0 ≤ √y := Real.sqrt_nonneg y
    have hsyT : √y ≤ √T := Real.sqrt_le_sqrt h2
    have habs : |t * (y - m)| ≤ θ / 2 * √y + θ * a / 2 := by
      rw [abs_mul]
      have h3 : |y - m| ≤ y + m := by rw [abs_le]; constructor <;> linarith
      have h4 : |t| * y ≤ θ / 2 * √y := by
        calc |t| * y = (|t| * √y) * √y := by rw [mul_assoc, hsy]
          _ ≤ (|t| * √T) * √y := by gcongr
          _ ≤ θ / 2 * √y := mul_le_mul_of_nonneg_right htT hsy0
      have h5 : |t| * m ≤ θ * a / 2 := by
        have : |t| ≤ θ / 2 := by
          calc |t| = |t| * 1 := (mul_one _).symm
            _ ≤ |t| * √T := mul_le_mul_of_nonneg_left hsT (abs_nonneg _)
            _ ≤ θ / 2 := htT
        calc |t| * m ≤ (θ / 2) * a := mul_le_mul this hm hm0 (by positivity)
          _ = θ * a / 2 := by ring
      calc |t| * |y - m| ≤ |t| * (y + m) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = |t| * y + |t| * m := by ring
        _ ≤ _ := add_le_add h4 h5
    have hsq : (y - m) ^ 2 ≤ y ^ 2 + a ^ 2 := by nlinarith
    have hE : Real.exp |t * (y - m)| ≤ Real.exp (θ / 2 * √y) * Real.exp (θ * a / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr habs
    have hY2 := Real.sq_mul_exp_half_sqrt_le h1 hθ
    have hEa : a ^ 2 * Real.exp (θ / 2 * √y) ≤ a ^ 2 * Real.exp (θ * √y) := by
      gcongr; nlinarith
    have hmain : (y - m) ^ 2 * Real.exp |t * (y - m)| ≤ C * Real.exp (θ * √y) := by
      calc (y - m) ^ 2 * Real.exp |t * (y - m)|
          ≤ (y ^ 2 + a ^ 2) * (Real.exp (θ / 2 * √y) * Real.exp (θ * a / 2)) := by
            gcongr
        _ = Real.exp (θ * a / 2) * (y ^ 2 * Real.exp (θ / 2 * √y) +
              a ^ 2 * Real.exp (θ / 2 * √y)) := by ring
        _ ≤ Real.exp (θ * a / 2) * (384 / θ ^ 4 * Real.exp (θ * √y) +
              a ^ 2 * Real.exp (θ * √y)) := by gcongr
        _ = C * Real.exp (θ * √y) := by rw [hC]; ring
    have : (t * (y - m)) ^ 2 * Real.exp |t * (y - m)| =
        t ^ 2 * ((y - m) ^ 2 * Real.exp |t * (y - m)|) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hmain (sq_nonneg t)
    linarith
  have hint2 : Integrable (fun ω => 1 + t * (Y ω - m) + t ^ 2 * C * Real.exp (θ * √(Y ω))) μ :=
    ((integrable_const 1).add hxint).add (hexpY.const_mul _)
  have hI := integral_mono_ae hexpint hint2 hpt
  have hx0 : ∫ ω, t * (Y ω - m) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hYint (integrable_const m)]
    simp [← hmdef]
  have hsplit : ∫ ω, (1 + t * (Y ω - m) + t ^ 2 * C * Real.exp (θ * √(Y ω))) ∂μ =
      1 + t ^ 2 * C * ∫ ω, Real.exp (θ * √(Y ω)) ∂μ := by
    rw [integral_add (f := fun ω => 1 + t * (Y ω - m))
        (g := fun ω => t ^ 2 * C * Real.exp (θ * √(Y ω)))
        ((integrable_const 1).add hxint) (hexpY.const_mul _),
      integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => t * (Y ω - m))
        (integrable_const 1) hxint, hx0, integral_const_mul]
    simp
  rw [hsplit] at hI
  change ∫ ω, Real.exp (t * (Y ω - m)) ∂μ ≤ _
  have h1 : t ^ 2 * C * ∫ ω, Real.exp (θ * √(Y ω)) ∂μ ≤ t ^ 2 * C * M :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  have := Real.add_one_le_exp (C * M * t ^ 2)
  have he : t ^ 2 * C * M = C * M * t ^ 2 := by ring
  linarith

end ProbabilityTheory
