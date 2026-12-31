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
import PricedGrammars.Classical.Probability.Sharpening

/-!
# Esseen's inequality with the classical constants, and the sharpened Berry–Esseen bound

This file proves Esseen's smoothing inequality with both classical constants, `2/π` on the
characteristic-function term and `24/π` on the smoothing term, and the Berry–Esseen theorem for
i.i.d. sums with a finite third absolute moment with the constant `21/4`. Three changes together
bring the smoothing constant from the `64/π` of `PricedGrammars.Classical.Probability.Sharpening` to
`24/π`: the oddness of `v ↦ v·k_T(v)` about the window centre (the part linear in `v` of the window
bound `m₀·(a − v)` integrates to zero against the Fejér kernel `k_T` on a centred window, instead of
the bound being taken at its extreme `2·m₀·a`), the tail coefficient `lam + Δ` in place of `2Δ`, and
the doubled window half-width `a = D/(2m₀)`.

## Main results

* `ProbabilityTheory.Esseen.integral_id_mul_fejerKernel_Ioo` — the odd-symmetry identity
  `∫_{−a}^{a} v·k_T(v) dv = 0`, for `0 ≤ a`.
* `ProbabilityTheory.Esseen.le_integral_mul_fejerKernel_affine` — the window bookkeeping with an
  **affine** lower bound `lam + c·v` on the window (`0 < T`, `0 < a`, `0 ≤ lam ≤ Δ`, `|g| ≤ Δ`),
  with tail coefficient `lam + Δ` in place of the `2Δ` of
  `ProbabilityTheory.Esseen.le_integral_mul_fejerKernel`.
* `ProbabilityTheory.Esseen.sup_mul_integral_le_of_smoothed` — **the mass-independent core** of
  the anti-smoothing argument: for monotone `F` and `m₀`-Lipschitz `G` valued in `[0, 1]`,
  `0 < m₀`, `0 < T`, `0 ≤ B` and every smoothed difference bounded by `B`,
  `D·(∫ k_T)/2 ≤ B + 12·m₀/(π·T)` with `D = ⨆ w, |F w − G w|` and the kernel's total mass left
  as a parameter.
* `ProbabilityTheory.Esseen.abs_sub_le_of_smoothed_24_div_pi` — under the same hypotheses,
  `|F z − G z| ≤ 2·B + (24/π)·m₀/T` at every `z`.
* `ProbabilityTheory.Esseen.kolmogorovDist_le_esseen_24_div_pi` — **Esseen's inequality with both
  classical constants**, `(2/π)·∫₀ᵀ ‖φ_μ − φ_ν‖/t dt + (24/π)·m₀/T`, for probability measures with
  first moments and `ν` with an `m₀`-Lipschitz distribution function (`0 < m₀`, `0 < T`).
* `ProbabilityTheory.BerryEsseen.norm_charFun_pow_sub_gaussian_le_of_three_mul_le_four_mul_sqrt`
  — for a law with mean `0`, variance `1` and finite third absolute moment `ρ`, and `2 ≤ n`, the
  characteristic-function gap on the wider window `3·|t|·ρ ≤ 4·√n`.
* `ProbabilityTheory.BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_le_21_div_4` and
  `ProbabilityTheory.BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_sub_le_21_div_4` — the
  Berry–Esseen theorem with constant `21/4`, for an i.i.d. sequence with finite third absolute
  moment and `n ≠ 0`: standardized (mean `0`, variance `1`), and general (mean `m`, variance
  `σ² > 0`, bound `(21/4)·ρ/(σ³√n)` with `ρ` the third central absolute moment).

## Modeling decisions

* The kernel mass enters the core as the symbol `∫ u, k_T u`; substituting its exact value `1`
  (`ProbabilityTheory.integral_fejerKernel_eq_one`) gives the classical constants; substituting
  the lower bound `9/(4π)` instead would give `(8π/9)·B + (32/3)·m₀/T`, which no statement here
  records.
* The window lower bound is `lam + c·v` with a **signed** coefficient `c`, because the two sign
  cases of the anti-smoothing argument produce `+m₀·v` and `−m₀·v` respectively; the odd-symmetry
  identity removes both.
* Laws of sums are pushforwards `P.map (…)` of the sample probability `P`; the Gaussian is
  `gaussianReal 0 1`, and distance is `ProbabilityTheory.kolmogorovDist`.

## Scope

* `21/4` is not the best known Berry–Esseen constant (see Shevtsova in the References); it is the
  rational bound this route proves, the route's exact value being about `5.011`.
* The Berry–Esseen statements are for identically distributed independent sequences with a finite
  third absolute moment; non-identically distributed sums are not covered.
* The Esseen inequalities are one-sided upper bounds and assume first moments of both measures; no
  optimality of `2/π` or `24/π` is claimed.
* `ProbabilityTheory.Esseen.abs_sub_le_of_smoothed_32_div_pi` is a weaker constant-version, implied
  by the `24/π` one and kept as a separate statement.

## References

* C.-G. Esseen, *Fourier analysis of distribution functions*, Acta Math. **77** (1945), 1–125.
* I. G. Shevtsova, *On the absolute constants in the Berry–Esseen type inequalities*, Doklady
  Mathematics **89** (2014), 378–381.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.,
  Wiley, 1971, Ch. XVI §5.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Ch. V.

## Tags

Esseen, Berry-Esseen, Kolmogorov distance, explicit constant
-/

@[expose] public section

open scoped NNReal ENNReal

open MeasureTheory Set Real

namespace ProbabilityTheory

namespace Esseen

/-! ### Odd symmetry of the Fejér kernel -/

/-- `v ↦ v·k_T(v)` is odd, so it integrates to zero over any interval centred at the origin. Here
`k_T` is the Fejér kernel at scale `T`. -/
theorem integral_id_mul_fejerKernel_uIoc (T a : ℝ) :
    ∫ v in (-a)..a, v * fejerKernel T v = 0 := by
  have hodd : ∀ v : ℝ, (-v) * fejerKernel T (-v) = -(v * fejerKernel T v) := by
    intro v
    rw [fejerKernel_neg]
    ring
  have hcomp : (∫ v in (-a)..a, (-v) * fejerKernel T (-v))
      = ∫ v in (-a)..a, v * fejerKernel T v := by
    have h := intervalIntegral.integral_comp_neg (a := -a) (b := a)
      (f := fun v : ℝ => v * fejerKernel T v)
    simpa using h
  have hneg : (∫ v in (-a)..a, (-v) * fejerKernel T (-v))
      = -∫ v in (-a)..a, v * fejerKernel T v := by
    rw [intervalIntegral.integral_congr (g := fun v : ℝ => -(v * fejerKernel T v))
      (fun v _ => hodd v), intervalIntegral.integral_neg]
  rw [hcomp] at hneg
  linarith

/-- The odd-symmetry identity `∫ v·k_T(v) dv = 0` over the open interval `(−a, a)`, for `0 ≤ a`, in
set-integral form; `k_T` is the Fejér kernel at scale `T`. -/
theorem integral_id_mul_fejerKernel_Ioo {T a : ℝ} (ha : 0 ≤ a) :
    ∫ v in Ioo (-a) a, v * fejerKernel T v = 0 := by
  have hle : (-a : ℝ) ≤ a := by linarith
  have h := integral_id_mul_fejerKernel_uIoc T a
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] at h
  exact h

/-! ### The window bookkeeping, with an affine lower bound -/

/-- **The window bookkeeping, sharpened.** If `g` is bounded by `Δ` in absolute value and bounded
below on the window `(−a, a)` by the *affine* function `lam + c·v`, its integral against the Fejér
kernel is at least `lam·∫k_T − (lam + Δ)·4/(πTa)`.

Two things sharpen `ProbabilityTheory.Esseen.le_integral_mul_fejerKernel`: the window bound may be
affine rather than flat (the linear part integrates to zero by
`ProbabilityTheory.Esseen.integral_id_mul_fejerKernel_Ioo`), and the tail coefficient is `lam + Δ`
rather than `2Δ`. Here `0 < T`, `0 < a` and `0 ≤ lam ≤ Δ`. -/
theorem le_integral_mul_fejerKernel_affine {T a Δ lam c : ℝ} (hT : 0 < T) (ha : 0 < a)
    (hlam0 : 0 ≤ lam) (hlamΔ : lam ≤ Δ) {g : ℝ → ℝ}
    (hgm : AEStronglyMeasurable g MeasureTheory.volume) (hgb : ∀ v, |g v| ≤ Δ)
    (hgl : ∀ v ∈ Ioo (-a) a, lam + c * v ≤ g v) :
    lam * (∫ u, fejerKernel T u) - (lam + Δ) * (4 / (π * T * a))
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
  -- the window: the affine minorant, whose linear part integrates to zero
  have hcontint : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Ioo (-a) a) := fun f hf =>
    (hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have haffint : IntegrableOn (fun v : ℝ => (lam + c * v) * fejerKernel T v) (Ioo (-a) a) :=
    hcontint _ (by fun_prop)
  have haffval : ∫ v in Ioo (-a) a, (lam + c * v) * fejerKernel T v = lam * P := by
    have hsplit : ∀ v : ℝ, (lam + c * v) * fejerKernel T v
        = lam * fejerKernel T v + c * (v * fejerKernel T v) := by
      intro v; ring
    simp_rw [hsplit]
    rw [integral_add ((hk.const_mul lam).integrableOn)
      ((hcontint (fun v : ℝ => v * fejerKernel T v) (by fun_prop)).const_mul c),
      integral_const_mul, integral_const_mul, integral_id_mul_fejerKernel_Ioo ha.le, ← hPdef]
    ring
  have hin : lam * P ≤ ∫ v in Ioo (-a) a, g v * fejerKernel T v := by
    rw [← haffval]
    refine setIntegral_mono_on haffint hgk.integrableOn hms ?_
    intro v hv
    exact mul_le_mul_of_nonneg_right (hgl v hv) (hkn v)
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
  have hQsum : (lam + Δ) * Q ≤ (lam + Δ) * (4 / (π * T * a)) :=
    mul_le_mul_of_nonneg_left hQle (by linarith)
  linarith [hsplitg, hin, hout, hPQ]

/-! ### The mass-independent core -/

/-- **The mass-independent core of Esseen's anti-smoothing argument.** With `D` the supremum of
the gap and the kernel's total mass left symbolic, `D·(∫k_T)/2 ≤ B + 12·m₀/(πT)`.

Substituting the exact mass `1` gives the classical `2` and `24/π`. The window half-width is
`a = D/(2m₀)`, twice the one the flat bound forced. Here `F` is nondecreasing, `F` and `G` take
values in `[0, 1]`, `G` is `m₀`-Lipschitz with `0 < m₀`, `0 < T`, `0 ≤ B`, and every Fejér-smoothed
difference `∫ (F − G)(y)·k_T(z − y) dy` is at most `B` in absolute value. -/
theorem sup_mul_integral_le_of_smoothed {F G : ℝ → ℝ} {m₀ T B : ℝ}
    (hFmono : Monotone F) (hF0 : ∀ z, 0 ≤ F z) (hF1 : ∀ z, F z ≤ 1)
    (hG0 : ∀ z, 0 ≤ G z) (hG1 : ∀ z, G z ≤ 1)
    (hGlip : ∀ z₁ z₂ : ℝ, |G z₁ - G z₂| ≤ m₀ * |z₁ - z₂|)
    (hm₀ : 0 < m₀) (hT : 0 < T) (hB : 0 ≤ B)
    (hsm : ∀ z : ℝ, |∫ y, (F y - G y) * fejerKernel T (z - y)| ≤ B) :
    (⨆ w : ℝ, |F w - G w|) * (∫ u, fejerKernel T u) / 2 ≤ B + 12 * m₀ / (π * T) := by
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
  rcases eq_or_lt_of_le hD0 with hD0' | hDpos
  · rw [← hD0', zero_mul, zero_div]
    have hnn : (0 : ℝ) ≤ 12 * m₀ / (π * T) := by positivity
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set a : ℝ := D / (2 * m₀) with hadef
  have hapos : 0 < a := by positivity
  have hma : m₀ * a = D / 2 := by
    rw [hadef]; field_simp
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
  -- the two sign cases, each producing an affine minorant on the window
  have main : ∃ zz : ℝ, ∃ g : ℝ → ℝ, ∃ cc : ℝ,
      AEStronglyMeasurable g MeasureTheory.volume ∧ (∀ v, |g v| ≤ D) ∧
      (∀ v ∈ Ioo (-a) a, lam + cc * v ≤ g v) ∧
      (∫ v, g v * fejerKernel T v) ≤ |∫ y, (F y - G y) * fejerKernel T (zz - y)| := by
    rcases le_or_gt 0 (F x₀ - G x₀) with hsign | hsign
    · refine ⟨x₀ + a, fun v => F (x₀ + a - v) - G (x₀ + a - v), m₀, ?_, ?_, ?_, ?_⟩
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
        have hmav : m₀ * (a - v) = D / 2 - m₀ * v := by
          rw [show m₀ * (a - v) = m₀ * a - m₀ * v by ring, hma]
        rw [hlamdef]
        linarith [hFy, hGy, hbig, hmav]
      · have hsub := Esseen.integral_comp_const_sub
          (fun y : ℝ => (F y - G y) * fejerKernel T (x₀ + a - y)) (x₀ + a)
        simp only [sub_sub_cancel] at hsub
        rw [hsub]
        exact le_abs_self _
    · refine ⟨x₀ - a, fun v => -(F (x₀ - a - v) - G (x₀ - a - v)), -m₀, ?_, ?_, ?_, ?_⟩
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
        have hmav : m₀ * (a + v) = D / 2 + m₀ * v := by
          rw [show m₀ * (a + v) = m₀ * a + m₀ * v by ring, hma]
        rw [hlamdef]
        linarith [hFy, hGy, hbig, hmav]
      · have hsub := Esseen.integral_comp_const_sub
          (fun y : ℝ => (F y - G y) * fejerKernel T (x₀ - a - y)) (x₀ - a)
        simp only [sub_sub_cancel] at hsub
        have hneg : ∫ v, -((F (x₀ - a - v) - G (x₀ - a - v)) * fejerKernel T v)
            = -∫ v, (F (x₀ - a - v) - G (x₀ - a - v)) * fejerKernel T v := integral_neg _
        simp only [neg_mul]
        rw [hneg, hsub]
        exact neg_le_abs _
  obtain ⟨zz, g, cc, hgm, hgb, hgl, hgle⟩ := main
  have hlow := le_integral_mul_fejerKernel_affine hT hapos hlam0 hlamD hgm hgb hgl
  have hB' : ∫ v, g v * fejerKernel T v ≤ B := le_trans hgle (hsm zz)
  -- the tail term, with the sharper coefficient `lam + D ≤ 3D/2`
  have hinv : (4 : ℝ) / (π * T * a) = 8 * m₀ / (π * T * D) := by
    rw [hadef]
    field_simp
    ring
  have hposinv : (0 : ℝ) < 4 / (π * T * a) := by positivity
  have hcoef : lam + D ≤ 3 * D / 2 := by rw [hlamdef]; linarith
  have htail : (lam + D) * (4 / (π * T * a)) ≤ 12 * m₀ / (π * T) := by
    have h1 : (lam + D) * (4 / (π * T * a)) ≤ (3 * D / 2) * (4 / (π * T * a)) :=
      mul_le_mul_of_nonneg_right hcoef hposinv.le
    have h2 : (3 * D / 2) * (4 / (π * T * a)) = 12 * m₀ / (π * T) := by
      rw [hinv]
      field_simp
      ring
    linarith
  have hlamc : lam * (∫ u, fejerKernel T u)
      = D * (∫ u, fejerKernel T u) / 2 - ε * (∫ u, fejerKernel T u) := by
    rw [hlamdef]; ring
  rw [hlamc] at hlow
  linarith [hlow, hB', htail, hεδ]

/-! ### The constant-versions -/

/-- **Esseen's anti-smoothing inequality, with the classical constants.** Here `F` is nondecreasing,
`F` and `G` take values in `[0, 1]`, `G` is `m₀`-Lipschitz with `0 < m₀`, `0 < T`, `0 ≤ B`, and
every Fejér-smoothed difference `∫ (F − G)(y)·k_T(z − y) dy` is at most `B` in absolute value. -/
theorem abs_sub_le_of_smoothed_24_div_pi {F G : ℝ → ℝ} {m₀ T B : ℝ}
    (hFmono : Monotone F) (hF0 : ∀ z, 0 ≤ F z) (hF1 : ∀ z, F z ≤ 1)
    (hG0 : ∀ z, 0 ≤ G z) (hG1 : ∀ z, G z ≤ 1)
    (hGlip : ∀ z₁ z₂ : ℝ, |G z₁ - G z₂| ≤ m₀ * |z₁ - z₂|)
    (hm₀ : 0 < m₀) (hT : 0 < T) (hB : 0 ≤ B)
    (hsm : ∀ z : ℝ, |∫ y, (F y - G y) * fejerKernel T (z - y)| ≤ B) (z : ℝ) :
    |F z - G z| ≤ 2 * B + 24 / π * (m₀ / T) := by
  have hpi := Real.pi_pos
  have hcore := sup_mul_integral_le_of_smoothed hFmono hF0 hF1 hG0 hG1 hGlip hm₀ hT hB hsm
  rw [integral_fejerKernel_eq_one hT, mul_one] at hcore
  have hbdd : BddAbove (Set.range fun w : ℝ => |F w - G w|) := by
    refine ⟨1, ?_⟩
    rintro r ⟨w, rfl⟩
    rw [abs_le]
    constructor <;> [linarith [hF0 w, hG1 w]; linarith [hF1 w, hG0 w]]
  have hle : |F z - G z| ≤ ⨆ w : ℝ, |F w - G w| := le_ciSup hbdd z
  have harith : 2 * (12 * m₀ / (π * T)) = 24 / π * (m₀ / T) := by
    field_simp
    ring
  linarith [hcore, hle, harith]

/-- **The classical constants really are sharper.** At every input the `24/π` bound is at most
the `8π/9`, `256/9` bound of `PricedGrammars.Classical.Probability.EsseenSmoothing`. -/
example {m₀ T B : ℝ} (hB : 0 ≤ B) (hm₀ : 0 < m₀) (hT : 0 < T) :
    2 * B + 24 / π * (m₀ / T) ≤ 8 * π / 9 * B + 256 / 9 * (m₀ / T) := by
  have hpi := Real.pi_gt_d2
  have hq : (0 : ℝ) ≤ m₀ / T := by positivity
  have h1 : (2 : ℝ) ≤ 8 * π / 9 := by linarith
  have h2 : (24 : ℝ) / π ≤ 256 / 9 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < π)]
    nlinarith
  nlinarith [h1, h2, hB, hq]

/-- The anti-smoothing inequality with smoothing constant `32/π`. It is implied by
`ProbabilityTheory.Esseen.abs_sub_le_of_smoothed_24_div_pi`, because the affine window bound and the
sharper tail coefficient arrive together in the same core lemma. Here `F` is nondecreasing, `F` and
`G` take values in `[0, 1]`, `G` is `m₀`-Lipschitz with `0 < m₀`, `0 < T`, `0 ≤ B`, and every
Fejér-smoothed difference `∫ (F − G)(y)·k_T(z − y) dy` is at most `B` in absolute value. -/
theorem abs_sub_le_of_smoothed_32_div_pi {F G : ℝ → ℝ} {m₀ T B : ℝ}
    (hFmono : Monotone F) (hF0 : ∀ z, 0 ≤ F z) (hF1 : ∀ z, F z ≤ 1)
    (hG0 : ∀ z, 0 ≤ G z) (hG1 : ∀ z, G z ≤ 1)
    (hGlip : ∀ z₁ z₂ : ℝ, |G z₁ - G z₂| ≤ m₀ * |z₁ - z₂|)
    (hm₀ : 0 < m₀) (hT : 0 < T) (hB : 0 ≤ B)
    (hsm : ∀ z : ℝ, |∫ y, (F y - G y) * fejerKernel T (z - y)| ≤ B) (z : ℝ) :
    |F z - G z| ≤ 2 * B + 32 / π * (m₀ / T) := by
  have hpi := Real.pi_pos
  have h := abs_sub_le_of_smoothed_24_div_pi hFmono hF0 hF1 hG0 hG1 hGlip hm₀ hT hB hsm z
  have hmono : 24 / π * (m₀ / T) ≤ 32 / π * (m₀ / T) := by
    have hq : (0 : ℝ) ≤ m₀ / T := by positivity
    have : (24 : ℝ) / π ≤ 32 / π := by
      apply div_le_div_of_nonneg_right (by norm_num) hpi.le
    nlinarith
  linarith

/-! ### Esseen's inequality with both classical constants -/

/-- **Esseen's inequality, classical form.** For probability measures `μ` and `ν` on `ℝ` with first
moments, `ν` having an `m₀`-Lipschitz distribution function, the distribution functions differ at
every point by at most `(2/π)·∫₀ᵀ ‖charFun μ t − charFun ν t‖/t dt + (24/π)·m₀/T`. Both constants
are the classical ones. Here `0 < m₀` and `0 < T`. -/
theorem abs_cdf_sub_le_esseen_24_div_pi {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h1μ : Integrable (fun x : ℝ => x) μ)
    (h1ν : Integrable (fun x : ℝ => x) ν) {m₀ T : ℝ} (hm₀ : 0 < m₀) (hT : 0 < T)
    (hlip : ∀ z₁ z₂ : ℝ, |ν.real (Iic z₁) - ν.real (Iic z₂)| ≤ m₀ * |z₁ - z₂|) (z : ℝ) :
    |μ.real (Iic z) - ν.real (Iic z)|
      ≤ 2 / π * (∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t) + 24 / π * (m₀ / T) := by
  have hpi := Real.pi_pos
  have hI := integral_norm_charFun_sub_div_nonneg μ ν hT
  have hB : (0:ℝ) ≤ (1 / π) * ∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t := by positivity
  have h := abs_sub_le_of_smoothed_24_div_pi (F := fun y => μ.real (Iic y))
    (G := fun y => ν.real (Iic y))
    (fun _ _ hab => measureReal_mono (Iic_subset_Iic.mpr hab)) (fun _ => measureReal_nonneg)
    (fun _ => measureReal_le_one) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
    hlip hm₀ hT hB (fun w => abs_integral_sub_mul_fejerKernel_le h1μ h1ν hT w) z
  have harith : 2 * ((1 / π) * ∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t)
      = 2 / π * ∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t := by
    field_simp
  rwa [harith] at h

/-- **Esseen's inequality in Kolmogorov distance, classical form.** Here `μ` and `ν` are probability
measures on `ℝ` with first moments, the distribution function of `ν` is `m₀`-Lipschitz, `0 < m₀` and
`0 < T`. -/
theorem kolmogorovDist_le_esseen_24_div_pi {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h1μ : Integrable (fun x : ℝ => x) μ)
    (h1ν : Integrable (fun x : ℝ => x) ν) {m₀ T : ℝ} (hm₀ : 0 < m₀) (hT : 0 < T)
    (hlip : ∀ z₁ z₂ : ℝ, |ν.real (Iic z₁) - ν.real (Iic z₂)| ≤ m₀ * |z₁ - z₂|) :
    kolmogorovDist μ ν
      ≤ 2 / π * (∫ t in (0:ℝ)..T, ‖charFun μ t - charFun ν t‖ / t) + 24 / π * (m₀ / T) :=
  kolmogorovDist_le fun z => abs_cdf_sub_le_esseen_24_div_pi h1μ h1ν hm₀ hT hlip z

end Esseen

namespace BerryEsseen

/-! ### The characteristic-function gap on the wider window -/

/-- The quadratic and the Gaussian characteristic function agree to fourth order at the origin,
under the weaker hypothesis `u² ≤ 2`. This is
`ProbabilityTheory.BerryEsseen.norm_quad_sub_exp_le_of_abs_le_one` with the hypothesis relaxed
exactly as far as
its proof allows, which is what the wider window `|u| ≤ 4/3` needs. -/
theorem norm_quad_sub_exp_le_of_sq_le_two {u : ℝ} (hu : u ^ 2 ≤ 2) :
    ‖(1 - (u : ℂ) ^ 2 / 2) - Complex.exp (-(u : ℂ) ^ 2 / 2)‖ ≤ u ^ 4 / 4 := by
  have hcast : (-(u : ℂ) ^ 2 / 2) = ((-u ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hcast2 : ((1 : ℂ) - (u : ℂ) ^ 2 / 2) = ((1 - u ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, hcast2, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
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

/-- **The characteristic-function gap of the normalized sum, on the wider window** `3·|t|·ρ ≤ 4·√n`.
Three constants change against
`ProbabilityTheory.BerryEsseen.norm_charFun_pow_sub_gaussian_le_of_mul_le_sqrt`: the window bound
`ρ|u| ≤ 4/3`, the fourth-order comparison `u⁴/4 ≤ ρ|u|³/3`, and the modulus bound
`‖φ(u)‖ ≤ exp (−5u²/18)`, which moves the final Gaussian factor from `exp (−t²/6)` to
`exp (−5t²/36)`. The gap bound `ρ|u|³/2` itself is unchanged, because
`1/6 + 1/3 = 1/6 + 1/4 + 1/12`. Here the law is a probability law with mean `0`, variance `1` and
finite third absolute moment `ρ`, `φ` is its characteristic function, `u = t/√n`, and `2 ≤ n`. -/
theorem norm_charFun_pow_sub_gaussian_le_of_three_mul_le_four_mul_sqrt {μ : Measure ℝ}
    [IsProbabilityMeasure μ]
    (h3 : Integrable (fun x : ℝ => |x| ^ 3) μ)
    (hm1 : ∫ x, x ∂μ = 0) (hm2 : ∫ x, x ^ 2 ∂μ = 1)
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 3 * (|t| * (∫ x, |x| ^ 3 ∂μ)) ≤ 4 * √n) :
    ‖charFun μ ((√n)⁻¹ * t) ^ n - Complex.exp (-(t : ℂ) ^ 2 / 2)‖
      ≤ (∫ x, |x| ^ 3 ∂μ) / (2 * √n) * (|t| ^ 3 * Real.exp (-(5 / 36 : ℝ) * t ^ 2)) := by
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
  have hwin : ρ * |u| ≤ 4 / 3 := by
    rw [habsu, ← mul_div_assoc, div_le_iff₀ hsn]
    nlinarith [ht, hsn]
  have hu1 : |u| ≤ 4 / 3 := by nlinarith [abs_nonneg u]
  have hu2le : u ^ 2 ≤ 16 / 9 := by nlinarith [abs_nonneg u, sq_abs u]
  have habs3 : |u| ^ 3 = |u| * u ^ 2 := by
    rw [← sq_abs u]
    ring
  have hcube3 : (0 : ℝ) ≤ |u| ^ 3 := by positivity
  have hTay := norm_charFun_sub_quad_le h3 hm1 hm2 u
  rw [← hρdef] at hTay
  have hExp := norm_quad_sub_exp_le_of_sq_le_two (u := u) (by linarith)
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
    -- `3|u| ≤ 4 ≤ 4ρ`, so `3·u⁴ = 3|u|·|u|³ ≤ 4ρ|u|³`
    have hlin : 3 * |u| ≤ 4 * ρ := by linarith [hu1, hρ1]
    have h4 : u ^ 4 / 4 ≤ ρ * |u| ^ 3 / 3 := by
      rw [hu4]
      nlinarith [mul_le_mul_of_nonneg_right hlin hcube3, hcube3]
    calc ‖charFun μ u - Complex.exp (-(u : ℂ) ^ 2 / 2)‖
        ≤ ‖charFun μ u - (1 - (u : ℂ) ^ 2 / 2)‖
          + ‖(1 - (u : ℂ) ^ 2 / 2) - Complex.exp (-(u : ℂ) ^ 2 / 2)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ |u| ^ 3 * ρ / 6 + u ^ 4 / 4 := add_le_add hTay hExp
      _ ≤ |u| ^ 3 * ρ / 6 + ρ * |u| ^ 3 / 3 := by linarith
      _ ≤ ρ * |u| ^ 3 / 2 := by nlinarith [mul_nonneg hρ0.le hcube3]
  have hmodw : ‖Complex.exp (-(u : ℂ) ^ 2 / 2)‖ ≤ Real.exp (-(5 / 18 : ℝ) * u ^ 2) := by
    have hc : (-(u : ℂ) ^ 2 / 2) = ((-u ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  have hmodz : ‖charFun μ u‖ ≤ Real.exp (-(5 / 18 : ℝ) * u ^ 2) := by
    have hq : ‖(1 : ℂ) - (u : ℂ) ^ 2 / 2‖ = |1 - u ^ 2 / 2| := by
      rw [show ((1 : ℂ) - (u : ℂ) ^ 2 / 2) = ((1 - u ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    have hqv : |1 - u ^ 2 / 2| = 1 - u ^ 2 / 2 := abs_of_nonneg (by linarith)
    have hsmall : |u| ^ 3 * ρ / 6 ≤ 2 * u ^ 2 / 9 := by
      rw [habs3]
      nlinarith [mul_le_mul_of_nonneg_right hwin (sq_nonneg u)]
    have hlin : (1 : ℝ) - 5 * u ^ 2 / 18 ≤ Real.exp (-(5 / 18 : ℝ) * u ^ 2) := by
      have := Real.add_one_le_exp (-(5 / 18 : ℝ) * u ^ 2)
      linarith
    have htri : ‖charFun μ u‖
        ≤ ‖(1 : ℂ) - (u : ℂ) ^ 2 / 2‖ + ‖charFun μ u - (1 - (u : ℂ) ^ 2 / 2)‖ := by
      have h := norm_add_le ((1 : ℂ) - (u : ℂ) ^ 2 / 2)
        (charFun μ u - (1 - (u : ℂ) ^ 2 / 2))
      simpa using h
    calc ‖charFun μ u‖ ≤ (1 - u ^ 2 / 2) + 2 * u ^ 2 / 9 := by
          rw [hq, hqv] at htri; linarith [hTay, hsmall]
      _ = 1 - 5 * u ^ 2 / 18 := by ring
      _ ≤ Real.exp (-(5 / 18 : ℝ) * u ^ 2) := hlin
  have hpow := norm_pow_succ_sub_pow_succ_le hmodz hmodw (m + 1)
  have hwpow : Complex.exp (-(u : ℂ) ^ 2 / 2) ^ (m + 1 + 1) = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    have hc : (((((m : ℝ) + 2) * u ^ 2 : ℝ)) : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by rw [hu2]
    push_cast at hc ⊢
    linear_combination (-(1 : ℂ) / 2) * hc
  rw [hwpow] at hpow
  have hcastm : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
  rw [hcastm] at hpow
  have hMpow : Real.exp (-(5 / 18 : ℝ) * u ^ 2) ^ (m + 1)
      ≤ Real.exp (-(5 / 36 : ℝ) * t ^ 2) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, ← hu2]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    nlinarith [mul_nonneg hm0 (sq_nonneg u), sq_nonneg u]
  have hcube : ((m : ℝ) + 2) * |u| ^ 3 = |t| ^ 3 / √((m + 2 : ℕ) : ℝ) := by
    rw [habsu, div_pow, ← hsqsq]
    field_simp
  have hkey : ((m : ℝ) + 2) * Real.exp (-(5 / 36 : ℝ) * t ^ 2) * (ρ * |u| ^ 3 / 2)
      = ρ / (2 * √((m + 2 : ℕ) : ℝ)) * (|t| ^ 3 * Real.exp (-(5 / 36 : ℝ) * t ^ 2)) := by
    calc ((m : ℝ) + 2) * Real.exp (-(5 / 36 : ℝ) * t ^ 2) * (ρ * |u| ^ 3 / 2)
        = (Real.exp (-(5 / 36 : ℝ) * t ^ 2) * ρ / 2) * (((m : ℝ) + 2) * |u| ^ 3) := by ring
      _ = (Real.exp (-(5 / 36 : ℝ) * t ^ 2) * ρ / 2) * (|t| ^ 3 / √((m + 2 : ℕ) : ℝ)) := by
          rw [hcube]
      _ = ρ / (2 * √((m + 2 : ℕ) : ℝ)) * (|t| ^ 3 * Real.exp (-(5 / 36 : ℝ) * t ^ 2)) := by
          ring
  refine hpow.trans ?_
  rw [← hkey]
  have hc1 : (0 : ℝ) ≤ (m : ℝ) + 2 := by positivity
  have hstep1 : ((m : ℝ) + 2) * Real.exp (-(5 / 18 : ℝ) * u ^ 2) ^ (m + 1)
      ≤ ((m : ℝ) + 2) * Real.exp (-(5 / 36 : ℝ) * t ^ 2) := mul_le_mul_of_nonneg_left hMpow hc1
  exact mul_le_mul hstep1 hgap (norm_nonneg _) (by positivity)

/-! ### The Berry–Esseen theorem with the classical Esseen constants -/

/-- **The composition step, with both classical Esseen constants.** Here `ν` is a probability law
with a first moment, `0 ≤ A`, `0 < T`, `0 < c`, and the characteristic function of `ν` differs from
that of the standard normal law by at most `A·t³·exp (−c·t²)` for `0 < t ≤ T`. -/
theorem kolmogorovDist_le_of_charFun_gap_24_div_pi {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h1ν : Integrable (fun x : ℝ => x) ν) {A T c : ℝ} (hA : 0 ≤ A) (hT : 0 < T) (hc : 0 < c)
    (hgap : ∀ t : ℝ, 0 < t → t ≤ T →
      ‖charFun ν t - charFun (gaussianReal 0 1) t‖ ≤ A * (t ^ 3 * Real.exp (-c * t ^ 2))) :
    kolmogorovDist ν (gaussianReal 0 1)
      ≤ 2 / π * (1 / 4 * √(π / c ^ 3) * A) + 24 / π * ((√(2 * π))⁻¹ / T) := by
  have hpi := Real.pi_pos
  have h1g : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    ProbabilityTheory.IsGaussian.integrable_fun_id
  have hm₀ : (0 : ℝ) < (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
    have : (0 : ℝ) < 2 * π * ((1 : ℝ≥0) : ℝ) := by positivity
    positivity
  have hlip : ∀ z₁ z₂ : ℝ, |(gaussianReal 0 1).real (Iic z₁) - (gaussianReal 0 1).real (Iic z₂)|
      ≤ (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * |z₁ - z₂| :=
    fun z₁ z₂ => abs_gaussianReal_cdf_sub_le (by norm_num) z₁ z₂
  have hE := Esseen.kolmogorovDist_le_esseen_24_div_pi h1ν h1g hm₀ hT hlip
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

/-- **The Berry–Esseen theorem with the constant `21/4`**: for independent, identically distributed
`X k` of mean `0`, second moment `1` and finite third absolute moment, and `n ≠ 0`, the Kolmogorov
distance of the law of `(∑_{k<n} X k)/√n` from the standard normal law is at most `(21/4)·E|X
0|³/√n`. Same hypotheses as
`ProbabilityTheory.BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_le_twentyEight` (constant `28`) and
`ProbabilityTheory.BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_le_eleven` (constant `11`), and
sharper than both. The exact value this route delivers is `√(46656π/125)/(4π) + 18/(π√(2π)) =
5.011…`; `21/4` is the rational bound proved. -/
theorem kolmogorovDist_inv_sqrt_mul_sum_le_21_div_4
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h3 : Integrable (fun ω => |X 0 ω| ^ 3) P)
    (hm1 : ∫ ω, X 0 ω ∂P = 0) (hm2 : ∫ ω, X 0 ω ^ 2 ∂P = 1)
    {n : ℕ} (hn : n ≠ 0) :
    kolmogorovDist (P.map fun ω => (√n)⁻¹ * ∑ k ∈ Finset.range n, X k ω)
        (gaussianReal 0 1)
      ≤ 21 / 4 * (∫ ω, |X 0 ω| ^ 3 ∂P) / √n := by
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
  set T : ℝ := 4 * √(n : ℝ) / (3 * ρ) with hTdef
  have hT : 0 < T := by rw [hTdef]; positivity
  have hA : (0 : ℝ) ≤ ρ / (2 * √(n : ℝ)) := by positivity
  have hgap : ∀ t : ℝ, 0 < t → t ≤ T →
      ‖charFun ν t - charFun (gaussianReal 0 1) t‖
        ≤ ρ / (2 * √(n : ℝ)) * (t ^ 3 * Real.exp (-(5 / 36 : ℝ) * t ^ 2)) := by
    intro t ht0 htT
    have hchar : charFun ν t = charFun μ ((√(n : ℝ))⁻¹ * t) ^ n := by
      rw [hνdef, hμdef]
      exact charFun_inv_sqrt_mul_sum hindep hident
    have hwin : 3 * (|t| * (∫ x, |x| ^ 3 ∂μ)) ≤ 4 * √(n : ℝ) := by
      rw [hI3, abs_of_pos ht0]
      rw [hTdef, le_div_iff₀ (by positivity)] at htT
      linarith
    have h := norm_charFun_pow_sub_gaussian_le_of_three_mul_le_four_mul_sqrt hint3 hI1 hI2 hbig hwin
    rw [hI3, abs_of_pos ht0] at h
    rw [hchar, charFun_stdGaussian]
    exact h
  refine (kolmogorovDist_le_of_charFun_gap_24_div_pi h1ν hA hT
    (by norm_num : (0:ℝ) < 5 / 36) hgap).trans ?_
  -- the numerical collection
  have hpi314 : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi315 : π < 3.15 := Real.pi_lt_d2
  have hroot : √(π / (5 / 36 : ℝ) ^ 3) = √(46656 / 125 * π) := by
    congr 1
    norm_num
    ring
  have hS0 : (0 : ℝ) ≤ √(46656 / 125 * π) := Real.sqrt_nonneg _
  have hS : √(46656 / 125 * π) ≤ 343 / 10 := by
    rw [show (343 : ℝ) / 10 = √((343 / 10) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hspos : (0 : ℝ) < √(2 * π) := by positivity
  have hs2pi : (5 : ℝ) / 2 ≤ √(2 * π) := by
    rw [show (5 : ℝ) / 2 = √((5 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hinv0 : (0 : ℝ) < (√(2 * π))⁻¹ := by positivity
  have hinv : (√(2 * π))⁻¹ ≤ 2 / 5 := by
    have h1 : (√(2 * π))⁻¹ * √(2 * π) = 1 := inv_mul_cancel₀ (ne_of_gt hspos)
    nlinarith [hs2pi, h1, hinv0]
  have hdiv : (√(2 * π))⁻¹ / T = (√(2 * π))⁻¹ * (3 * ρ) / (4 * √(n : ℝ)) := by
    rw [hTdef]
    field_simp
  rw [hroot, hdiv]
  have hq : (0 : ℝ) < ρ / √(n : ℝ) := div_pos hρ0 hsn
  have hnum : √(46656 / 125 * π) / (4 * π) + 18 / π * (√(2 * π))⁻¹ ≤ 21 / 4 := by
    have hA1 : √(46656 / 125 * π) / (4 * π) ≤ 274 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hS, hpi314]
    have hA2 : 18 / π * (√(2 * π))⁻¹ ≤ 230 / 100 := by
      have h1 : (18 : ℝ) / π ≤ 18 / 3.14 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have h2 : (18 : ℝ) / 3.14 * (2 / 5) ≤ 230 / 100 := by norm_num
      nlinarith [h1, hinv, hinv0]
    linarith
  calc 2 / π * (1 / 4 * √(46656 / 125 * π) * (ρ / (2 * √(n : ℝ))))
        + 24 / π * ((√(2 * π))⁻¹ * (3 * ρ) / (4 * √(n : ℝ)))
      = (√(46656 / 125 * π) / (4 * π) + 18 / π * (√(2 * π))⁻¹) * (ρ / √(n : ℝ)) := by
        field_simp
        ring
    _ ≤ 21 / 4 * (ρ / √(n : ℝ)) := mul_le_mul_of_nonneg_right hnum hq.le
    _ = 21 / 4 * ρ / √(n : ℝ) := by ring

/-- **The Berry–Esseen theorem, general form, with the constant `21/4`.** For an i.i.d. sequence
with mean `m`, variance `σ² > 0` and finite third central absolute moment `ρ`, the law of
`(σ√n)⁻¹·(∑_{k<n} X k − n·m)` is within `(21/4)·ρ/(σ³√n)` of the standard Gaussian in Kolmogorov
distance. -/
theorem kolmogorovDist_inv_sqrt_mul_sum_sub_le_21_div_4
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {m σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h3 : Integrable (fun ω => |X 0 ω - m| ^ 3) P)
    (hm1 : ∫ ω, X 0 ω ∂P = m) (hm2 : ∫ ω, (X 0 ω - m) ^ 2 ∂P = σ ^ 2)
    {n : ℕ} (hn : n ≠ 0) :
    kolmogorovDist
        (P.map fun ω => (σ * √n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * m)) (gaussianReal 0 1)
      ≤ 21 / 4 * (∫ ω, |X 0 ω - m| ^ 3 ∂P) / (σ ^ 3 * √n) := by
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
  have hmap : (P.map fun ω => (σ * √n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * m))
      = P.map fun ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (X k ω - m) / σ := by
    congr 1
    funext ω
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
  rw [hmap]
  refine (kolmogorovDist_inv_sqrt_mul_sum_le_21_div_4 hYindep hYident hY3 hYm1 hYm2 hn).trans ?_
  rw [hY3val]
  have hs3 : (σ : ℝ) ^ 3 ≠ 0 := by positivity
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (n : ℝ)) with h0 | hpos
  · rw [← h0]
    simp
  · refine le_of_eq ?_
    field_simp

end BerryEsseen

end ProbabilityTheory
