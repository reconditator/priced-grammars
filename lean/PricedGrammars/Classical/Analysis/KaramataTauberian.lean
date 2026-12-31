/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Karamata's Tauberian theorem at a power, and the monotone density theorem

For a nonnegative real sequence `a` whose power series converges on `[0, 1)`, Karamata's form of
the Hardy–Littlewood Tauberian theorem: if `(1 - s)^ρ Σ aₙ sⁿ → c` as `s ↑ 1`, with `ρ > 0`, then
`(a₀ + ⋯ + a_N) / N^ρ → c / Γ(ρ + 1)`. The proof is Karamata's: the limit holds against every test
function `x ↦ x·P(x)`, `P` a real polynomial (the monomials are the hypothesis at `s^(k+1)`), and
a polynomial sandwich of the step `x ↦ [e⁻¹ ≤ x]`, built from continuous ramps by Weierstrass's
theorem, passes it to the partial sums, the ramps converging to the step by dominated convergence
against the Gamma weight `y^(ρ-1) e^{-y}`. The monotone density theorem then turns partial sums
into terms for an antitone sequence.

## Main results

* `Tauberian.tendsto_sum_range_div_rpow` — Karamata's theorem: `a ≥ 0`, the power series
  convergent on `[0, 1)`, `ρ > 0`.
* `Tauberian.tendsto_rpow_mul_of_antitone` — the monotone density theorem: for an antitone `a`
  and any real `ρ`, `(a₀ + ⋯ + a_N) / N^ρ → C` gives `N^(1-ρ) a_N → ρ C`.
* `Tauberian.tendsto_rpow_mul_of_tendsto_mul_tsum` — the two together for a nonnegative antitone
  sequence: `N^(1-ρ) a_N → c / Γ(ρ)`.
* `Tauberian.exists_polynomial_step_le`, `Tauberian.exists_polynomial_le_step` — polynomials
  above and below the step on `[0, 1]` whose Gamma integrals are within `ε` of `1/ρ`.
* `Tauberian.tendsto_mul_tsum_mul_eval` — the limit against `x ↦ x·P(x)`.

## Modeling decisions

* The convergence of `Σ aₙ sⁿ` on `[0, 1)` is a hypothesis: a `tsum` of a non-summable series is
  `0`, so the limit alone would not carry it.
* The limit is one-sided, along `𝓝[<] 1`; the partial sums are `Σ_{k ≤ N}` (`Finset.range (N+1)`)
  and the normalisation `N^ρ` is `Real.rpow` (at `N = 0` the quotient is a junk value, irrelevant
  to the limit).
* The limit functional on test functions is the Gamma integral
  `(c / Γ(ρ)) ∫₀^∞ y^(ρ-1) e^{-y} f(e^{-y}) dy`; at the step it is `c / (ρ Γ(ρ)) = c / Γ(ρ + 1)`.

## Scope

* Only the power scale `(1 - s)^(-ρ)`; slowly varying factors (the full Hardy–Littlewood–Karamata
  theorem with regular variation) are not treated.
* The monotone density theorem is stated for antitone sequences only; the nondecreasing case is not
  stated.
* No rate of convergence is given.

## References

J. Karamata, Über die Hardy–Littlewoodschen Umkehrungen des Abelschen Stetigkeitssatzes,
Math. Z. 32 (1930); W. Feller, *An Introduction to Probability Theory and Its Applications II*,
§XIII.5; N. H. Bingham, C. M. Goldie, J. L. Teugels, *Regular Variation*, Thm 1.7.1 and §1.7.3.

## Tags

Tauberian theorem, Karamata, Hardy–Littlewood, power series, monotone density, Gamma function
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Tauberian

variable {a : ℕ → ℝ} {ρ c : ℝ}

/-- The weighted Gamma integrand: `y ↦ y^(ρ-1)·e^{-y}·f(e^{-y})` is integrable on `(0, ∞)` for
`ρ > 0` and a measurable `f` bounded on `[0, 1]`. -/
theorem integrableOn_rpow_mul_exp_neg_mul (hρ : 0 < ρ) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) :
    IntegrableOn (fun y => y ^ (ρ - 1) * (rexp (-y) * f (rexp (-y)))) (Ioi 0) := by
  have hg := (GammaIntegral_convergent hρ).const_mul M
  refine Integrable.mono' hg ?_ ?_
  · exact ((measurable_id.pow_const _).mul (measurable_exp.comp measurable_neg |>.mul
      (hf.comp (measurable_exp.comp measurable_neg)))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    have hx : rexp (-y) ∈ Icc (0 : ℝ) 1 :=
      ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt hy))⟩
    have hy0 : 0 ≤ y ^ (ρ - 1) := rpow_nonneg (le_of_lt hy) _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hy0, Real.norm_of_nonneg (exp_pos _).le,
      Real.norm_eq_abs]
    calc y ^ (ρ - 1) * (rexp (-y) * |f (rexp (-y))|) ≤ y ^ (ρ - 1) * (rexp (-y) * M) := by
          gcongr
          exact hM _ hx
      _ = M * (rexp (-y) * y ^ (ρ - 1)) := by ring

/-- The monomial integrals: `∫₀^∞ y^(ρ-1)·e^{-y}·(e^{-y})^k dy = Γ(ρ)·(k+1)^(-ρ)` for `ρ > 0`. -/
theorem integral_rpow_mul_exp_neg_mul_pow (hρ : 0 < ρ) (k : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * rexp (-y) ^ k) =
      Gamma ρ * ((k : ℝ) + 1) ^ (-ρ) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h := integral_rpow_mul_exp_neg_mul_Ioi hρ hk
  have heq : ∀ y : ℝ, rexp (-y) * rexp (-y) ^ k = rexp (-(((k : ℝ) + 1) * y)) := by
    intro y
    rw [← exp_nat_mul, ← exp_add]
    ring_nf
  simp_rw [heq]
  rw [h, one_div, inv_rpow hk.le, ← rpow_neg hk.le, mul_comm]

/-- Near one from below, `s` lies in `[0, 1)`. -/
theorem eventually_mem_Ico_nhdsLT : ∀ᶠ s : ℝ in 𝓝[<] 1, s ∈ Ico (0 : ℝ) 1 := by
  have h0 : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < s :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h0, self_mem_nhdsWithin] with s hs hs1 using ⟨hs.le, hs1⟩

/-- **The monomial limits**: if `(1-s)^ρ Σ aₙsⁿ → c` as `s ↑ 1`, then for every `k`,
`(1-s)^ρ Σ aₙ (sⁿ)^(k+1) → c·(k+1)^(-ρ)`. -/
theorem tendsto_mul_tsum_pow_succ
    (h : Tendsto (fun s => (1 - s) ^ ρ * ∑' n, a n * s ^ n) (𝓝[<] 1) (𝓝 c)) (k : ℕ) :
    Tendsto (fun s => (1 - s) ^ ρ * ∑' n, a n * (s ^ n) ^ (k + 1)) (𝓝[<] 1)
      (𝓝 (c * ((k : ℝ) + 1) ^ (-ρ))) := by
  set q : ℝ → ℝ := fun s => ∑ i ∈ Finset.range (k + 1), s ^ i with hq
  have hpow : Tendsto (fun s : ℝ => s ^ (k + 1)) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_pow (k + 1)).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
      simpa using this
    · filter_upwards [eventually_mem_Ico_nhdsLT] with s hs
      exact pow_lt_one₀ hs.1 hs.2 (Nat.succ_ne_zero k)
  have hmain := h.comp hpow
  have hq1 : Tendsto q (𝓝[<] 1) (𝓝 ((k : ℝ) + 1)) := by
    have hc : Continuous q := continuous_finsetSum _ fun i _ => continuous_pow i
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa [hq] using this
  have hqρ : Tendsto (fun s => (q s) ^ (-ρ)) (𝓝[<] 1) (𝓝 (((k : ℝ) + 1) ^ (-ρ))) :=
    hq1.rpow_const (Or.inl (by positivity))
  have hlim := hqρ.mul hmain
  rw [mul_comm] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_Ico_nhdsLT] with s hs
  have hs0 := hs.1
  have hqpos : 0 < q s := by
    have h1 := Finset.single_le_sum (s := Finset.range (k + 1)) (f := fun i => s ^ i)
      (fun i _ => pow_nonneg hs0 i) (Finset.mem_range.2 (Nat.succ_pos k))
    have : (1 : ℝ) ≤ q s := by simpa [hq] using h1
    linarith
  have hgeom : 1 - s ^ (k + 1) = (1 - s) * q s := by
    have := geom_sum_mul s (k + 1)
    rw [hq]
    linarith
  simp only [Function.comp_apply]
  rw [hgeom, mul_rpow (by linarith [hs.2]) hqpos.le, rpow_neg hqpos.le]
  have hqρ0 : q s ^ ρ ≠ 0 := (rpow_pos_of_pos hqpos _).ne'
  simp_rw [← pow_mul, mul_comm _ (k + 1), pow_mul]
  field_simp

/-- **The polynomial limits**: if `Σ aₙsⁿ` converges on `[0, 1)` and `(1-s)^ρ Σ aₙsⁿ → c` as
`s ↑ 1`, then for every real polynomial `P`, `(1-s)^ρ Σ aₙ sⁿ P(sⁿ) → c Σ_k P_k (k+1)^(-ρ)`. -/
theorem tendsto_mul_tsum_mul_eval
    (hsum : ∀ s, 0 ≤ s → s < 1 → Summable fun n => a n * s ^ n)
    (h : Tendsto (fun s => (1 - s) ^ ρ * ∑' n, a n * s ^ n) (𝓝[<] 1) (𝓝 c))
    (P : Polynomial ℝ) :
    Tendsto (fun s => (1 - s) ^ ρ * ∑' n, a n * (s ^ n * P.eval (s ^ n))) (𝓝[<] 1)
      (𝓝 (c * ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ((k : ℝ) + 1) ^ (-ρ))) := by
  have hlim : Tendsto (fun s => ∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * ((1 - s) ^ ρ * ∑' n, a n * (s ^ n) ^ (k + 1))) (𝓝[<] 1)
      (𝓝 (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (c * ((k : ℝ) + 1) ^ (-ρ)))) :=
    tendsto_finsetSum _ fun k _ => (tendsto_mul_tsum_pow_succ h k).const_mul _
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm c]
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_Ico_nhdsLT] with s hs
  have hsk : ∀ k : ℕ, Summable fun n => a n * (s ^ n) ^ (k + 1) := fun k => by
    have := hsum (s ^ (k + 1)) (pow_nonneg hs.1 _) (pow_lt_one₀ hs.1 hs.2 (Nat.succ_ne_zero k))
    simpa only [← pow_mul, mul_comm (k + 1)] using this
  have hterm : ∀ n, a n * (s ^ n * P.eval (s ^ n)) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (a n * (s ^ n) ^ (k + 1)) := by
    intro n
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun k _ => (hsk k).mul_left _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tsum_mul_left]
  ring

/-- **The polynomial integrals**: `∫₀^∞ y^(ρ-1)·e^{-y}·P(e^{-y}) dy = Γ(ρ) Σ_k P_k (k+1)^(-ρ)` for
`ρ > 0`. -/
theorem integral_rpow_mul_exp_neg_mul_eval (hρ : 0 < ρ) (P : Polynomial ℝ) :
    ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * P.eval (rexp (-y))) =
      Gamma ρ * ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ((k : ℝ) + 1) ^ (-ρ) := by
  have hterm : ∀ y : ℝ, y ^ (ρ - 1) * (rexp (-y) * P.eval (rexp (-y))) =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (y ^ (ρ - 1) * (rexp (-y) * rexp (-y) ^ k)) := by
    intro y
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hterm]
  have hint : ∀ k : ℕ, IntegrableOn (fun y : ℝ => y ^ (ρ - 1) * (rexp (-y) * rexp (-y) ^ k))
      (Ioi 0) := fun k =>
    integrableOn_rpow_mul_exp_neg_mul hρ (f := fun x => x ^ k) (measurable_id.pow_const k)
      (M := 1) fun x hx => by
        rw [abs_of_nonneg (pow_nonneg hx.1 k)]
        exact pow_le_one₀ hx.1 hx.2
  rw [integral_finsetSum _ fun k _ => (hint k).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_pow hρ k]
  ring

/-- **The step integral**: with the step `x ↦ x⁻¹·[e⁻¹ ≤ x]`,
`∫₀^∞ y^(ρ-1)·e^{-y}·step(e^{-y}) dy = ∫₀¹ y^(ρ-1) dy = 1/ρ` for `ρ > 0`. -/
theorem integral_rpow_mul_exp_neg_mul_step (hρ : 0 < ρ) :
    ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) *
        (rexp (-y) * (if rexp (-1) ≤ rexp (-y) then (rexp (-y))⁻¹ else 0)) = 1 / ρ := by
  have heq : ∀ y : ℝ, y ^ (ρ - 1) *
      (rexp (-y) * (if rexp (-1) ≤ rexp (-y) then (rexp (-y))⁻¹ else 0)) =
        (Iic 1).indicator (fun y => y ^ (ρ - 1)) y := by
    intro y
    by_cases hy : y ≤ 1
    · rw [if_pos (exp_le_exp.2 (neg_le_neg hy)), mul_inv_cancel₀ (exp_pos _).ne', mul_one,
        indicator_of_mem (show y ∈ Iic 1 from hy)]
    · rw [if_neg (fun h => hy (by simpa using exp_le_exp.1 h)), mul_zero, mul_zero,
        indicator_of_notMem (show y ∉ Iic 1 from hy)]
  simp_rw [heq]
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < ρ - 1))]
  rw [sub_add_cancel, one_rpow, zero_rpow hρ.ne', sub_zero]

/-- **Dominated convergence towards the step**: if `ρ > 0` and uniformly bounded measurable `F δ`
converge, as `δ ↓ 0`, to the step `x ↦ x⁻¹·[e⁻¹ ≤ x]` at every `x ≠ e⁻¹`, then
`∫₀^∞ y^(ρ-1)·e^{-y}·F δ (e^{-y}) dy → 1/ρ`. -/
theorem tendsto_integral_of_tendsto_step (hρ : 0 < ρ) {F : ℝ → ℝ → ℝ} {B : ℝ}
    (hmeas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Measurable (F δ))
    (hB : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, |F δ x| ≤ B)
    (hlim : ∀ x, x ≠ rexp (-1) →
      Tendsto (fun δ => F δ x) (𝓝[>] 0) (𝓝 (if rexp (-1) ≤ x then x⁻¹ else 0))) :
    Tendsto (fun δ => ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * F δ (rexp (-y))))
      (𝓝[>] 0) (𝓝 (1 / ρ)) := by
  rw [← integral_rpow_mul_exp_neg_mul_step hρ]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => y ^ (ρ - 1) * (rexp (-y) * B)) ?_ ?_ ?_ ?_
  · filter_upwards [hmeas] with δ hδ
    exact ((measurable_id.pow_const _).mul (measurable_exp.comp measurable_neg |>.mul
      (hδ.comp (measurable_exp.comp measurable_neg)))).aestronglyMeasurable
  · filter_upwards [hB] with δ hδ
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 ≤ y ^ (ρ - 1) := rpow_nonneg (le_of_lt hy) _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hy0, Real.norm_of_nonneg (exp_pos _).le,
      Real.norm_eq_abs]
    gcongr
    exact hδ _
  · exact integrableOn_rpow_mul_exp_neg_mul hρ (f := fun _ => B) measurable_const
      (M := |B|) fun _ _ => le_rfl
  · refine ae_restrict_of_ae ((Measure.ae_ne volume 1).mono fun y hy => ?_)
    have hx : rexp (-y) ≠ rexp (-1) := fun h => hy (by simpa using h)
    exact ((hlim _ hx).const_mul _).const_mul _

/-- The integral of the weight alone: `∫₀^∞ y^(ρ-1)·e^{-y} dy = Γ(ρ)` for `ρ > 0`. -/
theorem integral_rpow_mul_exp_neg (hρ : 0 < ρ) :
    ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * rexp (-y) = Gamma ρ := by
  have h := integral_rpow_mul_exp_neg_mul_pow hρ 0
  simpa using h

/-- Adding a constant `b` to `f` in `∫₀^∞ y^(ρ-1)·e^{-y}·f(e^{-y}) dy` adds `b·Γ(ρ)`, for `ρ > 0`
and a measurable `f` bounded on `[0, 1]`. -/
theorem integral_rpow_mul_exp_neg_mul_add (hρ : 0 < ρ) {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) (b : ℝ) :
    ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * (f (rexp (-y)) + b)) =
      (∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * f (rexp (-y)))) + b * Gamma ρ := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul hρ hf hM
  have h2 : IntegrableOn (fun y : ℝ => b * (y ^ (ρ - 1) * rexp (-y))) (Ioi 0) := by
    have := (integrableOn_rpow_mul_exp_neg_mul hρ (f := fun _ => (1 : ℝ)) measurable_const
      (M := 1) fun _ _ => by simp).const_mul b
    simp only [mul_one] at this
    exact this
  have heq : ∀ y : ℝ, y ^ (ρ - 1) * (rexp (-y) * (f (rexp (-y)) + b)) =
      y ^ (ρ - 1) * (rexp (-y) * f (rexp (-y))) + b * (y ^ (ρ - 1) * rexp (-y)) := by
    intro y; ring
  simp_rw [heq]
  rw [integral_add h1 h2, integral_const_mul, integral_rpow_mul_exp_neg hρ]

/-- **A polynomial above the step with integral close to `1/ρ`**: for `ρ > 0` and every `ε > 0`
there is a real polynomial `P` with `[e⁻¹ ≤ x] ≤ x·P(x)` on `[0, 1]` and
`∫₀^∞ y^(ρ-1)·e^{-y}·P(e^{-y}) dy < 1/ρ + ε`. -/
theorem exists_polynomial_step_le (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, (∀ x ∈ Icc (0 : ℝ) 1,
      (if rexp (-1) ≤ x then (1 : ℝ) else 0) ≤ x * P.eval x) ∧
      ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * P.eval (rexp (-y))) < 1 / ρ + ε := by
  set θ := rexp (-1) with hθ
  have hθ0 : 0 < θ := exp_pos _
  set F : ℝ → ℝ → ℝ := fun δ x => min 1 (max 0 ((x - θ + δ) / δ)) / max x (θ - δ) with hF
  have hcont : ∀ δ, 0 < δ → δ < θ → Continuous (F δ) := by
    intro δ hδ hδθ
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
    exact (lt_of_lt_of_le (by linarith) (le_max_right x (θ - δ))).ne'
  have hnum : ∀ δ x, 0 ≤ min 1 (max 0 ((x - θ + δ) / δ)) ∧ min 1 (max 0 ((x - θ + δ) / δ)) ≤ 1 :=
    fun δ x => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hF0 : ∀ δ, δ < θ → ∀ x, 0 ≤ F δ x := fun δ hδ x =>
    div_nonneg (hnum δ x).1 (le_trans (by linarith) (le_max_right _ _))
  have hFle : ∀ δ, δ ≤ θ / 2 → ∀ x, F δ x ≤ 2 / θ := by
    intro δ hδ x
    have hden : θ / 2 ≤ max x (θ - δ) := le_trans (by linarith) (le_max_right _ _)
    calc F δ x ≤ 1 / max x (θ - δ) :=
          div_le_div_of_nonneg_right (hnum δ x).2 (by linarith)
      _ ≤ 1 / (θ / 2) := one_div_le_one_div_of_le (by linarith) hden
      _ = 2 / θ := by ring
  have hFstep : ∀ δ, 0 < δ → ∀ x, θ ≤ x → F δ x = x⁻¹ := by
    intro δ hδ x hx
    have h1 : 1 ≤ (x - θ + δ) / δ := by rw [le_div_iff₀ hδ]; linarith
    simp only [hF]
    rw [max_eq_right (by linarith), min_eq_left h1, max_eq_left (by linarith), one_div]
  have hlim : Tendsto (fun δ => ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * F δ (rexp (-y))))
      (𝓝[>] 0) (𝓝 (1 / ρ)) := by
    have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ θ / 2 :=
      (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (θ / 2) from
        Ioo_mem_nhdsGT (by linarith)).mono fun δ h => ⟨h.1, h.2.le⟩
    refine tendsto_integral_of_tendsto_step hρ (B := 2 / θ) ?_ ?_ ?_
    · filter_upwards [hsmall] with δ hδ using (hcont δ hδ.1 (by linarith)).measurable
    · filter_upwards [hsmall] with δ hδ x
      rw [abs_of_nonneg (hF0 δ (by linarith) x)]
      exact hFle δ hδ.2 x
    · intro x hx
      by_cases hxθ : θ ≤ x
      · rw [if_pos hxθ]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ hδ using (hFstep δ hδ x hxθ).symm
      · rw [if_neg hxθ]
        refine tendsto_const_nhds.congr' ?_
        have hpos : 0 < θ - x := by linarith [lt_of_not_ge hxθ]
        filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
        have h0 : (x - θ + δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hδ.2])
          hδ.1.le
        simp only [hF]
        rw [max_eq_left h0, min_eq_right zero_le_one, zero_div]
  obtain ⟨δ, hδI, hδ0, hδθ⟩ := ((hlim.eventually (gt_mem_nhds (by linarith : 1 / ρ < 1 / ρ +
    ε / 2))).and (Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < θ / 2))).exists
  have hΓ := Gamma_pos_of_pos hρ
  set η := ε / (4 * Gamma ρ) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun x => F δ x + η)
    ((hcont δ hδ0 (by linarith)).add continuous_const).continuousOn η hη0
  have hPlo : ∀ x ∈ Icc (0 : ℝ) 1, F δ x < P.eval x := fun x hx => by
    have := (abs_lt.1 (hP x hx)).1; linarith
  have hPhi : ∀ x ∈ Icc (0 : ℝ) 1, P.eval x ≤ F δ x + 2 * η := fun x hx => by
    have := (abs_lt.1 (hP x hx)).2; linarith
  refine ⟨P, fun x hx => ?_, ?_⟩
  · by_cases hxθ : θ ≤ x
    · rw [if_pos hxθ]
      have hx0 : 0 < x := lt_of_lt_of_le hθ0 hxθ
      have := mul_lt_mul_of_pos_left (hPlo x hx) hx0
      rw [hFstep δ hδ0 x hxθ, mul_inv_cancel₀ hx0.ne'] at this
      exact this.le
    · rw [if_neg hxθ]
      exact mul_nonneg hx.1 ((hF0 δ (by linarith) x).trans (hPlo x hx).le)
  · have hFM : ∀ x ∈ Icc (0 : ℝ) 1, |F δ x| ≤ 2 / θ := fun x _ => by
      rw [abs_of_nonneg (hF0 δ (by linarith) x)]; exact hFle δ hδθ.le x
    have hmeasF := (hcont δ hδ0 (by linarith)).measurable
    have hPint := integrableOn_rpow_mul_exp_neg_mul hρ (f := fun x => P.eval x)
      (Polynomial.continuous P).measurable (M := ⨆ x : Icc (0 : ℝ) 1, |P.eval x|) fun x hx =>
        le_ciSup (f := fun x : Icc (0 : ℝ) 1 => |P.eval x.1|)
          (IsCompact.bddAbove_image isCompact_Icc
            (Polynomial.continuous P).abs.continuousOn |>.mono (by
              rintro _ ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩)) ⟨x, hx⟩
    have hRint : IntegrableOn (fun y : ℝ => y ^ (ρ - 1) * (rexp (-y) * (F δ (rexp (-y)) + 2 * η)))
        (Ioi 0) := integrableOn_rpow_mul_exp_neg_mul hρ (f := fun x => F δ x + 2 * η)
          (hmeasF.add_const _) (M := 2 / θ + 2 * η) fun x hx => by
            rw [abs_of_nonneg (by linarith [hF0 δ (by linarith) x])]
            linarith [hFle δ hδθ.le x]
    calc ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * P.eval (rexp (-y)))
        ≤ ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * (F δ (rexp (-y)) + 2 * η)) := by
          refine setIntegral_mono_on hPint hRint measurableSet_Ioi fun y hy => ?_
          have hx : rexp (-y) ∈ Icc (0 : ℝ) 1 :=
            ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt hy))⟩
          gcongr
          · exact rpow_nonneg (le_of_lt hy) _
          · exact hPhi _ hx
      _ = (∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * F δ (rexp (-y)))) +
            2 * η * Gamma ρ := integral_rpow_mul_exp_neg_mul_add hρ hmeasF hFM _
      _ < 1 / ρ + ε := by
          have h2 : 2 * η * Gamma ρ = ε / 2 := by
            rw [hη]
            field_simp
            ring
          linarith

/-- **A polynomial below the step with integral close to `1/ρ`**: for `ρ > 0` and every `ε > 0`
there is a real polynomial `P` with `x·P(x) ≤ [e⁻¹ ≤ x]` on `[0, 1]` and
`1/ρ - ε < ∫₀^∞ y^(ρ-1)·e^{-y}·P(e^{-y}) dy`. -/
theorem exists_polynomial_le_step (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, (∀ x ∈ Icc (0 : ℝ) 1,
      x * P.eval x ≤ if rexp (-1) ≤ x then (1 : ℝ) else 0) ∧
      1 / ρ - ε < ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * P.eval (rexp (-y))) := by
  set θ := rexp (-1) with hθ
  have hθ0 : 0 < θ := exp_pos _
  set F : ℝ → ℝ → ℝ := fun δ x => min 1 (max 0 ((x - θ) / δ)) / max x θ with hF
  have hden : ∀ x, θ ≤ max x θ := fun x => le_max_right _ _
  have hcont : ∀ δ, 0 < δ → Continuous (F δ) := by
    intro δ hδ
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
    exact (lt_of_lt_of_le hθ0 (hden x)).ne'
  have hnum : ∀ δ x, 0 ≤ min 1 (max 0 ((x - θ) / δ)) ∧ min 1 (max 0 ((x - θ) / δ)) ≤ 1 :=
    fun δ x => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hF0 : ∀ δ x, 0 ≤ F δ x := fun δ x =>
    div_nonneg (hnum δ x).1 (hθ0.le.trans (hden x))
  have hFle : ∀ δ x, F δ x ≤ 1 / θ := fun δ x =>
    (div_le_div_of_nonneg_right (hnum δ x).2 (hθ0.le.trans (hden x))).trans
      (one_div_le_one_div_of_le hθ0 (hden x))
  have hFbelow : ∀ δ, 0 < δ → ∀ x, x < θ → F δ x = 0 := by
    intro δ hδ x hx
    have h0 : (x - θ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp only [hF]
    rw [max_eq_left h0, min_eq_right zero_le_one, zero_div]
  have hFabove : ∀ δ x, θ ≤ x → F δ x ≤ x⁻¹ := by
    intro δ x hx
    simp only [hF]
    rw [max_eq_left hx]
    exact (div_le_div_of_nonneg_right (hnum δ x).2 (hθ0.le.trans hx)).trans_eq (one_div x)
  have hlim : Tendsto (fun δ => ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * F δ (rexp (-y))))
      (𝓝[>] 0) (𝓝 (1 / ρ)) := by
    refine tendsto_integral_of_tendsto_step hρ (B := 1 / θ) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using (hcont δ hδ).measurable
    · exact Eventually.of_forall fun δ x => by
        rw [abs_of_nonneg (hF0 δ x)]; exact hFle δ x
    · intro x hx
      by_cases hxθ : θ ≤ x
      · rw [if_pos hxθ]
        refine tendsto_const_nhds.congr' ?_
        have hpos : 0 < x - θ := lt_of_le_of_ne (sub_nonneg.2 hxθ) (fun h => hx (by linarith))
        filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
        have h1 : 1 ≤ (x - θ) / δ := by rw [le_div_iff₀ hδ.1]; linarith [hδ.2]
        simp only [hF]
        rw [max_eq_right (by linarith), min_eq_left h1, max_eq_left hxθ, one_div]
      · rw [if_neg hxθ]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact (hFbelow δ hδ x (lt_of_not_ge hxθ)).symm
  obtain ⟨δ, hδI, hδ0⟩ := ((hlim.eventually (lt_mem_nhds (by linarith : 1 / ρ - ε / 2 < 1 / ρ))).and
    self_mem_nhdsWithin).exists
  have hΓ := Gamma_pos_of_pos hρ
  set η := ε / (4 * Gamma ρ) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun x => F δ x - η)
    ((hcont δ hδ0).sub continuous_const).continuousOn η hη0
  have hPhi : ∀ x ∈ Icc (0 : ℝ) 1, P.eval x < F δ x := fun x hx => by
    have := (abs_lt.1 (hP x hx)).2; linarith
  have hPlo : ∀ x ∈ Icc (0 : ℝ) 1, F δ x - 2 * η ≤ P.eval x := fun x hx => by
    have := (abs_lt.1 (hP x hx)).1; linarith
  refine ⟨P, fun x hx => ?_, ?_⟩
  · by_cases hxθ : θ ≤ x
    · rw [if_pos hxθ]
      have hx0 : 0 < x := lt_of_lt_of_le hθ0 hxθ
      calc x * P.eval x ≤ x * x⁻¹ :=
            mul_le_mul_of_nonneg_left ((hPhi x hx).le.trans (hFabove δ x hxθ)) hx.1
        _ = 1 := mul_inv_cancel₀ hx0.ne'
    · rw [if_neg hxθ]
      have := mul_le_mul_of_nonneg_left (hPhi x hx).le hx.1
      rwa [hFbelow δ hδ0 x (lt_of_not_ge hxθ), mul_zero] at this
  · have hFM : ∀ x ∈ Icc (0 : ℝ) 1, |F δ x| ≤ 1 / θ := fun x _ => by
      rw [abs_of_nonneg (hF0 δ x)]; exact hFle δ x
    have hmeasF := (hcont δ hδ0).measurable
    have hPint := integrableOn_rpow_mul_exp_neg_mul hρ (f := fun x => P.eval x)
      (Polynomial.continuous P).measurable (M := ⨆ x : Icc (0 : ℝ) 1, |P.eval x|) fun x hx =>
        le_ciSup (f := fun x : Icc (0 : ℝ) 1 => |P.eval x.1|)
          (IsCompact.bddAbove_image isCompact_Icc
            (Polynomial.continuous P).abs.continuousOn |>.mono (by
              rintro _ ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩)) ⟨x, hx⟩
    have hRint : IntegrableOn
        (fun y : ℝ => y ^ (ρ - 1) * (rexp (-y) * (F δ (rexp (-y)) + -(2 * η)))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul hρ (f := fun x => F δ x + -(2 * η))
        (hmeasF.add_const _) (M := 1 / θ + 2 * η) fun x hx => by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (hF0 δ x), abs_neg, abs_of_pos (by positivity)]
          linarith [hFle δ x]
    calc 1 / ρ - ε
        < (∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * F δ (rexp (-y)))) +
            -(2 * η) * Gamma ρ := by
          have h2 : 2 * η * Gamma ρ = ε / 2 := by
            rw [hη]
            field_simp
            ring
          linarith
      _ = ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * (F δ (rexp (-y)) + -(2 * η))) :=
          (integral_rpow_mul_exp_neg_mul_add hρ hmeasF hFM _).symm
      _ ≤ ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) * (rexp (-y) * P.eval (rexp (-y))) := by
          refine setIntegral_mono_on hRint hPint measurableSet_Ioi fun y hy => ?_
          have hx : rexp (-y) ∈ Icc (0 : ℝ) 1 :=
            ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt hy))⟩
          gcongr
          · exact rpow_nonneg (le_of_lt hy) _
          · linarith [hPlo _ hx]

/-- The series `Σ aₙ sⁿ P(sⁿ)` converges at `s ∈ [0, 1)` where `Σ aₙ sⁿ` converges throughout. -/
theorem summable_mul_eval (hsum : ∀ s, 0 ≤ s → s < 1 → Summable fun n => a n * s ^ n) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (P : Polynomial ℝ) :
    Summable fun n => a n * (s ^ n * P.eval (s ^ n)) := by
  have hsk : ∀ k : ℕ, Summable fun n => P.coeff k * (a n * (s ^ n) ^ (k + 1)) := fun k => by
    have := hsum (s ^ (k + 1)) (pow_nonneg hs0 _) (pow_lt_one₀ hs0 hs1 (Nat.succ_ne_zero k))
    exact (by simpa only [← pow_mul, mul_comm (k + 1)] using this : Summable
      fun n => a n * (s ^ n) ^ (k + 1)).mul_left _
  refine (summable_sum (s := Finset.range (P.natDegree + 1)) fun k _ => hsk k).congr
    fun n => ?_
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `e^{-1/N} → 1` from below. -/
theorem tendsto_exp_neg_inv_natCast : Tendsto (fun N : ℕ => rexp (-(N : ℝ)⁻¹)) atTop (𝓝[<] 1) := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((continuous_exp.comp continuous_neg).tendsto 0).comp
      (tendsto_nhdsWithin_iff.1 ht).1
    simpa [Function.comp_def] using this
  · filter_upwards [(tendsto_nhdsWithin_iff.1 ht).2] with N hN
    exact exp_lt_one_iff.2 (neg_lt_zero.2 hN)

/-- `N (1 - e^{-1/N}) → 1`. -/
theorem tendsto_natCast_mul_one_sub_exp_neg_inv :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - rexp (-(N : ℝ)⁻¹))) atTop (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - rexp (-t)) 1 0 := by
    have := ((hasDerivAt_neg 0).exp).const_sub 1
    simpa using this
  have hslope := hd.tendsto_slope_zero_right
  have ht : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  refine (hslope.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp [smul_eq_mul]

/-- **Karamata's Tauberian theorem at a power.** Let `aₙ ≥ 0`, let `Σ aₙ sⁿ` converge for
`s ∈ [0, 1)`, and let `(1-s)^ρ Σ aₙ sⁿ → c` as `s ↑ 1`, for some `ρ > 0`. Then
`(a₀ + ⋯ + a_N) / N^ρ → c / Γ(ρ + 1)`. -/
theorem tendsto_sum_range_div_rpow (hρ : 0 < ρ) (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ s, 0 ≤ s → s < 1 → Summable fun n => a n * s ^ n)
    (h : Tendsto (fun s => (1 - s) ^ ρ * ∑' n, a n * s ^ n) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (N + 1), a k) / (N : ℝ) ^ ρ) atTop
      (𝓝 (c / Gamma (ρ + 1))) := by
  have hΓ := Gamma_pos_of_pos hρ
  have hc : 0 ≤ c := by
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_mem_Ico_nhdsLT] with s hs
    exact mul_nonneg (rpow_nonneg (by linarith [hs.2]) _)
      (tsum_nonneg fun n => mul_nonneg (ha n) (pow_nonneg hs.1 n))
  set θ := rexp (-1) with hθ
  set sN : ℕ → ℝ := fun N => rexp (-(N : ℝ)⁻¹) with hsN
  set κ : ℕ → ℝ := fun N => ((N : ℝ) * (1 - sN N)) ^ (-ρ) with hκ
  have hκlim : Tendsto κ atTop (𝓝 1) := by
    have := tendsto_natCast_mul_one_sub_exp_neg_inv.rpow_const (p := -ρ) (Or.inl one_ne_zero)
    simpa [one_rpow] using this
  have hsN0 : ∀ N, 0 ≤ sN N := fun N => (exp_pos _).le
  have hsN1 : ∀ N : ℕ, 1 ≤ N → sN N < 1 := fun N hN =>
    exp_lt_one_iff.2 (neg_lt_zero.2 (inv_pos.2 (by exact_mod_cast hN)))
  -- the limit along `sN` of a polynomial functional
  have hP : ∀ P : Polynomial ℝ, Tendsto (fun N : ℕ => κ N * ((1 - sN N) ^ ρ *
      ∑' n, a n * (sN N ^ n * P.eval (sN N ^ n)))) atTop
      (𝓝 (c / Gamma ρ * ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) *
        (rexp (-y) * P.eval (rexp (-y))))) := by
    intro P
    have h1 := (tendsto_mul_tsum_mul_eval hsum h P).comp tendsto_exp_neg_inv_natCast
    rw [integral_rpow_mul_exp_neg_mul_eval hρ P, show ∀ S : ℝ, c / Gamma ρ * (Gamma ρ * S) =
      1 * (c * S) from fun S => by field_simp]
    exact hκlim.mul h1
  -- the partial sum as the step functional
  have hstep : ∀ N : ℕ, 1 ≤ N → (∑ k ∈ Finset.range (N + 1), a k) / (N : ℝ) ^ ρ =
      κ N * ((1 - sN N) ^ ρ * ∑' n, a n * (if θ ≤ sN N ^ n then (1 : ℝ) else 0)) := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hind : ∀ n : ℕ, (θ ≤ sN N ^ n ↔ n ∈ Finset.range (N + 1)) := by
      intro n
      rw [hθ, hsN, ← exp_nat_mul, exp_le_exp, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · intro h'
        have : (n : ℝ) * (N : ℝ)⁻¹ ≤ 1 := by linarith
        rw [← div_eq_mul_inv, div_le_one hN0] at this
        exact_mod_cast this
      · intro h'
        have : (n : ℝ) ≤ N := by exact_mod_cast h'
        have : (n : ℝ) * (N : ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hN0]; exact this
        linarith
    have htsum : ∑' n, a n * (if θ ≤ sN N ^ n then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.range (N + 1), a k := by
      rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => by
        rw [if_neg (fun h' => hn ((hind n).1 h')), mul_zero]]
      exact Finset.sum_congr rfl fun n hn => by rw [if_pos ((hind n).2 hn), mul_one]
    rw [htsum, ← mul_assoc]
    have h1s : 0 < 1 - sN N := by linarith [hsN1 N hN]
    rw [hκ]
    dsimp only
    rw [mul_rpow hN0.le h1s.le, rpow_neg hN0.le, rpow_neg h1s.le]
    have h1 := (rpow_pos_of_pos h1s ρ).ne'
    have h2 := (rpow_pos_of_pos hN0 ρ).ne'
    field_simp
  -- comparison of the step functional with polynomial functionals
  have hcmp : ∀ (P : Polynomial ℝ) (N : ℕ), 1 ≤ N →
      (∀ x ∈ Icc (0 : ℝ) 1, (if θ ≤ x then (1 : ℝ) else 0) ≤ x * P.eval x) →
      (∑ k ∈ Finset.range (N + 1), a k) / (N : ℝ) ^ ρ ≤
        κ N * ((1 - sN N) ^ ρ * ∑' n, a n * (sN N ^ n * P.eval (sN N ^ n))) := by
    intro P N hN hPx
    rw [hstep N hN]
    have hx : ∀ n, sN N ^ n ∈ Icc (0 : ℝ) 1 := fun n =>
      ⟨pow_nonneg (hsN0 N) n, pow_le_one₀ (hsN0 N) (hsN1 N hN).le⟩
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg
      (by linarith [hsN1 N hN]) _)) (rpow_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (by linarith [hsN1 N hN])) _)
    refine Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hPx _ (hx n)) (ha n)) ?_
      (summable_mul_eval hsum (hsN0 N) (hsN1 N hN) P)
    exact summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => by
      rw [if_neg, mul_zero]
      intro h'
      have : (n : ℝ) * (N : ℝ)⁻¹ ≤ 1 := by
        have := exp_le_exp.1 ((exp_nat_mul _ n).trans_ge h')
        linarith
      rw [← div_eq_mul_inv, div_le_one (by exact_mod_cast hN)] at this
      exact hn (Finset.mem_range.2 (Nat.lt_succ_of_le (by exact_mod_cast this)))
  have hcmp' : ∀ (P : Polynomial ℝ) (N : ℕ), 1 ≤ N →
      (∀ x ∈ Icc (0 : ℝ) 1, x * P.eval x ≤ if θ ≤ x then (1 : ℝ) else 0) →
      κ N * ((1 - sN N) ^ ρ * ∑' n, a n * (sN N ^ n * P.eval (sN N ^ n))) ≤
        (∑ k ∈ Finset.range (N + 1), a k) / (N : ℝ) ^ ρ := by
    intro P N hN hPx
    rw [hstep N hN]
    have hx : ∀ n, sN N ^ n ∈ Icc (0 : ℝ) 1 := fun n =>
      ⟨pow_nonneg (hsN0 N) n, pow_le_one₀ (hsN0 N) (hsN1 N hN).le⟩
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg
      (by linarith [hsN1 N hN]) _)) (rpow_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (by linarith [hsN1 N hN])) _)
    refine Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hPx _ (hx n)) (ha n))
      (summable_mul_eval hsum (hsN0 N) (hsN1 N hN) P) ?_
    exact summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => by
      rw [if_neg, mul_zero]
      intro h'
      have : (n : ℝ) * (N : ℝ)⁻¹ ≤ 1 := by
        have := exp_le_exp.1 ((exp_nat_mul _ n).trans_ge h')
        linarith
      rw [← div_eq_mul_inv, div_le_one (by exact_mod_cast hN)] at this
      exact hn (Finset.mem_range.2 (Nat.lt_succ_of_le (by exact_mod_cast this)))
  have htarget : c / Gamma (ρ + 1) = c / Gamma ρ * (1 / ρ) := by
    rw [Gamma_add_one hρ.ne']
    field_simp
  have hcΓ : 0 ≤ c / Gamma ρ := div_nonneg hc hΓ.le
  rw [htarget]
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · set ε := (c / Gamma ρ * (1 / ρ) - l) / (c / Gamma ρ + 1) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    obtain ⟨P, hPx, hPI⟩ := exists_polynomial_le_step hρ hε0
    have hlt : l < c / Gamma ρ * ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) *
        (rexp (-y) * P.eval (rexp (-y))) := by
      have h1 : c / Gamma ρ * (1 / ρ - ε) ≤ c / Gamma ρ * ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) *
          (rexp (-y) * P.eval (rexp (-y))) := mul_le_mul_of_nonneg_left hPI.le hcΓ
      have h2 : c / Gamma ρ * ε < c / Gamma ρ * (1 / ρ) - l := by
        rw [hε, mul_div_assoc']
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      nlinarith
    filter_upwards [(hP P).eventually (lt_mem_nhds hlt), eventually_ge_atTop 1] with N hN h1
    exact lt_of_lt_of_le hN (hcmp' P N h1 hPx)
  · set ε := (u - c / Gamma ρ * (1 / ρ)) / (c / Gamma ρ + 1) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    obtain ⟨P, hPx, hPI⟩ := exists_polynomial_step_le hρ hε0
    have hlt : c / Gamma ρ * ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) *
        (rexp (-y) * P.eval (rexp (-y))) < u := by
      have h1 : c / Gamma ρ * ∫ y in Ioi (0 : ℝ), y ^ (ρ - 1) *
          (rexp (-y) * P.eval (rexp (-y))) ≤ c / Gamma ρ * (1 / ρ + ε) :=
        mul_le_mul_of_nonneg_left hPI.le hcΓ
      have h2 : c / Gamma ρ * ε < u - c / Gamma ρ * (1 / ρ) := by
        rw [hε, mul_div_assoc']
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      nlinarith
    filter_upwards [(hP P).eventually (gt_mem_nhds hlt), eventually_ge_atTop 1] with N hN h1
    exact lt_of_le_of_lt (hcmp P N h1 hPx) hN

/-- The difference quotient of `x ↦ x^ρ` at `1`: `(x^ρ - 1)/(x - 1) → ρ` as `x → 1`, `x ≠ 1`. -/
theorem tendsto_rpow_sub_one_div_sub_one (ρ : ℝ) :
    Tendsto (fun x : ℝ => (x ^ ρ - 1) / (x - 1)) (𝓝[≠] 1) (𝓝 ρ) := by
  have h := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_rpow_const (p := ρ) (x := 1)
    (Or.inl one_ne_zero))
  rw [one_rpow, mul_one] at h
  refine h.congr fun x => ?_
  rw [slope_def_field, one_rpow]

/-- **The lower difference bound** for an antitone sequence: with `A N = a₀ + ⋯ + a_N` and
`1 ≤ N < M`, `N^(1-ρ) a_N ≥ ((A M / M^ρ)(M/N)^ρ - A N / N^ρ) / (M/N - 1)`. -/
theorem div_le_rpow_mul_of_antitone (hanti : Antitone a) {N M : ℕ} (hN : 1 ≤ N) (hNM : N < M) :
    ((∑ k ∈ Finset.range (M + 1), a k) / (M : ℝ) ^ ρ * ((M : ℝ) / N) ^ ρ -
        (∑ k ∈ Finset.range (N + 1), a k) / (N : ℝ) ^ ρ) / ((M : ℝ) / N - 1) ≤
      (N : ℝ) ^ (1 - ρ) * a N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le N) hNM)
  have hMN : (N : ℝ) < M := by exact_mod_cast hNM
  have hsub : (∑ k ∈ Finset.range (M + 1), a k) - ∑ k ∈ Finset.range (N + 1), a k ≤
      ((M : ℝ) - N) * a N := by
    rw [← Finset.sum_Ico_eq_sub _ (by omega : N + 1 ≤ M + 1)]
    refine (Finset.sum_le_card_nsmul _ _ (a N) fun k hk => hanti
      (by simp at hk; omega)).trans_eq ?_
    rw [Nat.card_Ico, nsmul_eq_mul]
    congr 1
    rw [show M + 1 - (N + 1) = M - N by omega, Nat.cast_sub hNM.le]
  have hρN := rpow_pos_of_pos hN0 ρ
  have hρM := rpow_pos_of_pos hM0 ρ
  rw [div_rpow hM0.le hN0.le, rpow_sub hN0, rpow_one]
  have hden : 0 < (M : ℝ) / N - 1 := by rw [sub_pos, one_lt_div hN0]; exact hMN
  rw [div_le_iff₀ hden]
  have key : ((∑ k ∈ Finset.range (M + 1), a k) / (M : ℝ) ^ ρ * ((M : ℝ) ^ ρ / (N : ℝ) ^ ρ) -
      (∑ k ∈ Finset.range (N + 1), a k) / (N : ℝ) ^ ρ) =
      ((∑ k ∈ Finset.range (M + 1), a k) - ∑ k ∈ Finset.range (N + 1), a k) / (N : ℝ) ^ ρ := by
    field_simp
  rw [key, div_le_iff₀ hρN]
  calc _ ≤ ((M : ℝ) - N) * a N := hsub
    _ = _ := by field_simp

/-- **The upper difference bound** for an antitone sequence: with `A N = a₀ + ⋯ + a_N` and
`1 ≤ M < N`, `N^(1-ρ) a_N ≤ (A N / N^ρ - (A M / M^ρ)(M/N)^ρ) / (1 - M/N)`. -/
theorem rpow_mul_le_div_of_antitone (hanti : Antitone a) {N M : ℕ} (hM : 1 ≤ M) (hMN : M < N) :
    (N : ℝ) ^ (1 - ρ) * a N ≤
      ((∑ k ∈ Finset.range (N + 1), a k) / (N : ℝ) ^ ρ -
        (∑ k ∈ Finset.range (M + 1), a k) / (M : ℝ) ^ ρ * ((M : ℝ) / N) ^ ρ) /
        (1 - (M : ℝ) / N) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le M) hMN)
  have hMN' : (M : ℝ) < N := by exact_mod_cast hMN
  have hsub : ((N : ℝ) - M) * a N ≤
      (∑ k ∈ Finset.range (N + 1), a k) - ∑ k ∈ Finset.range (M + 1), a k := by
    rw [← Finset.sum_Ico_eq_sub _ (by omega : M + 1 ≤ N + 1)]
    refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum _ _ (a N) fun k hk => hanti
      (by simp at hk; omega))
    rw [Nat.card_Ico, nsmul_eq_mul]
    congr 1
    rw [show N + 1 - (M + 1) = N - M by omega, Nat.cast_sub hMN.le]
  have hρN := rpow_pos_of_pos hN0 ρ
  have hρM := rpow_pos_of_pos hM0 ρ
  rw [div_rpow hM0.le hN0.le, rpow_sub hN0, rpow_one]
  have hden : 0 < 1 - (M : ℝ) / N := by rw [sub_pos, div_lt_one hN0]; exact hMN'
  rw [le_div_iff₀ hden]
  have key : ((∑ k ∈ Finset.range (N + 1), a k) / (N : ℝ) ^ ρ -
      (∑ k ∈ Finset.range (M + 1), a k) / (M : ℝ) ^ ρ * ((M : ℝ) ^ ρ / (N : ℝ) ^ ρ)) =
      ((∑ k ∈ Finset.range (N + 1), a k) - ∑ k ∈ Finset.range (M + 1), a k) / (N : ℝ) ^ ρ := by
    field_simp
  rw [key, le_div_iff₀ hρN]
  calc _ = ((N : ℝ) - M) * a N := by field_simp
    _ ≤ _ := hsub

/-- **The monotone density theorem**: for an antitone sequence `a` and every real `ρ`, if
`(a₀ + ⋯ + a_N) / N^ρ → C` then `N^(1-ρ) a_N → ρ C`. -/
theorem tendsto_rpow_mul_of_antitone (hanti : Antitone a) {C : ℝ}
    (h : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (N + 1), a k) / (N : ℝ) ^ ρ) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - ρ) * a N) atTop (𝓝 (ρ * C)) := by
  set f : ℕ → ℝ := fun N => (∑ k ∈ Finset.range (N + 1), a k) / (N : ℝ) ^ ρ with hf
  have hg := tendsto_rpow_sub_one_div_sub_one ρ
  -- along `M = ⌊λ N⌋₊` the bounds converge
  have hbound : ∀ lam : ℝ, 0 < lam → lam ≠ 1 →
      Tendsto (fun N : ℕ => (f ⌊lam * N⌋₊ * ((⌊lam * N⌋₊ : ℝ) / N) ^ ρ - f N) /
        ((⌊lam * N⌋₊ : ℝ) / N - 1)) atTop (𝓝 (C * ((lam ^ ρ - 1) / (lam - 1)))) := by
    intro lam hlam hlam1
    have hratio : Tendsto (fun N : ℕ => (⌊lam * N⌋₊ : ℝ) / N) atTop (𝓝 lam) :=
      (tendsto_nat_floor_mul_div_atTop hlam.le).comp tendsto_natCast_atTop_atTop
    have hM : Tendsto (fun N : ℕ => ⌊lam * N⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop).const_mul_atTop hlam)
    have hfM := h.comp hM
    have := ((hfM.mul (hratio.rpow_const (p := ρ) (Or.inl hlam.ne'))).sub h).div
      (hratio.sub_const 1) (sub_ne_zero.2 hlam1)
    rw [show C * ((lam ^ ρ - 1) / (lam - 1)) = (C * lam ^ ρ - C) / (lam - 1) by ring]
    exact this
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · -- a ratio `λ > 1` with `C (λ^ρ - 1)/(λ - 1) > l`
    have hev : ∀ᶠ lam in 𝓝[>] (1 : ℝ), l < C * ((lam ^ ρ - 1) / (lam - 1)) := by
      have := ((hg.mono_left (nhdsGT_le_nhdsNE 1)).const_mul C).eventually (lt_mem_nhds
        (by rwa [mul_comm] at hl))
      exact this
    obtain ⟨lam, hl', hlam⟩ := (hev.and self_mem_nhdsWithin).exists
    have hlam' : (1 : ℝ) < lam := hlam
    filter_upwards [(hbound lam (by linarith) hlam'.ne').eventually (lt_mem_nhds hl'),
      eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hlam')
        ).eventually_ge_atTop 1] with N hN hN1 hNl
    refine lt_of_lt_of_le hN (div_le_rpow_mul_of_antitone hanti hN1 ?_)
    have : (N : ℝ) + 1 ≤ lam * N := by linarith
    have h2 : ((N + 1 : ℕ) : ℝ) ≤ lam * N := by push_cast; exact this
    exact Nat.lt_of_succ_le (Nat.le_floor h2)
  · have hev : ∀ᶠ lam in 𝓝[<] (1 : ℝ), C * ((lam ^ ρ - 1) / (lam - 1)) < u := by
      have := ((hg.mono_left (nhdsLT_le_nhdsNE 1)).const_mul C).eventually (gt_mem_nhds
        (by rwa [mul_comm] at hu))
      exact this
    obtain ⟨lam, hu', hlam0, hlam⟩ := (hev.and ((Ioo_mem_nhdsLT (by norm_num :
      (0 : ℝ) < 1)))).exists
    filter_upwards [(hbound lam hlam0 hlam.ne).eventually (gt_mem_nhds hu'),
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hlam)).eventually_ge_atTop 1,
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hlam0).eventually_ge_atTop 1]
      with N hN hNl hlN
    have hM1 : 1 ≤ ⌊lam * N⌋₊ := Nat.le_floor (by simpa using hlN)
    have hMN : ⌊lam * N⌋₊ < N := by
      have h1 : (⌊lam * N⌋₊ : ℝ) ≤ lam * N := Nat.floor_le (by positivity)
      have h2 : lam * N < N := by nlinarith
      exact_mod_cast h1.trans_lt h2
    refine lt_of_le_of_lt (rpow_mul_le_div_of_antitone hanti hM1 hMN) (lt_of_eq_of_lt ?_ hN)
    have hden : (1 : ℝ) - (⌊lam * N⌋₊ : ℝ) / N ≠ 0 := by
      have hN0 : (0 : ℝ) < N := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hMN
      rw [sub_ne_zero]
      intro h'
      rw [eq_div_iff hN0.ne', one_mul] at h'
      exact absurd h' (by exact_mod_cast hMN.ne')
    have hden' : (⌊lam * N⌋₊ : ℝ) / N - 1 ≠ 0 := fun h' => hden (by linarith)
    rw [div_eq_div_iff hden hden', hf]
    ring

/-- **Karamata's theorem for an antitone sequence.** Let `a` be nonnegative and antitone, let
`Σ aₙ sⁿ` converge for `s ∈ [0, 1)`, and let `(1-s)^ρ Σ aₙ sⁿ → c` as `s ↑ 1`, for some `ρ > 0`.
Then `N^(1-ρ) a_N → c / Γ(ρ)`. -/
theorem tendsto_rpow_mul_of_tendsto_mul_tsum (hρ : 0 < ρ) (ha : ∀ n, 0 ≤ a n)
    (hanti : Antitone a) (hsum : ∀ s, 0 ≤ s → s < 1 → Summable fun n => a n * s ^ n)
    (h : Tendsto (fun s => (1 - s) ^ ρ * ∑' n, a n * s ^ n) (𝓝[<] 1) (𝓝 c)) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - ρ) * a N) atTop (𝓝 (c / Gamma ρ)) := by
  have := tendsto_rpow_mul_of_antitone hanti (tendsto_sum_range_div_rpow hρ ha hsum h)
  rwa [Gamma_add_one hρ.ne', mul_div_assoc', mul_div_mul_left _ _ hρ.ne'] at this

end Tauberian

end
