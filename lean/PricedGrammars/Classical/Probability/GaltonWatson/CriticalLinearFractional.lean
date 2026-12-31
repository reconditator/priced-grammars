/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PricedGrammars.Classical.Probability.GaltonWatson.ProbGenFun
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import PricedGrammars.Classical.Probability.PMFIntegral

/-!
# The critical linear fractional offspring law

For `a ≥ 0` the critical linear fractional law on `ℕ` has the mass `a/(1 + a)` at `0` and the mass
`a^(k−1)/(1 + a)^(k+1)` at `k ≥ 1`. Its generating function is
`f_a(s) = 1 − (1 − s)/(1 + a(1 − s))`, its mean is one and its variance `2a`. In the
variable `v = 1 − s` the generating function is the step `v ↦ v/(1 + a·v)`, that is
`1/v ↦ 1/v + a`: it adds `a` to the reciprocal.

## Main definitions

* `GaltonWatson.criticalLinearFractionalMass` — the masses, as real numbers.
* `GaltonWatson.criticalLinearFractional` — the law, as a probability mass function on `ℕ`.

## Main results

* `GaltonWatson.hasSum_criticalLinearFractionalMass_mul_pow`,
  `GaltonWatson.genFun_criticalLinearFractionalMass` — the generating function, for `|s| ≤ 1`.
* `GaltonWatson.hasSum_criticalLinearFractionalMass` — the masses sum to one.
* `GaltonWatson.integral_criticalLinearFractional`,
  `GaltonWatson.variance_criticalLinearFractional` — the mean is one and the variance is `2a`.
* `GaltonWatson.tsum_criticalLinearFractional_mul_pow_add` — at `a = γ/c`, `c > 0`, if `s + c/x = 1`
  in `[0, ∞]` then `f_a(s) + c/(γ + x) = 1`: the generating function at a complement.

## Modeling decisions

* The masses are defined for every real `a`; the statements ask `a ≥ 0`, and the law takes `a` in
  `ℝ≥0`. At `a = 0` it is the point mass at `1`.

## Scope

* The offspring law only: no branching process is built here, and its iterates are not computed.

## References

* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, ch. I.4 (the linear fractional
  case).

## Tags

branching process, linear fractional law, critical, generating function, variance
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace GaltonWatson

/-- **The critical linear fractional offspring law** at `a ≥ 0`: the mass `a/(1 + a)` at `0` and
the mass `a^(k−1)/(1 + a)^(k+1)` at `k ≥ 1`. -/
def criticalLinearFractionalMass (a : ℝ) : ℕ → ℝ
  | 0 => a / (1 + a)
  | k + 1 => a ^ k / (1 + a) ^ (k + 2)

theorem criticalLinearFractionalMass_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ criticalLinearFractionalMass a k := by
  cases k <;> simp only [criticalLinearFractionalMass] <;> positivity

/-- The masses from `1` on are a geometric sequence. Here `0 ≤ a`. -/
theorem criticalLinearFractionalMass_succ {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    criticalLinearFractionalMass a (k + 1) = ((1 + a) ^ 2)⁻¹ * (a / (1 + a)) ^ k := by
  have h : 0 < 1 + a := by linarith
  rw [criticalLinearFractionalMass, div_pow, pow_add]
  field_simp

/-- **The generating function of the critical linear fractional law**, as a series:
`Σ_k f_a(k)·s^k = 1 − (1 − s)/(1 + a·(1 − s))` for `|s| ≤ 1`. Here `0 ≤ a`. -/
theorem hasSum_criticalLinearFractionalMass_mul_pow {a s : ℝ} (ha : 0 ≤ a) (hs : |s| ≤ 1) :
    HasSum (fun k => criticalLinearFractionalMass a k * s ^ k)
      (1 - (1 - s) / (1 + a * (1 - s))) := by
  have h : 0 < 1 + a := by linarith
  have hs1 : s ≤ 1 := (le_abs_self s).trans hs
  have hd : 0 < 1 + a * (1 - s) := by
    have := mul_nonneg ha (sub_nonneg.2 hs1); linarith
  have hr : ‖a / (1 + a) * s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg ha h.le)]
    calc a / (1 + a) * |s| ≤ a / (1 + a) * 1 := by gcongr
      _ < 1 := by rw [mul_one, div_lt_one h]; linarith
  rw [← hasSum_nat_add_iff' 1]
  have hg := (hasSum_geometric_of_norm_lt_one hr).mul_left (((1 + a) ^ 2)⁻¹ * s)
  have hd' : 1 - a / (1 + a) * s ≠ 0 := by
    have : 1 - a / (1 + a) * s = (1 + a * (1 - s)) / (1 + a) := by field_simp; ring
    rw [this]; exact (div_pos hd h).ne'
  convert! hg using 1
  · funext k
    rw [criticalLinearFractionalMass_succ ha, mul_pow]; ring
  · have e : 1 - a / (1 + a) * s = (1 + a * (1 - s)) / (1 + a) := by field_simp; ring
    have hd'' := hd.ne'
    rw [e]
    simp only [Finset.sum_range_one, criticalLinearFractionalMass, pow_zero, mul_one]
    generalize hD : 1 + a * (1 - s) = D at *
    field_simp
    linear_combination -hD

/-- The generating function of the critical linear fractional law:
`f_a(s) = 1 − (1 − s)/(1 + a·(1 − s))` for `|s| ≤ 1`. Here `0 ≤ a`. -/
theorem genFun_criticalLinearFractionalMass {a s : ℝ} (ha : 0 ≤ a) (hs : |s| ≤ 1) :
    genFun (criticalLinearFractionalMass a) s = 1 - (1 - s) / (1 + a * (1 - s)) :=
  (hasSum_criticalLinearFractionalMass_mul_pow ha hs).tsum_eq

/-- The masses of the critical linear fractional law sum to one. Here `0 ≤ a`. -/
theorem hasSum_criticalLinearFractionalMass {a : ℝ} (ha : 0 ≤ a) :
    HasSum (criticalLinearFractionalMass a) 1 := by
  simpa using hasSum_criticalLinearFractionalMass_mul_pow ha (s := 1) (by simp)

/-- **The mean is one**: `Σ_k k·f_a(k) = 1`. Here `0 ≤ a`. -/
theorem hasSum_mul_criticalLinearFractionalMass {a : ℝ} (ha : 0 ≤ a) :
    HasSum (fun k : ℕ => (k : ℝ) * criticalLinearFractionalMass a k) 1 := by
  have h : 0 < 1 + a := by linarith
  have hr : ‖a / (1 + a)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha h.le), div_lt_one h]; linarith
  have e : 1 - a / (1 + a) = 1 / (1 + a) := by field_simp; ring
  rw [← hasSum_nat_add_iff' 1]
  have hg := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).mul_left ((1 + a) ^ 2)⁻¹
  convert! hg using 1
  · funext k
    rw [criticalLinearFractionalMass_succ ha, Nat.choose_one_right]; ring
  · rw [e]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, one_div, inv_pow, inv_inv]
    exact (inv_mul_cancel₀ (pow_pos h 2).ne').symm

/-- **The second moment**: `Σ_k k²·f_a(k) = 1 + 2a`. Here `0 ≤ a`. -/
theorem hasSum_sq_mul_criticalLinearFractionalMass {a : ℝ} (ha : 0 ≤ a) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * criticalLinearFractionalMass a k) (1 + 2 * a) := by
  have h : 0 < 1 + a := by linarith
  have hr : ‖a / (1 + a)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha h.le), div_lt_one h]; linarith
  have e : 1 - a / (1 + a) = 1 / (1 + a) := by field_simp; ring
  rw [← hasSum_nat_add_iff' 1]
  have hg := (((hasSum_choose_mul_geometric_of_norm_lt_one 2 hr).mul_left 2).sub
    (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr)).mul_left ((1 + a) ^ 2)⁻¹
  convert! hg using 1
  · funext k
    rw [criticalLinearFractionalMass_succ ha, Nat.choose_one_right, Nat.cast_choose_two]
    push_cast
    ring
  · rw [e]
    simp only [Finset.sum_range_one, Nat.cast_zero, one_div, inv_pow, inv_inv]
    field_simp
    ring

/-- The critical linear fractional law as a probability mass function on `ℕ`. -/
def criticalLinearFractional (a : ℝ≥0) : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (criticalLinearFractionalMass a k), by
    have h := hasSum_criticalLinearFractionalMass a.coe_nonneg
    have h' := ENNReal.ofReal_tsum_of_nonneg
      (criticalLinearFractionalMass_nonneg a.coe_nonneg) h.summable
    rw [h.tsum_eq, ENNReal.ofReal_one] at h'
    rw [h']
    exact ENNReal.summable.hasSum⟩

theorem criticalLinearFractional_apply (a : ℝ≥0) (k : ℕ) :
    criticalLinearFractional a k = ENNReal.ofReal (criticalLinearFractionalMass a k) := rfl

/-- **An expectation under the critical linear fractional law is a series**: where `f ≥ 0` has
`Σ_k f(k)·f_a(k) = x`, it is integrable with integral `x`. -/
theorem integrable_and_integral_criticalLinearFractional (a : ℝ≥0) {f : ℕ → ℝ} {x : ℝ}
    (hf : ∀ k, 0 ≤ f k) (h : HasSum (fun k => f k * criticalLinearFractionalMass a k) x) :
    Integrable f (criticalLinearFractional a).toMeasure ∧
      ∫ k, f k ∂(criticalLinearFractional a).toMeasure = x := by
  have hg := criticalLinearFractionalMass_nonneg a.coe_nonneg
  have hi : Integrable f (criticalLinearFractional a).toMeasure := by
    have h1 := PMF.integrable_toReal (criticalLinearFractional a) (fun k => .ofReal (f k)) (by
      rw [PMF.expect_def]
      have h2 := ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hf k) (hg k)) h.summable
      simp_rw [ENNReal.ofReal_mul (hf _)] at h2
      simp_rw [criticalLinearFractional_apply,
        mul_comm (ENNReal.ofReal (criticalLinearFractionalMass _ _))]
      rw [← h2]
      exact ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (hf _)] using h1
  refine ⟨hi, ?_⟩
  rw [PMF.integral_eq_tsum _ _ hi, ← h.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [criticalLinearFractional_apply, ENNReal.toReal_ofReal (hg k), smul_eq_mul, mul_comm]

/-- **The critical linear fractional law has mean one.** -/
theorem integral_criticalLinearFractional (a : ℝ≥0) :
    ∫ k : ℕ, (k : ℝ) ∂(criticalLinearFractional a).toMeasure = 1 :=
  (integrable_and_integral_criticalLinearFractional a (fun k => k.cast_nonneg)
    (hasSum_mul_criticalLinearFractionalMass a.coe_nonneg)).2

/-- **The critical linear fractional law has variance `2a`.** -/
theorem variance_criticalLinearFractional (a : ℝ≥0) :
    ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) (criticalLinearFractional a).toMeasure =
      2 * a := by
  have h := integrable_and_integral_criticalLinearFractional a (fun k => sq_nonneg (k : ℝ))
    (hasSum_sq_mul_criticalLinearFractionalMass a.coe_nonneg)
  have hL : MemLp (fun k : ℕ => (k : ℝ)) 2 (criticalLinearFractional a).toMeasure :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 h.1
  rw [ProbabilityTheory.variance_eq_sub hL, integral_criticalLinearFractional]
  simp only [Pi.pow_apply]
  rw [h.2]
  ring

/-- **The generating function at a complement**, in `[0, ∞]`: for `x ∈ [0, ∞]`, `0 < c < ∞` and
`s + c/x = 1`, the generating function of the critical linear fractional law at `a = γ/c`
satisfies `f_a(s) + c/(γ + x) = 1`. -/
theorem tsum_criticalLinearFractional_mul_pow_add {c γ : ℝ≥0} (hc : 0 < c) {s x : ℝ≥0∞}
    (h : s + c / x = 1) :
    ∑' k, criticalLinearFractional (γ / c) k * s ^ k + c / (γ + x) = 1 := by
  have hs : s ≤ 1 := h ▸ le_self_add
  have hs' : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [ENNReal.div_zero (by exact_mod_cast hc.ne')] at h
    simp at h
  have hsr : |s.toReal| ≤ 1 := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hs)
  have hg := criticalLinearFractionalMass_nonneg (γ / c).coe_nonneg
  have hS := hasSum_criticalLinearFractionalMass_mul_pow (γ / c).coe_nonneg hsr
  have h1 : ∑' k, criticalLinearFractional (γ / c) k * s ^ k =
      ENNReal.ofReal (1 - (1 - s.toReal) / (1 + (γ / c : ℝ≥0) * (1 - s.toReal))) := by
    rw [← hS.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (hg k) (pow_nonneg ENNReal.toReal_nonneg k)) hS.summable]
    refine tsum_congr fun k => ?_
    rw [ENNReal.ofReal_mul (hg k), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hs', criticalLinearFractional_apply]
  have hc' : (0 : ℝ) < c := hc
  rw [h1]
  by_cases hx : x = ⊤
  · subst hx
    have : s = 1 := by simpa using h
    simp [this]
  · obtain ⟨y, rfl⟩ : ∃ y : ℝ≥0, (y : ℝ≥0∞) = x := ⟨x.toNNReal, ENNReal.coe_toNNReal hx⟩
    have hy : 0 < y := pos_iff_ne_zero.2 (by exact_mod_cast hx0)
    have hy' : (0 : ℝ) < y := hy
    have hγ : (0 : ℝ) ≤ γ := γ.coe_nonneg
    have hsv : 1 - s.toReal = c / y := by
      have h2 := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_add hs' (ENNReal.div_ne_top ENNReal.coe_ne_top hx0),
        ENNReal.toReal_div, ENNReal.toReal_one] at h2
      simp only [ENNReal.coe_toReal] at h2
      linarith
    have hv : (c : ℝ) / y ≤ 1 := by
      rw [← hsv]; linarith [ENNReal.toReal_nonneg (a := s)]
    have h3 : (1 : ℝ) - c / y / (1 + (γ / c : ℝ≥0) * (c / y)) = 1 - c / (γ + y) := by
      rw [NNReal.coe_div]
      field_simp
      ring
    have h4 : (c : ℝ≥0∞) / (γ + y) = ENNReal.ofReal (c / (γ + y) : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add hγ hy'.le]
      simp
    have h5 : (c : ℝ) / (γ + y) ≤ 1 :=
      (div_le_div_of_nonneg_left hc'.le hy' (by linarith)).trans hv
    rw [hsv, h3, h4, ← ENNReal.ofReal_add (by linarith) (by positivity)]
    simp

end GaltonWatson

end
