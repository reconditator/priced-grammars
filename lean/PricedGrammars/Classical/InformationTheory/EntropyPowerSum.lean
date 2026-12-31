/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import PricedGrammars.Classical.Probability.LawExponent
import PricedGrammars.Classical.InformationTheory.NegMulLogBounds
import PricedGrammars.Classical.Probability.KarlinOccupancy

/-!
# The entropy of a countable law is bounded by its power sums

For a family `p` of masses and an order `β < 1`, the entropy `H(p) = Σ_i −p_i ln p_i` is at most
`Σ_i p_i^β/(e(1 − β))`. Termwise, `−t ln t = t^β · (−u ln u)/(1 − β)` with `u = t^{1−β}`, and
`−u ln u ≤ 1/e`. So a law of infinite entropy has a divergent power sum at every order below one:
its exponent, the least order of a finite power sum, is one. The converse is not stated in this
module.

## Main results

* `Real.negMulLog_le_rpow_div` — `−t ln t ≤ t^β/(e(1 − β))` for `t ≥ 0`, `β < 1`.
* `ENNReal.ofReal_negMulLog_toReal_le_rpow` — the same in `[0, ∞]`, at every `a ∈ [0, ∞]`.
* `InformationTheory.tsum_negMulLog_le_tsum_rpow` — `Σ_i −p_i ln p_i ≤ Σ_i p_i^β/(e(1 − β))` for
  every family `p` in `[0, ∞]` and `β < 1`; no normalisation is assumed.
* `InformationTheory.tsum_rpow_eq_top_of_tsum_negMulLog_eq_top` — infinite entropy forces
  `Σ_i p_i^β = ∞` at every `β < 1`.
* `ProbabilityTheory.Occupancy.lawExponent_eq_one_of_tsum_negMulLog_eq_top` — a probability measure
  on a countable set whose point masses have infinite entropy has exponent one.

## Modeling decisions

* Masses are values in `[0, ∞]`; the entropy is the series `Σ_i ENNReal.ofReal (−p_i ln p_i)` of
  the real terms read through `toReal` (a mass `∞` contributes `0`), and powers are `ENNReal.rpow`.
* The exponent of a law is `ProbabilityTheory.Occupancy.lawExponent`, the infimum of the
  nonnegative orders of finite power sum.

## Scope

* Only the upper bound is proved; the constant `1/(e(1 − β))` is the one the termwise bound gives
  and is not claimed optimal.
* The converse (finite entropy does not force an exponent below one) is not stated here.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, ch. 2.

## Tags

entropy, power sum, Rényi entropy, exponent of a law, infinite entropy
-/

@[expose] public section

open scoped ENNReal

/-- **The entropy term under a power.** For `t ≥ 0` and `β < 1`,
`−t ln t ≤ t^β/(e(1 − β))`: write `−t ln t = t^β · (−u ln u)/(1 − β)` with `u = t^{1−β}` and use
`−u ln u ≤ 1/e`. -/
theorem Real.negMulLog_le_rpow_div {t β : ℝ} (ht : 0 ≤ t) (hβ : β < 1) :
    Real.negMulLog t ≤ t ^ β / (Real.exp 1 * (1 - β)) := by
  have h1β : 0 < 1 - β := by linarith
  rcases ht.eq_or_lt with rfl | ht
  · simp only [Real.negMulLog_zero]
    exact div_nonneg (Real.rpow_nonneg le_rfl _) (by positivity)
  have hu := Real.negMulLog_le_exp_neg_one (t ^ (1 - β)) (Real.rpow_nonneg ht.le _)
  have hsplit : t ^ β * t ^ (1 - β) = t := by
    rw [← Real.rpow_add ht, add_sub_cancel, Real.rpow_one]
  have key : Real.negMulLog t = t ^ β * Real.negMulLog (t ^ (1 - β)) / (1 - β) := by
    rw [Real.negMulLog, Real.negMulLog, Real.log_rpow ht, eq_div_iff h1β.ne']
    have : t ^ β * (-t ^ (1 - β) * ((1 - β) * Real.log t)) =
        -(t ^ β * t ^ (1 - β)) * Real.log t * (1 - β) := by ring
    rw [this, hsplit]
  rw [key, Real.exp_neg] at *
  rw [div_le_div_iff₀ h1β (by positivity)]
  have htb : 0 < t ^ β := Real.rpow_pos_of_pos ht _
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  calc t ^ β * Real.negMulLog (t ^ (1 - β)) * (Real.exp 1 * (1 - β))
      ≤ t ^ β * (Real.exp 1)⁻¹ * (Real.exp 1 * (1 - β)) := by gcongr
    _ = t ^ β * (1 - β) := by field_simp

/-- **The entropy term under a power, in `[0, ∞]`.** For every `a ∈ [0, ∞]` and `β < 1`,
`ENNReal.ofReal (−a ln a) ≤ a^β/(e(1 − β))`, the real term read through `toReal`. -/
theorem ENNReal.ofReal_negMulLog_toReal_le_rpow (a : ℝ≥0∞) {β : ℝ} (hβ : β < 1) :
    ENNReal.ofReal (Real.negMulLog a.toReal) ≤
      ENNReal.ofReal (1 / (Real.exp 1 * (1 - β))) * a ^ β := by
  have h1β : 0 < 1 - β := by linarith
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have hpos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
  rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.2 ha0) ha),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.toReal_rpow]
  refine ENNReal.ofReal_le_ofReal ((Real.negMulLog_le_rpow_div hpos.le hβ).trans_eq ?_)
  ring

namespace InformationTheory

/-- **The entropy is bounded by a power sum.** For every family `p` in `[0, ∞]` and every `β < 1`,
`Σ_i −p_i ln p_i ≤ Σ_i p_i^β/(e(1 − β))` in `[0, ∞]`. -/
theorem tsum_negMulLog_le_tsum_rpow {ι : Type*} (p : ι → ℝ≥0∞) {β : ℝ} (hβ : β < 1) :
    ∑' i, ENNReal.ofReal (Real.negMulLog (p i).toReal) ≤
      ENNReal.ofReal (1 / (Real.exp 1 * (1 - β))) * ∑' i, p i ^ β := by
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_negMulLog_toReal_le_rpow (p i) hβ

/-- **Infinite entropy forces every power sum below order one to diverge**: if
`Σ_i −p_i ln p_i = ∞` then `Σ_i p_i^β = ∞` for every `β < 1`. -/
theorem tsum_rpow_eq_top_of_tsum_negMulLog_eq_top {ι : Type*} {p : ι → ℝ≥0∞}
    (h : ∑' i, ENNReal.ofReal (Real.negMulLog (p i).toReal) = ⊤) {β : ℝ} (hβ : β < 1) :
    ∑' i, p i ^ β = ⊤ := by
  by_contra hne
  have := tsum_negMulLog_le_tsum_rpow p hβ
  rw [h, top_le_iff] at this
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne this

end InformationTheory

namespace ProbabilityTheory.Occupancy

open MeasureTheory

/-- **A law of infinite entropy has exponent one.** For a probability measure on a countable set
whose point masses have infinite entropy, the exponent `inf {β ≥ 0 : Σ_x μ{x}^β < ∞}` is `1`. -/
theorem lawExponent_eq_one_of_tsum_negMulLog_eq_top {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] [Countable T] [MeasurableSingletonClass T]
    (h : ∑' x, ENNReal.ofReal (Real.negMulLog (μ {x}).toReal) = ⊤) : lawExponent μ = 1 := by
  refine le_antisymm (lawExponent_le μ zero_le_one ?_) ?_
  · simp only [ENNReal.rpow_one, tsum_measure_singleton μ]
    exact ENNReal.one_ne_top
  · refine le_csInf ⟨1, zero_le_one, ?_⟩ fun β hβ => ?_
    · simp only [ENNReal.rpow_one, tsum_measure_singleton μ]
      exact ENNReal.one_ne_top
    · by_contra hlt
      exact hβ.2 (InformationTheory.tsum_rpow_eq_top_of_tsum_negMulLog_eq_top h (not_le.mp hlt))

end ProbabilityTheory.Occupancy
