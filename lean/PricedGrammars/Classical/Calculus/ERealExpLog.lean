/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Logarithm and exponential between `[0, ∞]` and the extended reals

The logarithm `ENNReal.log : [0, ∞] → [−∞, ∞]` and the exponential `EReal.exp` are inverse order
isomorphisms. Read at the reading `ofReal x` of a positive real and an extended-real exponent `p`,
this turns a comparison `ofReal x < e^{−p}` into `log x + p < 0`, and back only in the weak
form (`log x + p ≤ 0` gives `ofReal x ≤ e^{−p}`), and a two-sided bracket `z₀ ≤ e^{−p} ≤ z₁`
into `−log z₁ ≤ p.toReal ≤ −log z₀`.

## Main results

* `ENNReal.log_add_neg_of_lt_exp_neg`, `ENNReal.ofReal_le_exp_neg_of_log_add_nonpos` — for
  `x > 0` and `p` in the extended reals, `ofReal x < e^{−p}` gives `log x + p < 0`, and
  `log x + p ≤ 0` gives `ofReal x ≤ e^{−p}`.
* `EReal.neg_log_le_toReal_and_toReal_le_neg_log` — `z₀ ≤ e^{−p} ≤ z₁` with `z₀ > 0` gives
  `−log z₁ ≤ p ≤ −log z₀`, read through `EReal.toReal` (finiteness of `p` is not stated).
* `EReal.coe_finsetSum` — the coercion of a finite sum of reals to the extended reals is the sum
  of the coercions.

## Modeling decisions

* **Positive reals read in `[0, ∞]`.** The real `x` enters as `ENNReal.ofReal x` with `x > 0`, so
  its logarithm is the real logarithm; the exponent `p` ranges over the extended reals, `±∞`
  included.

## Scope

Only these three comparisons, each at a positive real (`x > 0`, `z₀ > 0`), and the coercion of a
finite sum of reals. No continuity or monotonicity statement beyond Mathlib's is added.

## Tags

extended reals, logarithm, exponential
-/

@[expose] public section

namespace ENNReal

/-- From `x < e^{-p}` with `x > 0` real: `log x + p < 0`. -/
theorem log_add_neg_of_lt_exp_neg {x : ℝ} (hx : (0 : ℝ) < x) {p : EReal}
    (h : ENNReal.ofReal x < (-p).exp) : (ENNReal.ofReal x).log + p < (0 : EReal) := by
  rw [← ENNReal.log_lt_log_iff, EReal.log_exp, ENNReal.log_ofReal_of_pos hx] at h
  rw [ENNReal.log_ofReal_of_pos hx]
  induction p using EReal.rec with
  | bot => simp
  | top => simp at h
  | coe r =>
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff] at h
    rw [← EReal.coe_add]
    exact EReal.coe_neg'.2 (by linarith)

/-- From `log x + p ≤ 0` with `x > 0` real: `x ≤ e^{-p}`. -/
theorem ofReal_le_exp_neg_of_log_add_nonpos {x : ℝ} (hx : (0 : ℝ) < x) {p : EReal}
    (h : (ENNReal.ofReal x).log + p ≤ (0 : EReal)) : ENNReal.ofReal x ≤ (-p).exp := by
  rw [← ENNReal.log_le_log_iff, EReal.log_exp, ENNReal.log_ofReal_of_pos hx]
  rw [ENNReal.log_ofReal_of_pos hx] at h
  induction p using EReal.rec with
  | bot => simp
  | top => simp at h
  | coe r =>
    rw [← EReal.coe_add] at h
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
    have := EReal.coe_nonpos.1 h
    linarith

end ENNReal

namespace EReal

/-- **Reading a pressure off two bounds on `e^{−p}`.** If `z₀ ≤ e^{−p} ≤ z₁` with `z₀ > 0`, then
`−log z₁ ≤ p ≤ −log z₀`, read through `EReal.toReal`. -/
theorem neg_log_le_toReal_and_toReal_le_neg_log {p : EReal} {z₀ z₁ : ℝ} (h₀ : (0 : ℝ) < z₀)
    (hl : ENNReal.ofReal z₀ ≤ (-p).exp) (hu : (-p).exp ≤ ENNReal.ofReal z₁) : -Real.log z₁ ≤
    p.toReal ∧ p.toReal ≤ -Real.log z₀ := by
  induction p using EReal.rec with
  | bot => simp at hu
  | top =>
    simp only [EReal.neg_top, EReal.exp_bot, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hl
    linarith
  | coe r =>
    rw [← EReal.coe_neg, EReal.exp_coe] at hl hu
    rw [EReal.toReal_coe]
    have h1 := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hl
    have hz₁ : 0 < z₁ := by
      by_contra h
      push Not at h
      rw [ENNReal.ofReal_of_nonpos h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hu
      linarith [Real.exp_pos (-r)]
    have h2 := (ENNReal.ofReal_le_ofReal_iff hz₁.le).1 hu
    have h3 := Real.log_le_log h₀ h1
    have h4 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at h3 h4
    constructor <;> linarith

/-- The coercion of a finite sum of reals to the extended reals is the sum of the coercions. -/
theorem coe_finsetSum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ S, f i : ℝ) : EReal) = ∑ i ∈ S, (f i : EReal) :=
  map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) f S

end EReal
