/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A power bound on `−x ln x`

`−x ln x ≤ 4·x^{3/4}` for every `x > 0`: the entropy function is dominated by a power below one,
so a summable family of `x^{3/4}` has summable entropy terms.

## Main results

* `Real.negMulLog_le_four_mul_rpow` — `negMulLog x ≤ 4·x^{3/4}` for `x > 0`.

## Modeling decisions

* Real-valued, through Mathlib's `Real.negMulLog`; the bound comes from `ln y ≤ y^ε/ε` at
  `y = 1/x`, `ε = 1/4`.

## Scope

* One exponent: `3/4` with the constant `4`; other exponents are not stated.

## Tags

entropy function, negMulLog, power bound
-/

@[expose] public section

noncomputable section

namespace Real

/-- `−x ln x ≤ 4·x^{3/4}` for `x > 0`. -/
theorem negMulLog_le_four_mul_rpow {x : ℝ} (hx : 0 < x) :
    Real.negMulLog x ≤ 4 * x ^ (3 / 4 : ℝ) := by
  have hlog := Real.log_le_rpow_div (inv_nonneg.2 hx.le) (by norm_num : (0 : ℝ) < 1 / 4)
  rw [Real.log_inv, Real.inv_rpow hx.le] at hlog
  have hx14 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hsplit : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
    rw [← Real.rpow_add hx]; norm_num
  rw [Real.negMulLog, neg_mul, ← mul_neg]
  calc x * -Real.log x ≤ x * ((x ^ (1 / 4 : ℝ))⁻¹ / (1 / 4)) :=
        mul_le_mul_of_nonneg_left hlog hx.le
    _ = 4 * x ^ (3 / 4 : ℝ) := by
        have h34 : x ^ (3 / 4 : ℝ) = x * (x ^ (1 / 4 : ℝ))⁻¹ := by
          rw [← div_eq_mul_inv, eq_div_iff hx14.ne']
          exact hsplit
        rw [h34]
        ring

end Real

end
