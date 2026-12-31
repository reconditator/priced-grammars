/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PricedGrammars.Classical.Convex.ExpConvexCombination

/-!
# The second-order expansion of `log (1 + r)`

`log (1 + r) = r − r²/2 + O(r³)` as `r → 0`. Read along a function `r` of `t` that vanishes to
first order at `0` with slope `c`, this gives `(log (1 + r t) − r t)/t² → −c²/2` as `t → 0`.
Beside it, a handful of explicit scalar bounds on `log` and `exp`.

## Main results

* `Real.tendsto_log_one_add_sub_div_sq` — if `r t / t → c` as `t → 0` (`t ≠ 0`), then
  `(log (1 + r t) − r t)/t² → −c²/2`.
* `Real.log_one_add_le` (`log (1 + u) ≤ u` for `u > 0`), `Real.half_le_log_one_add`
  (`u/2 ≤ log (1 + u)` for `u ∈ (0, 1]`), `Real.log_one_add_le_two_log`
  (`log (1 + v) ≤ 2 log v` for `v ≥ 2`), `Real.abs_log_le_two_mul_abs_sub_one`
  (`|log x| ≤ 2|x − 1|` for `x ≥ 1/2`) — explicit bounds on the logarithm.
* `Real.abs_exp_mul_sub_one_div_le` — `|(e^{hL} − 1)/h| ≤ |L| + e^{−L}` for `h ∈ [−1, 0)`;
  `Real.add_one_pow_le_exp` — `(x + 1)^j ≤ j!·δ^{−j}·e^δ·e^{δx}` for `x ≥ 0`, `δ > 0`.

## Modeling decisions

* **Punctured neighbourhoods.** The hypothesis and the conclusion are along `𝓝[≠] 0`, so the
  value of `r` at `0` is never read.

## Scope

For the expansion only the second-order term is stated; no bound on its remainder at finite `t` is
given beyond what the limit asserts. The scalar bounds above are one-sided; no sharpness is claimed.

## Tags

logarithm, Taylor expansion, second order
-/

@[expose] public section

open Filter Topology

namespace Real

/-- **The second-order expansion of `log (1 + r)`.** If `r t / t → c` as `t → 0` (`t ≠ 0`),
then `(log (1 + r t) − r t)/t² → −c²/2`. -/
theorem tendsto_log_one_add_sub_div_sq {r : ℝ → ℝ} {c : ℝ}
    (hr : Tendsto (fun t => r t / t) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun t => (Real.log (1 + r t) - r t) / t ^ 2) (𝓝[≠] 0) (𝓝 (-c ^ 2 / 2)) := by
  have hr0 : Tendsto r (𝓝[≠] 0) (𝓝 0) := by
    have h := hr.mul (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ))))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ (r t) ht
  have hsplit : ∀ t, (Real.log (1 + r t) - r t) / t ^ 2
      = -(r t / t) ^ 2 / 2 + (Real.log (1 + r t) - r t + r t ^ 2 / 2) / t ^ 2 := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp
      ring
  simp_rw [hsplit]
  have hlim : -c ^ 2 / 2 = -c ^ 2 / 2 + 0 := by ring
  rw [hlim]
  refine ((hr.pow 2).neg.div_const 2).add ?_
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |r t| < 1 / 2 := by
    have := hr0.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with t ht
    simpa [Real.dist_eq] using ht
  have hbound : Tendsto (fun t => 2 * (r t / t) ^ 2 * |r t|) (𝓝[≠] 0) (𝓝 0) := by
    have := ((hr.pow 2).const_mul 2).mul hr0.abs
    simpa using this
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
  have ht0' : t ≠ 0 := ht0
  have hlog := Real.abs_log_sub_add_sum_range_le (x := -r t) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add, abs_neg] at hlog
  norm_num at hlog
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
  rw [div_le_iff₀ (by positivity)]
  have e1 : |Real.log (1 + r t) - r t + r t ^ 2 / 2| ≤ |r t| ^ 3 / (1 - |r t|) := by
    have : Real.log (1 + r t) - r t + r t ^ 2 / 2 = -r t + r t ^ 2 / 2 + Real.log (1 + r t) := by
      ring
    rw [this]
    simpa [add_comm] using hlog
  have e2 : |r t| ^ 3 / (1 - |r t|) ≤ 2 * |r t| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (r t), pow_nonneg (abs_nonneg (r t)) 3]
  have e3 : 2 * (r t / t) ^ 2 * |r t| * t ^ 2 = 2 * |r t| ^ 3 := by
    field_simp
    rw [show |r t| ^ 3 = |r t| * |r t| ^ 2 by ring, sq_abs]
    ring
  rw [e3]
  exact e1.trans e2

end Real

namespace Real

open Set in
open scoped BigOperators ENNReal in
/-- **The scalar bound on the difference quotients**: for `h ∈ [−1, 0)` and every real `L`,
`|(e^{hL} − 1)/h| ≤ |L| + e^{−L}`. -/
theorem abs_exp_mul_sub_one_div_le {h L : ℝ} (hh0 : h < (0 : ℝ)) (hh1 : (-1 : ℝ) ≤ h) : |(Real.exp
    (h * L) - (1 : ℝ)) / h| ≤ |L| + Real.exp (-L) := by
  rw [abs_div, abs_of_neg hh0, div_le_iff₀ (neg_pos.2 hh0)]
  have hexp := (Real.exp_pos (-L)).le
  rcases le_or_gt 0 L with hL | hL
  · have he : Real.exp (h * L) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hh0.le hL)
    have he2 := Real.add_one_le_exp (h * L)
    rw [abs_of_nonpos (sub_nonpos.2 he), abs_of_nonneg hL]
    nlinarith [mul_nonneg hexp (neg_nonneg.2 hh0.le)]
  · have hconv := Real.exp_add_mul_le_add_mul_exp (A := -L) (B := 0)
      (neg_nonneg.2 hh0.le) (by linarith : (0 : ℝ) ≤ 1 + h) (by ring : -h + (1 + h) = 1)
    have he : 1 ≤ Real.exp (h * L) :=
      Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hh0.le hL.le)
    have e : -h * -L + (1 + h) * 0 = h * L := by ring
    rw [e, Real.exp_zero] at hconv
    rw [abs_of_nonneg (sub_nonneg.2 he), abs_of_neg hL]
    nlinarith [mul_nonneg (neg_nonneg.2 hh0.le) (neg_nonneg.2 hL.le)]

end Real

namespace Real

/-- `u ≤ 2·ln(1+u)` for `u ∈ (0,1]` — equivalently `exp(u/2) ≤ 1+u`. -/
theorem half_le_log_one_add {u : ℝ} (hu0 : (0 : ℝ) < u) (hu1 : u ≤ (1 : ℝ)) : u / (2 : ℝ) ≤ Real.log
    ((1 : ℝ) + u) := by
  have hd : (0 : ℝ) < 1 - u / 2 := by linarith
  have hexp := Real.add_one_le_exp (-(u / 2))
  have hpos : (0 : ℝ) < Real.exp (u / 2) := Real.exp_pos _
  have hmul : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h1 : Real.exp (u / 2) * (1 - u / 2) ≤ 1 := by nlinarith
  have h2 : (1 : ℝ) ≤ (1 + u) * (1 - u / 2) := by nlinarith
  have h3 : Real.exp (u / 2) * (1 - u / 2) ≤ (1 + u) * (1 - u / 2) :=
    le_trans h1 h2
  have h4 : Real.exp (u / 2) ≤ 1 + u := le_of_mul_le_mul_right h3 hd
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact h4

end Real

namespace Real

open scoped BigOperators Matrix ENNReal in
/-- A polynomial is dominated by any exponential: `(x + 1)^j ≤ j!·δ^{-j}·e^δ·e^{δx}` for
`x ≥ 0`, `δ > 0`. -/
theorem add_one_pow_le_exp {x δ : ℝ} (hx : (0 : ℝ) ≤ x) (hδ : (0 : ℝ) < δ) (j : ℕ) : (x + (1 : ℝ)) ^
    j ≤ (↑j.factorial : ℝ) / δ ^ j * Real.exp δ * Real.exp (δ * x) := by
  have h := Real.pow_div_factorial_le_exp (x := δ * (x + 1)) (by positivity) j
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j), mul_pow] at h
  have hδj : 0 < δ ^ j := pow_pos hδ j
  calc (x + 1) ^ j = δ ^ j * (x + 1) ^ j / δ ^ j := by field_simp
    _ ≤ Real.exp (δ * (x + 1)) * j.factorial / δ ^ j := by gcongr
    _ = j.factorial / δ ^ j * Real.exp δ * Real.exp (δ * x) := by
      rw [show δ * (x + 1) = δ + δ * x by ring, Real.exp_add]; ring

end Real

namespace Real

/-- `ln(1+v) ≤ 2·ln v` for `v ≥ 2` — i.e. `1 + v ≤ v²`. -/
theorem log_one_add_le_two_log {v : ℝ} (hv : (2 : ℝ) ≤ v) : Real.log ((1 : ℝ) + v) ≤ (2 : ℝ) *
    Real.log v := by
  have hv0 : (0 : ℝ) < v := by linarith
  have hsq : 1 + v ≤ v ^ 2 := by nlinarith
  calc Real.log (1 + v) ≤ Real.log (v ^ 2) :=
        Real.log_le_log (by linarith) hsq
    _ = 2 * Real.log v := by
        rw [Real.log_pow]
        push_cast
        ring

end Real

namespace Real

open scoped BigOperators in
/-- `|log x| ≤ 2·|x − 1|` for `x ≥ 1/2`. -/
theorem abs_log_le_two_mul_abs_sub_one {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) : |Real.log x| ≤ (2 : ℝ) * |x
    - (1 : ℝ)| := by
  have hx0 : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos hx0
  have h2 := Real.one_sub_inv_le_log_of_pos hx0
  rcases le_or_gt 1 x with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_neg (Real.log_neg hx0 h), abs_of_neg (by linarith)]
    have h4 : x⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hx0 two_pos]
      linarith
    have h5 : x⁻¹ - 1 = x⁻¹ * (1 - x) := by field_simp
    have h6 : x⁻¹ * (1 - x) ≤ 2 * (1 - x) := mul_le_mul_of_nonneg_right h4 (by linarith)
    linarith

end Real

namespace Real

/-- `ln(1+u) ≤ u` for `u > 0`. -/
theorem log_one_add_le {u : ℝ} (hu : (0 : ℝ) < u) : Real.log ((1 : ℝ) + u) ≤ u := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + u by linarith)
  linarith

end Real
