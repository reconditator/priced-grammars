/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The principal `2ᵏ`-th root and a branch that stays in the unit disc

For `0 < α ≤ 1/2` the principal power `w ^ α` of a number `w` of nonnegative real part lies in the
cone `Re t ≥ |t| / √2`. In that cone a function `1 + t g(t)` with `g` analytic at `0` and `g(0) < 0`
has modulus at most one near `0`. For `j ≤ k` the principal `2ʲ`-th root of a number is a power of
its principal `2ᵏ`-th root, at every complex number.

## Main definitions

* `Complex.dyadicRoot` — the principal power `w ^ (2⁻ᵏ)`.

## Main results

* `Complex.dyadicRoot_pow` — `(w ^ (2⁻ᵏ)) ^ 2ᵏ⁻ʲ = w ^ (2⁻ʲ)` for `j ≤ k` and every `w`.
* `Complex.exists_norm_one_add_mul_le_one` — `|1 + t g(t)| ≤ 1` for small `t` in the cone
  `Re t ≥ |t| / √2`, for `g` analytic at `0` with `g(0) = −c`, `c > 0`.
* `Complex.norm_div_sqrt_two_le_re_cpow` — `w ^ α` lies in that cone for `Re w ≥ 0`,
  `0 < α ≤ 1/2`.

## Modeling decisions

* The exponent is written `((2 : ℝ) ^ k)⁻¹`, a real number cast to `ℂ`, in every statement.
* At `w = 0` the root is `0` for every `k`, since the exponent is not zero.

## Scope

* Analyticity of the root is not treated; only its continuity, on the closed right half-plane and
  off the real axis.

## Tags

complex power, principal branch, root, unit disc
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace Complex

/-- The principal `2ᵏ`-th root of `w`: the principal power `w ^ (2⁻ᵏ)`, which is `0` at `w = 0`. -/
def dyadicRoot (k : ℕ) (w : ℂ) : ℂ := w ^ (((((2 : ℝ) ^ k)⁻¹ : ℝ)) : ℂ)

/-- **Roots are powers of roots**: for `j ≤ k` the `2ʲ`-th root is a power of the `2ᵏ`-th root, at
every `w`. -/
theorem dyadicRoot_pow {j k : ℕ} (hjk : j ≤ k) (w : ℂ) :
    dyadicRoot k w ^ 2 ^ (k - j) = dyadicRoot j w := by
  unfold dyadicRoot
  rw [← cpow_mul_nat]
  congr 1
  have h : (2 : ℂ) ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk]
  push_cast
  rw [h]
  field_simp

theorem dyadicRoot_zero_left (w : ℂ) : dyadicRoot 0 w = w := by simp [dyadicRoot]

/-- The `2ᵏ`-th power of the root is `w`. -/
theorem dyadicRoot_pow_self (k : ℕ) (w : ℂ) : dyadicRoot k w ^ 2 ^ k = w := by
  have h := dyadicRoot_pow (Nat.zero_le k) w
  rwa [Nat.sub_zero, dyadicRoot_zero_left] at h

theorem dyadicRoot_zero_right (k : ℕ) : dyadicRoot k 0 = 0 := by
  simp [dyadicRoot]

/-- The modulus of the `2ᵏ`-th root of `w` is `|w| ^ (2⁻ᵏ)`. -/
theorem norm_dyadicRoot (k : ℕ) (w : ℂ) : ‖dyadicRoot k w‖ = ‖w‖ ^ ((2 : ℝ) ^ k)⁻¹ :=
  norm_cpow_real w _

/-- At a nonnegative real number the root is the real one. -/
theorem dyadicRoot_ofReal (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    dyadicRoot k (x : ℂ) = ((x ^ ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) :=
  (ofReal_cpow hx _).symm

/-- The root is small near `0`: for every `δ > 0` there is `ε > 0` with `|w ^ (2⁻ᵏ)| < δ` whenever
`|w| < ε`. -/
theorem exists_forall_norm_dyadicRoot_lt (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ w : ℂ, ‖w‖ < ε → ‖dyadicRoot k w‖ < δ := by
  refine ⟨δ ^ 2 ^ k, by positivity, fun w hw => ?_⟩
  refine lt_of_pow_lt_pow_left₀ (2 ^ k) hδ.le ?_
  rwa [← norm_pow, dyadicRoot_pow_self]

/-- The root is continuous at every point of the closed right half-plane, `0` included, and at every
point off the real axis. -/
theorem continuousAt_dyadicRoot (k : ℕ) {w : ℂ} (hw : 0 ≤ w.re ∨ w.im ≠ 0) :
    ContinuousAt (dyadicRoot k) w :=
  continuousAt_cpow_const_of_re_pos hw (by rw [ofReal_re]; positivity)

/-- **A power in the cone.** For `0 < α ≤ 1/2` and `Re w ≥ 0` the principal power `t = w ^ α` has
`Re t ≥ |t| / √2`; its modulus is `|w| ^ α` (`Complex.norm_cpow_real`). -/
theorem norm_div_sqrt_two_le_re_cpow {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 1 / 2) {w : ℂ}
    (hw : 0 ≤ w.re) : ‖w ^ (α : ℂ)‖ / √2 ≤ (w ^ (α : ℂ)).re := by
  rw [norm_cpow_real, cpow_ofReal_re, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg w) α)
  have harg : |arg w * α| ≤ Real.pi / 4 := by
    rw [abs_mul, abs_of_pos hα]
    have h := mul_le_mul (abs_arg_le_pi_div_two_iff.2 hw) hα2 hα.le (by positivity)
    linarith
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (arg w * α))
    (by linarith [Real.pi_pos]) harg
  rwa [Real.cos_abs, Real.cos_pi_div_four, Real.sqrt_div_self', one_div] at hcos

/-- The `2ᵏ`-th root, `k ≥ 1`, of a number of nonnegative real part lies in the cone
`Re t ≥ |t| / √2`. -/
theorem norm_div_sqrt_two_le_re_dyadicRoot {k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖dyadicRoot k w‖ / √2 ≤ (dyadicRoot k w).re := by
  refine norm_div_sqrt_two_le_re_cpow (by positivity) ?_ hw
  rw [one_div]
  exact inv_anti₀ two_pos (le_self_pow₀ one_le_two (by omega))

/-- In the cone `Re t ≥ |t| / √2`, a small step `−c t` from `1` shortens the modulus by at least
`c |t| / 4`, for `c > 0` and `c |t| ≤ 1/2`. -/
theorem norm_one_sub_mul_le {c : ℝ} (hc : 0 < c) {t : ℂ} (ht : c * ‖t‖ ≤ 1 / 2)
    (hcone : ‖t‖ / √2 ≤ t.re) : ‖1 - c * t‖ ≤ 1 - c * ‖t‖ / 4 := by
  have hre : ‖t‖ / 2 ≤ t.re := by
    refine le_trans (div_le_div_of_nonneg_left (norm_nonneg t) (by positivity) ?_) hcone
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hsq : ‖1 - c * t‖ ^ 2 = 1 - 2 * c * t.re + c ^ 2 * ‖t‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp
    ring
  have hn : 0 ≤ c * ‖t‖ := by positivity
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [hsq]
  nlinarith [mul_le_mul_of_nonneg_left hre hc.le, mul_le_mul_of_nonneg_left ht hn]

/-- **The branch stays in the unit disc.** Let `g` be analytic at `0` with `g(0) = −c`, `c > 0`.
Then `|1 + t g(t)| ≤ 1` for every small `t` with `Re t ≥ |t| / √2`. -/
theorem exists_norm_one_add_mul_le_one {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {c : ℝ} (hc : 0 < c)
    (h0 : g 0 = -(c : ℂ)) :
    ∃ δ > 0, ∀ t : ℂ, ‖t‖ < δ → ‖t‖ / √2 ≤ t.re → ‖1 + t * g t‖ ≤ 1 := by
  obtain ⟨δ, hδ, hg'⟩ := Metric.continuousAt_iff.1 hg.continuousAt (c / 4) (by positivity)
  refine ⟨min δ (1 / (2 * c)), by positivity, fun t ht hcone => ?_⟩
  have hgt : ‖g t + c‖ ≤ c / 4 := by
    have h := (hg' (by simpa using ht.trans_le (min_le_left _ _))).le
    rwa [h0, dist_eq_norm, sub_neg_eq_add] at h
  have hct : c * ‖t‖ ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (ht.le.trans (min_le_right _ _)) hc.le
    rwa [show c * (1 / (2 * c)) = 1 / 2 by field_simp] at h
  calc ‖1 + t * g t‖ = ‖(1 - c * t) + t * (g t + c)‖ := by ring_nf
    _ ≤ ‖1 - c * t‖ + ‖t * (g t + c)‖ := norm_add_le _ _
    _ ≤ (1 - c * ‖t‖ / 4) + ‖t‖ * (c / 4) := by
        refine add_le_add (norm_one_sub_mul_le hc hct hcone) ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hgt (norm_nonneg t)
    _ = 1 := by ring

end Complex
