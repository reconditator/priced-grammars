/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries

/-!
# The decay scale

The scale `(n + 1) ^ (-α)` and the facts about it used to compare depth tails: monotonicity and
limit, the behaviour of its decrements and of its shifts, the smaller order of geometric tails, and
the divergence of its sums for `α ≤ 1`.

## Main results

* `Real.decayScale` — the scale `(n + 1) ^ (-α)`.
* `Real.tendsto_decayScale_sub_succ_div_sq` — for `0 < α < 1` the decrements are of smaller order
  than the square of the scale.
* `Real.tendsto_decayScale_shift_div` — the ratio of the scales at `n + m n` and `n`.
* `Real.tendsto_div_decayScale_of_le_geometric` — a geometric tail is of smaller order than the
  scale of exponent `α ≤ 1`.

## Modeling decisions

* The index is shifted by one, so that the scale is positive and equal to one at `n = 0`.

## Scope

* Real exponents; each limit asks what it needs of `α`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

/-- The scale `(n + 1) ^ (-α)`. -/
noncomputable def decayScale (α : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-α)

/-- The decay scale is positive. -/
theorem decayScale_pos (α : ℝ) (n : ℕ) : 0 < decayScale α n :=
    Real.rpow_pos_of_pos (by positivity) _

/-- The square of the scale of exponent `α / 2` is the scale of exponent `α`. -/
theorem decayScale_half_sq (α : ℝ) (n : ℕ) : decayScale (α / 2) n ^ 2 = decayScale α n := by
  rw [decayScale, decayScale, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

/-- For `α ≥ 0` the decay scale is nonincreasing. -/
theorem decayScale_antitone {α : ℝ} (hα : 0 ≤ α) : Antitone (decayScale α) := fun a b hab =>
  Real.rpow_le_rpow_of_nonpos (by positivity) (by simpa using (Nat.cast_le (α := ℝ)).2 hab)
    (neg_nonpos.2 hα)

/-- For `α > 0` the decay scale tends to zero. -/
theorem tendsto_decayScale_zero {α : ℝ} (hα : 0 < α) : Tendsto (decayScale α) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hα).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- For `0 < α < 1` the decrement of the scale is of smaller order than its square. -/
theorem tendsto_decayScale_sub_succ_div_sq {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => (decayScale α n - decayScale α (n + 1)) / decayScale α n ^ 2) atTop (𝓝 0) :=
      by
  refine squeeze_zero
    (fun n => div_nonneg (sub_nonneg.2 (decayScale_antitone hα.le (Nat.le_succ n)))
    (sq_nonneg _)) (fun n => ?_) (tendsto_decayScale_zero (sub_pos.2 hα1))
  set x : ℝ := (n : ℝ) + 1 with hx
  have hx0 : 0 < x := by positivity
  have e1 : decayScale α (n + 1) = decayScale α n * (x / (x + 1)) ^ α := by
    rw [decayScale, decayScale, Real.div_rpow hx0.le (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity)]
    push_cast
    rw [← hx]
    have := (Real.rpow_pos_of_pos hx0 α).ne'
    field_simp
  have hr0 : 0 ≤ x / (x + 1) := by positivity
  have hr1 : x / (x + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h1 : x / (x + 1) ≤ (x / (x + 1)) ^ α := by
    calc x / (x + 1) = (x / (x + 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity) hr1 hα1.le
  have h2 : 1 - (x / (x + 1)) ^ α ≤ x⁻¹ := by
    have : 1 - x / (x + 1) ≤ x⁻¹ := by
      rw [show 1 - x / (x + 1) = (x + 1)⁻¹ by field_simp; ring]
      exact inv_anti₀ hx0 (by linarith)
    linarith
  have hs := decayScale_pos α n
  rw [e1, show (decayScale α n - decayScale α n * (x / (x + 1)) ^ α) / decayScale α n ^ 2 =
    (1 - (x / (x + 1)) ^ α) * (decayScale α n)⁻¹ by field_simp]
  refine (mul_le_mul_of_nonneg_right h2 (inv_pos.2 hs).le).trans (le_of_eq ?_)
  rw [decayScale, decayScale, Real.rpow_neg hx0.le, inv_inv, ← Real.rpow_neg_one,
    ← Real.rpow_add hx0]
  congr 1; ring

/-- The ratio of the scales of exponents `α` and `β` is the scale of exponent `α - β`. -/
theorem decayScale_div_decayScale (α β : ℝ) (n : ℕ) : decayScale α n / decayScale β n =
    decayScale (α - β) n := by
  rw [decayScale, decayScale, decayScale, ← Real.rpow_sub (by positivity)]
  congr 1; ring

/-- A nonnegative sequence below a geometric one `K r ^ n`, `0 < r < 1`, is of smaller order than
`(n + 1) ^ (-α)`, for every `α ≤ 1`. -/
theorem tendsto_div_decayScale_of_le_geometric {y : ℕ → ℝ} {K r α : ℝ} (hy : ∀ n, 0 ≤ y n)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hα1 : α ≤ 1) (h : ∀ n, y n ≤ K * r ^ n) :
    Tendsto (fun n => y n / decayScale α n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => K * ((n : ℝ) * r ^ n + r ^ n)) atTop (𝓝 0) := by
    have := ((tendsto_self_mul_const_pow_of_lt_one hr0.le hr1).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)).const_mul K
    simpa using this
  refine squeeze_zero (fun n => div_nonneg (hy n) (decayScale_pos α n).le) (fun n => ?_) h1
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  have h2 : (decayScale α n)⁻¹ ≤ (n : ℝ) + 1 := by
    rw [decayScale, Real.rpow_neg (by positivity), inv_inv]
    calc ((n : ℝ) + 1) ^ α ≤ ((n : ℝ) + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hα1
      _ = _ := Real.rpow_one _
  rw [div_eq_mul_inv]
  calc y n * (decayScale α n)⁻¹ ≤ y n * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left h2 (hy n)
    _ ≤ K * r ^ n * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right (h n) (by positivity)
    _ = _ := by ring

/-- The scale of exponent `(1 / 2) ^ 0` is `1 / (n + 1)`. -/
theorem decayScale_half_pow_zero (n : ℕ) : decayScale ((1 / 2 : ℝ) ^ 0) n = ((n : ℝ) + 1)⁻¹ := by
  rw [decayScale, pow_zero, Real.rpow_neg_one]

/-- The scales at the indices `n + m n` and `n`, when `m n / n → c ≥ 0`: their ratio tends to `(1 +
c) ^ (-α)`. -/
theorem tendsto_decayScale_shift_div {α c : ℝ} (hc : 0 ≤ c) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => decayScale α (n + m n) / decayScale α n) atTop (𝓝 ((1 + c) ^ (-α))) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + m n + 1) / ((n : ℝ) + 1)) atTop (𝓝 (1 + c)) := by
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop (1 : ℝ)
    have h3 := (hm.mul h2).const_add 1
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h4 := h1.rpow_const (p := -α) (Or.inl (by positivity : (1 + c) ≠ 0))
  refine h4.congr fun n => ?_
  have hx : (0 : ℝ) ≤ ((n + m n : ℕ) : ℝ) + 1 := by positivity
  have hy : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [decayScale, decayScale, ← Real.div_rpow hx hy, Nat.cast_add]

/-- The sums of the scale `(n + 1) ^ (-α)`, `α ≤ 1`, diverge. -/
theorem tendsto_sum_decayScale_atTop {α : ℝ} (hα1 : α ≤ 1) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, decayScale α i) atTop atTop := by
  refine tendsto_atTop_mono (fun n => Finset.sum_le_sum fun i _ => ?_)
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have h1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) i; linarith
  have h2 := Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hα1)
  rw [Real.rpow_neg_one, inv_eq_one_div] at h2
  exact h2

/-- `exp (-θ a) ≤ 1 - θ (1 - exp (-a))` for `θ ∈ [0, 1]`: the exponential is convex. -/
theorem exp_neg_mul_le_one_sub {θ a : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.exp (-(θ * a)) ≤ 1 - θ * (1 - Real.exp (-a)) := by
  have h := convexOn_exp.2 (Set.mem_univ (-a)) (Set.mem_univ (0 : ℝ)) hθ0 (sub_nonneg.2 hθ1)
    (by ring : θ + (1 - θ) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have e : θ * -a = -(θ * a) := by ring
  rw [e] at h
  linarith

/-- The ratio of the scales at the indices `n + m` and `n` tends to one. -/
theorem tendsto_decayScale_add_div (α : ℝ) (m : ℕ) :
    Tendsto (fun n => decayScale α (n + m) / decayScale α n) atTop (𝓝 1) := by
  have h := tendsto_decayScale_shift_div (α := α) (m := fun _ => m) le_rfl
    (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
  rwa [add_zero, Real.one_rpow] at h

/-- The ratio of the scales at the indices `n + 1` and `n` tends to one. -/
theorem tendsto_decayScale_succ_div (α : ℝ) :
    Tendsto (fun n => decayScale α (n + 1) / decayScale α n) atTop (𝓝 1) :=
  tendsto_decayScale_add_div α 1

/-- A limit along the shifted sequence is a limit along the sequence, at any scale
`(n + 1) ^ (-α)`. -/
theorem tendsto_div_decayScale_of_succ {α : ℝ} {X : ℕ → ℝ} {K : ℝ}
    (h : Tendsto (fun n => X (n + 1) / decayScale α n) atTop (𝓝 K)) :
    Tendsto (fun n => X n / decayScale α n) atTop (𝓝 K) := by
  have h1 := h.div (tendsto_decayScale_succ_div α) one_ne_zero
  rw [div_one] at h1
  refine (tendsto_add_atTop_iff_nat 1).1 (h1.congr fun n => ?_)
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (decayScale_pos α n).ne']

end Real
