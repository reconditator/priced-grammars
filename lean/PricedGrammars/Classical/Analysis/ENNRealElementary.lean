/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Elementary identities and bounds in `[0, ∞]`

Six facts about `[0, ∞]` and its reading of the reals: a real number is the difference of its
positive and negative parts read through `[0, ∞]`; division telescopes, `(a/b)·(c/a) = c/b`, for
`c ≤ a ≤ b < ∞` and for `c ≤ a < ∞` with any `b`; `(b/a)/(1 − (1 − b/a)t) = b/(a − (a − b)t)`
for `a` finite and nonzero; `x^c·c ≤ 1/(e·(−ln x))` for `0 < x < 1` and a finite `c`; and a
bounded solution of the halving recursion `u_n = b_n + u_{n+1}/2` is
`u_0 = Σ_k 2^{−k}·b_k`.

## Main results

* `ENNReal.toReal_ofReal_sub_toReal_ofReal_neg` — `(ofReal r).toReal − (ofReal (−r)).toReal = r`.
* `ENNReal.div_mul_div_cancel_of_le` — `(a/b)·(c/a) = c/b` for `c ≤ a ≤ b`, `b ≠ ⊤`;
  `ENNReal.div_mul_div_cancel_of_le_of_ne_top` — the same for `c ≤ a`, `a ≠ ⊤`, any `b`.
* `ENNReal.div_div_one_sub_mul_eq` — `(b/a)/(1 − (1 − b/a)t) = b/(a − (a − b)t)` for `a ≠ 0`,
  `a ≠ ⊤`, any `b` and `t`, with the truncated subtraction of `[0, ∞]`.
* `ENNReal.rpow_toReal_mul_le_of_lt_one` — `x^c·c ≤ 1/(e·(−ln x))` for `0 < x < 1`, `c ≠ ⊤`.
* `ENNReal.eq_tsum_of_halving` — a solution of `u_n = b_n + u_{n+1}/2` bounded by a finite `B`
  has `u_0 = Σ_k 2^{−k}·b_k`.

## Modeling decisions

* Values in `[0, ∞]` with Mathlib's conventions (`x/0 = ⊤` for `x ≠ 0`, `0/0 = 0`); the hypotheses
  of each statement exclude the cases where those conventions would enter.

## Scope

* Only the six statements above. The halving recursion is not solved without a finite bound: an
  unbounded solution may add a multiple of `2^n`.

## Tags

extended nonnegative reals, positive part, telescoping, clearing a denominator, power bound,
linear recursion
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

/-- A real number is the difference of its positive and negative parts read through `[0, ∞]`. -/
theorem toReal_ofReal_sub_toReal_ofReal_neg (r : ℝ) :
    (ENNReal.ofReal r).toReal - (ENNReal.ofReal (-r)).toReal = r := by
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total 0 r with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- Division telescopes in `[0, ∞]`: `(a/b)·(c/a) = c/b` for `c ≤ a ≤ b < ∞`. -/
theorem div_mul_div_cancel_of_le {a b c : ℝ≥0∞} (hca : c ≤ a) (hab : a ≤ b) (hb : b ≠ ⊤) :
    a / b * (c / a) = c / b := by
  by_cases ha : a = 0
  · subst ha
    obtain rfl : c = 0 := le_antisymm hca (by simp)
    simp
  · have hat : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc a * b⁻¹ * (c * a⁻¹) = c * b⁻¹ * (a * a⁻¹) := by ring
      _ = c * b⁻¹ := by rw [ENNReal.mul_inv_cancel ha hat, mul_one]

/-- In `[0, ∞]`, `a / b * (c / a) = c / b` when `c ≤ a` and `a` is finite (also at `a = 0`). -/
theorem div_mul_div_cancel_of_le_of_ne_top {a b c : ℝ≥0∞} (hca : c ≤ a) (ha : a ≠ ⊤) :
    a / b * (c / a) = c / b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [nonpos_iff_eq_zero.1 hca, ENNReal.zero_div, zero_mul]
  · simp only [div_eq_mul_inv]
    calc a * b⁻¹ * (c * a⁻¹) = c * b⁻¹ * (a * a⁻¹) := by ring
      _ = c * b⁻¹ := by rw [ENNReal.mul_inv_cancel ha0 ha, mul_one]

/-- **The gap in two forms**: for `a` finite and nonzero, `(b/a)/(1 − (1 − b/a)t)` is
`b/(a − (a − b)t)`, in `[0, ∞]`. -/
theorem div_div_one_sub_mul_eq {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (b t : ℝ≥0∞) :
    b / a / (1 - (1 - b / a) * t) = b / (a - (a - b) * t) := by
  have hab : a * (b / a) = b := ENNReal.mul_div_cancel ha0 hat
  have h1 : a * (1 - b / a) = a - b := by
    rw [ENNReal.mul_sub fun _ _ => hat, mul_one, hab]
  have h2 : a * (1 - (1 - b / a) * t) = a - (a - b) * t := by
    rw [ENNReal.mul_sub fun _ _ => hat, mul_one, ← mul_assoc, h1]
  rw [← ENNReal.mul_div_mul_left _ _ ha0 hat, hab, h2]

/-- `x^c·c ≤ 1/(e·(−ln x))` for `0 < x < 1` and a finite `c`. -/
theorem rpow_toReal_mul_le_of_lt_one {x : ℝ≥0∞} (hx0 : 0 < x) (hx1 : x < 1) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) :
    x ^ c.toReal * c ≤ ENNReal.ofReal (1 / (Real.exp 1 * -Real.log x.toReal)) := by
  have hxt : x ≠ ⊤ := (hx1.trans ENNReal.one_lt_top).ne
  have hx0' : 0 < x.toReal := ENNReal.toReal_pos hx0.ne' hxt
  have hx1' : x.toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).2 hx1
  set t := -Real.log x.toReal with ht
  have htpos : 0 < t := by
    rw [ht, neg_pos]
    exact Real.log_neg hx0' hx1'
  set c' := c.toReal with hc'
  have hc'0 : 0 ≤ c' := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hxt, ENNReal.ofReal_rpow_of_pos hx0', ← ENNReal.ofReal_toReal hc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hx0'.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_def_of_pos hx0', ← hc']
  have hexp : Real.log x.toReal * c' = -(t * c') := by rw [ht]; ring
  rw [hexp]
  have key : t * c' ≤ Real.exp (t * c' - 1) := by
    have := Real.add_one_le_exp (t * c' - 1)
    linarith
  rw [Real.exp_sub] at key
  have he : 0 < Real.exp (t * c') := Real.exp_pos _
  rw [Real.exp_neg, div_eq_mul_inv, one_mul, mul_inv, inv_mul_le_iff₀ he]
  calc c' = t * c' / t := by field_simp
    _ ≤ Real.exp (t * c') / Real.exp 1 / t := by gcongr
    _ = Real.exp (t * c') * ((Real.exp 1)⁻¹ * t⁻¹) := by ring

/-- **A bounded solution of the halving recursion**: a bounded solution of `u_n = b_n + u_{n+1}/2`
is `u_0 = Σ_k 2^{−k}·b_k`. -/
theorem eq_tsum_of_halving {u b : ℕ → ℝ≥0∞} (h : ∀ n, u n = b n + 2⁻¹ * u (n + 1)) {B : ℝ≥0∞}
    (hB : ∀ n, u n ≤ B) (hBt : B ≠ ⊤) : u 0 = ∑' k, 2⁻¹ ^ k * b k := by
  have hsplit : ∀ n, u 0 = ∑ k ∈ Finset.range n, 2⁻¹ ^ k * b k + 2⁻¹ ^ n * u n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, h n, Finset.sum_range_succ, mul_add, pow_succ, mul_assoc, add_assoc]
  refine le_antisymm ?_ (ENNReal.tsum_le_of_sum_range_le fun n =>
    (le_self_add).trans (hsplit n).ge)
  refine _root_.le_of_forall_pos_le_add fun ε hε => ?_
  have htend : Filter.Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n * B) Filter.atTop (nhds 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (2⁻¹ : ℝ≥0∞) < 1 by norm_num)) (Or.inr hBt)
    rwa [zero_mul] at this
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  calc u 0 = ∑ k ∈ Finset.range n, 2⁻¹ ^ k * b k + 2⁻¹ ^ n * u n := hsplit n
    _ ≤ ∑' k, 2⁻¹ ^ k * b k + ε :=
      add_le_add (ENNReal.sum_le_tsum _) ((mul_le_mul_right (hB n) _).trans hn.le)

end ENNReal

end
