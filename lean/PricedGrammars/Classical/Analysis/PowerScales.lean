/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Limits along the powers of a small positive scale

Let `t` tend to zero from above along a filter. A function that has a limit after multiplication or
division by one power of `t` is read here at another power: the limit is kept where the two powers
are the same and is zero otherwise. The second part is on the exponents `2^{−k}`, `k` a natural
number.

## Main results

* `Real.tendsto_rpow_mul_of_le` — if `t ^ p f → L` and `p ≤ q`, then `t ^ q f` tends to `L` when
  `p = q` and to zero otherwise.
* `Real.tendsto_div_rpow_of_le` — if `f / t ^ a → L` and `b ≤ a`, then `f / t ^ b` tends to `L` when
  `a = b` and to zero otherwise.
* `Real.tendsto_one_sub_exp_div_rpow_one` — `(1 − e^{−t γ}) / t → γ`, for every real `γ`.
* `Filter.Tendsto.congr_limit` — the limit of a real function may be replaced by an equal one.
* `Real.inv_two_pow_inj`, `Real.inv_two_pow_le`, `Real.inv_two_pow_mem_Ioo` — `k ↦ 2^{−k}` is
  injective and antitone, with values in `(0, 1)` at `k ≥ 1`.
* `Real.rpow_one_div_inv_two_pow` — `x ^ {1 / 2^{−k}} = x ^ {2^k}`, for every real `x`.

## Modeling decisions

* The scale is a function `t` on any type along any filter, with `t → 0` within the positive reals;
  the powers are real powers.
* `2^{−k}` is written `((2 : ℝ) ^ k)⁻¹`.

## Scope

* Limits only: no rate is given.
* A power on the other side of the one at which the limit is given is not treated.

## Tags

real power, limit, asymptotic scale
-/

@[expose] public section

open Filter Topology

namespace Real

/-! ### Changing the power of the scale -/

/-- If `t ^ p f → L` as `t` tends to zero from above and `p ≤ q`, then `t ^ q f` tends to `L` when
`p = q` and to zero otherwise. -/
theorem tendsto_rpow_mul_of_le {α : Type*} {l : Filter α} {t f : α → ℝ}
    (ht : Tendsto t l (𝓝[>] 0)) {p q L : ℝ} (hpq : p ≤ q)
    (h : Tendsto (fun x => t x ^ p * f x) l (𝓝 L)) :
    Tendsto (fun x => t x ^ q * f x) l (𝓝 (if p = q then L else 0)) := by
  have hpos : ∀ᶠ x in l, 0 < t x := ht.eventually self_mem_nhdsWithin
  split_ifs with heq
  · rwa [← heq]
  · have h1 : Tendsto (fun x => t x ^ (q - p)) l (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (q - p)
        (Or.inr (sub_nonneg.2 hpq))).tendsto).comp (ht.mono_right nhdsWithin_le_nhds)
      rwa [Real.zero_rpow (sub_ne_zero.2 (Ne.symm heq))] at this
    have h2 := h1.mul h
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [hpos] with x hx
    rw [← mul_assoc, ← Real.rpow_add hx, sub_add_cancel]

/-- If `f / t ^ a → L` as `t` tends to zero from above and `b ≤ a`, then `f / t ^ b` tends to `L`
when `a = b` and to zero otherwise. -/
theorem tendsto_div_rpow_of_le {α : Type*} {l : Filter α} {t f : α → ℝ}
    (ht : Tendsto t l (𝓝[>] 0)) {a b L : ℝ} (hab : b ≤ a)
    (h : Tendsto (fun x => f x / t x ^ a) l (𝓝 L)) :
    Tendsto (fun x => f x / t x ^ b) l (𝓝 (if a = b then L else 0)) := by
  have hpos : ∀ᶠ x in l, 0 < t x := ht.eventually self_mem_nhdsWithin
  have hc : ∀ s : ℝ, ∀ᶠ x in l, f x / t x ^ s = t x ^ (-s) * f x := fun s => by
    filter_upwards [hpos] with x hx
    rw [Real.rpow_neg hx.le, div_eq_inv_mul]
  have := tendsto_rpow_mul_of_le ht (neg_le_neg hab) (h.congr' (hc a))
  simp only [neg_inj] at this
  exact this.congr' ((hc b).mono fun x hx => hx.symm)

/-- `(1 − e^{−t γ}) / t → γ` as `t` tends to zero from above, for every real `γ`. -/
theorem tendsto_one_sub_exp_div_rpow_one {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht : Tendsto t l (𝓝[>] 0)) (γ : ℝ) :
    Tendsto (fun x => (1 - Real.exp (-(t x * γ))) / t x ^ (1 : ℝ)) l (𝓝 γ) := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(s * γ))) γ 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const γ).neg).exp).const_sub 1
    simpa using this
  have h2 := h1.tendsto_slope_zero_right.comp ht
  refine h2.congr' (Eventually.of_forall fun x => ?_)
  simp [Real.rpow_one, div_eq_inv_mul]

/-- A limit may be replaced by an equal one. -/
theorem _root_.Filter.Tendsto.congr_limit {α : Type*} {l : Filter α} {f : α → ℝ} {a b : ℝ}
    (h : Tendsto f l (𝓝 a)) (hab : a = b) : Tendsto f l (𝓝 b) := hab ▸ h

/-! ### The exponents `2^{−k}` -/

/-- The exponents `2^{−k}` are distinct. -/
theorem inv_two_pow_inj {m n : ℕ} : ((2 : ℝ) ^ m)⁻¹ = ((2 : ℝ) ^ n)⁻¹ ↔ m = n := by
  rw [_root_.inv_inj]
  exact pow_right_inj₀ two_pos (by norm_num)

/-- The exponents `2^{−k}` decrease in `k`. -/
theorem inv_two_pow_le {m n : ℕ} (h : m ≤ n) : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)

/-- The exponent `2^{−k}` lies in `(0, 1)` at `k ≥ 1`. -/
theorem inv_two_pow_mem_Ioo {k : ℕ} (hk : 1 ≤ k) :
    ((2 : ℝ) ^ k)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by positivity, inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))⟩

/-- The real power with the exponent `1 / 2^{−k}` is the natural power with the exponent `2^k`. -/
theorem rpow_one_div_inv_two_pow (x : ℝ) (k : ℕ) :
    x ^ (1 / ((2 : ℝ) ^ k)⁻¹) = x ^ 2 ^ k := by
  rw [one_div, inv_inv]
  exact_mod_cast Real.rpow_natCast x (2 ^ k)

end Real
