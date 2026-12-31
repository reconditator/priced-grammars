/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Solver.ChargedNewtonRounded
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Solver.ChargedNewton
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# The rounded Newton solve: dyadic rounding, bit sizes and the step count

The rounding object of the rounded Newton solve: a positive real `a` rounded up on the dyadic
grid of spacing `2^e`, `e = ⌊log₂(ε a)⌋`, to `m·2^e`. It lands in `[a, (1 + ε)a]` and its
mantissa is below `2/ε + 1`. Along the iteration with `ε_n = δ κ(y_n)/2` this gives the bit
sizes, and the step count is proved for every `k ≥ 0` with the
contraction factor `5/8`.

## Main results

* `dyadicRoundUp`, `dyadicMantissa`, `dyadicExponent` — the rounding; `le_dyadicRoundUp`,
  `dyadicRoundUp_le`, `dyadicMantissa_lt` — its window and mantissa bound.
* `dyadicRoundUp_mantissa_exponent_bounds` — the mantissa and exponent bounds of the round-up of
  `(1+δ) y` at the relative step `δ κ/2`, for `δ = 2^{-(k+3)}`, `0 < κ₀ ≤ κ ≤ 1` and `y > 0`.
* `errorNorm_le_of_recursion` — the step count for every `k ≥ 0`, with
  `log₂(8/5)` in place of `log₂(16/9)`.
* `witness_recursion_logbCount_fails` — at `k = 0` the recursion alone does not give the
  count `(2 + log₂ M)/log₂(16/9)`: an explicit sequence obeying it violates the count.
* `Skeleton.roundedNewton_dyadic` — with every `z_{n+1}` the dyadic round-up of `(1+δ) y_n` at
  `ε_n = δ κ(y_n)/2`: every `z_n` is a supersolution, the error recursion and the step count hold,
  the mantissa satisfies `m·κ₀ < 2^{k+6}` with `κ₀ = κ((1 + max(ξ(x₀), 1))·x₀)`, and the exponent
  lies between explicit bounds.

* `Skeleton.le_fixedPoint_of_isShareVector` — at a share vector, a positive lower bound `L` of the
  charge at every production is a lower bound of a nonnegative fixed point at every rule.
* `Skeleton.le_chargedLfp_of_isShareVector` — the same for the from-zero solve of a productive
  skeleton, at a positive charge.

## Modeling decisions

* The grid spacing is chosen entrywise from the entry itself, `2^e ≤ ε a < 2^{e+1}`; the
  mantissa is a natural number and the exponent an integer, so a rounded entry is a dyadic
  rational `m·2^e`.
* The mantissa bound is stated as `m·κ₀ < 2^{k+6}`, that is `m < 2^{k+6}/κ₀`, which avoids a
  division by `κ₀` on a skeleton without rules.
* A rule always has a production (`Skeleton.nonempty`), so `n_S > 0` is no hypothesis of
  the floor at a share vector, which is `Skeleton.fixedPoint_ge_least` with the share sum `n_S`.
* The floor of `Γ` is stated against a positive lower bound `L` of the charge at every
  production: `Γ(S) ≥ n_S·L/Σ m`, which at normalised shares reads `Γ(S) ≥ L`.

## Scope

Bit sizes and exponent bounds are for the iterates `z_{n+1}`, `n ≥ 0`; the start `x₀` is given.
The cost of one exact Newton step is not treated. The statement at `k = 0` with the count
`log₂(16/9)` is neither proved nor refuted: only that the recursion does not imply it
(`witness_recursion_logbCount_fails`).

## Tags

dyadic rounding, mantissa, exponent, Newton step, step count
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

/-- The exponent `e = ⌊log₂(ε a)⌋` of the grid on which `a` is rounded at relative step `ε`. JUNK
VALUES: `0` where `ε·a = 0`, and `⌊log₂ |ε·a|⌋` where `ε·a < 0`. -/
noncomputable def dyadicExponent (ε a : ℝ) : ℤ := ⌊Real.logb 2 (ε * a)⌋

/-- The mantissa `⌈a / 2^e⌉` of the round-up of `a` at relative step `ε`, with `e = ⌊log₂(ε a)⌋` the
exponent of the grid; it is `0` where `a ≤ 0`. JUNK VALUE: `⌈a⌉₊` where `ε * a = 0`. -/
noncomputable def dyadicMantissa (ε a : ℝ) : ℕ := ⌈a / (2 : ℝ) ^ dyadicExponent ε a⌉₊

/-- **Round up** a real `a` on the dyadic grid of spacing `2^e`, `e = ⌊log₂(ε a)⌋`, at relative step
`ε`. The value is `0` where `a ≤ 0`, the mantissa being a natural number. -/
noncomputable def dyadicRoundUp (ε a : ℝ) : ℝ :=
  dyadicMantissa ε a * (2 : ℝ) ^ dyadicExponent ε a

section Rounding

variable {ε a : ℝ}

lemma dyadicGrid_le (hε : 0 < ε) (ha : 0 < a) : (2 : ℝ) ^ dyadicExponent ε a ≤ ε * a := by
  have h := Int.floor_le (Real.logb 2 (ε * a))
  have h2 : (2 : ℝ) ^ ((dyadicExponent ε a : ℤ) : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 (ε * a) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  rwa [Real.rpow_intCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h2

lemma lt_dyadicGrid (hε : 0 < ε) (ha : 0 < a) :
    ε * a < (2 : ℝ) ^ dyadicExponent ε a * 2 := by
  have h := Int.lt_floor_add_one (Real.logb 2 (ε * a))
  have h2 : (2 : ℝ) ^ Real.logb 2 (ε * a) < (2 : ℝ) ^ (((dyadicExponent ε a + 1 : ℤ)) : ℝ) := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    push_cast
    exact h
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_intCast,
    zpow_add_one₀ (by norm_num)] at h2
  exact h2

lemma dyadicGrid_pos (ε a : ℝ) : 0 < (2 : ℝ) ^ dyadicExponent ε a := by positivity

/-- The round-up of `a` is at least `a`, at every relative step `ε`. -/
lemma le_dyadicRoundUp (ε a : ℝ) : a ≤ dyadicRoundUp ε a := by
  have h := Nat.le_ceil (a / (2 : ℝ) ^ dyadicExponent ε a)
  rw [div_le_iff₀ (dyadicGrid_pos ε a)] at h
  exact h

/-- The round-up of a nonnegative `a` is below `a + 2^e`, with `e` the exponent of the grid. -/
lemma dyadicRoundUp_lt_add (ha : 0 ≤ a) (ε : ℝ) :
    dyadicRoundUp ε a < a + (2 : ℝ) ^ dyadicExponent ε a := by
  have h := Nat.ceil_lt_add_one (div_nonneg ha (dyadicGrid_pos ε a).le)
  have h2 := mul_lt_mul_of_pos_right h (dyadicGrid_pos ε a)
  have h3 : a / (2 : ℝ) ^ dyadicExponent ε a * (2 : ℝ) ^ dyadicExponent ε a = a :=
    div_mul_cancel₀ _ (dyadicGrid_pos ε a).ne'
  unfold dyadicRoundUp dyadicMantissa
  nlinarith

/-- **The window**: the round-up of `a > 0` at a relative step `ε > 0` is at most `(1 + ε) a`; it is
also at least `a` (`le_dyadicRoundUp`). -/
lemma dyadicRoundUp_le (hε : 0 < ε) (ha : 0 < a) : dyadicRoundUp ε a ≤ (1 + ε) * a := by
  have := dyadicRoundUp_lt_add ha.le ε
  have := dyadicGrid_le hε ha
  nlinarith

/-- **The mantissa** of the round-up of `a > 0` at a relative step `ε > 0` is below `2/ε + 1`. -/
lemma dyadicMantissa_lt (hε : 0 < ε) (ha : 0 < a) :
    (dyadicMantissa ε a : ℝ) < 2 / ε + 1 := by
  have h := Nat.ceil_lt_add_one (div_nonneg ha.le (dyadicGrid_pos ε a).le)
  have h1 : a / (2 : ℝ) ^ dyadicExponent ε a < 2 / ε := by
    rw [div_lt_div_iff₀ (dyadicGrid_pos ε a) hε]
    nlinarith [lt_dyadicGrid hε ha]
  unfold dyadicMantissa
  linarith

end Rounding

/-- **Mantissa and exponent bounds of a certified round-up.** Let `δ = 2^{-(k+3)}`,
`0 < κ₀ ≤ κ ≤ 1` and `y > 0`, and round `(1+δ) y` up at the relative step `δ κ/2`. The mantissa
`m` satisfies `m·κ₀ < 2^{k+6}`, hence `m < 2^{k+6+⌈log₂(1/κ₀)⌉}`, and the exponent `e` satisfies
`2^e ≤ y` and `δ κ₀ y < 4·2^e`. -/
theorem dyadicRoundUp_mantissa_exponent_bounds {δ κ κ0 y : ℝ} {k : ℕ}
    (hδ : δ = (1 / 2) ^ (k + 3)) (hκ0pos : 0 < κ0) (hκle : κ0 ≤ κ) (hκ1 : κ ≤ 1) (hy : 0 < y) :
    (dyadicMantissa (δ * κ / 2) ((1 + δ) * y) : ℝ) * κ0 < 2 ^ (k + 6) ∧
    (dyadicMantissa (δ * κ / 2) ((1 + δ) * y) : ℝ) < 2 ^ (k + 6 + ⌈Real.logb 2 (1 / κ0)⌉₊) ∧
    (2 : ℝ) ^ dyadicExponent (δ * κ / 2) ((1 + δ) * y) ≤ y ∧
    δ * κ0 * y < 4 * (2 : ℝ) ^ dyadicExponent (δ * κ / 2) ((1 + δ) * y) := by
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hκpos : 0 < κ := hκ0pos.trans_le hκle
  have hapos : 0 < (1 + δ) * y := mul_pos (by linarith) hy
  have hεpos : 0 < δ * κ / 2 := by positivity
  have hmk : (dyadicMantissa (δ * κ / 2) ((1 + δ) * y) : ℝ) * κ0 < 2 ^ (k + 6) := by
    have hm1 := dyadicMantissa_lt hεpos hapos
    have hP : δ * (2 : ℝ) ^ (k + 3) = 1 := by
      rw [hδ, ← mul_pow]; norm_num
    have h2 : (2 : ℝ) / (δ * κ / 2) * κ0 ≤ 2 ^ (k + 5) := by
      have : (2 : ℝ) / (δ * κ / 2) * κ0 = 4 / δ * (κ0 / κ) := by
        field_simp
        norm_num
      rw [this]
      have h4 : 4 / δ = (2 : ℝ) ^ (k + 5) := by
        field_simp
        have : (2 : ℝ) ^ (k + 5) = 2 ^ (k + 3) * 4 := by ring
        rw [this]; nlinarith [hP]
      rw [h4]
      have : κ0 / κ ≤ 1 := (div_le_one hκpos).mpr hκle
      calc _ ≤ (2 : ℝ) ^ (k + 5) * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := mul_one _
    have h3 := mul_lt_mul_of_pos_right hm1 hκ0pos
    have h6 : (2 : ℝ) ^ (k + 5) + 1 ≤ 2 ^ (k + 6) := by
      have : (1 : ℝ) ≤ 2 ^ (k + 5) := one_le_pow₀ (by norm_num)
      have h7 : (2 : ℝ) ^ (k + 6) = 2 ^ (k + 5) * 2 := by ring
      linarith
    nlinarith
  refine ⟨hmk, ?_, ?_, ?_⟩
  · have hc : 1 / κ0 ≤ (2 : ℝ) ^ ⌈Real.logb 2 (1 / κ0)⌉₊ := by
      have h1 := Nat.le_ceil (Real.logb 2 (1 / κ0))
      calc 1 / κ0 = (2 : ℝ) ^ Real.logb 2 (1 / κ0) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (1 / κ0)⌉₊ : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = _ := Real.rpow_natCast _ _
    have h2 : (dyadicMantissa (δ * κ / 2) ((1 + δ) * y) : ℝ) < 2 ^ (k + 6) * (1 / κ0) := by
      rw [mul_one_div, lt_div_iff₀ hκ0pos]
      exact hmk
    calc _ < _ := h2
      _ ≤ (2 : ℝ) ^ (k + 6) * 2 ^ ⌈Real.logb 2 (1 / κ0)⌉₊ :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := (pow_add _ _ _).symm
  · have h1 := dyadicGrid_le hεpos hapos
    have h2 : δ * κ / 2 * ((1 + δ) * y) ≤ y := by
      have h3 : δ * κ / 2 * (1 + δ) ≤ 1 := by
        have : δ * κ ≤ 1 := mul_le_one₀ hδ1 hκpos.le hκ1
        nlinarith [mul_nonneg hδ0.le hκpos.le]
      have h4 := mul_le_mul_of_nonneg_right h3 hy.le
      nlinarith
    exact h1.trans h2
  · have h1 := lt_dyadicGrid hεpos hapos
    have h2 : δ * κ / 2 * y ≤ δ * κ / 2 * ((1 + δ) * y) := by
      apply mul_le_mul_of_nonneg_left _ hεpos.le
      nlinarith
    have h3 : δ * κ0 * y ≤ δ * κ * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκle hδ0.le) hy.le
    nlinarith

/-! ### The step count at every `k ≥ 0` -/

/-- **The unrolled recursion**: for `e_n ≥ 0` and `0 ≤ δ ≤ 1/8`, `e_{n+1} ≤ (½+δ) e_n + 2δ` gives
`e_n ≤ 16δ/3 + (5/8)^n e_0`. -/
lemma unrolled_recursion {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) {e : ℕ → ℝ}
    (he0 : ∀ n, 0 ≤ e n) (hrec : ∀ n, e (n + 1) ≤ (1 / 2 + δ) * e n + 2 * δ) (n : ℕ) :
    e n ≤ 16 * δ / 3 + (5 / 8) ^ n * e 0 := by
  induction n with
  | zero => simp only [pow_zero, one_mul]; nlinarith
  | succ n ih =>
      have h1 := hrec n
      have h2 : (1 / 2 + δ) * e n ≤ 5 / 8 * e n :=
        mul_le_mul_of_nonneg_right (by linarith) (he0 n)
      have h3 : 5 / 8 * e n ≤ 5 / 8 * (16 * δ / 3 + (5 / 8) ^ n * e 0) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      have h4 : (5 / 8 : ℝ) ^ (n + 1) * e 0 = 5 / 8 * ((5 / 8) ^ n * e 0) := by ring
      rw [h4]
      linarith

/-- **The step count for every `k ≥ 0`**: if a nonnegative sequence has
`e_{n+1} ≤ (1/2 + δ)·e_n + 2δ` with `δ = 2^{-(k+3)}`, and `e_0 ≤ M` with `M ≥ 1`, then
`e_n ≤ 2^{-k}` once `n ≥ (k + 2 + log₂ M)/log₂(8/5)`. -/
theorem errorNorm_le_of_recursion {δ : ℝ} (k : ℕ) (hδ : δ = (1 / 2) ^ (k + 3)) {e : ℕ → ℝ}
    (he0 : ∀ n, 0 ≤ e n) (hrec : ∀ n, e (n + 1) ≤ (1 / 2 + δ) * e n + 2 * δ) {M : ℝ}
    (hM1 : 1 ≤ M) (hM : e 0 ≤ M) (n : ℕ)
    (hn : (k + 2 + Real.logb 2 M) / Real.logb 2 (8 / 5) ≤ n) : e n ≤ (1 / 2) ^ k := by
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδ8 : δ ≤ 1 / 8 := by
    rw [hδ]
    calc ((1 : ℝ) / 2) ^ (k + 3) ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 8 := by norm_num
  have hMpos : 0 < M := by linarith
  have hgeo := unrolled_recursion hδ0 hδ8 he0 hrec n
  have hL : 0 < Real.logb 2 (8 / 5 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  have hn' : (k + 2 + Real.logb 2 M) ≤ n * Real.logb 2 (8 / 5) := (div_le_iff₀ hL).mp hn
  have hP : (2 : ℝ) ^ (k + 2) * M ≤ (8 / 5) ^ n := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ (k + 2) * M) ≤ Real.logb 2 ((8 / 5 : ℝ) ^ n) := by
      rw [Real.logb_mul (by positivity) hMpos.ne', Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      push_cast
      linarith
    exact (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mp h1
  have hQ : (5 / 8 : ℝ) ^ n * M ≤ (1 / 2) ^ (k + 2) := by
    have hPQ : (5 / 8 : ℝ) ^ n * (8 / 5) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hQpos : 0 < (5 / 8 : ℝ) ^ n := by positivity
    have h2 : (5 / 8 : ℝ) ^ n * ((2 : ℝ) ^ (k + 2) * M) ≤ 1 := by
      calc _ ≤ (5 / 8 : ℝ) ^ n * (8 / 5) ^ n := mul_le_mul_of_nonneg_left hP hQpos.le
        _ = 1 := hPQ
    have h3 : (2 : ℝ) ^ (k + 2) * ((5 / 8 : ℝ) ^ n * M) ≤ 1 := by linarith
    have h4 : (1 / 2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) = 1 := by rw [← mul_pow]; norm_num
    have h5 : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    nlinarith [mul_nonneg h5.le (sub_nonneg.2 h3)]
  have hk3 : ((1 : ℝ) / 2) ^ (k + 3) = (1 / 2) ^ k * (1 / 8) := by rw [pow_add]; norm_num
  have hk2 : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2) ^ k * (1 / 4) := by rw [pow_add]; norm_num
  have hpos : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have h6 : (5 / 8 : ℝ) ^ n * e 0 ≤ (5 / 8) ^ n * M :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  rw [hk2] at hQ
  rw [hδ, hk3] at hgeo
  nlinarith

/-- **At `k = 0` the recursion alone does not give the count with `log₂(16/9)`.** The extremal
sequence
`e_{n+1} = (5/8) e_n + 1/4`, `e_0 = 1024 = M`, obeys the recursion at `δ = 1/8` and the bound
`e_0 ≤ M`, and `n = 15` meets `(2 + log₂ M)/log₂(16/9) ≤ n`, yet `e_15 > 1 = 2^{-0}`. -/
theorem witness_recursion_logbCount_fails :
    ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ (∀ n, e (n + 1) ≤ (1 / 2 + (1 / 2) ^ (0 + 3)) * e n +
        2 * (1 / 2) ^ (0 + 3)) ∧ e 0 ≤ 1024 ∧
      (0 + 2 + Real.logb 2 1024) / Real.logb 2 (16 / 9) ≤ (15 : ℕ) ∧ 1 < e 15 := by
  let e : ℕ → ℝ := fun n => 2 / 3 + (5 / 8) ^ n * (1024 - 2 / 3)
  refine ⟨e, fun n => ?_, fun n => ?_, by simp [e], ?_, by simp only [e]; norm_num⟩
  · simp only [e]
    have : 0 ≤ (5 / 8 : ℝ) ^ n * (1024 - 2 / 3) := by positivity
    linarith
  · simp only [e, pow_succ]
    norm_num
    nlinarith
  · have hL : 0 < Real.logb 2 (16 / 9 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
    rw [div_le_iff₀ hL]
    have h1 : Real.logb 2 (1024 : ℝ) = 10 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.logb_pow]
      simp
    have h2 : (12 : ℝ) ≤ 15 * Real.logb 2 (16 / 9) := by
      have h3 : Real.logb 2 ((2 : ℝ) ^ 12) ≤ Real.logb 2 ((16 / 9 : ℝ) ^ 15) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        norm_num
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h3
      push_cast at h3
      linarith
    rw [h1]
    push_cast
    linarith

/-! ### Bit sizes along the iteration -/

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}

/-- The relative slack `κ(y)` is positive at a positive charge and a nonnegative state `y`, on a
skeleton with a rule. -/
lemma chargeSlack_pos [Nonempty V] (hγ : G.IsPositiveCharge γ) {y : V → ℝ} (hy : ∀ S, 0 ≤ y S) :
    0 < chargeSlack G γ y := by
  obtain ⟨R⟩ := ‹Nonempty V›
  obtain ⟨p⟩ := G.nonempty R
  have hne : (Set.range fun q : (Σ R : V, G.Production R) =>
      γ q.1 q.2 / G.prodCharge γ y q.2).Nonempty := ⟨_, ⟨⟨R, p⟩, rfl⟩⟩
  obtain ⟨q, hq⟩ := Set.Nonempty.csInf_mem hne (Set.finite_range _)
  unfold chargeSlack
  rw [← hq]
  exact div_pos (hγ q.1 q.2) (prodCharge_pos_of_pos_charge hγ hy q.2)

/-- The relative slack `κ(y)` is at most `1` at a positive charge and a nonnegative state `y`, on a
skeleton with a rule. -/
lemma chargeSlack_le_one [Nonempty V] (hγ : G.IsPositiveCharge γ) {y : V → ℝ} (hy : ∀ S, 0 ≤ y S) :
    chargeSlack G γ y ≤ 1 := by
  obtain ⟨R⟩ := ‹Nonempty V›
  obtain ⟨p⟩ := G.nonempty R
  have h : chargeSlack G γ y ≤ γ R p / G.prodCharge γ y p :=
    csInf_le (Set.finite_range _).bddBelow ⟨⟨R, p⟩, rfl⟩
  refine h.trans ((div_le_one (prodCharge_pos_of_pos_charge hγ hy p)).mpr ?_)
  exact charge_le_prodCharge hy p

/-- **The floor of the fixed point**: if `L` bounds every production charge from below, then
`Γ(S) ≥ n_S·L/Σ_p m_p`. -/
lemma fixedPoint_ge_least {Γ : V → ℝ} (hm : G.IsUnnormalizedShares m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {L : ℝ} (hL : 0 < L)
    (hLγ : ∀ R (p : G.Production R), L ≤ γ R p) (S : V) :
    (G.n S : ℝ) * L / (∑ p : G.Production S, m S p) ≤ Γ S := by
  have h := mul_div_sum_le_chargedPhiAtShares (G := G) (γ := γ) (m := m) (x := Γ) (R := S)
    (fun R p => hm R p) hL (fun p => (hLγ S p).trans (charge_le_prodCharge hΓ.1 p))
  rwa [hΓ.2 S] at h

/-- **The floor at a share vector.** If `L > 0` bounds the charge below at every production, a
nonnegative fixed point is at least `L` at every rule: `Σ_p m_p = n_S > 0`, so
`n_S·L/Σ m = L`. -/
lemma le_fixedPoint_of_isShareVector (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {L : ℝ} (hL : 0 < L)
    (hLγ : ∀ R (p : G.Production R), L ≤ γ R p) (S : V) : L ≤ Γ S := by
  have h := fixedPoint_ge_least hm.1 hΓ hL hLγ S
  rw [hm.2 S] at h
  have hn : (0 : ℝ) < G.n S := by
    have := G.nonempty S
    exact_mod_cast Fintype.card_pos
  rwa [mul_div_cancel_left₀ _ hn.ne'] at h

/-- On a productive skeleton, at a positive charge and a share vector, a positive lower bound of the
charges is a lower bound of the solved charge at every rule. -/
lemma le_chargedLfp_of_isShareVector (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (hG : G.Productive) {L : ℝ} (hL : 0 < L) (hLγ : ∀ R (p : G.Production R), L ≤ γ R p)
    (S : V) : L ≤ G.chargedLfp γ m S :=
  le_fixedPoint_of_isShareVector hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG) hL hLγ S

variable [DecidableEq V]

/-- **Bit sizes of the rounded Newton solve.** Let every `z_{n+1}` be the dyadic round-up of
`(1+δ)·y_n` at the relative step `ε_n = δ·κ(y_n)/2` (`δ = 2^{-k-3}`, `y_n = N(z_n)`). Then every
`z_n` is a supersolution, the error recursion and the step count (with `log₂(8/5)`, every `k ≥ 0`)
hold, and each entry of `z_{n+1}` is `m·2^e` with `m·κ₀ < 2^{k+6}` (so `m < 2^b`, `b = k + 6 +
⌈log₂(1/κ₀)⌉`), `2^e ≤ (1 + max(ξ(x₀),1))·x₀(S)` and `δ·κ₀·Γ(S) < 4·2^e`, where `κ₀ = κ((1 +
max(ξ(x₀),1))·x₀)`; and `Γ(S) ≥ n_S·L/Σ m`. Here `Γ` is a nonnegative fixed point of the charged
operator at `γ` and `m`, `γ` is a positive charge and `m` is a vector of unnormalised shares. The
start `z_0 = x₀` is a supersolution and `L > 0` is a lower bound on every charge `γ(p)`. -/
theorem roundedNewton_dyadic (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x₀ : V → ℝ} (hx₀ : G.IsSupersolution γ m x₀)
    {δ : ℝ} (k : ℕ) (hδ : δ = (1 / 2) ^ (k + 3)) {z : ℕ → V → ℝ} (hz0 : z 0 = x₀)
    (hzd : ∀ n S, z (n + 1) S = dyadicRoundUp (δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2)
      ((1 + δ) * G.newtonStep γ m (z n) S))
    {L : ℝ} (hL : 0 < L) (hLγ : ∀ R (p : G.Production R), L ≤ γ R p) :
    (∀ n, G.IsSupersolution γ m (z n)) ∧
    (∀ n, errorNorm Γ (z (n + 1)) ≤ (1 / 2 + δ) * errorNorm Γ (z n) + 2 * δ) ∧
    (∀ n : ℕ, (k + 2 + Real.logb 2 (max (errorNorm Γ x₀) 1)) / Real.logb 2 (8 / 5) ≤ n →
        errorNorm Γ (z n) ≤ (1 / 2) ^ k) ∧
    (∀ n S, ∃ (mant : ℕ) (e : ℤ), z (n + 1) S = mant * (2 : ℝ) ^ e ∧
      0 < chargeSlack G γ (fun S => (1 + max (errorNorm Γ x₀) 1) * x₀ S) ∧
      (mant : ℝ) * chargeSlack G γ (fun S => (1 + max (errorNorm Γ x₀) 1) * x₀ S) < 2 ^ (k + 6) ∧
      (mant : ℝ) < 2 ^ (k + 6 + ⌈Real.logb 2
        (1 / chargeSlack G γ (fun S => (1 + max (errorNorm Γ x₀) 1) * x₀ S))⌉₊) ∧
      (2 : ℝ) ^ e ≤ (1 + max (errorNorm Γ x₀) 1) * x₀ S ∧
      δ * chargeSlack G γ (fun S => (1 + max (errorNorm Γ x₀) 1) * x₀ S) * Γ S < 4 * (2 : ℝ) ^ e) ∧
    (∀ S, (G.n S : ℝ) * L / (∑ p : G.Production S, m S p) ≤ Γ S) := by
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ8 : δ ≤ 1 / 8 := by
    rw [hδ]
    calc ((1 : ℝ) / 2) ^ (k + 3) ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 8 := by norm_num
  have hpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hy0 : ∀ n, G.IsSupersolution γ m (z n) → ∀ S, 0 ≤ G.newtonStep γ m (z n) S := fun n h =>
    (isSupersolution_newtonStep hγ hm hΓ h.1
      (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm h)).1
  -- the window, from the rounding
  have hwin : ∀ n, G.IsSupersolution γ m (z n) → ∀ S,
      (1 + δ) * G.newtonStep γ m (z n) S ≤ z (n + 1) S ∧
      z (n + 1) S ≤ (1 + δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2) *
        ((1 + δ) * G.newtonStep γ m (z n) S) := by
    intro n h S
    have : Nonempty V := ⟨S⟩
    have hk := chargeSlack_pos hγ (hy0 n h)
    have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm h
    have hΓy := le_newtonStep hγ hm hΓ h.1 hρ S
    have ha : 0 < (1 + δ) * G.newtonStep γ m (z n) S :=
      mul_pos (by linarith) ((hpos S).trans_le hΓy)
    rw [hzd n S]
    exact ⟨le_dyadicRoundUp _ _, dyadicRoundUp_le (by positivity) ha⟩
  have hsup : ∀ n, G.IsSupersolution γ m (z n) := by
    intro n
    induction n with
    | zero => rw [hz0]; exact hx₀
    | succ n ih =>
        have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm ih
        have hy := isSupersolution_newtonStep hγ hm hΓ ih.1 hρ
        refine isSupersolution_round hγ hm hy hδ0.le (by linarith)
          (ε := δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2)
          (by have := chargeSlack_nonneg hγ (hy0 n ih); positivity) (fun R p => ?_)
          (fun S => (hwin n ih S).1) (fun S => (hwin n ih S).2)
        have h1 := chargeSlack_mul_le hγ (hy0 n ih) R p
        have : δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2 *
            G.prodCharge γ (G.newtonStep γ m (z n)) p
            = δ / 2 * (chargeSlack G γ (G.newtonStep γ m (z n)) *
              G.prodCharge γ (G.newtonStep γ m (z n)) p) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hz1 : ∀ n S, (1 + δ) * G.newtonStep γ m (z n) S ≤ z (n + 1) S := fun n S =>
    (hwin n (hsup n) S).1
  have hz2 : ∀ n S, z (n + 1) S ≤
      (1 + δ * chargeSlack G γ (G.newtonStep γ m (z n)) / 2) *
        ((1 + δ) * G.newtonStep γ m (z n) S) :=
    fun n S => (hwin n (hsup n) S).2
  obtain ⟨-, hrec, hM, -⟩ := roundedNewton hγ hm hΓ hx₀ k hδ hz0 hz1 hz2
  have hΓx : ∀ S, Γ S ≤ x₀ S :=
    ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hΓ.isSubsolution hx₀
  have hM1 : 1 ≤ max (errorNorm Γ x₀) 1 := le_max_right _ _
  refine ⟨hsup, hrec, fun n hn => ?_, fun n S => ?_, fun S => fixedPoint_ge_least hm hΓ hL hLγ S⟩
  · exact errorNorm_le_of_recursion k hδ (e := fun n => errorNorm Γ (z n))
      (fun n => Matrix.weightedSupNorm_nonneg _ _) hrec hM1
      (by simpa only [hz0] using le_max_left (errorNorm Γ x₀) 1) n hn
  · have : Nonempty V := ⟨S⟩
    set M := max (errorNorm Γ x₀) 1 with hMdef
    set κ0 := chargeSlack G γ (fun S => (1 + M) * x₀ S) with hκ0
    set κn := chargeSlack G γ (G.newtonStep γ m (z n)) with hκn
    have hx0nn : ∀ S, 0 ≤ x₀ S := hx₀.1
    have hκ0pos : 0 < κ0 := chargeSlack_pos hγ (fun S => mul_nonneg (by linarith) (hx0nn S))
    have hκle : κ0 ≤ κn := chargeSlack_newtonStep_ge hγ hm hΓ hx₀ k hδ hz0 hz1 hz2 n
    have hκnle : κn ≤ 1 := chargeSlack_le_one hγ (hy0 n (hsup n))
    obtain ⟨hs, hys, hΓy, hyz⟩ := (by
      have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm (hsup n)
      exact ⟨hsup n, isSupersolution_newtonStep hγ hm hΓ (hsup n).1 hρ,
        le_newtonStep hγ hm hΓ (hsup n).1 hρ, newtonStep_le_self hm (hsup n) hρ⟩ :
      G.IsSupersolution γ m (z n) ∧ _ ∧ _ ∧ _)
    have hyS := hΓy S
    have hyzS := hyz S
    have hzM : z n S ≤ (1 + M) * x₀ S := by
      have h2 : |z n S - Γ S| ≤ errorNorm Γ (z n) * Γ S := by
        have h := Matrix.abs_le_weightedSupNorm_mul Γ (errorVec Γ (z n)) (hpos S)
        simp only [errorVec_apply] at h
        exact h
      have h1 : z n S ≤ (1 + errorNorm Γ (z n)) * Γ S := by
        have := le_abs_self (z n S - Γ S)
        nlinarith
      have h3 : (1 + errorNorm Γ (z n)) * Γ S ≤ (1 + M) * x₀ S :=
        mul_le_mul (by linarith [hM n]) (hΓx S) (hpos S).le (by linarith)
      exact h1.trans h3
    set y := G.newtonStep γ m (z n) S with hy
    obtain ⟨hmk, hlt, hle, hgt⟩ := dyadicRoundUp_mantissa_exponent_bounds hδ hκ0pos hκle hκnle
      ((hpos S).trans_le hyS)
    refine ⟨dyadicMantissa (δ * κn / 2) ((1 + δ) * y), dyadicExponent (δ * κn / 2) ((1 + δ) * y),
      hzd n S, hκ0pos, hmk, hlt, hle.trans (hyzS.trans hzM), lt_of_le_of_lt ?_ hgt⟩
    exact mul_le_mul_of_nonneg_left hyS (mul_nonneg hδ0.le hκ0pos.le)

end Skeleton

end PricedGrammars
