/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Central

/-!
# The central binomial coefficient: its asymptotic form

Stirling's formula gives the first-order asymptotics of the central binomial coefficient:
`binom(2m, m)/4^m ~ 1/√(πm)`, and of the middle coefficient of every row,
`binom(n, ⌊n/2⌋)/2^n ~ √(2/π)·n^{−1/2}`. The exact link is the identity
`binom(2m, m)/4^m·√m = s(2m)/s(m)²` with Mathlib's Stirling sequence `s(n) = n!/(√(2n)(n/e)^n)`,
whose limit is `√π`.

## Main results

* `Nat.centralBinom_div_four_pow_mul_sqrt_eq_stirlingSeq` — for `m ≥ 1`,
  `binom(2m, m)/4^m·√m = s(2m)/s(m)²`.
* `Nat.tendsto_centralBinom_div_four_pow_mul_sqrt` — `binom(2m, m)/4^m·√(πm) → 1`.
* `Nat.tendsto_choose_half_div_two_pow_mul_sqrt` — `binom(n, ⌊n/2⌋)/2^n·√n → √(2/π)`, along
  every `n` (even and odd).

## Modeling decisions

* All quantities are real numbers; `Nat.centralBinom m` is Mathlib's `binom(2m, m)` and
  `Stirling.stirlingSeq` Mathlib's Stirling sequence.
* The asymptotic equivalences are stated as limits of the ratio, multiplied out:
  `x_n·√n → c` rather than `Asymptotics.IsEquivalent`.

## Scope

First-order asymptotics only: no error term and no bound on the rate of convergence.

## Tags

central binomial coefficient, Stirling's formula, asymptotics
-/

@[expose] public section

noncomputable section

open Filter Topology Real

/-- **A sequence converges when its even and its odd terms converge to the same limit.** -/
theorem tendsto_nat_of_even_odd {α : Type*} {f : ℕ → α} {l : Filter α}
    (h0 : Tendsto (fun m => f (2 * m)) atTop l) (h1 : Tendsto (fun m => f (2 * m + 1)) atTop l) :
    Tendsto f atTop l := by
  refine tendsto_atTop'.2 fun s hs => ?_
  obtain ⟨a, ha⟩ := tendsto_atTop'.1 h0 s hs
  obtain ⟨b, hb⟩ := tendsto_atTop'.1 h1 s hs
  refine ⟨2 * (a + b) + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact ha k (by omega)
  · exact hb k (by omega)

namespace Nat

/-- **The central binomial coefficient through the Stirling sequence**: for `m ≥ 1`,
`binom(2m, m)/4^m·√m = s(2m)/s(m)²`. -/
theorem centralBinom_div_four_pow_mul_sqrt_eq_stirlingSeq {m : ℕ} (hm : m ≠ 0) :
    (m.centralBinom : ℝ) / 4 ^ m * √(m : ℝ) =
      Stirling.stirlingSeq (2 * m) / Stirling.stirlingSeq m ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hfac : (m.centralBinom : ℝ) * (m ! : ℝ) * (m ! : ℝ) = ((2 * m) ! : ℝ) := by
    rw [centralBinom_eq_two_mul_choose]
    have h := choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at h
    exact_mod_cast h
  have he : (0 : ℝ) < exp 1 := exp_pos 1
  have hs2 : √(2 * ((2 * m : ℕ) : ℝ)) = 2 * √(m : ℝ) := by
    rw [show 2 * ((2 * m : ℕ) : ℝ) = 2 ^ 2 * m by push_cast; ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsq : √(2 * (m : ℝ)) ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have hpow : (((2 * m : ℕ) : ℝ) / exp 1) ^ (2 * m) = 4 ^ m * (((m : ℝ) / exp 1) ^ m) ^ 2 := by
    rw [show ((2 * m : ℕ) : ℝ) / exp 1 = 2 * ((m : ℝ) / exp 1) by push_cast; ring, mul_pow,
      pow_mul, pow_mul]
    norm_num
    ring
  have hr : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm'
  have hfm : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast factorial_pos m
  have hq : (0 : ℝ) < ((m : ℝ) / exp 1) ^ m := by positivity
  simp only [Stirling.stirlingSeq]
  rw [hs2, hpow]
  generalize ((m : ℝ) / exp 1) ^ m = X at hq ⊢
  rw [div_pow (m ! : ℝ), mul_pow, hsq, ← hfac]
  field_simp
  rw [Real.sq_sqrt hm'.le]

/-- **The central binomial asymptotics**: `binom(2m, m)/4^m·√(πm) → 1`, that is
`binom(2m, m) ~ 4^m/√(πm)`. -/
theorem tendsto_centralBinom_div_four_pow_mul_sqrt :
    Tendsto (fun m : ℕ => (m.centralBinom : ℝ) / 4 ^ m * √(π * m)) atTop (𝓝 1) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * m)) atTop (𝓝 √π) :=
    hs.comp (tendsto_id.const_mul_atTop' two_pos)
  have hπ : (0 : ℝ) < √π := Real.sqrt_pos.2 pi_pos
  have hlim : Tendsto (fun m : ℕ => √π * (Stirling.stirlingSeq (2 * m) /
      Stirling.stirlingSeq m ^ 2)) atTop (𝓝 (√π * (√π / √π ^ 2))) :=
    (h2.div (hs.pow 2) (by positivity)).const_mul _
  rw [show √π * (√π / √π ^ 2) = 1 by field_simp] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  rw [← centralBinom_div_four_pow_mul_sqrt_eq_stirlingSeq hm, Real.sqrt_mul pi_pos.le]
  ring

/-- The odd rows: `binom(2m + 1, m)/2^{2m+1} = (binom(2m, m)/4^m)·(2m + 1)/(2m + 2)`. -/
theorem choose_two_mul_add_one_div_two_pow (m : ℕ) :
    ((2 * m + 1).choose m : ℝ) / 2 ^ (2 * m + 1) =
      (m.centralBinom : ℝ) / 4 ^ m * ((2 * m + 1) / (2 * m + 2)) := by
  have hc : ((2 * m + 1) : ℝ) * m.centralBinom = (m + 1) * ((2 * m + 1).choose m) := by
    have h := add_one_mul_choose_eq (2 * m) m
    rw [← centralBinom_eq_two_mul_choose,
      choose_symm_of_eq_add (show 2 * m + 1 = (m + 1) + m by omega)] at h
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    push_cast at this
    linarith
  rw [pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [div_eq_iff (by positivity)]
  field_simp
  linear_combination -hc

/-- **The middle binomial coefficient of every row**: `binom(n, ⌊n/2⌋)/2^n·√n → √(2/π)`, that
is `binom(n, ⌊n/2⌋)/2^n ~ √(2/π)·n^{−1/2}`. -/
theorem tendsto_choose_half_div_two_pow_mul_sqrt :
    Tendsto (fun n : ℕ => (n.choose (n / 2) : ℝ) / 2 ^ n * √(n : ℝ)) atTop (𝓝 √(2 / π)) := by
  have hc := tendsto_centralBinom_div_four_pow_mul_sqrt
  have hπ : 0 < π := pi_pos
  -- even rows: `binom(2m, m)/4^m·√(2m) = (binom(2m, m)/4^m·√(πm))·√(2/π)`
  have heven : Tendsto (fun m : ℕ => ((2 * m).choose (2 * m / 2) : ℝ) / 2 ^ (2 * m) *
      √((2 * m : ℕ) : ℝ)) atTop (𝓝 √(2 / π)) := by
    have h := hc.mul_const √(2 / π)
    rw [one_mul] at h
    refine h.congr fun m => ?_
    rw [show 2 * m / 2 = m by omega, ← centralBinom_eq_two_mul_choose, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc, ← Real.sqrt_mul (by positivity)]
    congr 2
    push_cast
    field_simp
  -- odd rows: the extra factor `(2m + 1)/(2m + 2)·√((2m + 1)/(2m))` tends to one
  have hodd : Tendsto (fun m : ℕ => ((2 * m + 1).choose ((2 * m + 1) / 2) : ℝ) /
      2 ^ (2 * m + 1) * √((2 * m + 1 : ℕ) : ℝ)) atTop (𝓝 √(2 / π)) := by
    have hfac : Tendsto (fun m : ℕ => ((2 * (m : ℝ) + 1) / (2 * m + 2)) *
        √((2 * m + 1) / (2 * m))) atTop (𝓝 (1 * √1)) := by
      have h1 : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1) / (2 * m + 2)) atTop (𝓝 1) := by
        have := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 / 2 : ℝ)
        have h' : Tendsto (fun m : ℕ => 1 - (1 / 2) / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
        rw [sub_zero] at h'
        refine h'.congr' ?_
        filter_upwards with m
        field_simp
        ring
      have h2 : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1) / (2 * m)) atTop (𝓝 1) := by
        have h' : Tendsto (fun m : ℕ => 1 + (1 / 2) / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at h'
        refine h'.congr' ?_
        filter_upwards [eventually_ne_atTop 0] with m hm
        have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
        field_simp
      exact h1.mul (continuous_sqrt.continuousAt.tendsto.comp h2)
    rw [Real.sqrt_one, mul_one] at hfac
    have h := heven.mul hfac
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [show (2 * m + 1) / 2 = m by omega, choose_two_mul_add_one_div_two_pow,
      show 2 * m / 2 = m by omega, ← centralBinom_eq_two_mul_choose, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hs : √((2 * m + 1 : ℕ) : ℝ) = √((2 * m : ℕ) : ℝ) * √((2 * m + 1) / (2 * m)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      push_cast
      field_simp
    rw [hs]
    ring
  exact tendsto_nat_of_even_odd heven hodd
end Nat
