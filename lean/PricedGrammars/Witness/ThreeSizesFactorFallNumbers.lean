/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.ThreeSizesSweepWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The numbers of the factor fall on three sizes

The witness that a stage's factor can fall in the size has `10⁶` derivations of size `1`, three of
size `2` and `13·10⁶` long ones. This module is its arithmetic: the masses are scaled, so that a
derivation of one of the first two sizes has mass `x/10⁶` and a long one `x/(13·10⁶)`, and the
expected repeats, multiplied by `10⁶`, are bracketed by sums over the pairs of draws.

## Main results

* `ThreeSizesFactorFall.total_mem` — the scaled repeats between the pairs less `0.003` and the
  pairs.
* `ThreeSizesFactorFall.stageOne_numbers` — what stationarity and a spent budget say of the
  masses of stage `1`.
* `ThreeSizesFactorFall.stageTwo_factor_lt` — at stage `2` the factor at size `2` is strictly below
  the factor at size `1`, since otherwise the budget fails.
* `ThreeSizesFactorFall.stageOne_test_lt`, `ThreeSizesFactorFall.stageTwo_test_lt` — masses strictly
  within the budgets.

## Modeling decisions

* The three stages draw `3`, `6` and `16` times; the budget is `1/10⁶`, so the scaled repeats of the
  stages `1` and `2` are held at `9` and `25`.

## Scope

* Real arithmetic for one choice of the counts; no grammar and no law appears.

## Tags

witness, sweep, size factor, repeats
-/

@[expose] public section

namespace PricedGrammars.ThreeSizesFactorFall

open ThreeSizesSweepWitness

/-- **The pairs of draws of one outcome**, over `3`, `6` and `16` draws of masses `a`, `b`, `c`. -/
def pairs (a b c : ℝ) : ℝ :=
  3 * a ^ 2 + 18 * a * b + 15 * b ^ 2 + 48 * a * c + 96 * b * c + 120 * c ^ 2

/-- **The scaled repeats**: `10⁶` times the expected repeats of the run, at the scaled masses. -/
noncomputable def total (a y z b w t c σ ρ : ℝ) : ℝ :=
  10 ^ 6 * (10 ^ 6 * expectedRepeats (a / 10 ^ 6) (y / 10 ^ 6) (z / 10 ^ 6) +
    3 * expectedRepeats (b / 10 ^ 6) (w / 10 ^ 6) (t / 10 ^ 6) +
      13 * 10 ^ 6 * expectedRepeats (c / (13 * 10 ^ 6)) (σ / (13 * 10 ^ 6)) (ρ / (13 * 10 ^ 6)))

/-- The scaled repeats at the scaled masses, in the masses themselves. -/
lemma total_scaled (a y z b w t c σ ρ : ℝ) :
    total (10 ^ 6 * a) (10 ^ 6 * y) (10 ^ 6 * z) (10 ^ 6 * b) (10 ^ 6 * w) (10 ^ 6 * t)
        (13 * 10 ^ 6 * c) (13 * 10 ^ 6 * σ) (13 * 10 ^ 6 * ρ) =
      10 ^ 6 * (10 ^ 6 * expectedRepeats a y z + 3 * expectedRepeats b w t +
        13 * 10 ^ 6 * expectedRepeats c σ ρ) := by
  have h6 : (10 ^ 6 : ℝ) ≠ 0 := by norm_num
  have h7 : (13 * 10 ^ 6 : ℝ) ≠ 0 := by norm_num
  rw [total]
  simp only [mul_div_cancel_left₀ _ h6, mul_div_cancel_left₀ _ h7]

/-- The expected repeats at masses `x/n`, multiplied by `n²`, bracketed by their pairs. Here `1 ≤ n`
and the masses `a`, `b`, `c` lie in `[0, n]`. -/
lemma sq_mul_expectedRepeats_mem {n a b c : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ a) (ha1 : a ≤ n) (hb : 0 ≤ b)
    (hb1 : b ≤ n) (hc : 0 ≤ c) (hc1 : c ≤ n) :
    pairs a b c - (3 * a + 6 * b + 16 * c) ^ 3 / (6 * n) ≤
        n ^ 2 * expectedRepeats (a / n) (b / n) (c / n) ∧
      n ^ 2 * expectedRepeats (a / n) (b / n) (c / n) ≤ pairs a b c := by
  have hn0 : 0 < n := by linarith
  have h := expectedRepeats_mem (a := a / n) (b := b / n) (c := c / n) (by positivity)
    ((div_le_one hn0).2 ha1) (by positivity) ((div_le_one hn0).2 hb1) (by positivity)
    ((div_le_one hn0).2 hc1)
  have e1 := mul_le_mul_of_nonneg_left h.1 (sq_nonneg n)
  have e2 := mul_le_mul_of_nonneg_left h.2 (sq_nonneg n)
  constructor
  · refine le_trans (le_of_eq ?_) e1
    rw [pairs]; field_simp
  · refine e2.trans (le_of_eq ?_)
    rw [pairs]; field_simp

/-- **One stage alone keeps the expected repeats up**: with six draws of mass `b` they are at least
`3b²`, with sixteen of mass `c` at least `8c²`. Here the masses lie in `[0, 1]`. -/
lemma sq_le_expectedRepeats {a b c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c)
    (hc1 : c ≤ 1) : 3 * b ^ 2 ≤ expectedRepeats a b c ∧ 8 * c ^ 2 ≤ expectedRepeats a b c := by
  have key : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → ∀ n : ℕ,
      0 ≤ (1 - x) ^ n ∧ (1 - x) ^ n ≤ 1 ∧ 1 - n * x ≤ (1 - x) ^ n := fun {x} h0 h1 n => by
    refine ⟨pow_nonneg (by linarith) n, pow_le_one₀ (by linarith) (by linarith), ?_⟩
    have := one_add_mul_le_pow (a := -x) (by linarith) n
    rw [← sub_eq_add_neg] at this
    linarith
  have two : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → ∀ n : ℕ, 1 - 2 * n * x + n * x ^ 2 ≤ (1 - x) ^ (2 * n) := by
    intro x h0 h1 n
    have := one_add_mul_le_pow (a := x ^ 2 - 2 * x) (by nlinarith [sq_nonneg (x - 1)]) n
    rw [pow_mul]
    have e : (1 - x) ^ 2 = 1 + (x ^ 2 - 2 * x) := by ring
    rw [e]
    linarith
  obtain ⟨a0, a1, a2⟩ := key ha ha1 3
  obtain ⟨b0, b1, b2⟩ := key hb hb1 6
  obtain ⟨c0, c1, c2⟩ := key hc hc1 16
  have b3 := two hb hb1 3
  have c3 := two hc hc1 8
  rw [expectedRepeats]
  norm_num at a2 b2 b3 c2 c3
  generalize (1 - a) ^ 3 = A at *
  generalize (1 - b) ^ 6 = B at *
  generalize (1 - c) ^ 16 = C at *
  have e1 := mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)
  have e2 := mul_nonneg a0 b0
  have e3 : A * B ≤ 1 := mul_le_one₀ a1 b0 b1
  have e4 := mul_nonneg (sub_nonneg.2 e3) (sub_nonneg.2 c1)
  constructor <;> linarith

/-- **The scaled repeats by the pairs of draws**: above, by the pairs of the three sizes; below, by
the pairs of the first and the last less `0.003`, and by what the size `2` alone repeats. Here the
masses of the first and last sizes lie in `[0, 1]` and those of the size `2` in `[0, 10⁶]`. -/
theorem total_mem {a y z b w t c σ ρ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 10 ^ 6) (hw : 0 ≤ w) (hw1 : w ≤ 10 ^ 6)
    (ht : 0 ≤ t) (ht1 : t ≤ 10 ^ 6) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    total a y z b w t c σ ρ ≤ pairs a y z + 3 * pairs b w t / 10 ^ 6 + pairs c σ ρ / 13 ∧
      pairs a y z + pairs c σ ρ / 13 - 3 / 1000 ≤ total a y z b w t c σ ρ ∧
      pairs a y z - 3 / 1000 + 9 * w ^ 2 / 10 ^ 6 ≤ total a y z b w t c σ ρ ∧
      pairs a y z - 3 / 1000 + 24 * t ^ 2 / 10 ^ 6 ≤ total a y z b w t c σ ρ := by
  have h1 := sq_mul_expectedRepeats_mem (n := 10 ^ 6) (by norm_num) ha (by linarith) hy
      (by linarith) hz
    (by linarith)
  have h2 := sq_mul_expectedRepeats_mem (n := 10 ^ 6) (by norm_num) hb hb1 hw hw1 ht ht1
  have h3 := sq_mul_expectedRepeats_mem (n := 13 * 10 ^ 6) (by norm_num) hc (by linarith) hσ
      (by linarith) hρ
    (by linarith)
  have h4 := sq_le_expectedRepeats (a := b / 10 ^ 6) (b := w / 10 ^ 6) (c := t / 10 ^ 6)
      (by positivity)
    ((div_le_one (by norm_num)).2 hb1) (by positivity) ((div_le_one (by norm_num)).2 hw1)
    (by positivity) ((div_le_one (by norm_num)).2 ht1)
  have e1 : (3 * a + 6 * y + 16 * z) ^ 3 ≤ 25 ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have e3 : (3 * c + 6 * σ + 16 * ρ) ^ 3 ≤ 25 ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have p3 : 0 ≤ pairs c σ ρ := by rw [pairs]; positivity
  have n3 : 0 ≤ expectedRepeats (c / (13 * 10 ^ 6)) (σ / (13 * 10 ^ 6)) (ρ / (13 * 10 ^ 6)) :=
    expectedRepeats_nonneg
      (by positivity) ((div_le_one (by norm_num)).2 (by linarith)) (by positivity)
      ((div_le_one (by norm_num)).2 (by linarith)) (by positivity)
      ((div_le_one (by norm_num)).2 (by linarith))
  rw [total]
  generalize expectedRepeats (a / 10 ^ 6) (y / 10 ^ 6) (z / 10 ^ 6) = E1 at *
  generalize expectedRepeats (b / 10 ^ 6) (w / 10 ^ 6) (t / 10 ^ 6) = E2 at *
  generalize expectedRepeats (c / (13 * 10 ^ 6)) (σ / (13 * 10 ^ 6)) (ρ / (13 * 10 ^ 6)) = E3 at *
  generalize pairs a y z = P1 at *
  generalize pairs b w t = P2 at *
  generalize pairs c σ ρ = P3 at *
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  obtain ⟨h3, h3'⟩ := h3
  obtain ⟨h4, h4'⟩ := h4
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have h5 : 0 ≤ E2 := le_trans (by positivity) h4
  rw [div_pow] at h4 h4'
  norm_num at h1 h1' h2 h2' h3 h3' h4 h4' e1 e3 ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The base alone, over the three draws of stage `0`, stays within the budget: the scaled repeats
are at most `3`. Here `a, b, c ≥ 0`, `b ≤ 1` and `a + 3b/10⁶ + c = 1`. -/
lemma total_base_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c)
    (hsum : a + 3 * b / 10 ^ 6 + c = 1) : total a 0 0 b 0 0 c 0 0 ≤ 3 := by
  have ha1 : a ≤ 1 := by
    have : 0 ≤ 3 * b / 10 ^ 6 := by positivity
    linarith
  have hc1 : c ≤ 1 := by
    have : 0 ≤ 3 * b / 10 ^ 6 := by positivity
    linarith
  refine (total_mem ha ha1 le_rfl zero_le_one le_rfl zero_le_one hb (by linarith) le_rfl
    (by norm_num) le_rfl (by norm_num) hc hc1 le_rfl zero_le_one le_rfl zero_le_one).1.trans ?_
  simp only [pairs, mul_zero, add_zero, zero_pow two_ne_zero]
  have e1 : a ^ 2 ≤ a := by nlinarith
  have e2 : b ^ 2 ≤ b := by nlinarith
  have e3 : c ^ 2 ≤ c := by nlinarith
  norm_num at hsum ⊢
  linarith

/-! ### Staleness -/

/-- **The staleness of an outcome** of masses `p`, `q`, `r` over `3`, `i` and `j` draws: the chance
that one of them has hit it. -/
def stale (p q r : ℝ) (i j : ℕ) : ℝ := 1 - (1 - p) ^ 3 * (1 - q) ^ i * (1 - r) ^ j

/-- The staleness is at most the expected hits, for masses in `[0, 1]`. -/
lemma stale_le {p q r : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (i j : ℕ) : stale p q r i j ≤ 3 * p + i * q + j * r := by
  have key : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → ∀ n : ℕ,
      0 ≤ (1 - x) ^ n ∧ (1 - x) ^ n ≤ 1 ∧ 1 - n * x ≤ (1 - x) ^ n := fun {x} h0 h1 n => by
    refine ⟨pow_nonneg (by linarith) n, pow_le_one₀ (by linarith) (by linarith), ?_⟩
    have := one_add_mul_le_pow (a := -x) (by linarith) n
    rw [← sub_eq_add_neg] at this
    linarith
  obtain ⟨a0, a1, a2⟩ := key hp hp1 3
  obtain ⟨b0, b1, b2⟩ := key hq hq1 i
  obtain ⟨c0, c1, c2⟩ := key hr hr1 j
  rw [stale]
  push_cast at a2
  generalize (1 - p) ^ 3 = A at *
  generalize (1 - q) ^ i = B at *
  generalize (1 - r) ^ j = C at *
  have e1 := mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)
  have e3 : A * B ≤ 1 := mul_le_one₀ a1 b0 b1
  have e4 := mul_nonneg (sub_nonneg.2 e3) (sub_nonneg.2 c1)
  linarith

/-- The staleness is at least the expected hits less half their square, for masses in `[0, 1]`. -/
lemma le_stale {p q r : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (i j : ℕ) :
    (3 * p + i * q + j * r) - (3 * p + i * q + j * r) ^ 2 / 2 ≤ stale p q r i j := by
  have key : ∀ {x : ℝ}, x ≤ 1 → ∀ n : ℕ, (1 - x) ^ n ≤ Real.exp (-(n * x)) := fun {x} h1 n => by
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) n
  set S := 3 * p + i * q + j * r with hS
  have hS0 : 0 ≤ S := by positivity
  have h1 : (1 - p) ^ 3 * (1 - q) ^ i * (1 - r) ^ j ≤ Real.exp (-S) := by
    have e : Real.exp (-S) = Real.exp (-((3 : ℕ) * p)) * Real.exp (-(i * q)) *
        Real.exp (-(j * r)) := by
      rw [← Real.exp_add, ← Real.exp_add, hS]
      congr 1
      push_cast
      ring
    rw [e]
    exact mul_le_mul (mul_le_mul (key hp1 3) (key hq1 i) (pow_nonneg (by linarith) i)
      (Real.exp_pos _).le) (key hr1 j) (pow_nonneg (by linarith) j) (by positivity)
  have h2 : Real.exp (-S) ≤ 1 - S + S ^ 2 / 2 := by
    rw [Real.exp_neg]
    have h3 := Real.quadratic_le_exp_of_nonneg hS0
    refine inv_le_of_inv_le₀ (by nlinarith [sq_nonneg (S - 1)]) (le_trans ?_ h3)
    rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (S - 1)])]
    nlinarith [sq_nonneg (S ^ 2)]
  rw [stale]
  linarith

/-- The staleness grows with the masses of the second and third batches of draws, for masses at most
`1`. -/
lemma stale_mono {p q r q' r' : ℝ} (hp1 : p ≤ 1) (hq : q ≤ q') (hq1 : q' ≤ 1)
    (hr : r ≤ r') (hr1 : r' ≤ 1) (i j : ℕ) : stale p q r i j ≤ stale p q' r' i j := by
  rw [stale, stale]
  have h1 : (1 - q') ^ i ≤ (1 - q) ^ i := pow_le_pow_left₀ (by linarith) (by linarith) i
  have h2 : (1 - r') ^ j ≤ (1 - r) ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
  have h3 : 0 ≤ (1 - p) ^ 3 := pow_nonneg (by linarith) 3
  have := mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (pow_nonneg (by linarith) j)
    (mul_nonneg h3 (pow_nonneg (by linarith) i))
  linarith

/-! ### Stage `1` -/

/-- Two masses in the ratio of a stationary law, crosswise. Here `y = a·exp(−l·S1)/Z` and
`w = b·exp(−l·S2)/Z` with `Z > 0`. -/
lemma cross_eq {a b y w l Z S1 S2 : ℝ} (hZ : 0 < Z) (hy : y = a * Real.exp (-(l * S1)) / Z)
    (hw : w = b * Real.exp (-(l * S2)) / Z) :
    w * a * Real.exp (-(l * S1)) = y * b * Real.exp (-(l * S2)) := by
  rw [hy, hw]
  field_simp

/-- The less stale of two outcomes keeps the larger factor. Here `y = a·exp(−l·S1)/Z` and
`w = b·exp(−l·S2)/Z` with `a, b, l ≥ 0`, `Z > 0` and `S1 ≤ S2`. -/
lemma cross_le {a b y w l Z S1 S2 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hZ : 0 < Z)
    (hy : y = a * Real.exp (-(l * S1)) / Z) (hw : w = b * Real.exp (-(l * S2)) / Z)
    (h : S1 ≤ S2) : w * a ≤ y * b := by
  have h5 : Real.exp (-(l * S2)) ≤ Real.exp (-(l * S1)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h hl))
  have e1 : w * a = a * b * Real.exp (-(l * S2)) / Z := by rw [hw]; ring
  have e2 : y * b = a * b * Real.exp (-(l * S1)) / Z := by rw [hy]; ring
  rw [e1, e2]
  gcongr

/-- **The bracket `0.2 ≤ y ≤ 0.2505`** of the mass of the first size at stage `1`, where the scaled
repeats of stage `1` are near `9` and the outcomes of size `2` hold little. Here `1 − 10⁻⁶ ≤ a ≤ 1`,
`0 ≤ c ≤ 10⁻⁹`, `y ≥ 0`, `σ ≥ 0`, `1 − y − 4·10⁻⁶ ≤ σ ≤ 1 − y`, and `pairs a y 0 + pairs c σ 0 / 13`
lies between `8.999` and `9.003`. -/
lemma stageOne_range {a c y σ : ℝ} (ha : 1 - 1 / 10 ^ 6 ≤ a) (ha1 : a ≤ 1) (hc : 0 ≤ c)
    (hc1 : c ≤ 1 / 10 ^ 9) (hy : 0 ≤ y) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 - y)
    (hσ2 : 1 - y - 4 / 10 ^ 6 ≤ σ)
    (hu : 9 ≤ pairs a y 0 + pairs c σ 0 / 13 + 1 / 1000)
    (hl : pairs a y 0 + pairs c σ 0 / 13 - 3 / 1000 ≤ 9) :
    2 / 10 ≤ y ∧ y ≤ 2505 / 10000 := by
  simp only [pairs, mul_zero, add_zero, zero_pow two_ne_zero] at hu hl
  norm_num at ha hc1 hσ2
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have ha3 : 999998 / 1000000 ≤ a ^ 2 := by nlinarith
  have hay : a * y ≤ y := mul_le_of_le_one_left hy ha1
  have hay' : 999999 / 1000000 * y ≤ a * y := mul_le_mul_of_nonneg_right ha hy
  have hcσ : 0 ≤ c * σ := mul_nonneg hc hσ
  have hcσ' : c * σ ≤ 1 / 1000000000 := by nlinarith
  have hc2 : c ^ 2 ≤ 1 / 1000000000 := by nlinarith
  have hc3 := sq_nonneg c
  constructor
  · by_contra hcon
    have hcon := not_le.1 hcon
    have e3 : σ ^ 2 ≤ (1 - y) ^ 2 := pow_le_pow_left₀ hσ hσ1 2
    have e4 : 0 ≤ y * (2 / 10 - y) := mul_nonneg hy (by linarith)
    have e5 : (1 - y) ^ 2 = 1 - 2 * y + y ^ 2 := by ring
    linarith
  · by_contra hcon
    have hcon := not_le.1 hcon
    have hσ3 : σ ^ 2 ≥ (1 - 4 / 1000000 - y) * (2 * (7495 / 10000) - (1 - 4 / 1000000 - y)) := by
      nlinarith [sq_nonneg (σ - 7495 / 10000), mul_nonneg hσ hy, sq_nonneg (y - 2505 / 10000)]
    have e4 : (2505 / 10000) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hcon.le 2
    nlinarith

/-- A scaled mass `x`, `0 ≤ x ≤ 10⁶`, is a mass: `x/10⁶` lies in `[0, 1]`. -/
lemma scaled_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 10 ^ 6) : 0 ≤ x / 10 ^ 6 ∧ x / 10 ^ 6 ≤ 1 :=
  ⟨by positivity, (div_le_one (by norm_num)).2 h1⟩

/-- At stage `1` the outcomes of size `2` keep at most `1`: a larger mass would be the staler. Here
`w` is that scaled mass, `w ≤ 10⁶`, `y` that of the size `1`, `y = a·exp(−l·S)/Z` and
`w = b·exp(−l·S')/Z` with `S, S'` their stalenesses, `l ≥ 0`, `Z > 0`, `0.5 ≤ a ≤ 1`,
`0.19 ≤ b ≤ 0.1905` and `0 < y ≤ 0.272`. -/
lemma stageOne_mass_two_le {a b y w l Z : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 19 / 100 ≤ b)
    (hb1 : b ≤ 1905 / 10000) (ha2 : 1 / 2 ≤ a) (hy : 0 < y) (hy1 : y ≤ 272 / 1000)
    (hw6 : w ≤ 10 ^ 6) (hl : 0 ≤ l) (hZ : 0 < Z)
    (hys : y = a * Real.exp (-(l * stale (a / 10 ^ 6) (y / 10 ^ 6) 0 5 0)) / Z)
    (hws : w = b * Real.exp (-(l * stale (b / 10 ^ 6) (w / 10 ^ 6) 0 5 0)) / Z) : w ≤ 1 := by
  by_contra hcon
  have hcon := not_le.1 hcon
  obtain ⟨a0, a1⟩ := scaled_mem ha.le (by linarith)
  obtain ⟨b0, b1⟩ := scaled_mem (x := b) (by linarith) (by linarith)
  obtain ⟨y0, y1⟩ := scaled_mem hy.le (by linarith)
  obtain ⟨w0, w1⟩ := scaled_mem (x := w) (by linarith) hw6
  have h1 := stale_le a0 a1 y0 y1 le_rfl zero_le_one 5 0
  have h2 := le_stale (q := 1 / 10 ^ 6) b0 b1 (by positivity) (by norm_num) le_rfl
    zero_le_one 5 0
  have h3 := stale_mono (p := b / 10 ^ 6) (q := 1 / 10 ^ 6) (q' := w / 10 ^ 6) (r := 0) (r' := 0)
    b1 (div_le_div_of_nonneg_right hcon.le (by norm_num)) w1 le_rfl zero_le_one 5 0
  have h4 : stale (a / 10 ^ 6) (y / 10 ^ 6) 0 5 0 ≤ stale (b / 10 ^ 6) (w / 10 ^ 6) 0 5 0 := by
    refine h1.trans (le_trans ?_ (h2.trans h3))
    have h5 : (3 * (b / 10 ^ 6) + ((5 : ℕ) : ℝ) * (1 / 10 ^ 6) + ((0 : ℕ) : ℝ) * 0) ^ 2 ≤
        (6 / 10 ^ 6) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
    norm_num at h5 ⊢
    linarith
  have h6 := cross_le ha.le (by linarith) hl hZ hys hws h4
  have h7 : y * b ≤ 272 / 1000 * (1905 / 10000) := mul_le_mul hy1 hb1 (by linarith) (by norm_num)
  have h8 : 1 * (1 / 2) ≤ w * a := mul_le_mul hcon.le ha2 (by norm_num) (by linarith)
  norm_num at h7 h8
  linarith

/-- **The strength of stage `1` is large**, the long outcomes having risen from a base mass of the
order `e^(−900000)`: it is at least `2·10¹¹`. Here `y = a·exp(−l·S1)/Z` and `σ = c·exp(−l·S3)/Z`
with `l ≥ 0`, `Z > 0`, `S3 ≥ 0`, `S1 ≤ 4.26·10⁻⁶`, `a ≥ 0.9`, `0 < c ≤ e^(−900000)`, `0 < y ≤ 1/2`
and `σ ≥ 0.7`. -/
lemma stageOne_strength {a c y σ l Z S1 S3 : ℝ} (ha : 9 / 10 ≤ a) (hc : 0 < c)
    (hc1 : c ≤ Real.exp (-900000)) (hy : 0 < y) (hy1 : y ≤ 1 / 2) (hσ : 7 / 10 ≤ σ) (hl : 0 ≤ l)
    (hZ : 0 < Z) (hys : y = a * Real.exp (-(l * S1)) / Z)
    (hσs : σ = c * Real.exp (-(l * S3)) / Z) (hS3 : 0 ≤ S3) (hS1 : S1 ≤ 426 / 100 / 10 ^ 6) :
    2 * 10 ^ 11 ≤ l := by
  have hlS : 900000 ≤ l * S1 := by
    have e1 := cross_eq hZ hys hσs
    have e2 : Real.exp (-(l * S3)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hl hS3
      linarith)
    have e3 : y ≤ σ * a := by nlinarith
    have e4 : y * Real.exp (-(l * S1)) ≤ y * Real.exp (-900000) := by
      calc y * Real.exp (-(l * S1)) ≤ σ * a * Real.exp (-(l * S1)) := by gcongr
        _ = y * c * Real.exp (-(l * S3)) := e1
        _ ≤ y * c * 1 := by gcongr
        _ ≤ y * Real.exp (-900000) := by rw [mul_one]; gcongr
    have e5 := Real.exp_le_exp.1 (le_of_mul_le_mul_left e4 hy)
    linarith
  by_contra hcon
  have hcon := not_le.1 hcon
  have e1 : l * S1 ≤ l * (426 / 100 / 10 ^ 6) := mul_le_mul_of_nonneg_left hS1 hl
  norm_num at e1 hcon
  linarith

/-- At a large strength the outcomes of size `2` are nearly as stale as those of size `1`:
`S1 − S2 ≤ 10⁻¹⁰`. Here `y = a·exp(−l·S1)/Z` and `w = b·exp(−l·S2)/Z` with `l ≥ 2·10¹¹`, `Z > 0`,
`0 < a ≤ 1`, `b ≥ 0.19`, `y ≥ 0.2` and `w ≤ 1`. -/
lemma stageOne_stale_sub_le {a b y w l Z S1 S2 : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 19 / 100 ≤ b) (hy : 2 / 10 ≤ y) (hw : w ≤ 1) (hl : 2 * 10 ^ 11 ≤ l)
    (hZ : 0 < Z) (hys : y = a * Real.exp (-(l * S1)) / Z)
    (hws : w = b * Real.exp (-(l * S2)) / Z) : S1 - S2 ≤ 1 / 10 ^ 10 := by
  have hl0 : 0 < l := by linarith
  have e1 := cross_eq hZ hys hws
  have e2 : Real.exp (l * (S1 - S2)) * (y * b) = w * a := by
    have h1 : Real.exp (l * (S1 - S2)) = Real.exp (-(l * S2)) * Real.exp (l * S1) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(l * S1)) * Real.exp (l * S1) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [h1]
    linear_combination (-Real.exp (l * S1)) * e1 + w * a * h2
  have e3 : Real.exp (l * (S1 - S2)) ≤ 27 := by
    by_contra hcon
    have hcon := not_le.1 hcon
    have h1 : 2 / 10 * (19 / 100) ≤ y * b := mul_le_mul hy hb (by norm_num) (by linarith)
    have h2 : w * a ≤ 1 := mul_le_one₀ hw ha.le ha1
    nlinarith
  have e4 : (27 : ℝ) ≤ Real.exp 4 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have h3 : (27 / 10 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    norm_num at h3
    linarith
  have hdiff := Real.exp_le_exp.1 (e3.trans e4)
  by_contra hcon
  have hcon := not_le.1 hcon
  have h2 : 2 * 10 ^ 11 * (1 / 10 ^ 10) < l * (S1 - S2) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl (by norm_num)) ?_
    exact mul_lt_mul_of_pos_left hcon hl0
  norm_num at h2
  linarith

/-- `e^(−900000)` is at most `10⁻⁹`. -/
lemma exp_neg_nine_hundred_thousand_le : Real.exp (-900000) ≤ 1 / 10 ^ 9 := by
  have h := Real.add_one_le_exp (450000 : ℝ)
  have h2 : Real.exp 900000 = Real.exp 450000 * Real.exp 450000 := by
    rw [← Real.exp_add]; norm_num
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  rw [h2]
  nlinarith

/-- **The masses of stage `1`.** At base masses `a`, `b`, `c` with `b` between `0.19` and `0.1905`
and `c` at most `e^(−900000)`, a stationary law of strength `l` whose scaled repeats are `9` has `y`
between `0.2` and `0.2505`, `w ≤ 1`, and expected hits at size `2` no fewer than at size `1` less
`0.001`. Here the base and the stage law each sum to one, `a + 3b/10⁶ + c = 1` and
`y + 3w/10⁶ + σ = 1`, with all these masses positive, `l ≥ 0` and `Z > 0`. -/
theorem stageOne_numbers {a b c y w σ l Z : ℝ} (ha : 0 < a) (hb : 19 / 100 ≤ b)
    (hb1 : b ≤ 1905 / 10000) (hc : 0 < c) (hc1 : c ≤ Real.exp (-900000))
    (hsum : a + 3 * b / 10 ^ 6 + c = 1) (hy : 0 < y) (hw : 0 < w) (hσ : 0 < σ)
    (hsum' : y + 3 * w / 10 ^ 6 + σ = 1) (hl : 0 ≤ l) (hZ : 0 < Z)
    (hys : y = a * Real.exp (-(l * stale (a / 10 ^ 6) (y / 10 ^ 6) 0 5 0)) / Z)
    (hws : w = b * Real.exp (-(l * stale (b / 10 ^ 6) (w / 10 ^ 6) 0 5 0)) / Z)
    (hσs : σ = c * Real.exp (-(l * stale (c / (13 * 10 ^ 6)) (σ / (13 * 10 ^ 6)) 0 5 0)) / Z)
    (htot : total a y 0 b w 0 c σ 0 = 9) :
    2 / 10 ≤ y ∧ y ≤ 2505 / 10000 ∧ w ≤ 1 ∧ 3 * a + 5 * y - 3 * b - 1 / 1000 ≤ 5 * w := by
  have hc2 := hc1.trans exp_neg_nine_hundred_thousand_le
  norm_num at hsum hsum' hc2
  have ha1 : a ≤ 1 := by linarith
  have ha2 : 999999 / 1000000 ≤ a := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hσ1 : σ ≤ 1 := by linarith
  have hw6 : w ≤ 10 ^ 6 := by norm_num; linarith
  obtain ⟨t1, t2, t3, -⟩ := total_mem ha.le ha1 hy.le hy1 le_rfl zero_le_one
    (by linarith : 0 ≤ b) (by norm_num; linarith) hw.le hw6 le_rfl (by norm_num) hc.le
    (by linarith) hσ.le hσ1 le_rfl zero_le_one
  rw [htot] at t1 t2 t3
  have hy272 : y ≤ 272 / 1000 := by
    by_contra hcon
    have hcon := not_le.1 hcon
    simp only [pairs, mul_zero, add_zero, zero_pow two_ne_zero] at t3
    have e1 : 999998 / 1000000 ≤ a ^ 2 := by nlinarith
    have e2 : 999999 / 1000000 * (272 / 1000) ≤ a * y := mul_le_mul ha2 hcon.le (by norm_num) ha.le
    have e3 : (272 / 1000) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hcon.le 2
    have e4 : 0 ≤ 9 * w ^ 2 / 10 ^ 6 := by positivity
    norm_num at e2 e3
    linarith
  have hw1 : w ≤ 1 := stageOne_mass_two_le ha ha1 hb hb1 (by linarith) hy hy272 hw6 hl hZ hys hws
  have hP2 : pairs b w 0 ≤ 48 := by
    simp only [pairs, mul_zero, add_zero, zero_pow two_ne_zero]
    have e1 : b ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have e2 : b * w ≤ 1 := mul_le_one₀ (by linarith) hw.le hw1
    have e3 : w ^ 2 ≤ 1 := pow_le_one₀ hw.le hw1
    linarith
  obtain ⟨hyl, hyu⟩ := stageOne_range (by norm_num; linarith) ha1 hc.le (by norm_num; linarith)
    hy.le hσ.le (by linarith) (by norm_num; linarith) (by norm_num at t1; linarith) t2
  refine ⟨hyl, hyu, hw1, ?_⟩
  obtain ⟨a0, a1⟩ := scaled_mem ha.le (by linarith)
  obtain ⟨b0, b1⟩ := scaled_mem (x := b) (by linarith) (by linarith)
  obtain ⟨y0, y1⟩ := scaled_mem hy.le (by linarith)
  obtain ⟨w0, w1⟩ := scaled_mem hw.le hw6
  have s1u := stale_le a0 a1 y0 y1 le_rfl zero_le_one 5 0
  have s1l := le_stale a0 a1 y0 y1 le_rfl zero_le_one 5 0
  have s2u := stale_le b0 b1 w0 w1 le_rfl zero_le_one 5 0
  have s3 : 0 ≤ stale (c / (13 * 10 ^ 6)) (σ / (13 * 10 ^ 6)) 0 5 0 := by
    have h1 := stale_mono (p := c / (13 * 10 ^ 6)) (q := 0) (q' := σ / (13 * 10 ^ 6)) (r := 0)
      (r' := 0) ((div_le_one (by norm_num)).2 (by linarith)) (by positivity)
      ((div_le_one (by norm_num)).2 (by linarith)) le_rfl zero_le_one 5 0
    have h2 : (1 - c / (13 * 10 ^ 6)) ^ 3 ≤ 1 := pow_le_one₀
      (by rw [sub_nonneg, div_le_one (by norm_num)]; linarith)
      (by linarith [show 0 ≤ c / (13 * 10 ^ 6) by positivity])
    refine le_trans ?_ h1
    rw [stale]
    simpa using h2
  generalize stale (a / 10 ^ 6) (y / 10 ^ 6) 0 5 0 = S1 at *
  generalize stale (b / 10 ^ 6) (w / 10 ^ 6) 0 5 0 = S2 at *
  generalize stale (c / (13 * 10 ^ 6)) (σ / (13 * 10 ^ 6)) 0 5 0 = S3 at *
  norm_num at s1u s1l s2u
  have hlb := stageOne_strength (by linarith) hc hc1 hy (by linarith) (by linarith) hl hZ hys hσs s3
    (by norm_num; linarith)
  have hd := stageOne_stale_sub_le ha ha1 hb hyl hw1 hlb hZ hys hws
  have hsq : (3 * (a / 1000000) + 5 * (y / 1000000)) ^ 2 ≤ (5 / 1000000) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  norm_num at hsq hd
  linarith

/-- Masses strictly within the budget of stage `1`: a thousandth on each of the first two sizes.
Here `a, b, σ` lie in `[0, 1]` and `c` in `[0, 10⁻⁹]`. -/
theorem stageOne_test_lt {a b c : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1 / 10 ^ 9) {σ : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    total a (1 / 1000) 0 b (1 / 1000) 0 c σ 0 < 9 := by
  have h := (total_mem ha ha1 (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num) le_rfl zero_le_one
    hb (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num) le_rfl (by norm_num) hc
    (hc1.trans (by norm_num)) hσ hσ1 le_rfl zero_le_one).1
  refine h.trans_lt ?_
  simp only [pairs, mul_zero, add_zero, zero_pow two_ne_zero]
  norm_num at hc1
  have e1 : a ^ 2 ≤ 1 := pow_le_one₀ ha ha1
  have e2 : b ^ 2 ≤ 1 := pow_le_one₀ hb hb1
  have e3 : c ^ 2 ≤ 1 := pow_le_one₀ hc (by linarith)
  have e4 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ hσ1
  have e5 : c * σ ≤ 1 / 1000000000 := by nlinarith
  norm_num
  linarith

/-- Where the long outcomes keep the factor of size `2`, the budget of stage `1` fails. Here
`0.999999 ≤ a ≤ 1`, `0.19 ≤ b ≤ 0.1905`, `0 ≤ c ≤ 10⁻⁹`, `y, w, σ ≥ 0` and `y + 3w/10⁶ + σ = 1`. -/
theorem stageOne_tied_false {a b c y w σ : ℝ} (ha : 999999 / 1000000 ≤ a) (ha1 : a ≤ 1)
    (hb : 19 / 100 ≤ b) (hb1 : b ≤ 1905 / 10000) (hc : 0 ≤ c) (hc1 : c ≤ 1 / 10 ^ 9) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hσ : 0 ≤ σ) (hsum' : y + 3 * w / 10 ^ 6 + σ = 1) (htie : σ * b = w * c)
    (htot : total a y 0 b w 0 c σ 0 ≤ 9) : False := by
  norm_num at hsum' hc1
  have hw6 : w ≤ 10 ^ 6 := by norm_num; linarith
  have h := (total_mem (by linarith : 0 ≤ a) ha1 hy (by linarith) le_rfl zero_le_one
    (by linarith : 0 ≤ b) (by linarith) hw hw6 le_rfl (by norm_num) hc (by linarith) hσ
    (by linarith) le_rfl zero_le_one).2.2.1
  simp only [pairs, mul_zero, add_zero, zero_pow two_ne_zero] at h
  have hay : 0 ≤ a * y := mul_nonneg (by linarith) hy
  have hw2 : w ≤ 1100 := by
    by_contra hcon
    have hcon := not_le.1 hcon
    have e1 : (1100 : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by norm_num) hcon.le 2
    have e2 := sq_nonneg a
    have e3 := sq_nonneg y
    norm_num at e1 h
    linarith
  have hσ1 : σ ≤ 1 / 1000 := by
    have e1 : w * c ≤ 1100 * (1 / 1000000000) := mul_le_mul hw2 hc1 hc (by norm_num)
    have e2 : σ * (19 / 100) ≤ σ * b := mul_le_mul_of_nonneg_left hb hσ
    linarith
  have hy1 : 99 / 100 ≤ y := by linarith
  have e1 : (99 / 100 : ℝ) * (99 / 100) ≤ a * y := mul_le_mul (by linarith) hy1 (by norm_num)
    (by linarith)
  have e2 := sq_nonneg a
  have e3 := sq_nonneg y
  have e4 := sq_nonneg w
  norm_num at h e1
  linarith

/-! ### Stage `2` -/

/-- Where the long outcomes keep the factor of size `2`, the budget of stage `2` fails. Here
`a ∈ [0, 1]`, `0.19 ≤ b ≤ 0.1905`, `0 ≤ c ≤ 10⁻⁹`, `y, w, σ` lie in `[0, 1]`, `z, t, ρ ≥ 0` and
`z + 3t/10⁶ + ρ = 1`. -/
theorem stageTwo_tied_false {a b c y w σ z t ρ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 19 / 100 ≤ b) (hb1 : b ≤ 1905 / 10000) (hc : 0 ≤ c) (hc1 : c ≤ 1 / 10 ^ 9) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hρ : 0 ≤ ρ) (hsum : z + 3 * t / 10 ^ 6 + ρ = 1) (htie : ρ * b = t * c)
    (htot : total a y z b w t c σ ρ ≤ 25) : False := by
  norm_num at hsum hc1
  have ht6 : t ≤ 10 ^ 6 := by norm_num; linarith
  have h := (total_mem ha ha1 hy hy1 hz (by linarith) (by linarith : 0 ≤ b) (by linarith) hw
    (by linarith) ht ht6 hc (by linarith) hσ hσ1 hρ (by linarith)).2.2.2
  have hP : 120 * z ^ 2 ≤ pairs a y z := by
    have : 0 ≤ 3 * a ^ 2 + 18 * a * y + 15 * y ^ 2 + 48 * a * z + 96 * y * z := by positivity
    rw [pairs]
    linarith
  have hz2 := sq_nonneg z
  have ht2 : t ≤ 1100 := by
    by_contra hcon
    have hcon := not_le.1 hcon
    have e1 : (1100 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) hcon.le 2
    norm_num at e1 h
    linarith
  have hρ1 : ρ ≤ 1 / 1000 := by
    have e1 : t * c ≤ 1100 * (1 / 1000000000) := mul_le_mul ht2 hc1 hc (by norm_num)
    have e2 : ρ * (19 / 100) ≤ ρ * b := mul_le_mul_of_nonneg_left hb hρ
    linarith
  have e1 : (99 / 100 : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have e4 := sq_nonneg t
  norm_num at h e1
  linarith

/-- **Masses strictly within the budget of stage `2`**, at a stage `1` whose scaled repeats are at
most `9` and whose `y` is at least `0.2`: a thousandth on each of the first two sizes. Here
`a, b, w, ρ` lie in `[0, 1]`, `c` in `[0, 10⁻⁹]`, `y ≤ 0.2505` and `0 ≤ σ ≤ 1 − y`. -/
theorem stageTwo_test_lt {a b c y w σ ρ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1 / 10 ^ 9) (hy : 2 / 10 ≤ y) (hy1 : y ≤ 2505 / 10000) (hw : 0 ≤ w)
    (hw1 : w ≤ 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 - y) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (htot : total a y 0 b w 0 c σ 0 ≤ 9) :
    total a y (1 / 1000) b w (1 / 1000) c σ ρ < 25 := by
  have h1 := (total_mem ha ha1 (by linarith : 0 ≤ y) (by linarith) le_rfl zero_le_one hb
    (by linarith) hw (by linarith) le_rfl (by norm_num) hc (hc1.trans (by norm_num)) hσ
    (by linarith) le_rfl zero_le_one).2.1
  have h2 := (total_mem ha ha1 (by linarith : 0 ≤ y) (by linarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num) hb (by linarith) hw (by linarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by norm_num) hc (hc1.trans (by norm_num)) hσ
    (by linarith) hρ hρ1).1
  refine h2.trans_lt ?_
  simp only [pairs, mul_zero, add_zero, zero_pow two_ne_zero] at h1 ⊢
  norm_num at hc1
  have e1 : b ^ 2 ≤ 1 := pow_le_one₀ hb hb1
  have e2 : b * w ≤ 1 := mul_le_one₀ hb1 hw hw1
  have e3 : w ^ 2 ≤ 1 := pow_le_one₀ hw hw1
  have e4 : σ * ρ ≤ 8 / 10 := by nlinarith
  have e5 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ hρ1
  have e6 : c * ρ ≤ 1 / 1000000000 := by nlinarith
  norm_num
  linarith

/-- **Stationarity forces mass on the first size at stage `2`**: its scaled mass `z` is at least
`0.0398` when `z·b ≤ t·a`. Here `z = a·exp(−l·S)/Z` and `t = b·exp(−l·S')/Z` with `S, S'` the
stalenesses over the three stages, `l > 0`, `Z > 0`, `0.999999 ≤ a ≤ 1`, `0.19 ≤ b ≤ 0.1905`, `y, w`
in `[0, 1]`, `3a + 5y − 3b − 0.001 ≤ 5w`, `0 < z ≤ 1` and `t ≤ 10⁶`. -/
lemma stageTwo_mass_ge {a b y w z t l Z : ℝ} (ha : 999999 / 1000000 ≤ a) (ha1 : a ≤ 1)
    (hb : 19 / 100 ≤ b) (hb1 : b ≤ 1905 / 10000) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hw : 0 ≤ w)
    (hw1 : w ≤ 1) (hyw : 3 * a + 5 * y - 3 * b - 1 / 1000 ≤ 5 * w) (hz : 0 < z) (hz1 : z ≤ 1)
    (ht1 : t ≤ 10 ^ 6) (hl : 0 < l) (hZ : 0 < Z)
    (hzs : z = a * Real.exp (-(l * stale (a / 10 ^ 6) (y / 10 ^ 6) (z / 10 ^ 6) 6 15)) / Z)
    (hts : t = b * Real.exp (-(l * stale (b / 10 ^ 6) (w / 10 ^ 6) (t / 10 ^ 6) 6 15)) / Z)
    (hcon : z * b ≤ t * a) : 398 / 10000 ≤ z := by
  have hzb : 0 ≤ z * b := mul_nonneg hz.le (by linarith)
  have hzb1 : z * b ≤ 1905 / 10000 := by nlinarith
  have ht0 : z * b ≤ t := by
    have : 0 ≤ t := by
      by_contra h
      have h := not_le.1 h
      nlinarith
    nlinarith
  obtain ⟨a0, a1⟩ := scaled_mem (x := a) (by linarith) (by linarith)
  obtain ⟨b0, b1⟩ := scaled_mem (x := b) (by linarith) (by linarith)
  obtain ⟨y0, y1⟩ := scaled_mem hy (by linarith)
  obtain ⟨w0, w1⟩ := scaled_mem hw (by linarith)
  obtain ⟨z0, z1⟩ := scaled_mem hz.le (by linarith)
  obtain ⟨t0, t1⟩ := scaled_mem (hzb.trans ht0) ht1
  obtain ⟨q0, q1⟩ := scaled_mem hzb (by linarith)
  have h1 := stale_le a0 a1 y0 y1 z0 z1 6 15
  have h2 := le_stale b0 b1 w0 w1 q0 q1 6 15
  have h3 := stale_mono (p := b / 10 ^ 6) (r := z * b / 10 ^ 6) (r' := t / 10 ^ 6) b1
    (le_refl (w / 10 ^ 6)) w1 (div_le_div_of_nonneg_right ht0 (by norm_num)) t1 6 15
  have hc := cross_eq hZ hzs hts
  generalize stale (a / 10 ^ 6) (y / 10 ^ 6) (z / 10 ^ 6) 6 15 = S1 at *
  generalize stale (b / 10 ^ 6) (w / 10 ^ 6) (t / 10 ^ 6) 6 15 = S2 at *
  have h4 : S2 ≤ S1 := by
    have e1 : z * b * Real.exp (-(l * S1)) ≤ z * b * Real.exp (-(l * S2)) := by
      rw [← hc]
      exact mul_le_mul_of_nonneg_right hcon (Real.exp_pos _).le
    have e2 := Real.exp_le_exp.1 (le_of_mul_le_mul_left e1 (by nlinarith))
    exact le_of_mul_le_mul_left (by linarith) hl
  have hsq : (3 * (b / 10 ^ 6) + ((6 : ℕ) : ℝ) * (w / 10 ^ 6) +
      ((15 : ℕ) : ℝ) * (z * b / 10 ^ 6)) ^ 2 ≤ (10 / 10 ^ 6) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
  have h5 := (h2.trans h3).trans (h4.trans h1)
  norm_num at h5 hsq
  nlinarith

/-- The pairs that stage `2` adds on the first and the last size exceed `16.01`, its mass on the
first size being at least `0.0398`. Here `a ≥ 0.999999`, `c ≥ 0`, `y ≥ 0.2`, `σ ≥ 0.7494` and
`ρ ≥ 0.997 − z` with `ρ ≥ 0`. -/
lemma stageTwo_pairs_lt {a c y σ z ρ : ℝ} (ha : 999999 / 1000000 ≤ a) (hc : 0 ≤ c)
    (hy : 2 / 10 ≤ y) (hz : 0 ≤ z) (hρ : 0 ≤ ρ) (hzl : 398 / 10000 ≤ z)
    (hσl : 7494 / 10000 ≤ σ) (hρl : 997 / 1000 - z ≤ ρ) :
    pairs a y 0 + pairs c σ 0 / 13 + 1601 / 100 < pairs a y z + pairs c σ ρ / 13 := by
  have e4 : 999999 / 1000000 * z ≤ a * z := mul_le_mul_of_nonneg_right ha hz
  have e5 : 2 / 10 * z ≤ y * z := mul_le_mul_of_nonneg_right hy hz
  have e6 : 0 ≤ c * ρ := mul_nonneg hc hρ
  have e7 : 7494 / 10000 * (997 / 1000 - z) ≤ σ * ρ :=
    (mul_le_mul_of_nonneg_left hρl (by norm_num)).trans (mul_le_mul_of_nonneg_right hσl hρ)
  have e8 : 2 * (957 / 1000) * (997 / 1000 - z) - (957 / 1000) ^ 2 ≤ ρ ^ 2 := by
    have := sq_nonneg (ρ - 957 / 1000)
    have h : (ρ - 957 / 1000) ^ 2 = ρ ^ 2 - 2 * (957 / 1000) * ρ + (957 / 1000) ^ 2 := by ring
    linarith
  have e9 : 2 * (398 / 10000) * z - (398 / 10000) ^ 2 ≤ z ^ 2 := by
    have := sq_nonneg (z - 398 / 10000)
    have h : (z - 398 / 10000) ^ 2 = z ^ 2 - 2 * (398 / 10000) * z + (398 / 10000) ^ 2 := by ring
    linarith
  have h1 : pairs a y z + pairs c σ ρ / 13 - (pairs a y 0 + pairs c σ 0 / 13) =
      48 * (a * z) + 96 * (y * z) + 120 * z ^ 2 +
        (48 * (c * ρ) + 96 * (σ * ρ) + 120 * ρ ^ 2) / 13 := by
    rw [pairs, pairs, pairs, pairs]; ring
  generalize a * z = X1 at *
  generalize y * z = X2 at *
  generalize c * ρ = X3 at *
  generalize σ * ρ = X4 at *
  generalize z ^ 2 = X5 at *
  generalize ρ ^ 2 = X6 at *
  generalize pairs a y z + pairs c σ ρ / 13 = X7 at *
  generalize pairs a y 0 + pairs c σ 0 / 13 = X8 at *
  norm_num at e8 e9
  linarith

/-- **The budget of stage `2` fails** where the factor at size `2` is at least the factor at size
`1`: so it is strictly below. Here the masses of stage `2`, `z, t > 0` and `ρ ≥ 0` with
`z + 3t/10⁶ + ρ = 1`, are stationary at a strength `l > 0` with `Z > 0` and their scaled repeats are
at most `25`; those of stage `1` sum to one as `y + 3w/10⁶ + σ = 1`, their scaled repeats are at
least `9`, `0.2 ≤ y ≤ 0.2505`, `0 ≤ w ≤ 1`, `σ ≥ 0` and `3a + 5y − 3b − 0.001 ≤ 5w`; and
`0.999999 ≤ a ≤ 1`, `0.19 ≤ b ≤ 0.1905`, `0 ≤ c ≤ 10⁻⁹`. -/
theorem stageTwo_factor_lt {a b c y w σ z t ρ l Z : ℝ} (ha : 999999 / 1000000 ≤ a) (ha1 : a ≤ 1)
    (hb : 19 / 100 ≤ b) (hb1 : b ≤ 1905 / 10000) (hc : 0 ≤ c) (hc1 : c ≤ 1 / 10 ^ 9)
    (hy : 2 / 10 ≤ y) (hy1 : y ≤ 2505 / 10000) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hyw : 3 * a + 5 * y - 3 * b - 1 / 1000 ≤ 5 * w) (hσ : 0 ≤ σ)
    (hsum' : y + 3 * w / 10 ^ 6 + σ = 1) (hz : 0 < z) (ht : 0 < t) (hρ : 0 ≤ ρ)
    (hsum : z + 3 * t / 10 ^ 6 + ρ = 1) (hl : 0 < l) (hZ : 0 < Z)
    (hzs : z = a * Real.exp (-(l * stale (a / 10 ^ 6) (y / 10 ^ 6) (z / 10 ^ 6) 6 15)) / Z)
    (hts : t = b * Real.exp (-(l * stale (b / 10 ^ 6) (w / 10 ^ 6) (t / 10 ^ 6) 6 15)) / Z)
    (htot : 9 ≤ total a y 0 b w 0 c σ 0) (htot' : total a y z b w t c σ ρ ≤ 25) :
    t * a < z * b := by
  by_contra hcon
  have hcon := not_lt.1 hcon
  norm_num at hsum hsum' hc1
  have hz1 : z ≤ 1 := by linarith
  have ht1 : t ≤ 10 ^ 6 := by norm_num; linarith
  have hzl := stageTwo_mass_ge ha ha1 hb hb1 (by linarith) (by linarith) hw hw1 hyw hz hz1 ht1 hl hZ
    hzs hts hcon
  have h1 := (total_mem (by linarith : 0 ≤ a) ha1 (by linarith : 0 ≤ y) (by linarith) le_rfl
    zero_le_one (by linarith : 0 ≤ b) (by linarith) hw (by linarith) le_rfl (by norm_num) hc
    (by linarith) hσ (by linarith) le_rfl zero_le_one).1
  obtain ⟨-, h2, -, h3⟩ := total_mem (by linarith : 0 ≤ a) ha1 (by linarith : 0 ≤ y) (by linarith)
    hz.le hz1 (by linarith : 0 ≤ b) (by linarith) hw (by linarith) ht.le ht1 hc (by linarith) hσ
    (by linarith) hρ (by linarith)
  have ht2 : t ≤ 1000 := by
    by_contra h
    have h := not_le.1 h
    have e1 : (1000 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) h.le 2
    have e2 : 3 - 1 / 1000 ≤ pairs a y z := by
      have : 0 ≤ 18 * a * y + 15 * y ^ 2 + 48 * a * z + 96 * y * z + 120 * z ^ 2 := by
        have : 0 ≤ a := by linarith
        have : 0 ≤ y := by linarith
        positivity
      rw [pairs]
      nlinarith
    norm_num at e1 h3
    linarith
  have h4 := stageTwo_pairs_lt ha hc hy hz.le hρ hzl (by linarith : 7494 / 10000 ≤ σ)
    (by linarith)
  have hP2 : pairs b w 0 ≤ 48 := by
    simp only [pairs, mul_zero, add_zero, zero_pow two_ne_zero]
    have e1 : b ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have e2 : b * w ≤ 1 := mul_le_one₀ (by linarith) hw hw1
    have e3 : w ^ 2 ≤ 1 := pow_le_one₀ hw hw1
    linarith
  norm_num at h1 h2 h4
  linarith

end PricedGrammars.ThreeSizesFactorFall
