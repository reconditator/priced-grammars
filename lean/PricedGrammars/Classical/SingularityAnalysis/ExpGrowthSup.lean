/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
import Mathlib.Algebra.Order.Ring.Star

/-!
# The exponential growth rate and the convergence of a series

For a sequence `u : ℕ → [0, ∞]`, Mathlib's upper exponential growth rate `expGrowthSup u`
decides the convergence of `Σ u n` as an abscissa does: a finite sum forces a rate at most `0`,
and a strictly negative rate with finite terms makes the sum finite. A real power `u^β`,
`β ≥ 0`, multiplies the rate by `β`.

## Main results

* `ExpGrowth.expGrowthSup_le_zero_of_tsum_ne_top` — `Σ u n ≠ ⊤ → expGrowthSup u ≤ 0`.
* `ExpGrowth.tsum_ne_top_of_expGrowthSup_neg` — finite terms and `expGrowthSup u < 0` give
  `Σ u n ≠ ⊤`.
* `ExpGrowth.expGrowthSup_rpow` — `expGrowthSup (u^β) = β·expGrowthSup u` for `β ≥ 0`.
* `ExpGrowth.tsum_eq_top_of_expGrowthSup_pos` — a strictly positive rate makes the sum infinite.
* `ExpGrowth.expGrowthSup_mul_pow`, `ExpGrowth.tsum_mul_pow_ne_top`,
  `ExpGrowth.tsum_mul_pow_eq_top` — for `z ∉ {0, ⊤}`, multiplying by `zⁿ` shifts the rate by
  `log z`, and the power series is finite below its radius (finite terms assumed) and infinite
  above it.

## Modeling decisions

* Rates live in `EReal`, terms in `[0, ∞]`, as in Mathlib's `ExpGrowth`.

## Scope

* The rate-zero case is not decided: a rate of exactly `0` is compatible with both a finite and an
  infinite sum, and nothing here separates them.

## Tags

exponential growth rate, abscissa of convergence, series
-/

@[expose] public section

namespace ExpGrowth

open Filter Set ExpGrowth in
open scoped ENNReal Topology BigOperators in
/-- **A finite total forces a nonpositive growth rate.** Every stratum is bounded
by the total, and a nonzero finite constant has growth rate `0`. -/
theorem expGrowthSup_le_zero_of_tsum_ne_top {u : ℕ → ENNReal} (h : ∑' (n : ℕ), u n ≠ ⊤) :
    ExpGrowth.expGrowthSup u ≤ (0 : EReal) := by
  by_cases hz : ∑' n, u n = 0
  · have hu : u = 0 := by
      funext n
      have hn : u n ≤ 0 := (ENNReal.le_tsum n).trans hz.le
      simpa using nonpos_iff_eq_zero.1 hn
    rw [hu, expGrowthSup_zero]; exact bot_le
  · have hle : u ≤ fun _ => ∑' n, u n := fun n => ENNReal.le_tsum n
    calc expGrowthSup u ≤ expGrowthSup (fun _ => ∑' n, u n) := expGrowthSup_monotone hle
      _ = 0 := expGrowthSup_const hz h

open Filter Set ExpGrowth in
open scoped ENNReal Topology BigOperators in
/-- A real power `β ≥ 0` scales an exponential growth rate by `β`. -/
theorem expGrowthSup_rpow {β : ℝ} (hβ : (0 : ℝ) ≤ β) (u : ℕ → ENNReal) : (ExpGrowth.expGrowthSup
    fun n
    ↦ u n ^ β) = (↑β : EReal) * ExpGrowth.expGrowthSup u := by
  rw [ExpGrowth.expGrowthSup, ExpGrowth.expGrowthSup,
    ← EReal.limsup_const_mul_of_nonneg_of_ne_top (f := atTop)
      (u := fun n : ℕ => ENNReal.log (u n) / (n : EReal)) (c := (β : EReal))
      (by exact_mod_cast hβ) (EReal.coe_ne_top β)]
  refine limsup_congr (Eventually.of_forall fun n => ?_)
  rw [ENNReal.log_rpow, EReal.mul_div]

open Filter Set ExpGrowth in
open scoped ENNReal Topology BigOperators in
/-- **A strictly negative growth rate makes the total finite**, provided every
stratum is finite (the strata are eventually dominated by a geometric sequence
of ratio `< 1`). -/
theorem tsum_ne_top_of_expGrowthSup_neg {u : ℕ → ENNReal} (hfin : ∀ (n : ℕ), u n ≠ ⊤)
    (h : ExpGrowth.expGrowthSup u < (0 : EReal)) : ∑' (n : ℕ), u n ≠ ⊤ := by
  obtain ⟨a, hua, ha0⟩ := exists_between h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_le_exp hua)
  set b : ℝ≥0∞ := EReal.exp a with hbdef
  have hb1 : b < 1 := by
    have hlog : ENNReal.log b < ENNReal.log 1 := by
      rw [hbdef, EReal.log_exp, ENNReal.log_one]; exact ha0
    simpa using ENNReal.logOrderIso.lt_iff_lt.1 hlog
  have hpow : ∀ n : ℕ, EReal.exp (a * n) = b ^ n := by
    intro n; rw [hbdef, mul_comm, EReal.exp_nmul]
  -- the head, supported on `Finset.range N`
  have hhead : (∑' n : ℕ, if n < N then u n else 0) ≠ ⊤ := by
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn => if_neg (by simpa using hn))]
    refine (ENNReal.sum_lt_top.2 fun n hn => ?_).ne
    rw [if_pos (Finset.mem_range.1 hn)]
    exact (hfin n).lt_top
  -- the tail, dominated by a geometric series
  have htail : (∑' n : ℕ, if n < N then 0 else b ^ n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (tsum_geometric_lt_top.2 hb1).ne ?_
    exact ENNReal.tsum_le_tsum fun n => by split <;> simp
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hhead, htail⟩) ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases hn : n < N
  · simp [hn]
  · have := (hN n (le_of_not_gt hn)).trans_eq (hpow n)
    simpa [hn] using this

section PowerSeries

open Filter Set
open scoped ENNReal

/-- **A strictly positive growth rate makes the total infinite.** -/
theorem tsum_eq_top_of_expGrowthSup_pos {u : ℕ → ℝ≥0∞} (h : 0 < expGrowthSup u) :
    ∑' n, u n = ⊤ := by
  by_contra hne
  exact absurd (expGrowthSup_le_zero_of_tsum_ne_top hne) (not_le.2 h)

/-! ### A geometric factor shifts an exponential growth rate -/

/-- **A geometric factor shifts an exponential growth rate by the logarithm of its ratio.** The
ratio is assumed neither `0` nor `⊤` so that the shift is a finite one rather than an
indeterminate sum. -/
theorem expGrowthSup_mul_pow {u : ℕ → ℝ≥0∞} {z : ℝ≥0∞} (hz0 : z ≠ 0) (hztop : z ≠ ⊤) :
    ExpGrowth.expGrowthSup (fun n => u n * z ^ n)
      = ENNReal.log z + ExpGrowth.expGrowthSup u := by
  have hpowSup : ExpGrowth.expGrowthSup (fun n : ℕ => z ^ n) = ENNReal.log z :=
    ExpGrowth.expGrowthSup_pow
  have hpowInf : ExpGrowth.expGrowthInf (fun n : ℕ => z ^ n) = ENNReal.log z :=
    ExpGrowth.expGrowthInf_pow
  have hfun : (fun n : ℕ => u n * z ^ n) = (fun n : ℕ => z ^ n) * u := by
    funext n
    exact mul_comm _ _
  rw [hfun]
  refine le_antisymm ?_ ?_
  · refine (ExpGrowth.expGrowthSup_mul_le (Or.inl (by rw [hpowSup]; simp [hz0]))
      (Or.inl (by rw [hpowSup]; simp [hztop]))).trans_eq ?_
    rw [hpowSup]
  · have h := ExpGrowth.le_expGrowthSup_mul' (u := fun n : ℕ => z ^ n) (v := u)
    rwa [hpowInf] at h

/-- **Below the radius the power series is finite.** For finite terms and `z ∉ {0, ⊤}` with
`log z` strictly below minus the growth rate, `∑ u n · zⁿ` is finite. -/
theorem tsum_mul_pow_ne_top {u : ℕ → ℝ≥0∞} (hu : ∀ n, u n ≠ ⊤) {z : ℝ≥0∞} (hz0 : z ≠ 0)
    (hztop : z ≠ ⊤) (h : ENNReal.log z < -ExpGrowth.expGrowthSup u) :
    ∑' n : ℕ, u n * z ^ n ≠ ⊤ := by
  refine ExpGrowth.tsum_ne_top_of_expGrowthSup_neg
    (fun n => ENNReal.mul_ne_top (hu n) (ENNReal.pow_ne_top hztop)) ?_
  rw [expGrowthSup_mul_pow hz0 hztop]
  exact (EReal.lt_sub_iff_add_lt (Or.inr (by simp [hztop])) (Or.inr (by simp [hz0]))).1
    (by rwa [zero_sub])

/-- **Above the radius the power series diverges**: for `z ∉ {0, ⊤}` with `log z` strictly
above minus the growth rate, `∑ u n · zⁿ = ⊤`. -/
theorem tsum_mul_pow_eq_top {u : ℕ → ℝ≥0∞} {z : ℝ≥0∞} (hz0 : z ≠ 0) (hztop : z ≠ ⊤)
    (h : -ExpGrowth.expGrowthSup u < ENNReal.log z) : ∑' n : ℕ, u n * z ^ n = ⊤ := by
  refine tsum_eq_top_of_expGrowthSup_pos ?_
  rw [expGrowthSup_mul_pow hz0 hztop]
  exact (EReal.sub_lt_iff (Or.inr (by simp)) (Or.inr (by simp))).1 (by rwa [zero_sub])

end PowerSeries

end ExpGrowth
