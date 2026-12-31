/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Interval ends for the spread of a row known only within bounds

A row is a probability vector `P` over a finite index set together with a value `y_p` at every
index. Its *spread* is the variance `Var(y) = Σ_p P(p)·(y_p − μ)²`, `μ = Σ_p P(p)·y_p`, and the
*co-spread* of two value vectors is the covariance `Σ_p P(p)·(y_p − μ)·(y′_p − μ′)`. This module
names interval ends for both when the row is known only as `P̲ ≤ P ≤ P̄`, every value only as
`y̲_p ≤ y_p ≤ ȳ_p`, and the mean only as `μ̲ ≤ μ ≤ μ̄`.

## Main definitions

* `Real.intervalGap`: the distance between two closed intervals (`0` when they meet).
* `Real.intervalMulLo`, `Real.intervalMulHi`: the least and greatest products of a point of one
  interval
  with a point of another.
* `Real.rowSpreadLo`: `Σ_p P̲(p)·gap([y̲_p, ȳ_p], [μ̲, μ̄])²`.
* `Real.rowSpreadHi`: `Σ_p P̄(p)·max((y̲_p − c)², (ȳ_p − c)²)`, `c` the midpoint of `[μ̲, μ̄]`.
* `Real.rowCoSpreadLo`, `Real.rowCoSpreadHi`: `Σ_p` of the least (greatest) of `P̲(p)·t` and
  `P̄(p)·t` at the least (greatest) product `t` of `[y̲_p − μ̄, ȳ_p − μ̲]` with
  `[y̲′_p − c′, ȳ′_p − c′]`, `c′` the midpoint of the second mean interval `[μ̲′, μ̄′]`.

## Main results

* `Real.intervalGap_sq_le`, `Real.sq_sub_le_max_sq`, `Real.min_mul_le_mul_le_max_mul`,
  `Real.intervalMulLo_le_mul_le_intervalMulHi` — the interval facts the ends rest on.
* `Real.sum_mul_sub_sq_eq` — at a row summing to one, `Σ_p P(p)·(y_p − c)² = Var(y) + (μ − c)²`.
* `Real.rowSpreadLo_le_spread_le_rowSpreadHi` — for a row `0 ≤ P̲ ≤ P ≤ P̄` summing to one (or over
  an
  empty index type), values within bounds and a mean interval containing the row mean, the
  spread lies between the two ends.
* `Real.tendsto_rowSpread` — both spread ends tend to `Σ_p P(p)·(y_p − μ)²` when the row, value and
  mean bounds tend to `P`, `y`, `μ`, along any filter.
* `Real.intervalMulLo_self`, `Real.intervalMulHi_self` — at a degenerate box both product ends
  are the product.
* `Real.tendsto_rowCoSpread` — the co-spread ends tend to `Σ_p P(p)·(y_p − μ)·(y′_p − μ′)` when
  the row, value and mean bounds tend to `P`, `y`, `y′`, `μ`, `μ′`, along any filter and with no
  order assumed.

## Modeling decisions

* The ends rest on two identities of a probability row: `Σ_p P(p)·(y_p − c)² = Var(y) + (μ − c)²`
  for every number `c` (so the sum at any `c` lies above the spread, and equals it at `c = μ`),
  and `Σ_p P(p)·(y_p − μ) = 0` (so the co-spread equals `Σ_p P(p)·(y_p − μ)·(y′_p − c′)` for every
  `c′`). The lower spread end bounds each `(y_p − μ)²` below by the squared distance between the
  value's interval and the mean's; the upper end bounds `(y_p − c)²` at the midpoint `c`, which
  tends to `μ` as the mean's interval closes.
* The lower spread end is a sum of nonnegative terms when `P̲ ≥ 0`, so it is floored at `0`
  without a separate `max`.
* The co-spread ends multiply a signed product by a row value known within `[P̲(p), P̄(p)]`,
  taking the smaller (larger) of the two end products; with `0 ≤ P̲` this encloses `P(p)·t`.
* Everything is over an arbitrary finite index type and real vectors, and the ends apply to any row
  whose bounds are given.

## Scope

* The enclosure is proved here for the spread only; the limit is proved for the spread and the
  co-spread. None of the definitions asserts that its inputs are ordered or that the row sums to
  one; the enclosure is proved only under those hypotheses.
* The ends are not claimed to be the tightest possible: the true extreme spread over the box of
  rows, values and means is not computed, only bounds that tend to the spread as the box shrinks to
  a point.
-/

@[expose] public section

noncomputable section

namespace Real

/-- The **distance between the closed intervals** `[a, b]` and `[c, d]`: `0` when they meet,
otherwise the length of the gap between them. -/
def intervalGap (a b c d : ℝ) : ℝ := max 0 (max (c - b) (a - d))

/-- The **least product** of a point of `[a, b]` with a point of `[c, d]`. -/
def intervalMulLo (a b c d : ℝ) : ℝ := min (min (a * c) (a * d)) (min (b * c) (b * d))

/-- The **greatest product** of a point of `[a, b]` with a point of `[c, d]`. -/
def intervalMulHi (a b c d : ℝ) : ℝ := max (max (a * c) (a * d)) (max (b * c) (b * d))

variable {ι : Type*} [Fintype ι]

/-- The **lower end of a row's spread**: `Σ_p P̲(p)·gap([y̲_p, ȳ_p], [μ̲, μ̄])²`, for a lower bound
`P̲` on the row, value intervals `[y̲_p, ȳ_p]` and a mean interval `[μ̲, μ̄]`. -/
def rowSpreadLo (Plo ylo yhi : ι → ℝ) (μlo μhi : ℝ) : ℝ :=
  ∑ p, Plo p * intervalGap (ylo p) (yhi p) μlo μhi ^ 2

/-- The **upper end of a row's spread**: `Σ_p P̄(p)·max((y̲_p − c)², (ȳ_p − c)²)` with `c` the
midpoint of the mean's interval `[μ̲, μ̄]`, for an upper bound `P̄` on the row and value intervals
`[y̲_p, ȳ_p]`. -/
def rowSpreadHi (Phi ylo yhi : ι → ℝ) (μlo μhi : ℝ) : ℝ :=
  ∑ p, Phi p * max ((ylo p - (μlo + μhi) / 2) ^ 2) ((yhi p - (μlo + μhi) / 2) ^ 2)

/-- The **lower end of a row's co-spread** of two value vectors: at every index, the least product
`t` of `[y̲_p − μ̄, ȳ_p − μ̲]` with `[y̲′_p − c′, ȳ′_p − c′]` (`c′` the midpoint of `[μ̲′, μ̄′]`),
weighted by the smaller of `P̲(p)·t` and `P̄(p)·t`, and summed over the indices. Here
`[P̲(p), P̄(p)]` bounds the row, `[y̲_p, ȳ_p]` and `[y̲′_p, ȳ′_p]` the two value vectors, and
`[μ̲, μ̄]` and `[μ̲′, μ̄′]` their means. -/
def rowCoSpreadLo (Plo Phi ylo yhi ylo' yhi' : ι → ℝ) (μlo μhi μlo' μhi' : ℝ) : ℝ :=
  ∑ p, min (Plo p * intervalMulLo (ylo p - μhi) (yhi p - μlo)
      (ylo' p - (μlo' + μhi') / 2) (yhi' p - (μlo' + μhi') / 2))
    (Phi p * intervalMulLo (ylo p - μhi) (yhi p - μlo)
      (ylo' p - (μlo' + μhi') / 2) (yhi' p - (μlo' + μhi') / 2))

/-- The **upper end of a row's co-spread** of two value vectors: at every index, the greatest
product `t` of `[y̲_p − μ̄, ȳ_p − μ̲]` with `[y̲′_p − c′, ȳ′_p − c′]` (`c′` the midpoint of
`[μ̲′, μ̄′]`), weighted by the larger of `P̲(p)·t` and `P̄(p)·t`, and summed over the indices. Here
`[P̲(p), P̄(p)]` bounds the row, `[y̲_p, ȳ_p]` and `[y̲′_p, ȳ′_p]` the two value vectors, and
`[μ̲, μ̄]` and `[μ̲′, μ̄′]` their means. -/
def rowCoSpreadHi (Plo Phi ylo yhi ylo' yhi' : ι → ℝ) (μlo μhi μlo' μhi' : ℝ) : ℝ :=
  ∑ p, max (Plo p * intervalMulHi (ylo p - μhi) (yhi p - μlo)
      (ylo' p - (μlo' + μhi') / 2) (yhi' p - (μlo' + μhi') / 2))
    (Phi p * intervalMulHi (ylo p - μhi) (yhi p - μlo)
      (ylo' p - (μlo' + μhi') / 2) (yhi' p - (μlo' + μhi') / 2))

/-- The gap between two one-point intervals is the distance of the points. -/
theorem intervalGap_self (y m : ℝ) : Real.intervalGap y y m m = |y - m| := by
  have h : max (m - y) (y - m) = |y - m| := by
    rw [abs_eq_max_neg, neg_sub, max_comm]
  rw [intervalGap, h, max_eq_right (abs_nonneg _)]

/-! ### Interval facts -/

/-- The squared gap between two intervals is at most the squared distance of any two of their
points. -/
theorem intervalGap_sq_le {a b c d y m : ℝ} (hy : a ≤ y ∧ y ≤ b) (hm : c ≤ m ∧ m ≤ d) :
    intervalGap a b c d ^ 2 ≤ (y - m) ^ 2 := by
  have h0 : 0 ≤ intervalGap a b c d := le_max_left _ _
  have h1 : intervalGap a b c d ≤ |y - m| :=
    max_le (abs_nonneg _) (max_le
      (((by linarith : c - b ≤ m - y).trans (le_abs_self _)).trans_eq (abs_sub_comm _ _))
      ((by linarith : a - d ≤ y - m).trans (le_abs_self _)))
  calc intervalGap a b c d ^ 2 ≤ |y - m| ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (y - m) ^ 2 := sq_abs _

/-- A square on an interval is largest at an end. -/
theorem sq_sub_le_max_sq {a b c y : ℝ} (hy : a ≤ y ∧ y ≤ b) :
    (y - c) ^ 2 ≤ max ((a - c) ^ 2) ((b - c) ^ 2) := by
  rcases le_total c y with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

/-- A product with a factor in `[a, b]` lies between the products at the two ends. -/
theorem min_mul_le_mul_le_max_mul {a b x : ℝ} (w : ℝ) (hx : a ≤ x ∧ x ≤ b) :
    min (a * w) (b * w) ≤ x * w ∧ x * w ≤ max (a * w) (b * w) := by
  rcases le_total 0 w with hw | hw
  · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
  · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩

/-- **A product of points of two intervals** lies between their least and greatest products. -/
theorem intervalMulLo_le_mul_le_intervalMulHi {a b c d x w : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (hw : c ≤ w ∧ w ≤ d) :
    intervalMulLo a b c d ≤ x * w ∧ x * w ≤ intervalMulHi a b c d := by
  have hxw := min_mul_le_mul_le_max_mul w hx
  have ha : min (a * c) (a * d) ≤ a * w ∧ a * w ≤ max (a * c) (a * d) := by
    have := min_mul_le_mul_le_max_mul a hw
    simpa only [mul_comm _ a] using this
  have hb : min (b * c) (b * d) ≤ b * w ∧ b * w ≤ max (b * c) (b * d) := by
    have := min_mul_le_mul_le_max_mul b hw
    simpa only [mul_comm _ b] using this
  exact ⟨(min_le_min ha.1 hb.1).trans hxw.1, hxw.2.trans (max_le_max ha.2 hb.2)⟩

/-! ### The spread ends enclose the spread -/

/-- At a row summing to one, `Σ_p P(p)·(y_p − c)² = (Σ_p P(p)·y_p² − μ²) + (μ − c)²`,
`μ = Σ_p P(p)·y_p`. -/
theorem sum_mul_sub_sq_eq {P y : ι → ℝ} (h1 : ∑ p, P p = 1) (c : ℝ) :
    ∑ p, P p * (y p - c) ^ 2 =
      (∑ p, P p * y p ^ 2 - (∑ p, P p * y p) ^ 2) + (∑ p, P p * y p - c) ^ 2 := by
  have h : ∀ p, P p * (y p - c) ^ 2 = P p * y p ^ 2 - 2 * c * (P p * y p) + c ^ 2 * P p :=
    fun p => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
  ring

/-- **The spread ends enclose the spread.** For a row `0 ≤ P̲ ≤ P ≤ P̄` with `P` summing to one
(or over an empty index type), values `y̲ ≤ y ≤ ȳ` and a mean interval `[μ̲, μ̄]` containing
`μ = Σ_p P(p)·y_p`, the spread `Σ_p P(p)·y_p² − μ²` lies between `Real.rowSpreadLo` and
`Real.rowSpreadHi`. -/
theorem rowSpreadLo_le_spread_le_rowSpreadHi {P Plo Phi y ylo yhi : ι → ℝ} {μlo μhi : ℝ}
    (hP : ∀ p, 0 ≤ Plo p ∧ Plo p ≤ P p ∧ P p ≤ Phi p) (h1 : ∑ p, P p = 1 ∨ IsEmpty ι)
    (hy : ∀ p, ylo p ≤ y p ∧ y p ≤ yhi p)
    (hμ : μlo ≤ ∑ p, P p * y p ∧ ∑ p, P p * y p ≤ μhi) :
    rowSpreadLo Plo ylo yhi μlo μhi ≤ ∑ p, P p * y p ^ 2 - (∑ p, P p * y p) ^ 2 ∧
      ∑ p, P p * y p ^ 2 - (∑ p, P p * y p) ^ 2 ≤ rowSpreadHi Phi ylo yhi μlo μhi := by
  rcases h1 with h1 | he
  · set μ := ∑ p, P p * y p
    have hP0 : ∀ p, 0 ≤ P p := fun p => (hP p).1.trans (hP p).2.1
    constructor
    · have hc := sum_mul_sub_sq_eq (y := y) h1 μ
      rw [sub_self, zero_pow two_ne_zero, add_zero] at hc
      rw [← hc]
      refine Finset.sum_le_sum fun p _ => ?_
      exact (mul_le_mul_of_nonneg_right (hP p).2.1 (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (intervalGap_sq_le (hy p) hμ) (hP0 p))
    · have hc := sum_mul_sub_sq_eq (y := y) h1 ((μlo + μhi) / 2)
      calc ∑ p, P p * y p ^ 2 - μ ^ 2 ≤ ∑ p, P p * (y p - (μlo + μhi) / 2) ^ 2 := by
            rw [hc]; nlinarith [sq_nonneg (μ - (μlo + μhi) / 2)]
        _ ≤ rowSpreadHi Phi ylo yhi μlo μhi := Finset.sum_le_sum fun p _ =>
            (mul_le_mul_of_nonneg_left (sq_sub_le_max_sq (hy p)) (hP0 p)).trans
              (mul_le_mul_of_nonneg_right (hP p).2.2
                ((sq_nonneg _).trans (le_max_left _ _)))
  · simp [rowSpreadLo, rowSpreadHi, Finset.univ_eq_empty]

/-! ### The spread ends close -/

section SpreadLimit

open Filter Topology

variable {κ : Type*} {l : Filter κ}

/-- **The spread ends close.** When the row bounds tend to a row `P`, the value bounds to `y` and
both mean bounds to `μ`, both spread ends tend to `Σ_p P(p)·(y_p − μ)²`. -/
theorem tendsto_rowSpread {P y : ι → ℝ} {μ : ℝ} {Plo Phi ylo yhi : κ → ι → ℝ} {ml mh : κ → ℝ}
    (hPlo : ∀ p, Tendsto (fun i => Plo i p) l (𝓝 (P p)))
    (hPhi : ∀ p, Tendsto (fun i => Phi i p) l (𝓝 (P p)))
    (hylo : ∀ p, Tendsto (fun i => ylo i p) l (𝓝 (y p)))
    (hyhi : ∀ p, Tendsto (fun i => yhi i p) l (𝓝 (y p)))
    (hml : Tendsto ml l (𝓝 μ)) (hmh : Tendsto mh l (𝓝 μ)) :
    Tendsto (fun i => rowSpreadLo (Plo i) (ylo i) (yhi i) (ml i) (mh i)) l
        (𝓝 (∑ p, P p * (y p - μ) ^ 2)) ∧
      Tendsto (fun i => rowSpreadHi (Phi i) (ylo i) (yhi i) (ml i) (mh i)) l
        (𝓝 (∑ p, P p * (y p - μ) ^ 2)) := by
  constructor
  · refine tendsto_finsetSum _ fun p _ => ?_
    have hg : Tendsto (fun i => intervalGap (ylo i p) (yhi i p) (ml i) (mh i)) l
        (𝓝 (intervalGap (y p) (y p) μ μ)) :=
      tendsto_const_nhds.max ((hml.sub (hyhi p)).max ((hylo p).sub hmh))
    rw [intervalGap_self] at hg
    simpa only [sq_abs] using (hPlo p).mul (hg.pow 2)
  · refine tendsto_finsetSum _ fun p _ => ?_
    have hc : Tendsto (fun i => (ml i + mh i) / 2) l (𝓝 μ) := by
      simpa using (hml.add hmh).div_const 2
    have h := (hPhi p).mul ((((hylo p).sub hc).pow 2).max (((hyhi p).sub hc).pow 2))
    simpa only [max_self] using h

open Matrix in
/-- The least product of two one-point intervals is their product. -/
theorem intervalMulLo_self (x w : ℝ) : x.intervalMulLo x w w = x * w := by
  simp [Real.intervalMulLo]

open Matrix in
/-- The greatest product of two one-point intervals is their product. -/
theorem intervalMulHi_self (x w : ℝ) : x.intervalMulHi x w w = x * w := by
  simp [Real.intervalMulHi]

open Matrix in
/-- **The co-spread ends close.** When the row bounds tend to a row `P`, the value bounds to `y`
and `y′`, and the mean bounds to `μ` and `μ′`, both co-spread ends tend to
`Σ_p P(p)·(y_p − μ)·(y′_p − μ′)`. -/
theorem tendsto_rowCoSpread {ι : Type*} [Fintype ι] {κ : Type*} {l : Filter κ} {P y y' : ι → ℝ}
    {μ μ' : ℝ} {Plo Phi ylo yhi ylo' yhi' : κ → ι → ℝ} {ml mh ml' mh' : κ → ℝ}
    (hPlo : ∀ (p : ι), Filter.Tendsto (fun i ↦ Plo i p) l (nhds (P p)))
    (hPhi : ∀ (p : ι), Filter.Tendsto (fun i ↦ Phi i p) l (nhds (P p)))
    (hylo : ∀ (p : ι), Filter.Tendsto (fun i ↦ ylo i p) l (nhds (y p)))
    (hyhi : ∀ (p : ι), Filter.Tendsto (fun i ↦ yhi i p) l (nhds (y p)))
    (hylo' : ∀ (p : ι), Filter.Tendsto (fun i ↦ ylo' i p) l (nhds (y' p)))
    (hyhi' : ∀ (p : ι), Filter.Tendsto (fun i ↦ yhi' i p) l (nhds (y' p)))
    (hml : Filter.Tendsto ml l (nhds μ)) (hmh : Filter.Tendsto mh l (nhds μ))
    (hml' : Filter.Tendsto ml' l (nhds μ')) (hmh' : Filter.Tendsto mh' l (nhds μ')) : Filter.Tendsto
    (fun i ↦ Real.rowCoSpreadLo (Plo i) (Phi i) (ylo i) (yhi i) (ylo' i) (yhi' i) (ml i) (mh i) (ml'
    i) (mh' i)) l (nhds (∑ p, P p * ((y p - μ) * (y' p - μ')))) ∧ Filter.Tendsto (fun i
        ↦ Real.rowCoSpreadHi
    (Plo i) (Phi i) (ylo i) (yhi i) (ylo' i) (yhi' i) (ml i) (mh i) (ml' i) (mh' i)) l (nhds (∑ p, P
    p * ((y p - μ) * (y' p - μ')))) := by
  have hc : Tendsto (fun i => (ml' i + mh' i) / 2) l (𝓝 μ') := by
    simpa using (hml'.add hmh').div_const 2
  have ha : ∀ p, Tendsto (fun i => ylo i p - mh i) l (𝓝 (y p - μ)) := fun p => (hylo p).sub hmh
  have hb : ∀ p, Tendsto (fun i => yhi i p - ml i) l (𝓝 (y p - μ)) := fun p => (hyhi p).sub hml
  have hc' : ∀ p, Tendsto (fun i => ylo' i p - (ml' i + mh' i) / 2) l (𝓝 (y' p - μ')) :=
    fun p => (hylo' p).sub hc
  have hd' : ∀ p, Tendsto (fun i => yhi' i p - (ml' i + mh' i) / 2) l (𝓝 (y' p - μ')) :=
    fun p => (hyhi' p).sub hc
  constructor
  · refine tendsto_finsetSum _ fun p _ => ?_
    have hL : Tendsto (fun i => Real.intervalMulLo (ylo i p - mh i) (yhi i p - ml i)
        (ylo' i p - (ml' i + mh' i) / 2) (yhi' i p - (ml' i + mh' i) / 2)) l
        (𝓝 (Real.intervalMulLo (y p - μ) (y p - μ) (y' p - μ') (y' p - μ'))) :=
      (((ha p).mul (hc' p)).min ((ha p).mul (hd' p))).min
        (((hb p).mul (hc' p)).min ((hb p).mul (hd' p)))
    rw [Real.intervalMulLo_self] at hL
    simpa only [min_self] using ((hPlo p).mul hL).min ((hPhi p).mul hL)
  · refine tendsto_finsetSum _ fun p _ => ?_
    have hH : Tendsto (fun i => Real.intervalMulHi (ylo i p - mh i) (yhi i p - ml i)
        (ylo' i p - (ml' i + mh' i) / 2) (yhi' i p - (ml' i + mh' i) / 2)) l
        (𝓝 (Real.intervalMulHi (y p - μ) (y p - μ) (y' p - μ') (y' p - μ'))) :=
      (((ha p).mul (hc' p)).max ((ha p).mul (hd' p))).max
        (((hb p).mul (hc' p)).max ((hb p).mul (hd' p)))
    rw [Real.intervalMulHi_self] at hH
    simpa only [max_self] using ((hPlo p).mul hH).max ((hPhi p).mul hH)

end SpreadLimit

end Real
