/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# Spike-block weights: a witness weight sequence

A deterministic sequence of positive weights built in blocks, at a constant `C > 0`: an initial
weight `1`, then block `l + 1`, with scale `L_l = C ln(l + 2)` and `T_l` the total weight before
it, is one *spike* of weight `T_l/L_l` followed by `⌈L_l²⌉` equal weights adding up to `T_l`.
The total weight grows by the factor `2 + 1/L_l` per block, and the spike carries a fraction of
order `1/L_l` of it. The effective sample size `(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²` of these weights is
at most a constant times `ln(n + 2)²` and grows faster than `ln n`.

It is a shared object: `PooledSpikeWitness` weights its corpora by it to show that a growing
effective sample size does not give pooled consistency.

## Main definitions

* `SpikeBlockWeights.spikeBlockList` — the list of weights through block `l`.
* `SpikeBlockWeights.spikeBlockWeight` — the weight sequence.
* `SpikeBlockWeights.scale`, `SpikeBlockWeights.count`, `SpikeBlockWeights.total`,
  `SpikeBlockWeights.len` — the scale `L_l`, the number `⌈L_l²⌉`, the total `T_l` and the length
  of the list through block `l`.

## Main results

* `SpikeBlockWeights.spikeBlockWeight_pos` — the weights are positive (at `C > 0`).
* `SpikeBlockWeights.spikeBlockWeight_len` — the spike of block `l + 1` sits at the index
  `len l` and weighs `T_l/L_l`.
* `SpikeBlockWeights.sum_range_len` — the weights through block `l` add up to `T_l`.
* `SpikeBlockWeights.spikeBlockWeight_le` — every weight before that spike is at most
  `max 1 C · T_l/L_l`.
* `SpikeBlockWeights.ess_le` — the effective sample size is at most `(2C + 1)² ln(n + 2)²`.
* `SpikeBlockWeights.tendsto_ess_div_log` — the effective sample size over `ln(n + 2)` tends to
  infinity.

## Modeling decisions

* **Indexing.** Block `l + 1` is built from the list through block `l`; its scale reads
  `ln(l + 2)` so that every scale is positive. The weight at index `i` is read off the list
  through block `i`, which is long enough because every block adds at least two entries; the
  lists are prefixes of one another, so any covering block gives the same weight.
* **Effective sample size.** It is `(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²` with the convention `0/0 = 0`
  at `n = 0`.

## Scope

* The positivity of the weights and the bounds are stated at `C > 0`. The bounds are explicit but
  not sharp: the upper bound has constant `(2C + 1)²`, and the lower bound is only shown to grow
  faster than `ln n`, not to be of order `(ln n)²`.
* This module is a witness: a hand-built weight sequence, on which `PooledSpikeWitness` shows
  that the almost-sure consistency of `Skeleton.pooled_weighted_consistency` fails when its
  negligible-rate condition is replaced by a growing effective sample size; nothing here is a
  statement about a grammar.

## Tags

witness
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace SpikeBlockWeights

/-- The **spike-block weight list** at a constant `C`, through block `l`: an initial weight `1`,
then block `l + 1` (scale `L = C ln(l + 2)`, `T` the total weight before it) is one spike `T/L`
followed by `⌈L²⌉` equal weights adding up to `T`. -/
noncomputable def spikeBlockList (C : ℝ) : ℕ → List ℝ
  | 0 => [1]
  | l + 1 =>
      (spikeBlockList C l) ++
        ((spikeBlockList C l).sum / (C * Real.log (l + 2)) ::
          List.replicate ⌈(C * Real.log (l + 2)) ^ 2⌉₊
            ((spikeBlockList C l).sum / ⌈(C * Real.log (l + 2)) ^ 2⌉₊))

/-- The **spike-block weight sequence** at a constant `C`: the `i`-th entry of the list through
block `i`. -/
noncomputable def spikeBlockWeight (C : ℝ) (i : ℕ) : ℝ :=
  (spikeBlockList C i).getD i 0

/-- The scale `L_l = C ln(l + 2)` of block `l + 1`. -/
noncomputable def scale (C : ℝ) (l : ℕ) : ℝ := C * Real.log (l + 2)

/-- The number `⌈L_l²⌉` of equal weights of block `l + 1`. -/
noncomputable def count (C : ℝ) (l : ℕ) : ℕ := ⌈scale C l ^ 2⌉₊

/-- The total weight `T_l` of the list through block `l`. -/
noncomputable def total (C : ℝ) (l : ℕ) : ℝ := (spikeBlockList C l).sum

/-- The length of the list through block `l`. -/
noncomputable def len (C : ℝ) (l : ℕ) : ℕ := (spikeBlockList C l).length

theorem spikeBlockList_succ (C : ℝ) (l : ℕ) :
    spikeBlockList C (l + 1) = spikeBlockList C l ++
      (total C l / scale C l :: List.replicate (count C l) (total C l / count C l)) := by
  rw [spikeBlockList]
  rfl

variable {C : ℝ}

theorem scale_pos (hC : 0 < C) (l : ℕ) : 0 < scale C l :=
  mul_pos hC (Real.log_pos (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith))

theorem one_le_count (hC : 0 < C) (l : ℕ) : 1 ≤ count C l :=
  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos (scale_pos hC l) 2)).ne'

theorem sq_scale_le_count (l : ℕ) : scale C l ^ 2 ≤ count C l := Nat.le_ceil _

theorem len_zero : len C 0 = 1 := rfl

theorem len_succ (l : ℕ) : len C (l + 1) = len C l + 1 + count C l := by
  rw [len, spikeBlockList_succ, List.length_append, List.length_cons, List.length_replicate, len]
  ring

theorem total_zero : total C 0 = 1 := by simp [total, spikeBlockList]

theorem total_succ (hC : 0 < C) (l : ℕ) :
    total C (l + 1) = total C l * (2 + 1 / scale C l) := by
  have hk : (0 : ℝ) < count C l := by exact_mod_cast one_le_count hC l
  have hL := scale_pos hC l
  rw [total, spikeBlockList_succ, List.sum_append, List.sum_cons, List.sum_replicate, nsmul_eq_mul,
    ← total]
  field_simp
  ring

theorem total_pos (hC : 0 < C) (l : ℕ) : 0 < total C l := by
  induction l with
  | zero => rw [total_zero]; exact one_pos
  | succ l ih =>
    rw [total_succ hC]
    have := scale_pos hC l
    positivity

theorem two_mul_total_le (hC : 0 < C) (l : ℕ) : 2 * total C l ≤ total C (l + 1) := by
  rw [total_succ hC]
  have := scale_pos hC l
  have := total_pos hC l
  have : 0 ≤ total C l * (1 / scale C l) := by positivity
  nlinarith

theorem pos_of_mem (hC : 0 < C) {l : ℕ} {x : ℝ} (hx : x ∈ spikeBlockList C l) : 0 < x := by
  induction l generalizing x with
  | zero =>
    rw [spikeBlockList, List.mem_singleton] at hx
    rw [hx]
    exact one_pos
  | succ l ih =>
    rw [spikeBlockList_succ] at hx
    have := total_pos hC l
    have := scale_pos hC l
    have hk : (0 : ℝ) < count C l := by exact_mod_cast one_le_count hC l
    rcases List.mem_append.mp hx with h | h
    · exact ih h
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; positivity
      · rw [List.eq_of_mem_replicate h]; positivity

theorem lt_len (l : ℕ) : l < len C l := by
  induction l with
  | zero => rw [len_zero]; exact one_pos
  | succ l ih => rw [len_succ]; omega

theorem isPrefix_succ (l : ℕ) : spikeBlockList C l <+: spikeBlockList C (l + 1) := by
  rw [spikeBlockList_succ]
  exact List.prefix_append _ _

theorem isPrefix_of_le {l l' : ℕ} (h : l ≤ l') : spikeBlockList C l <+: spikeBlockList C l' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (isPrefix_succ _)

theorem getD_of_le {l l' i : ℕ} (h : l ≤ l') (hi : i < len C l) :
    (spikeBlockList C l').getD i 0 = (spikeBlockList C l).getD i 0 := by
  obtain ⟨t, ht⟩ := isPrefix_of_le (C := C) h
  rw [← ht, List.getD_append _ _ _ _ hi]

/-- The weight sequence reads the list through any block that covers its index. -/
theorem spikeBlockWeight_eq {l i : ℕ} (hi : i < len C l) :
    spikeBlockWeight C i = (spikeBlockList C l).getD i 0 := by
  rw [spikeBlockWeight]
  rcases le_total l i with h | h
  · exact getD_of_le h hi
  · exact (getD_of_le h (lt_len i)).symm

/-- **The spike-block weights are positive** at `C > 0`. -/
theorem spikeBlockWeight_pos (hC : 0 < C) (i : ℕ) : 0 < spikeBlockWeight C i := by
  rw [spikeBlockWeight, List.getD_eq_getElem _ _ (lt_len i)]
  exact pos_of_mem hC (List.getElem_mem _)

/-- The spike of block `l + 1` sits at the index `len l` and weighs `T_l/L_l`. -/
theorem spikeBlockWeight_len (l : ℕ) : spikeBlockWeight C (len C l) = total C l / scale C l := by
  rw [spikeBlockWeight_eq (l := l + 1) (by rw [len_succ]; omega), spikeBlockList_succ]
  simp [List.getD_eq_getElem?_getD, len]

/-- The equal weights of block `l + 1` weigh `T_l/⌈L_l²⌉` each. -/
theorem spikeBlockWeight_len_add {l j : ℕ} (hj : j < count C l) :
    spikeBlockWeight C (len C l + (j + 1)) = total C l / count C l := by
  rw [spikeBlockWeight_eq (l := l + 1) (by rw [len_succ]; omega), spikeBlockList_succ]
  simp [List.getD_eq_getElem?_getD, len, hj]

/-- The weights of block `l + 1`, summed with any function: the spike and the equal weights. -/
theorem sum_range_len_succ (f : ℝ → ℝ) (l : ℕ) :
    ∑ i ∈ Finset.range (len C (l + 1)), f (spikeBlockWeight C i) =
      ∑ i ∈ Finset.range (len C l), f (spikeBlockWeight C i) + f (total C l / scale C l) +
        count C l * f (total C l / count C l) := by
  have h1 : len C (l + 1) = len C l + (count C l + 1) := by rw [len_succ]; ring
  have h2 : ∑ j ∈ Finset.range (count C l), f (spikeBlockWeight C (len C l + (j + 1))) =
      count C l * f (total C l / count C l) := by
    rw [Finset.sum_congr rfl fun j hj => by rw [spikeBlockWeight_len_add (Finset.mem_range.mp hj)],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h1, Finset.sum_range_add, Finset.sum_range_succ', h2, add_zero, spikeBlockWeight_len]
  ring

/-- The weights through block `l` add up to `T_l`, at `C > 0`. -/
theorem sum_range_len (hC : 0 < C) (l : ℕ) :
    ∑ i ∈ Finset.range (len C l), spikeBlockWeight C i = total C l := by
  induction l with
  | zero =>
    rw [len_zero, Finset.sum_range_one, total_zero, spikeBlockWeight]
    rfl
  | succ l ih =>
    have h := sum_range_len_succ (C := C) id l
    simp only [id] at h
    rw [h, ih, total_succ hC]
    have hk : (count C l : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mp (one_le_count hC l))
    field_simp
    ring

/-- The partial sums of the weights are monotone, at `C > 0`. -/
theorem sum_range_mono (hC : 0 < C) {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ Finset.range m, spikeBlockWeight C i ≤ ∑ i ∈ Finset.range n, spikeBlockWeight C i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun i _ _ => (spikeBlockWeight_pos hC i).le

/-- The partial sums of the squared weights are monotone. -/
theorem sum_range_sq_mono {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ Finset.range m, spikeBlockWeight C i ^ 2 ≤
      ∑ i ∈ Finset.range n, spikeBlockWeight C i ^ 2 :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => sq_nonneg _

/-! ### The scales -/

theorem scale_mono (hC : 0 < C) {l l' : ℕ} (h : l ≤ l') : scale C l ≤ scale C l' := by
  have : (l : ℝ) ≤ l' := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hC.le

/-- Consecutive scales differ by a factor at most `8/5`, at `C > 0`. -/
theorem scale_succ_le (hC : 0 < C) (l : ℕ) : scale C (l + 1) ≤ 8 / 5 * scale C l := by
  have hx : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hpow : ((l : ℝ) + 3) ^ 5 ≤ ((l : ℝ) + 2) ^ 8 := by
    nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
      pow_nonneg hx 6, pow_nonneg hx 7, pow_nonneg hx 8]
  have hlog : 5 * Real.log ((l : ℝ) + 3) ≤ 8 * Real.log ((l : ℝ) + 2) := by
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  rw [scale, scale]
  push_cast
  rw [show (l : ℝ) + 1 + 2 = l + 3 by ring]
  nlinarith

theorem scale_le (hC : 0 < C) (l : ℕ) : scale C l ≤ C * ((l : ℝ) + 2) := by
  rw [scale]
  exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by positivity)).trans
    (by linarith)) hC.le

/-! ### Totals and maximal weight -/

theorem two_pow_le_total (hC : 0 < C) (l : ℕ) : (2 : ℝ) ^ l ≤ total C l := by
  induction l with
  | zero => rw [total_zero, pow_zero]
  | succ l ih => rw [pow_succ]; linarith [two_mul_total_le hC l]

/-- The ratio `T_l/L_l` does not decrease, at `C > 0`. -/
theorem total_div_scale_le (hC : 0 < C) (l : ℕ) :
    total C l / scale C l ≤ total C (l + 1) / scale C (l + 1) := by
  have hL := scale_pos hC l
  have hL' := scale_pos hC (l + 1)
  have hT := total_pos hC l
  rw [div_le_div_iff₀ hL hL', total_succ hC]
  have := scale_succ_le hC l
  have : total C l * (1 / scale C l) * scale C l = total C l := by field_simp
  nlinarith

/-- Every weight through block `l` is at most `max 1 C · T_l/L_l`, at `C > 0`. -/
theorem le_of_mem (hC : 0 < C) {l : ℕ} {x : ℝ} (hx : x ∈ spikeBlockList C l) :
    x ≤ max 1 C * (total C l / scale C l) := by
  induction l generalizing x with
  | zero =>
    rw [spikeBlockList, List.mem_singleton] at hx
    rw [hx, total_zero, scale]
    have h2 : Real.log ((0 : ℕ) + 2 : ℝ) ≤ 1 := by
      norm_num
      exact (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    have hL := scale_pos hC 0
    rw [scale] at hL
    rw [mul_one_div, le_div_iff₀ hL, one_mul]
    calc C * Real.log ((0 : ℕ) + 2 : ℝ) ≤ C * 1 := mul_le_mul_of_nonneg_left h2 hC.le
      _ ≤ max 1 C := by rw [mul_one]; exact le_max_right _ _
  | succ l ih =>
    have hmono := mul_le_mul_of_nonneg_left (total_div_scale_le hC l)
      (le_max_left 1 C |>.trans' zero_le_one)
    rw [spikeBlockList_succ] at hx
    have hL := scale_pos hC l
    have hT := total_pos hC l
    have hk1 : (1 : ℝ) ≤ count C l := by exact_mod_cast one_le_count hC l
    have hspike : total C l / scale C l ≤ max 1 C * (total C l / scale C l) :=
      le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    rcases List.mem_append.mp hx with h | h
    · exact (ih h).trans hmono
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact hspike.trans hmono
      · rw [List.eq_of_mem_replicate h]
        refine le_trans ?_ (hspike.trans hmono)
        rcases le_or_gt 1 (scale C l) with h1 | h1
        · have : scale C l ≤ count C l := by
            have := sq_scale_le_count (C := C) l
            nlinarith
          exact div_le_div_of_nonneg_left hT.le hL this
        · exact div_le_div_of_nonneg_left hT.le hL (h1.le.trans hk1)

/-- Every weight before the spike of block `l + 1` is at most `max 1 C · T_l/L_l`, at `C > 0`. -/
theorem spikeBlockWeight_le (hC : 0 < C) {l i : ℕ} (hi : i < len C l) :
    spikeBlockWeight C i ≤ max 1 C * (total C l / scale C l) := by
  rw [spikeBlockWeight_eq hi, List.getD_eq_getElem _ _ hi]
  exact le_of_mem hC (List.getElem_mem _)

/-! ### Squared weights and lengths -/

theorem total_div_scale_growth (hC : 0 < C) (l : ℕ) :
    5 / 4 * (total C l / scale C l) ≤ total C (l + 1) / scale C (l + 1) := by
  have hL := scale_pos hC l
  have hL' := scale_pos hC (l + 1)
  have hT := total_pos hC l
  have h1 := scale_succ_le hC l
  have h2 := two_mul_total_le hC l
  rw [le_div_iff₀ hL']
  calc 5 / 4 * (total C l / scale C l) * scale C (l + 1)
      ≤ 5 / 4 * (total C l / scale C l) * (8 / 5 * scale C l) := by gcongr
    _ = 2 * total C l := by field_simp; ring
    _ ≤ total C (l + 1) := h2

/-- The squared weights through block `l` add up to at most `4 (T_l/L_l)² + 1`, at `C > 0`. -/
theorem sum_sq_range_len_le (hC : 0 < C) (l : ℕ) :
    ∑ i ∈ Finset.range (len C l), spikeBlockWeight C i ^ 2 ≤
      4 * (total C l / scale C l) ^ 2 + 1 := by
  induction l with
  | zero =>
    rw [len_zero, Finset.sum_range_one, spikeBlockWeight]
    change (1 : ℝ) ^ 2 ≤ _
    nlinarith [sq_nonneg (total C 0 / scale C 0)]
  | succ l ih =>
    have h := sum_range_len_succ (C := C) (fun x => x ^ 2) l
    rw [h]
    have hL := scale_pos hC l
    have hT := total_pos hC l
    have hk1 : (1 : ℝ) ≤ count C l := by exact_mod_cast one_le_count hC l
    have hk : scale C l ^ 2 ≤ count C l := sq_scale_le_count l
    have hcnt : (count C l : ℝ) * (total C l / count C l) ^ 2 ≤ (total C l / scale C l) ^ 2 := by
      rw [div_pow, div_pow, mul_div_assoc', sq (count C l : ℝ), mul_div_mul_left _ _
        (by positivity : (count C l : ℝ) ≠ 0)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hk
    have hg := total_div_scale_growth hC l
    have hpos : 0 ≤ total C l / scale C l := by positivity
    nlinarith

theorem len_le (hC : 0 < C) (l : ℕ) :
    (len C l : ℝ) ≤ 1 + l * (2 + C ^ 2 * ((l : ℝ) + 2) ^ 2) := by
  induction l with
  | zero => rw [len_zero]; norm_num
  | succ l ih =>
    rw [len_succ]
    push_cast
    have hk : (count C l : ℝ) ≤ scale C l ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hs := scale_le hC l
    have hs0 := scale_pos hC l
    have hsq : scale C l ^ 2 ≤ C ^ 2 * ((l : ℝ) + 2) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hs0.le hs 2
    have hx : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith [sq_nonneg C, mul_nonneg (sq_nonneg C) hx]

theorem len_mono {l l' : ℕ} (h : l ≤ l') : len C l ≤ len C l' :=
  (isPrefix_of_le h).length_le

/-- Every index from `2` on lies in some block `l + 1`, after the spike's predecessor. -/
theorem exists_block {n : ℕ} (hn : 2 ≤ n) : ∃ l, len C l < n ∧ n ≤ len C (l + 1) := by
  have hex : ∃ l, n ≤ len C (l + 1) := ⟨n, (lt_len (n + 1)).le.trans' (by omega)⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h, len_zero]; omega
  · have := Nat.find_min hex (Nat.sub_lt h one_pos)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    omega

/-! ### The effective sample size -/

theorem one_le_log_add_two {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Real.log ((n : ℝ) + 2) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [Real.exp_one_lt_three]

theorem spikeBlockWeight_zero : spikeBlockWeight C 0 = 1 := rfl

/-- **The effective sample size of the spike-block weights is at most `(2C + 1)² ln(n + 2)²`** at
`C > 0`. -/
theorem ess_le (hC : 0 < C) (n : ℕ) :
    (∑ i ∈ Finset.range n, spikeBlockWeight C i) ^ 2 /
        (∑ i ∈ Finset.range n, spikeBlockWeight C i ^ 2) ≤
      (2 * C + 1) ^ 2 * Real.log (n + 2) ^ 2 := by
  have hK : 0 ≤ (2 * C + 1) ^ 2 * Real.log (n + 2) ^ 2 := by positivity
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simpa using hK
    · simp only [Finset.range_one, Finset.sum_singleton, spikeBlockWeight_zero]
      have h1 := one_le_log_add_two (le_refl 1)
      have : (1 : ℝ) ≤ (2 * C + 1) ^ 2 := by nlinarith
      norm_num at h1 ⊢
      nlinarith
  obtain ⟨l, hl1, hl2⟩ := exists_block (C := C) hn
  have hL := scale_pos hC l
  have hT := total_pos hC l
  have hS : ∑ i ∈ Finset.range n, spikeBlockWeight C i ≤ total C (l + 1) := by
    rw [← sum_range_len hC (l + 1)]
    exact sum_range_mono hC hl2
  have hS0 : 0 ≤ ∑ i ∈ Finset.range n, spikeBlockWeight C i :=
    Finset.sum_nonneg fun i _ => (spikeBlockWeight_pos hC i).le
  have hQ : (total C l / scale C l) ^ 2 ≤ ∑ i ∈ Finset.range n, spikeBlockWeight C i ^ 2 := by
    rw [← spikeBlockWeight_len]
    exact Finset.single_le_sum (f := fun i => spikeBlockWeight C i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hl1)
  have hQ0 : 0 < (total C l / scale C l) ^ 2 := by positivity
  have hlog : scale C l ≤ C * Real.log (n + 2) := by
    have : (l : ℝ) + 2 ≤ n + 2 := by
      have := lt_len (C := C) l
      have : (l : ℝ) ≤ n := by exact_mod_cast (this.trans hl1).le
      linarith
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) this) hC.le
  have h1 := one_le_log_add_two (by omega : 1 ≤ n)
  calc (∑ i ∈ Finset.range n, spikeBlockWeight C i) ^ 2 /
        (∑ i ∈ Finset.range n, spikeBlockWeight C i ^ 2)
      ≤ total C (l + 1) ^ 2 / (total C l / scale C l) ^ 2 :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ hS0 hS 2) hQ0 hQ
    _ = (2 * scale C l + 1) ^ 2 := by
        rw [total_succ hC]
        field_simp
    _ ≤ (2 * C + 1) ^ 2 * Real.log (n + 2) ^ 2 := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        nlinarith

/-- The effective sample size within block `l + 1`, over `ln(n + 2)`, is at least a quantity of the
block alone, at `C > 0`. -/
theorem blockBound_le (hC : 0 < C) {l n : ℕ} (hl1 : len C l < n) (hl2 : n ≤ len C (l + 1)) :
    total C l ^ 2 / (4 * (total C (l + 1) / scale C (l + 1)) ^ 2 + 1) /
        Real.log (len C (l + 1) + 2) ≤
      (∑ i ∈ Finset.range n, spikeBlockWeight C i) ^ 2 /
        (∑ i ∈ Finset.range n, spikeBlockWeight C i ^ 2) / Real.log (n + 2) := by
  have hT := total_pos hC l
  have hn1 : 1 ≤ n := (Nat.one_le_iff_ne_zero.mpr (by rw [len] at hl1; omega))
  have hlog := one_le_log_add_two hn1
  have hS : total C l ≤ ∑ i ∈ Finset.range n, spikeBlockWeight C i := by
    rw [← sum_range_len hC l]
    exact sum_range_mono hC hl1.le
  have hQ : ∑ i ∈ Finset.range n, spikeBlockWeight C i ^ 2 ≤
      4 * (total C (l + 1) / scale C (l + 1)) ^ 2 + 1 :=
    (sum_range_sq_mono hl2).trans (sum_sq_range_len_le hC (l + 1))
  have hQ0 : 0 < ∑ i ∈ Finset.range n, spikeBlockWeight C i ^ 2 :=
    Finset.sum_pos (fun i _ => pow_pos (spikeBlockWeight_pos hC i) 2)
      (Finset.nonempty_range_iff.mpr (by omega))
  have hlogle : Real.log ((n : ℝ) + 2) ≤ Real.log (len C (l + 1) + 2) := by
    have : (n : ℝ) ≤ len C (l + 1) := by exact_mod_cast hl2
    exact Real.log_le_log (by positivity) (by linarith)
  calc total C l ^ 2 / (4 * (total C (l + 1) / scale C (l + 1)) ^ 2 + 1) /
        Real.log (len C (l + 1) + 2)
      ≤ total C l ^ 2 / (4 * (total C (l + 1) / scale C (l + 1)) ^ 2 + 1) /
        Real.log (n + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hlogle
    _ ≤ _ := by gcongr

theorem log_len_succ_le (hC : 0 < C) (l : ℕ) :
    Real.log (len C (l + 1) + 2) ≤ Real.log (5 + C ^ 2) + 6 * Real.log ((l : ℝ) + 2) := by
  have hlen := len_le hC (l + 1)
  push_cast at hlen
  set y : ℝ := (l : ℝ) + 2 with hy
  have hy2 : 2 ≤ y := by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith
  have hb : (len C (l + 1) : ℝ) + 2 ≤ (5 + C ^ 2) * y ^ 6 := by
    have h1 : (l : ℝ) + 1 ≤ y := by linarith
    have h3 : (l : ℝ) + 1 + 2 ≤ y ^ 2 := by nlinarith
    have hy1 : 1 ≤ y := by linarith
    have hp4 : (y ^ 2) ^ 2 ≤ y ^ 5 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hy1 (by norm_num)
    have hp5 : y ^ 5 ≤ y ^ 6 := pow_le_pow_right₀ hy1 (by norm_num)
    have hp1 : y ≤ y ^ 6 := by
      calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 6 := pow_le_pow_right₀ hy1 (by norm_num)
    have hp0 : 1 ≤ y ^ 6 := one_le_pow₀ hy1
    have hsq : ((l : ℝ) + 1 + 2) ^ 2 ≤ (y ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    have hC2 := sq_nonneg C
    have hA : ((l : ℝ) + 1) * (C ^ 2 * ((l : ℝ) + 1 + 2) ^ 2) ≤ C ^ 2 * y ^ 6 := by
      have := mul_le_mul h1 (mul_le_mul_of_nonneg_left hsq hC2) (by positivity) (by positivity)
      nlinarith
    nlinarith
  calc Real.log (len C (l + 1) + 2) ≤ Real.log ((5 + C ^ 2) * y ^ 6) :=
        Real.log_le_log (by positivity) hb
    _ = Real.log (5 + C ^ 2) + 6 * Real.log y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        norm_num

theorem tendsto_blockBound (hC : 0 < C) :
    Tendsto (fun l : ℕ => total C l ^ 2 / (4 * (total C (l + 1) / scale C (l + 1)) ^ 2 + 1) /
      Real.log (len C (l + 1) + 2)) atTop atTop := by
  set a := Real.log (5 + C ^ 2) with ha
  have hlog : Tendsto (fun l : ℕ => Real.log ((l : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun l : ℕ => ((l : ℝ) + 2) / 2 ^ l) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2 : ℝ)) one_lt_two
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2
    simp only [pow_one, mul_zero] at h1 h2
    rw [← add_zero (0 : ℝ)]
    refine (h1.add h2).congr fun l => ?_
    rw [one_div_pow, add_div]
    field_simp
  have hev : ∀ᶠ l : ℕ in atTop, C ^ 2 * Real.log ((l : ℝ) + 2) / 259 ≤
      total C l ^ 2 / (4 * (total C (l + 1) / scale C (l + 1)) ^ 2 + 1) /
        Real.log (len C (l + 1) + 2) := by
    filter_upwards [hlog.eventually_ge_atTop (max (max a 1) (1 / C)),
      hpow.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / C))] with l hx hp
    set x := Real.log ((l : ℝ) + 2) with hxdef
    have hxa : a ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
    have hx1 : 1 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
    have hxC : 1 / C ≤ x := (le_max_right _ _).trans hx
    have hL := scale_pos hC l
    have hT := total_pos hC l
    have hL1 : 1 ≤ scale C l := by
      rw [scale, ← hxdef]
      rw [div_le_iff₀ hC] at hxC
      linarith
    have hLT : scale C l ≤ total C l := by
      have h2 : C * ((l : ℝ) + 2) ≤ 2 ^ l := by
        rw [div_lt_div_iff₀ (by positivity) hC] at hp
        linarith
      exact (scale_le hC l).trans (h2.trans (two_pow_le_total hC l))
    have hL' : scale C l ≤ scale C (l + 1) := scale_mono hC (Nat.le_succ l)
    have hr : total C (l + 1) / scale C (l + 1) ≤ 3 * (total C l / scale C l) := by
      rw [total_succ hC, div_le_iff₀ (hL.trans_le hL')]
      have : total C l * (1 / scale C l) ≤ total C l := by
        rw [mul_one_div, div_le_iff₀ hL]; nlinarith
      calc total C l * (2 + 1 / scale C l) ≤ 3 * total C l := by nlinarith
        _ = 3 * (total C l / scale C l) * scale C l := by field_simp
        _ ≤ 3 * (total C l / scale C l) * scale C (l + 1) := by gcongr
    have hTL : 1 ≤ total C l / scale C l := by rw [le_div_iff₀ hL]; linarith
    have hD : 4 * (total C (l + 1) / scale C (l + 1)) ^ 2 + 1 ≤
        37 * (total C l / scale C l) ^ 2 := by
      have h0 : 0 ≤ total C (l + 1) / scale C (l + 1) := by
        have := total_pos hC (l + 1); have := scale_pos hC (l + 1); positivity
      nlinarith
    have hlg : Real.log (len C (l + 1) + 2) ≤ 7 * x := by
      have := log_len_succ_le hC l; rw [← hxdef] at this; linarith
    have hlg0 : 0 < Real.log (len C (l + 1) + 2) := by
      apply Real.log_pos; have := (Nat.cast_nonneg (len C (l + 1)) : (0 : ℝ) ≤ _); linarith
    have hfrac : scale C l ^ 2 / 37 ≤
        total C l ^ 2 / (4 * (total C (l + 1) / scale C (l + 1)) ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      calc scale C l ^ 2 * (4 * (total C (l + 1) / scale C (l + 1)) ^ 2 + 1)
          ≤ scale C l ^ 2 * (37 * (total C l / scale C l) ^ 2) := by gcongr
        _ = total C l ^ 2 * 37 := by field_simp
    calc C ^ 2 * x / 259 = (scale C l ^ 2 / 37) / (7 * x) := by
          rw [scale, ← hxdef]; field_simp; ring
      _ ≤ _ := by
          refine div_le_div₀ (by positivity) hfrac hlg0 hlg
  exact tendsto_atTop_mono' atTop hev
    ((hlog.const_mul_atTop (by positivity : (0 : ℝ) < C ^ 2)).atTop_div_const (by norm_num))

/-- **The effective sample size of the spike-block weights grows faster than `ln n`** at `C > 0`. -/
theorem tendsto_ess_div_log (hC : 0 < C) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, spikeBlockWeight C i) ^ 2 /
      (∑ i ∈ Finset.range n, spikeBlockWeight C i ^ 2) / Real.log (n + 2)) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨l0, hl0⟩ := eventually_atTop.mp ((tendsto_blockBound hC).eventually_ge_atTop M)
  refine eventually_atTop.mpr ⟨len C l0 + 2, fun n hn => ?_⟩
  obtain ⟨l, hl1, hl2⟩ := exists_block (C := C) (by omega : 2 ≤ n)
  have hl : l0 ≤ l := by
    by_contra h
    have := len_mono (C := C) (show l + 1 ≤ l0 by omega)
    omega
  exact (hl0 l hl).trans (blockBound_le hC hl1 hl2)

end SpikeBlockWeights

end PricedGrammars
