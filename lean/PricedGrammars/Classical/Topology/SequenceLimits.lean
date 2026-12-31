/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Positive infinite products and convolution limits of real sequences

Two limit statements on real sequences indexed by `ℕ`: when the partial products of factors
`1 − δⱼ` with `δⱼ ∈ [0, 1)` stay above a positive constant, and the limit of the discrete
convolution of a convergent sequence with a summable one.

## Main results

* `Real.iInf_prod_range_one_sub_pos_iff` — for `δⱼ ∈ [0, 1)` at every `j`, the infimum of the
  partial products `∏_{j < n} (1 − δⱼ)` is positive if and only if `∑ δⱼ < ∞`.
* `tendsto_sum_range_mul_of_tendsto_of_summable` — if `Kₖ → L` and `∑ rᵢ` converges absolutely (no
  sign condition on either sequence), then `∑_{i < n} K_{n − 1 − i} rᵢ → L ∑ rᵢ`.

## Modeling decisions

* The partial products are indexed by `Finset.range n`, and their limit is written as the infimum
  `⨅ n, ∏ j ∈ range n, (1 − δⱼ)`: the partial products are non-increasing and nonnegative, so
  the infimum is their limit.
* Summability is Mathlib's unconditional `Summable` on `ℕ → ℝ`; the convolution limit is stated
  with `∑' i, rᵢ`.

## Scope

* Real sequences indexed by `ℕ` only. The product criterion needs `0 ≤ δⱼ < 1` at every `j`;
  factors that may vanish or exceed one, and the value of the infinite product, are not treated.
* The convolution limit is stated for one convergent kernel against one summable sequence; no
  rate of convergence is given.

## Tags

infinite product, summable sequence, discrete convolution, dominated convergence
-/

@[expose] public section

open Filter Finset Topology

/-- **Positive infinite products of factors `1 − δⱼ`.** For `δⱼ ∈ [0, 1)`, the partial products
`∏_{j < n} (1 − δⱼ)` stay above a positive constant if and only if `∑ δⱼ < ∞`. -/
theorem Real.iInf_prod_range_one_sub_pos_iff {δ : ℕ → ℝ} (h0 : ∀ j, 0 ≤ δ j)
    (h1 : ∀ j, δ j < 1) : 0 < ⨅ n, ∏ j ∈ range n, (1 - δ j) ↔ Summable δ := by
  set P : ℕ → ℝ := fun n ↦ ∏ j ∈ range n, (1 - δ j) with hP
  have hP0 : ∀ n, 0 ≤ P n := fun n ↦ prod_nonneg fun j _ ↦ (sub_pos.2 (h1 j)).le
  have hanti : Antitone P := antitone_nat_of_succ_le fun n ↦ by
    simp only [hP, prod_range_succ]
    exact mul_le_of_le_one_right (hP0 n) (by linarith [h0 n])
  have hbdd : BddBelow (Set.range P) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hP0 n⟩
  have hlim : Tendsto P atTop (𝓝 (⨅ n, P n)) := tendsto_atTop_ciInf hanti hbdd
  constructor
  · intro hc
    have hup : ∀ n, P n ≤ Real.exp (-∑ j ∈ range n, δ j) := by
      intro n
      induction n with
      | zero => simp [hP]
      | succ n ih =>
        simp only [hP, prod_range_succ, sum_range_succ, neg_add, Real.exp_add]
        have := Real.add_one_le_exp (-δ n)
        exact mul_le_mul ih (by linarith) (by linarith [h1 n]) (Real.exp_pos _).le
    refine summable_of_sum_range_le h0 (c := -Real.log (⨅ n, P n)) fun n ↦ ?_
    have h := (Real.log_le_log hc ((ciInf_le hbdd n).trans (hup n)))
    rw [Real.log_exp] at h
    linarith
  · intro hs
    have hm : Multipliable fun j ↦ 1 + -δ j := Real.multipliable_one_add_of_summable hs.neg
    have hne : ∏' j, (1 + -δ j) ≠ 0 :=
      tprod_one_add_ne_zero_of_summable (fun j ↦ by linarith [h1 j]) hs.neg.norm
    have hT := hm.hasProd.tendsto_prod_nat
    simp only [← sub_eq_add_neg] at hT hne
    have heq := tendsto_nhds_unique hlim hT
    exact lt_of_le_of_ne (le_ciInf hP0) (heq ▸ hne.symm)

/-- **A summable sequence against a convergent kernel.** If `Kₖ → L` and `∑ rᵢ` converges
absolutely, then `∑_{i < n} K_{n − 1 − i} rᵢ → L ∑ rᵢ`. -/
theorem tendsto_sum_range_mul_of_tendsto_of_summable {K r : ℕ → ℝ} {L : ℝ}
    (hK : Tendsto K atTop (𝓝 L)) (hr : Summable r) :
    Tendsto (fun n ↦ ∑ i ∈ range n, K (n - 1 - i) * r i) atTop (𝓝 (L * ∑' i, r i)) := by
  obtain ⟨B, hB⟩ := hK.abs.bddAbove_range
  have hB' : ∀ k, |K k| ≤ B := fun k ↦ hB ⟨k, rfl⟩
  set f : ℕ → ℕ → ℝ := fun n i ↦ if i < n then K (n - 1 - i) * r i else 0 with hf
  have hsum : ∀ n, ∑ i ∈ range n, K (n - 1 - i) * r i = ∑' i, f n i := fun n ↦ by
    rw [tsum_eq_sum (s := range n) fun i hi ↦ by simp [hf, mem_range.not.1 hi]]
    exact sum_congr rfl fun i hi ↦ by simp [hf, mem_range.1 hi]
  simp only [hsum, ← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (bound := fun i ↦ B * |r i|)
    (hr.abs.mul_left B) (fun i ↦ ?_) (Eventually.of_forall fun n i ↦ ?_)
  · have hK' : Tendsto (fun n ↦ K (n - 1 - i)) atTop (𝓝 L) := by
      refine hK.comp ?_
      simp_rw [Nat.sub_sub]
      exact tendsto_sub_atTop_nat (1 + i)
    refine (hK'.mul_const (r i)).congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [hf, hn]
  · simp only [hf]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB' _) (abs_nonneg _)
    · simpa using mul_nonneg ((abs_nonneg _).trans (hB' 0)) (abs_nonneg (r i))
