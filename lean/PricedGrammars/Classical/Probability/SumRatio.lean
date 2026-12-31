/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProductMeasure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.LeaveOneOutSums
import PricedGrammars.Classical.Probability.LeaveOneOutMaximal

/-!
# Ratios of sums of independent draws, one draw left out

Three statistics `e ≤ v` and `α` of independent draws from one law give, over the first `n` draws,
the ratio `E·A / (n·V)` of their sums. The average of the ratio over the ways to leave one draw out
exceeds the ratio by at most an error, which this module defines. It bounds the means of the ratio
and of the error where the mean of `α` given the values of `e` and `v` is at most `g·v`.

## Main definitions

* `MeasureTheory.firstSum`, `MeasureTheory.sumWithout` — the sum of a statistic over the first terms
  of a sequence, and the same with one term left out.
* `MeasureTheory.sumRatio`, `MeasureTheory.sumRatioError` — the ratio of sums over the first terms
  of a sequence, and its error.
* `MeasureTheory.HasMeanLeGiven` — the mean of `α` given the values of `e` and `v` is at most `g·v`;
  with it `e ≤ v`, and `v` is `0` or at least `1`.

## Main results

* `MeasureTheory.sum_sumRatio_comp_swap_le` — for `e ≤ v` the average of the ratio over the term
  left out is at most the ratio plus its error.
* `MeasureTheory.HasMeanLeGiven.lintegral_sumRatio_le` — the mean of the ratio is at most `g·𝔼[e]`.
* `MeasureTheory.HasMeanLeGiven.lintegral_sumRatioError_le` — the mean of the error is at most `g`
  times the means of two errors with `v` in place of `α`.
* `MeasureTheory.sum_lintegral_crossError_le`, `MeasureTheory.lintegral_squareError_le` — the means
  of the first of the two at the times before any `M` sum to at most `𝔼[e]`; the mean of the second
  at the time `m` is at most `𝔼[e]` times the mean of the sum of the squares of `v` over `m` times
  the square of one plus the sum of `v`.

## Modeling decisions

* The statistics take values in `ℝ≥0`; a ratio with denominator `0` is `0`.
* The means are taken under the product measure on the sequences of draws.

## Scope

* The draws are independent with one law; nothing is stated for dependent draws.
* The bound of the second error asks that `v` is `0` or at least `1`.

## Tags

leave one out, ratio of sums, independent draws, conditional mean
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Function
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### The statistics of a sequence -/

section Statistics

variable {D : Type*}

/-- The sum of a statistic over the first `n` terms of a sequence. -/
def firstSum (f : D → ℝ≥0) (n : ℕ) (u : ℕ → D) : ℝ≥0 := ∑ i ∈ range n, f (u i)

/-- The sum of a statistic over the first `n` terms of a sequence but the term `i`. -/
def sumWithout (f : D → ℝ≥0) (n i : ℕ) (u : ℕ → D) : ℝ≥0 := ∑ j ∈ (range n).erase i, f (u j)

theorem firstSum_comp_perm (f : D → ℝ≥0) {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ k, n ≤ k → σ k = k)
    (u : ℕ → D) : firstSum f n (u ∘ σ) = firstSum f n u :=
  Equiv.Perm.sum_comp σ (range n) (fun k => f (u k)) fun k hk => by
    by_contra h
    exact hk (hσ k (not_lt.1 fun h' => h (by simpa using h')))

theorem sumWithout_add (f : D → ℝ≥0) {n i : ℕ} (hi : i ∈ range n) (u : ℕ → D) :
    sumWithout f n i u + f (u i) = firstSum f n u :=
  Finset.sum_erase_add _ _ hi

theorem firstSum_comp_swap (f : D → ℝ≥0) {m i : ℕ} (hi : i ∈ range (m + 1)) (u : ℕ → D) :
    firstSum f m (u ∘ Equiv.swap i m) = sumWithout f (m + 1) i u := by
  have h1 : firstSum f (m + 1) (u ∘ Equiv.swap i m) = firstSum f (m + 1) u :=
    firstSum_comp_perm f (fun k hk => Equiv.swap_apply_of_ne_of_ne
      (by have := mem_range.1 hi; omega) (by omega)) u
  rw [← sumWithout_add f hi u, firstSum, sum_range_succ] at h1
  simp only [comp_apply, Equiv.swap_apply_right] at h1
  exact add_right_cancel h1

theorem coe_firstSum (f : D → ℝ≥0) (n : ℕ) (u : ℕ → D) :
    (firstSum f n u : ℝ) = ∑ i ∈ range n, (f (u i) : ℝ) := NNReal.coe_sum _ _

theorem coe_sumWithout (f : D → ℝ≥0) {n i : ℕ} (hi : i ∈ range n) (u : ℕ → D) :
    (sumWithout f n i u : ℝ) = ∑ j ∈ range n, (f (u j) : ℝ) - f (u i) := by
  rw [← coe_firstSum, ← sumWithout_add f hi, NNReal.coe_add, add_sub_cancel_right]

/-- **The ratio of sums** `E·A / (n·V)` over the first `n` terms of a sequence, `E`, `V` and `A` the
sums of the statistics `e`, `v` and `α`; it is `0` where the denominator is `0`. -/
def sumRatio (e v α : D → ℝ≥0) (n : ℕ) (u : ℕ → D) : ℝ≥0 :=
  firstSum e n u * firstSum α n u / (n * firstSum v n u)

/-- The error by which the ratio of sums over `m` terms, on average over the one of the first
`m + 1` terms left out, may exceed the ratio over all of them. -/
def sumRatioError (e v α : D → ℝ≥0) (m : ℕ) (u : ℕ → D) : ℝ≥0 :=
  (∑ i ∈ range (m + 1), (e (u i) * α (u i) * sumWithout v (m + 1) i u / firstSum v (m + 1) u ^ 2 +
    sumWithout e (m + 1) i u * sumWithout α (m + 1) i u * v (u i) ^ 2 /
      (firstSum v (m + 1) u ^ 2 * sumWithout v (m + 1) i u))) / ((m + 1) * m)

theorem sumRatio_comp_perm (e v α : D → ℝ≥0) {n : ℕ} {σ : Equiv.Perm ℕ}
    (hσ : ∀ k, n ≤ k → σ k = k) (u : ℕ → D) :
    sumRatio e v α n (u ∘ σ) = sumRatio e v α n u := by
  simp only [sumRatio, firstSum_comp_perm _ hσ]

/-- **The ratio of sums with one term left out**: for `e ≤ v`, its average over the term left out of
the first `m + 1` is at most the ratio over the first `m + 1` terms plus the error. Both sides are
multiplied by `m + 1`. -/
theorem sum_sumRatio_comp_swap_le {e v : D → ℝ≥0} (α : D → ℝ≥0) (hev : ∀ d, e d ≤ v d) (m : ℕ)
    (u : ℕ → D) :
    ∑ i ∈ range (m + 1), sumRatio e v α m (u ∘ Equiv.swap i m) ≤
      (m + 1) * (sumRatio e v α (m + 1) u + sumRatioError e v α m u) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sumRatio]
  have h0 : ∑ i ∈ range (m + 1), sumRatio e v α m (u ∘ Equiv.swap i m) =
      ∑ i ∈ range (m + 1), sumWithout e (m + 1) i u * sumWithout α (m + 1) i u /
        (m * sumWithout v (m + 1) i u) := Finset.sum_congr rfl fun i hi => by
    simp only [sumRatio, firstSum_comp_swap _ hi]
  rw [h0]
  by_cases hV : firstSum v (m + 1) u = 0
  · have h1 : ∀ i ∈ range (m + 1), sumWithout e (m + 1) i u = 0 := fun i _ => by
      refine le_antisymm ?_ zero_le
      rw [← hV]
      exact (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans
        (Finset.sum_le_sum fun j _ => hev _)
    rw [Finset.sum_eq_zero fun i hi => by rw [h1 i hi, zero_mul, zero_div]]
    exact zero_le
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := sum_leaveOneOut_ratio_le (range (m + 1)) (fun i => (e (u i) : ℝ))
    (fun i => (α (u i) : ℝ)) (fun i => (v (u i) : ℝ)) (fun i _ => (e (u i)).2)
    (fun i _ => (α (u i)).2) (fun i _ => hev (u i)) (by
      rw [← coe_firstSum]; exact_mod_cast pos_iff_ne_zero.2 hV)
  have h' : ∑ i ∈ range (m + 1), (sumWithout e (m + 1) i u : ℝ) * sumWithout α (m + 1) i u /
      sumWithout v (m + 1) i u ≤ m * (firstSum e (m + 1) u * firstSum α (m + 1) u /
        firstSum v (m + 1) u) + ∑ i ∈ range (m + 1), ((e (u i) : ℝ) * α (u i) *
          sumWithout v (m + 1) i u / firstSum v (m + 1) u ^ 2 +
        sumWithout e (m + 1) i u * sumWithout α (m + 1) i u * v (u i) ^ 2 /
          (firstSum v (m + 1) u ^ 2 * sumWithout v (m + 1) i u)) := by
    refine (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)).trans (h.trans (le_of_eq ?_))
    · rw [coe_sumWithout _ hi, coe_sumWithout _ hi, coe_sumWithout _ hi]
    · rw [card_range, Nat.cast_add_one, add_sub_cancel_right]
      simp only [coe_firstSum]
      exact congrArg _ (Finset.sum_congr rfl fun i hi => by
        rw [coe_sumWithout _ hi, coe_sumWithout _ hi, coe_sumWithout _ hi])
  rw [← NNReal.coe_le_coe]
  have h2 : ∀ x y : ℝ, (m + 1 : ℝ) * (x / ((m + 1 : ℝ) * y)) = x / y := fun x y => by
    field_simp
  simp only [sumRatio, sumRatioError]
  push_cast
  rw [mul_add, h2, h2 _ (m : ℝ)]
  simp only [mul_comm (m : ℝ), ← div_div, ← Finset.sum_div]
  rw [div_le_iff₀ hm', add_mul, div_mul_cancel₀ _ hm'.ne', mul_comm _ (m : ℝ)]
  simpa only [div_div] using h'

end Statistics

/-! ### The means -/

section Means

variable {D : Type*} [MeasurableSpace D]

@[fun_prop]
theorem measurable_firstSum {f : D → ℝ≥0} (hf : Measurable f) (n : ℕ) :
    Measurable (firstSum f n) := by
  unfold firstSum
  fun_prop

@[fun_prop]
theorem measurable_sumWithout {f : D → ℝ≥0} (hf : Measurable f) (n i : ℕ) :
    Measurable (sumWithout f n i) := by
  unfold sumWithout
  fun_prop

omit [MeasurableSpace D] in
theorem apply_update_congr {f : D → ℝ≥0} {d d' : D} (h : f d = f d') (u : ℕ → D) (j k : ℕ) :
    f (update u j d k) = f (update u j d' k) := by
  by_cases hk : k = j
  · subst hk
    simpa using h
  · simp [update_of_ne hk]

omit [MeasurableSpace D] in
theorem firstSum_update_congr {f : D → ℝ≥0} {d d' : D} (h : f d = f d') (u : ℕ → D) (j n : ℕ) :
    firstSum f n (update u j d) = firstSum f n (update u j d') :=
  Finset.sum_congr rfl fun k _ => apply_update_congr h u j k

omit [MeasurableSpace D] in
theorem sumWithout_update_congr {f : D → ℝ≥0} {d d' : D} (h : f d = f d') (u : ℕ → D)
    (j n i : ℕ) : sumWithout f n i (update u j d) = sumWithout f n i (update u j d') :=
  Finset.sum_congr rfl fun k _ => apply_update_congr h u j k

omit [MeasurableSpace D] in
theorem sumWithout_update_self (f : D → ℝ≥0) (n j : ℕ) (u : ℕ → D) (d : D) :
    sumWithout f n j (update u j d) = sumWithout f n j u :=
  Finset.sum_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)]

/-- **A bound of the mean of a statistic given two others**: `e ≤ v`, the statistic `v` is `0` or at
least `1`, and the mean of `α` given the values of `e` and `v` is at most `g·v`, stated against
every function `φ` of these values. -/
structure HasMeanLeGiven (ρ : Measure D) (e v α : D → ℝ≥0) (g : ℝ≥0∞) : Prop where
  measurable_left : Measurable e
  measurable_right : Measurable v
  measurable_statistic : Measurable α
  le : ∀ d, e d ≤ v d
  one_le : ∀ d, v d ≠ 0 → 1 ≤ v d
  lintegral_mul_le : ∀ φ : D → ℝ≥0∞, Measurable φ →
    (∀ d d', e d = e d' → v d = v d' → φ d = φ d') →
      ∫⁻ d, α d * φ d ∂ρ ≤ g * ∫⁻ d, v d * φ d ∂ρ

variable {ρ : Measure D} [IsProbabilityMeasure ρ] {e v α : D → ℝ≥0} {g : ℝ≥0∞}
  (h : HasMeanLeGiven ρ e v α g)
include h

/-- The mean of `α` at one draw times a quantity that reads this draw through `e` and `v` only is at
most `g` times the same mean with `v` in place of `α`. Here the draws are independent with law `ρ`,
`e ≤ v`, `v` is `0` or at least `1`, and the mean of `α` given the values of `e` and `v` is at most
`g·v`. -/
theorem HasMeanLeGiven.lintegral_apply_mul_le (j : ℕ) {K : (ℕ → D) → ℝ≥0} (hK : Measurable K)
    (hKj : ∀ u d d', e d = e d' → v d = v d' → K (update u j d) = K (update u j d')) :
    ∫⁻ u, (α (u j) * K u : ℝ≥0) ∂(Measure.infinitePi fun _ : ℕ => ρ) ≤
      g * ∫⁻ u, (v (u j) * K u : ℝ≥0) ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  have hv := h.measurable_right
  have hα := h.measurable_statistic
  have hup : ∀ u : ℕ → D, Measurable fun d => update u j d := fun u => measurable_update u
  rw [lintegral_infinitePi_update ρ j (F := fun u => (α (u j) * K u : ℝ≥0)) (by fun_prop),
    lintegral_infinitePi_update ρ j (F := fun u => (v (u j) * K u : ℝ≥0)) (by fun_prop)]
  simp only [update_self, ENNReal.coe_mul]
  refine (lintegral_mono fun u => h.lintegral_mul_le (fun d => (K (update u j d) : ℝ≥0∞))
    ((hK.comp (hup u)).coe_nnreal_ennreal) fun d d' h1 h2 => by rw [hKj u d d' h1 h2]).trans ?_
  have hm : Measurable fun z : (ℕ → D) × D => (v z.2 : ℝ≥0∞) * K (update z.1 j z.2) :=
    (hv.comp measurable_snd).coe_nnreal_ennreal.mul
      (hK.comp measurable_update').coe_nnreal_ennreal
  rw [lintegral_const_mul _ hm.lintegral_prod_right']

/-- **The mean of the ratio of sums** is at most `g·𝔼[e]`. Here the draws are independent with law
`ρ`, `e ≤ v`, `v` is `0` or at least `1`, and the mean of `α` given the values of `e` and `v` is at
most `g·v`. -/
theorem HasMeanLeGiven.lintegral_sumRatio_le (n : ℕ) :
    ∫⁻ u, sumRatio e v α n u ∂(Measure.infinitePi fun _ : ℕ => ρ) ≤ g * ∫⁻ d, e d ∂ρ := by
  have he := h.measurable_left
  have hv := h.measurable_right
  have hα := h.measurable_statistic
  set ν := Measure.infinitePi fun _ : ℕ => ρ with hν
  let K : (ℕ → D) → ℝ≥0 := fun u => firstSum e n u / (n * firstSum v n u)
  have hK : Measurable K := by fun_prop
  have h1 : ∀ (f : D → ℝ≥0) (u : ℕ → D), firstSum f n u * K u = ∑ j ∈ range n, f (u j) * K u :=
    fun f u => Finset.sum_mul _ _ _
  have h2 : ∀ u, sumRatio e v α n u = ∑ j ∈ range n, α (u j) * K u := fun u => by
    rw [← h1, sumRatio, mul_comm (firstSum e n u), mul_div_assoc]
  calc ∫⁻ u, sumRatio e v α n u ∂ν
      = ∑ j ∈ range n, ∫⁻ u, (α (u j) * K u : ℝ≥0) ∂ν := by
        simp only [h2, ENNReal.ofNNReal_finsetSum]
        exact lintegral_finsetSum _ fun j _ => by fun_prop
    _ ≤ ∑ j ∈ range n, g * ∫⁻ u, (v (u j) * K u : ℝ≥0) ∂ν :=
        Finset.sum_le_sum fun j _ => h.lintegral_apply_mul_le j hK fun u d d' h1 h2 => by
          simp only [K, firstSum_update_congr h1, firstSum_update_congr h2]
    _ = g * ∫⁻ u, (firstSum v n u * K u : ℝ≥0) ∂ν := by
        simp only [h1, ENNReal.ofNNReal_finsetSum]
        rw [← Finset.mul_sum, lintegral_finsetSum _ fun j _ => by fun_prop]
    _ ≤ g * ∫⁻ u, (firstSum e n u / n : ℝ≥0) ∂ν := by
        gcongr with u
        rcases eq_or_ne (firstSum v n u) 0 with h0 | h0
        · rw [h0, zero_mul]
          exact zero_le
        · refine le_of_eq ?_
          simp only [K]
          rw [mul_comm (n : ℝ≥0), ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ h0]
    _ ≤ _ := by
        gcongr
        have h3 : ∀ u : ℕ → D, firstSum e n u / (n : ℝ≥0) =
            ∑ j ∈ range n, e (u j) * (n : ℝ≥0)⁻¹ := fun u => by
          rw [div_eq_mul_inv, firstSum, Finset.sum_mul]
        simp only [h3, ENNReal.ofNNReal_finsetSum]
        rw [lintegral_finsetSum _ fun j _ => by fun_prop]
        simp only [hν, lintegral_apply_mul ρ he _ measurable_const fun _ _ => rfl]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
          simp only [lintegral_const, measure_univ, mul_one, sum_const, card_range, nsmul_eq_mul]
          rw [ENNReal.coe_inv hn', ENNReal.coe_natCast, mul_left_comm,
            ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n), mul_one]

end Means

/-! ### The sum of the errors -/

section ErrorSum

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D} [IsProbabilityMeasure ρ]

/-- The first part of the error of the ratio of sums, `v` in place of `α`. -/
def crossError (e v : D → ℝ≥0) (m : ℕ) (u : ℕ → D) : ℝ≥0 :=
  (∑ i ∈ range (m + 1), e (u i) * v (u i) * sumWithout v (m + 1) i u /
    firstSum v (m + 1) u ^ 2) / ((m + 1) * m)

/-- The second part of the error of the ratio of sums, `v` in place of `α`. -/
def squareError (e v : D → ℝ≥0) (m : ℕ) (u : ℕ → D) : ℝ≥0 :=
  (∑ i ∈ range (m + 1), sumWithout e (m + 1) i u * v (u i) ^ 2 /
    firstSum v (m + 1) u ^ 2) / ((m + 1) * m)

/-- The sum of the squares of a statistic over the first `m` terms, over the square of one plus its
sum. -/
def squareRatio (v : D → ℝ≥0) (m : ℕ) (u : ℕ → D) : ℝ≥0 :=
  firstSum (fun d => v d ^ 2) m u / (1 + firstSum v m u) ^ 2

@[fun_prop]
theorem measurable_crossError {e v : D → ℝ≥0} (he : Measurable e) (hv : Measurable v) (m : ℕ) :
    Measurable (crossError e v m) := by
  unfold crossError
  fun_prop

@[fun_prop]
theorem measurable_squareError {e v : D → ℝ≥0} (he : Measurable e) (hv : Measurable v) (m : ℕ) :
    Measurable (squareError e v m) := by
  unfold squareError
  fun_prop

@[fun_prop]
theorem measurable_squareRatio {v : D → ℝ≥0} (hv : Measurable v) (m : ℕ) :
    Measurable (squareRatio v m) := by
  unfold squareRatio
  fun_prop

/-- **The mean of the error** of the ratio of sums is at most `g` times the means of its two parts
with `v` in place of `α`. Here the draws are independent with law `ρ`, `e ≤ v`, `v` is `0` or at
least `1`, and the mean of `α` given the values of `e` and `v` is at most `g·v`. -/
theorem HasMeanLeGiven.lintegral_sumRatioError_le {e v α : D → ℝ≥0} {g : ℝ≥0∞}
    (h : HasMeanLeGiven ρ e v α g) (m : ℕ) :
    ∫⁻ u, sumRatioError e v α m u ∂(Measure.infinitePi fun _ : ℕ => ρ) ≤
      g * (∫⁻ u, crossError e v m u ∂(Measure.infinitePi fun _ : ℕ => ρ) +
        ∫⁻ u, squareError e v m u ∂(Measure.infinitePi fun _ : ℕ => ρ)) := by
  have he := h.measurable_left
  have hv := h.measurable_right
  have hα := h.measurable_statistic
  set ν := Measure.infinitePi fun _ : ℕ => ρ with hν
  let K : ℕ → (ℕ → D) → ℝ≥0 := fun i u =>
    e (u i) * sumWithout v (m + 1) i u / firstSum v (m + 1) u ^ 2 / ((m + 1) * m)
  let M : ℕ → (ℕ → D) → ℝ≥0 := fun i u => sumWithout e (m + 1) i u * v (u i) ^ 2 /
    (firstSum v (m + 1) u ^ 2 * sumWithout v (m + 1) i u) / ((m + 1) * m)
  have hK : ∀ i, Measurable (K i) := fun i => by fun_prop
  have hM : ∀ i, Measurable (M i) := fun i => by fun_prop
  let I : (D → ℝ≥0) → (ℕ → D) → ℝ≥0 := fun f u => ∑ i ∈ range (m + 1),
    (f (u i) * K i u + ∑ j ∈ (range (m + 1)).erase i, f (u j) * M i u)
  have hI : ∀ f : D → ℝ≥0, Measurable f → ∫⁻ u, I f u ∂ν = ∑ i ∈ range (m + 1),
      (∫⁻ u, (f (u i) * K i u : ℝ≥0) ∂ν +
        ∑ j ∈ (range (m + 1)).erase i, ∫⁻ u, (f (u j) * M i u : ℝ≥0) ∂ν) := fun f hf => by
    simp only [I, ENNReal.ofNNReal_finsetSum, ENNReal.coe_add]
    rw [lintegral_finsetSum _ fun i _ => by fun_prop]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_add_left (by fun_prop), lintegral_finsetSum _ fun j _ => by fun_prop]
  have h1 : ∀ u, sumRatioError e v α m u = I α u := fun u => by
    simp only [sumRatioError, I, K, M, Finset.sum_div, ← Finset.sum_mul, add_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = _ + sumWithout α (m + 1) i u * _
    congr 1 <;> ring
  have h2 : ∀ u, I v u ≤ crossError e v m u + squareError e v m u := fun u => by
    simp only [crossError, squareError, I, K, M, Finset.sum_div, ← Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => add_le_add (le_of_eq (by ring)) ?_
    change sumWithout v (m + 1) i u * _ ≤ _
    rcases eq_or_ne (sumWithout v (m + 1) i u) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact zero_le
    · have h3 : ∀ a x b c : ℝ≥0, a ≠ 0 → a * (x / (b * a) / c) = x / b / c := fun a x b c ha => by
        rw [← div_div x, ← mul_div_assoc, mul_div_cancel₀ _ ha]
      exact (h3 _ _ _ _ h0).le
  calc ∫⁻ u, sumRatioError e v α m u ∂ν = ∫⁻ u, I α u ∂ν := by simp only [h1]
    _ ≤ g * ∫⁻ u, I v u ∂ν := by
        rw [hI α hα, hI v hv]
        simp only [Finset.mul_sum, mul_add]
        refine Finset.sum_le_sum fun i _ => add_le_add
          (h.lintegral_apply_mul_le i (hK i) fun u d d' h1 h2 => ?_)
          (Finset.sum_le_sum fun j _ => h.lintegral_apply_mul_le j (hM i) fun u d d' h1 h2 => ?_)
        · simp only [K, apply_update_congr h1, sumWithout_update_congr h2, firstSum_update_congr h2]
        · simp only [M, apply_update_congr h2, sumWithout_update_congr h1,
            sumWithout_update_congr h2, firstSum_update_congr h2]
    _ ≤ g * ∫⁻ u, (crossError e v m u + squareError e v m u : ℝ≥0) ∂ν := by
        gcongr with u
        exact h2 u
    _ = _ := by
        simp only [ENNReal.coe_add]
        rw [lintegral_add_left (by fun_prop)]

/-- **The means of the first parts of the errors**, at the times before any `M`, sum to at most the
mean of `e`. Here the draws are independent with law `ρ`. -/
theorem sum_lintegral_crossError_le {e v : D → ℝ≥0} (he : Measurable e) (hv : Measurable v)
    (M : ℕ) : ∑ m ∈ range M, ∫⁻ u, crossError e v m u ∂(Measure.infinitePi fun _ : ℕ => ρ) ≤
      ∫⁻ d, e d ∂ρ := by
  set ν := Measure.infinitePi fun _ : ℕ => ρ with hν
  let F : ℕ → (ℕ → D) → ℝ≥0 := fun n u =>
    firstSum (fun d => e d * v d) n u / firstSum v n u / n
  have hF : ∀ n, Measurable (F n) := fun n => by fun_prop
  have hstep : ∀ m, 1 ≤ m → ∫⁻ u, crossError e v m u ∂ν + ∫⁻ u, F (m + 1) u ∂ν ≤
      ∫⁻ u, F m u ∂ν := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h := lintegral_le_add_of_le_sum_swap_add (ρ := ρ) m (F := fun u => F m u) (A := fun _ => 0)
      (B := fun u => crossError e v m u + F (m + 1) u) (by fun_prop) (by fun_prop) (by fun_prop)
      fun u => ?_
    · rwa [lintegral_zero, add_zero, lintegral_add_left (by fun_prop)] at h
    rw [mul_zero, add_zero]
    have hsw : ∀ i ∈ range (m + 1), F m (u ∘ Equiv.swap i m) =
        sumWithout (fun d => e d * v d) (m + 1) i u / sumWithout v (m + 1) i u / m := fun i hi => by
      simp only [F, firstSum_comp_swap _ hi]
    rw [← ENNReal.ofNNReal_finsetSum, Finset.sum_congr rfl hsw, ← Finset.sum_div]
    norm_cast
    rcases eq_or_ne (firstSum v (m + 1) u) 0 with hV | hV
    · simp [crossError, F, hV]
    have h1 := le_sum_leaveOneOut_div (range (m + 1)) (fun i => (e (u i) * v (u i) : ℝ))
      (fun i => (v (u i) : ℝ)) (fun i _ => by positivity) (fun i _ => (v (u i)).2)
      (fun i _ h => by simp [h]) (by
        rw [← coe_firstSum]; exact_mod_cast pos_iff_ne_zero.2 hV)
    have h2 : (m : ℝ) * (firstSum (fun d => e d * v d) (m + 1) u / firstSum v (m + 1) u) +
        ∑ i ∈ range (m + 1), (e (u i) : ℝ) * v (u i) * sumWithout v (m + 1) i u /
          firstSum v (m + 1) u ^ 2 ≤ ∑ i ∈ range (m + 1),
            (sumWithout (fun d => e d * v d) (m + 1) i u : ℝ) / sumWithout v (m + 1) i u := by
      refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)))
      · rw [card_range, Nat.cast_add_one, add_sub_cancel_right]
        simp only [coe_firstSum, NNReal.coe_mul]
        exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [coe_sumWithout _ hi])
      · rw [coe_sumWithout _ hi, coe_sumWithout _ hi]
        simp only [NNReal.coe_mul]
    rw [← NNReal.coe_le_coe]
    simp only [crossError, F]
    push_cast
    rw [le_div_iff₀ hm']
    refine le_trans (le_of_eq ?_) h2
    field_simp
    ring
  have key : ∀ M, 1 ≤ M → ∑ m ∈ range M, ∫⁻ u, crossError e v m u ∂ν + ∫⁻ u, F M u ∂ν ≤
      ∫⁻ d, e d ∂ρ := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have h0 : ∀ u, crossError e v 0 u = 0 := fun u => by simp [crossError]
      simp only [range_one, sum_singleton, h0, ENNReal.coe_zero, lintegral_zero, zero_add]
      calc ∫⁻ u, F 1 u ∂ν ≤ ∫⁻ u, (e (u 0) * 1 : ℝ≥0) ∂ν := by
            refine lintegral_mono fun u => ENNReal.coe_le_coe.2 ?_
            simp only [F, firstSum, range_one, sum_singleton, Nat.cast_one, div_one, mul_one]
            rw [mul_div_assoc]
            exact mul_le_of_le_one_right zero_le (div_self_le_one _)
        _ = _ := by
            rw [lintegral_apply_mul ρ he 0 measurable_const fun _ _ => rfl]
            simp
    | succ m hm ih =>
      rw [sum_range_succ, add_assoc]
      exact (add_le_add le_rfl (hstep m hm)).trans ih
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · exact le_self_add.trans (key M hM)

/-- **The mean of the second part of the error** at the time `m` is at most the mean of `e` times
the mean of `squareRatio v m / m`, where `e ≤ v` and `v` is `0` or at least `1`. Here the draws are
independent with law `ρ`. -/
theorem lintegral_squareError_le {e v : D → ℝ≥0} (he : Measurable e) (hv : Measurable v)
    (hev : ∀ d, e d ≤ v d) (h1 : ∀ d, v d ≠ 0 → 1 ≤ v d) (m : ℕ) :
    ∫⁻ u, squareError e v m u ∂(Measure.infinitePi fun _ : ℕ => ρ) ≤
      (∫⁻ d, e d ∂ρ) *
        ∫⁻ u, (squareRatio v m u / m : ℝ≥0) ∂(Measure.infinitePi fun _ : ℕ => ρ) := by
  set ν := Measure.infinitePi fun _ : ℕ => ρ with hν
  have hpt : ∀ u, squareError e v m u ≤ ∑ i ∈ range (m + 1),
      e (u i) * (squareRatio v m (u ∘ Equiv.swap i m) / m) * ((m : ℝ≥0) + 1)⁻¹ := fun u => by
    have h := sum_leaveOneOut_mul_sq_le (range (m + 1)) (fun i => (e (u i) : ℝ))
      (fun i => (v (u i) : ℝ)) (fun i _ => (e (u i)).2) (fun i _ => (v (u i)).2) fun i _ hi => by
        have : v (u i) ≠ 0 := fun h0 => hi (by
          exact_mod_cast le_antisymm ((hev (u i)).trans h0.le) zero_le)
        exact_mod_cast h1 _ this
    have h2 : ∑ i ∈ range (m + 1), sumWithout e (m + 1) i u * v (u i) ^ 2 /
        firstSum v (m + 1) u ^ 2 ≤ ∑ i ∈ range (m + 1),
          e (u i) * squareRatio v m (u ∘ Equiv.swap i m) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
        (h.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)))
      · rw [coe_sumWithout _ hi, coe_firstSum]
      · simp only [squareRatio, firstSum_comp_swap _ hi]
        push_cast
        rw [coe_sumWithout _ hi, coe_sumWithout _ hi]
        simp only [NNReal.coe_pow]
    refine (div_le_div_of_nonneg_right h2 zero_le).trans (le_of_eq ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← div_div, ← mul_div_assoc, ← div_eq_mul_inv, div_right_comm]
  have hterm : ∀ i ∈ range (m + 1), ∫⁻ u, (e (u i) *
      (squareRatio v m (u ∘ Equiv.swap i m) / m) : ℝ≥0) ∂ν =
        (∫⁻ d, e d ∂ρ) * ∫⁻ u, (squareRatio v m u / m : ℝ≥0) ∂ν := fun i _ => by
    rw [← lintegral_apply_mul ρ he m (K := fun u => squareRatio v m u / m) (by fun_prop) ?_]
    · rw [← lintegral_infinitePi_comp_perm ρ (Equiv.swap i m)
        (F := fun u => (e (u m) * (squareRatio v m u / m) : ℝ≥0)) (by fun_prop)]
      simp only [comp_apply, Equiv.swap_apply_right]
      rfl
    · intro u d
      have h : ∀ f : D → ℝ≥0, firstSum f m (update u m d) = firstSum f m u := fun f =>
        Finset.sum_congr rfl fun k hk => by rw [update_of_ne (mem_range.1 hk).ne]
      simp only [squareRatio, h]
  have hsm : ∀ i, Measurable fun u : ℕ → D => u ∘ Equiv.swap i m := fun i =>
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  have hmeas : ∀ i, Measurable fun u : ℕ → D => squareRatio v m (u ∘ Equiv.swap i m) := fun i =>
    (measurable_squareRatio hv m).comp (hsm i)
  refine (lintegral_mono fun u => ENNReal.coe_le_coe.2 (hpt u)).trans (le_of_eq ?_)
  simp only [ENNReal.ofNNReal_finsetSum]
  rw [lintegral_finsetSum _ fun i _ => by have := hmeas i; fun_prop]
  have h3 : ∀ i ∈ range (m + 1), ∫⁻ u, (e (u i) * (squareRatio v m (u ∘ Equiv.swap i m) / m) *
      ((m : ℝ≥0) + 1)⁻¹ : ℝ≥0) ∂ν = ((∫⁻ d, e d ∂ρ) *
        ∫⁻ u, (squareRatio v m u / m : ℝ≥0) ∂ν) * ((((m : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    fun i hi => by
      rw [← hterm i hi, ← lintegral_mul_const _ (by have := hmeas i; fun_prop)]
      simp only [ENNReal.coe_mul]
  rw [Finset.sum_congr rfl h3, sum_const, card_range, nsmul_eq_mul, mul_left_comm]
  have h4 : ((m + 1 : ℕ) : ℝ≥0∞) * ((((m : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, Nat.cast_add_one,
      mul_inv_cancel₀ (by positivity), ENNReal.coe_one]
  rw [h4, mul_one]

end ErrorSum

end MeasureTheory
