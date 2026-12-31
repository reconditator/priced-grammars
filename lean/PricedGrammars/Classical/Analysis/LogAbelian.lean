/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A logarithmic Abelian theorem, and log-periodic sequences

A real sequence `c` whose partial sums are `a · log n + O(1)` has Abel sums
`∑ⱼ cⱼ zʲ = a · log (1 / (1 - z)) + O(1)`, uniformly on `[0, 1)`. The sequences
`cⱼ = η(log (j + 1)) / (j + 1)`, `η` Lipschitz and periodic, are of this kind with `a` the mean
of `η` over a period: their partial sums are `∫₀^{log n} η + O(1)`, and that integral is
`(mean of η) · log n + O(1)`. So a log-periodic oscillation of index zero leaves the Abel sums
logarithmic, with a bounded error.

## Main results

* `Real.abs_sum_range_inv_sub_log_le` — `|∑_{j<n} 1/(j+1) - log n| ≤ 1` for every `n`.
* `Real.summable_mul_pow_and_abs_tsum_le` — Abel summation with bounded partial sums: if
  `|∑_{j<n} dⱼ| ≤ B` for every `n`, then `∑ⱼ dⱼ zʲ` converges and `|∑ⱼ dⱼ zʲ| ≤ B` on `[0, 1)`.
* `Real.exists_abs_tsum_mul_pow_sub_mul_log_le` — **the logarithmic Abelian theorem**: if
  `|∑_{j<n} cⱼ - a log n| ≤ C` for every `n`, then on `[0, 1)` the series `∑ⱼ cⱼ zʲ` converges and
  `|∑ⱼ cⱼ zʲ - a log (1 - z)⁻¹| ≤ C + 2|a|`.
* `Real.abs_sum_range_div_sub_intervalIntegral_le` — for `η` Lipschitz with constant `K` and
  bounded by `M`, `|∑_{j<n} η(log (j+1))/(j+1) - ∫₀^{log n} η| ≤ 2M + 2K`.
* `Function.Periodic.abs_intervalIntegral_sub_mul_le` — for `η` periodic with period `P > 0`,
  integrable on intervals and bounded by `M`, `|∫₀^x η - m x| ≤ 2MP`, `m` the mean over a period.
* `Real.exists_abs_tsum_logPeriodic_sub_mul_log_le` — for `η` Lipschitz and periodic with
  period `P > 0` and mean `m`, the Abel sums of `η(log (j+1))/(j+1)` are
  `m · log (1 - z)⁻¹ + O(1)` uniformly on `[0, 1)`.

## Modeling decisions

* The Abel variable is `z ∈ [0, 1)` and the logarithmic scale is `log (1 - z)⁻¹`; the scale
  `log (1/ε)` at `z = e^{-ε}` differs from it by a bounded amount.
* `log 0 = 0` in Mathlib, so the partial-sum hypotheses read at `n = 0` as `|0| ≤ C`.
* The error bounds are explicit constants, uniform in `z`, not only asymptotic.

## Scope

* The log-periodic statement needs regularity of `η`: for an `η` that is merely bounded, periodic
  and of mean zero, the values `η(log (j+1))` can be `1` at every `j` (change `η` on the countable
  set of points `log (j+1)` modulo the period, as in
  `Real.exists_periodic_not_abs_tsum_logPeriodic_sub_mul_log_le`), and then the partial sums grow
  like `log n`. Lipschitz continuity is the hypothesis used here; bounded variation is not covered.
* Only the direction from partial sums to Abel sums (Abelian); no Tauberian converse.

## References

G. H. Hardy, *Divergent Series*, Oxford 1949, ch. VII.

## Tags

Abelian theorem, Abel summation, logarithm, harmonic numbers, periodic function, log-periodic
-/

@[expose] public section

noncomputable section

open Finset Set intervalIntegral

namespace Real

/-- The harmonic sums stay within `1` of the logarithm: `|∑_{j<n} 1/(j+1) - log n| ≤ 1`. -/
theorem abs_sum_range_inv_sub_log_le (n : ℕ) :
    |∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ - Real.log n| ≤ 1 := by
  have hH : ∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ = (harmonic n : ℝ) := by
    simp [harmonic]
  rw [hH, abs_le]
  constructor
  · have h1 := log_add_one_le_harmonic n
    have h2 : Real.log n ≤ Real.log ↑(n + 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact Real.log_le_log (by exact_mod_cast hn) (by push_cast; linarith)
    linarith
  · linarith [harmonic_le_one_add_log n]

/-- **Abel summation with bounded partial sums**: if every partial sum of `d` lies in
`[-B, B]`, then on `[0, 1)` the series `∑ⱼ dⱼ zʲ` converges and lies in `[-B, B]`. -/
theorem summable_mul_pow_and_abs_tsum_le {d : ℕ → ℝ} {B : ℝ}
    (hB : ∀ n, |∑ j ∈ range n, d j| ≤ B) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun j => d j * z ^ j) ∧ |∑' j, d j * z ^ j| ≤ B := by
  set D : ℕ → ℝ := fun n => ∑ j ∈ range n, d j with hD
  have hgeo : Summable (fun j => B * z ^ j) :=
    (summable_geometric_of_lt_one hz0 hz1).mul_left B
  have hs1 : Summable (fun j => D (j + 1) * z ^ j) := by
    refine Summable.of_norm_bounded hgeo fun j => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz0]
    exact mul_le_mul_of_nonneg_right (hB _) (pow_nonneg hz0 _)
  have hs0 : Summable (fun j => D j * z ^ j) := by
    refine Summable.of_norm_bounded hgeo fun j => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz0]
    exact mul_le_mul_of_nonneg_right (hB _) (pow_nonneg hz0 _)
  have hd : ∀ j, d j * z ^ j = D (j + 1) * z ^ j - D j * z ^ j := by
    intro j
    simp only [hD, sum_range_succ]
    ring
  have hsum : Summable (fun j => d j * z ^ j) := by
    simp_rw [hd]
    exact hs1.sub hs0
  refine ⟨hsum, ?_⟩
  have hshift : ∑' j, D j * z ^ j = z * ∑' j, D (j + 1) * z ^ j := by
    rw [hs0.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [hD, range_zero, sum_empty, zero_mul, zero_add]
    exact tsum_congr fun j => by ring
  have heq : ∑' j, d j * z ^ j = (1 - z) * ∑' j, D (j + 1) * z ^ j := by
    simp_rw [hd]
    rw [hs1.tsum_sub hs0, hshift]
    ring
  have hle : |∑' j, D (j + 1) * z ^ j| ≤ B * (1 - z)⁻¹ := by
    calc |∑' j, D (j + 1) * z ^ j| ≤ ∑' j, |D (j + 1) * z ^ j| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs1.norm
      _ ≤ ∑' j, B * z ^ j := by
          refine hs1.abs.tsum_le_tsum (fun j => ?_) hgeo
          rw [abs_mul, abs_pow, abs_of_nonneg hz0]
          exact mul_le_mul_of_nonneg_right (hB _) (pow_nonneg hz0 _)
      _ = B * (1 - z)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hz0 hz1]
  have h1z : 0 < 1 - z := by linarith
  rw [heq, abs_mul, abs_of_pos h1z]
  calc (1 - z) * |∑' j, D (j + 1) * z ^ j| ≤ (1 - z) * (B * (1 - z)⁻¹) :=
        mul_le_mul_of_nonneg_left hle h1z.le
    _ = B := by field_simp

/-- The Abel sums of `1/(j+1)` converge on `[0, 1)` and stay within `1` of the logarithmic
scale: `|∑ⱼ zʲ/(j+1) - log (1 - z)⁻¹| ≤ 1`. -/
theorem abs_tsum_pow_div_sub_log_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 1)⁻¹ * z ^ j) ∧
      |∑' j : ℕ, ((j : ℝ) + 1)⁻¹ * z ^ j - Real.log (1 - z)⁻¹| ≤ 1 := by
  have hgeo := summable_geometric_of_lt_one hz0 hz1
  have hle : ∀ j : ℕ, ((j : ℝ) + 1)⁻¹ * z ^ j ≤ z ^ j := fun j =>
    mul_le_of_le_one_left (pow_nonneg hz0 _) (inv_le_one_of_one_le₀
      (by have := (j.cast_nonneg : (0 : ℝ) ≤ j); linarith))
  have hnn : ∀ j : ℕ, 0 ≤ ((j : ℝ) + 1)⁻¹ * z ^ j := fun j => by positivity
  have hs : Summable (fun j : ℕ => ((j : ℝ) + 1)⁻¹ * z ^ j) :=
    Summable.of_nonneg_of_le hnn hle hgeo
  refine ⟨hs, ?_⟩
  set S := ∑' j : ℕ, ((j : ℝ) + 1)⁻¹ * z ^ j
  have hlog : z * S = Real.log (1 - z)⁻¹ := by
    rw [Real.log_inv, ← (hasSum_pow_div_log_of_abs_lt_one
      (by rwa [abs_of_nonneg hz0])).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun j => by rw [pow_succ]; field_simp
  have hS0 : 0 ≤ S := tsum_nonneg hnn
  have hS1 : S ≤ (1 - z)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hz0 hz1]
    exact hs.tsum_le_tsum hle hgeo
  have h1z : 0 < 1 - z := by linarith
  rw [← hlog, show S - z * S = (1 - z) * S by ring, abs_of_nonneg (by positivity)]
  calc (1 - z) * S ≤ (1 - z) * (1 - z)⁻¹ := mul_le_mul_of_nonneg_left hS1 h1z.le
    _ = 1 := mul_inv_cancel₀ h1z.ne'

/-- **The logarithmic Abelian theorem.** If the partial sums of `c` are `a · log n` up to `C`,
then on `[0, 1)` the series `∑ⱼ cⱼ zʲ` converges and lies within `C + 2|a|` of
`a · log (1 - z)⁻¹`. -/
theorem exists_abs_tsum_mul_pow_sub_mul_log_le {c : ℕ → ℝ} {a C : ℝ}
    (hC : ∀ n : ℕ, |∑ j ∈ range n, c j - a * Real.log n| ≤ C) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) :
    Summable (fun j => c j * z ^ j) ∧
      |∑' j, c j * z ^ j - a * Real.log (1 - z)⁻¹| ≤ C + 2 * |a| := by
  set d : ℕ → ℝ := fun j => c j - a * ((j : ℝ) + 1)⁻¹ with hd
  have hB : ∀ n, |∑ j ∈ range n, d j| ≤ C + |a| := by
    intro n
    have h : ∑ j ∈ range n, d j = (∑ j ∈ range n, c j - a * Real.log n) -
        a * (∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ - Real.log n) := by
      simp only [hd, sum_sub_distrib, ← mul_sum]
      ring
    rw [h]
    calc _ ≤ |∑ j ∈ range n, c j - a * Real.log n| +
          |a * (∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ - Real.log n)| := abs_sub _ _
      _ ≤ C + |a| * 1 := by
          rw [abs_mul]
          gcongr
          · exact hC n
          · exact abs_sum_range_inv_sub_log_le n
      _ = C + |a| := by ring
  obtain ⟨hsd, hd'⟩ := summable_mul_pow_and_abs_tsum_le hB hz0 hz1
  obtain ⟨hsh, hh⟩ := abs_tsum_pow_div_sub_log_le hz0 hz1
  have hc : ∀ j, c j * z ^ j = d j * z ^ j + a * (((j : ℝ) + 1)⁻¹ * z ^ j) := by
    intro j
    simp only [hd]
    ring
  have hsum : Summable (fun j => c j * z ^ j) := by
    simp_rw [hc]
    exact hsd.add (hsh.mul_left a)
  refine ⟨hsum, ?_⟩
  simp_rw [hc]
  rw [hsd.tsum_add (hsh.mul_left a), tsum_mul_left]
  calc |∑' j, d j * z ^ j + a * ∑' j : ℕ, ((j : ℝ) + 1)⁻¹ * z ^ j - a * Real.log (1 - z)⁻¹|
      = |∑' j, d j * z ^ j +
          a * (∑' j : ℕ, ((j : ℝ) + 1)⁻¹ * z ^ j - Real.log (1 - z)⁻¹)| := by
        congr 1
        ring
    _ ≤ |∑' j, d j * z ^ j| +
          |a * (∑' j : ℕ, ((j : ℝ) + 1)⁻¹ * z ^ j - Real.log (1 - z)⁻¹)| := abs_add_le _ _
    _ ≤ (C + |a|) + |a| * 1 := by
        rw [abs_mul]
        gcongr
    _ = C + 2 * |a| := by ring

/-- The step `log (j + 2) - log (j + 1)` lies between `1/(j+2)` and `1/(j+1)`. -/
theorem log_succ_sub_log_mem (j : ℕ) :
    ((j : ℝ) + 1 + 1)⁻¹ ≤ Real.log ((j : ℝ) + 1 + 1) - Real.log ((j : ℝ) + 1) ∧
      Real.log ((j : ℝ) + 1 + 1) - Real.log ((j : ℝ) + 1) ≤ ((j : ℝ) + 1)⁻¹ := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hj2 : (0 : ℝ) < (j : ℝ) + 1 + 1 := by positivity
  rw [← Real.log_div hj2.ne' hj.ne']
  have hq : (0 : ℝ) < ((j : ℝ) + 1 + 1) / ((j : ℝ) + 1) := div_pos hj2 hj
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hq
    have he : 1 - (((j : ℝ) + 1 + 1) / ((j : ℝ) + 1))⁻¹ = ((j : ℝ) + 1 + 1)⁻¹ := by
      field_simp
      ring
    linarith
  · have h := Real.log_le_sub_one_of_pos hq
    have he : ((j : ℝ) + 1 + 1) / ((j : ℝ) + 1) - 1 = ((j : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    linarith

/-- One step of the comparison of a sum with an integral on the logarithmic scale: for `η`
Lipschitz with constant `K` and bounded by `M`, the term `η(log (j+1))/(j+1)` differs from
`∫_{log (j+1)}^{log (j+2)} η` by at most `(M + 2K)(1/(j+1) - 1/(j+2))`. -/
theorem abs_div_sub_intervalIntegral_le {η : ℝ → ℝ} {K : NNReal} {M : ℝ}
    (hη : LipschitzWith K η) (hM : ∀ u, |η u| ≤ M) (j : ℕ) :
    |η (Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1)⁻¹ -
        ∫ u in Real.log ((j : ℝ) + 1)..Real.log ((j : ℝ) + 1 + 1), η u| ≤
      (M + 2 * K) * (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 1 + 1)⁻¹) := by
  obtain ⟨hδl, hδu⟩ := log_succ_sub_log_mem j
  set ℓ := Real.log ((j : ℝ) + 1)
  set ℓ' := Real.log ((j : ℝ) + 1 + 1)
  have hδ0 : 0 ≤ ℓ' - ℓ := le_trans (by positivity) hδl
  have hcont := hη.continuous
  have hsplit : ∫ u in ℓ..ℓ', η u = (∫ u in ℓ..ℓ', (η u - η ℓ)) + η ℓ * (ℓ' - ℓ) := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint : |∫ u in ℓ..ℓ', (η u - η ℓ)| ≤ K * (ℓ' - ℓ) * |ℓ' - ℓ| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (hη.dist_le_mul x ℓ).trans ?_
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
    exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) K.coe_nonneg
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hgap : ((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 1 + 1)⁻¹ = ((j : ℝ) + 1)⁻¹ * ((j : ℝ) + 1 + 1)⁻¹ := by
    field_simp
    ring
  have hsq : (ℓ' - ℓ) * |ℓ' - ℓ| ≤ 2 * (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 1 + 1)⁻¹) := by
    rw [abs_of_nonneg hδ0, hgap]
    have h2 : ((j : ℝ) + 1)⁻¹ ≤ 2 * ((j : ℝ) + 1 + 1)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hj]
      field_simp
      linarith
    calc (ℓ' - ℓ) * (ℓ' - ℓ) ≤ ((j : ℝ) + 1)⁻¹ * ((j : ℝ) + 1)⁻¹ :=
          mul_le_mul hδu hδu hδ0 (by positivity)
      _ ≤ ((j : ℝ) + 1)⁻¹ * (2 * ((j : ℝ) + 1 + 1)⁻¹) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * (((j : ℝ) + 1)⁻¹ * ((j : ℝ) + 1 + 1)⁻¹) := by ring
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [hsplit]
  calc |η ℓ * ((j : ℝ) + 1)⁻¹ - ((∫ u in ℓ..ℓ', (η u - η ℓ)) + η ℓ * (ℓ' - ℓ))|
      = |η ℓ * (((j : ℝ) + 1)⁻¹ - (ℓ' - ℓ)) - ∫ u in ℓ..ℓ', (η u - η ℓ)| := by
        congr 1
        ring
    _ ≤ |η ℓ * (((j : ℝ) + 1)⁻¹ - (ℓ' - ℓ))| + |∫ u in ℓ..ℓ', (η u - η ℓ)| := abs_sub _ _
    _ ≤ M * (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 1 + 1)⁻¹) +
          K * (2 * (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 1 + 1)⁻¹)) := by
        gcongr
        · rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((j : ℝ) + 1)⁻¹ - (ℓ' - ℓ) by linarith)]
          exact mul_le_mul (hM _) (by linarith) (by linarith) hM0
        · calc _ ≤ K * (ℓ' - ℓ) * |ℓ' - ℓ| := hint
            _ = K * ((ℓ' - ℓ) * |ℓ' - ℓ|) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hsq K.coe_nonneg
    _ = (M + 2 * K) * (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 1 + 1)⁻¹) := by ring

/-- **A sum on the logarithmic scale against an integral**: for `η` Lipschitz with constant `K`
and bounded by `M`, `|∑_{j<n} η(log (j+1))/(j+1) - ∫₀^{log n} η| ≤ 2M + 2K` for every `n`. -/
theorem abs_sum_range_div_sub_intervalIntegral_le {η : ℝ → ℝ} {K : NNReal} {M : ℝ}
    (hη : LipschitzWith K η) (hM : ∀ u, |η u| ≤ M) (n : ℕ) :
    |∑ j ∈ range n, η (Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1)⁻¹ -
        ∫ u in (0 : ℝ)..Real.log n, η u| ≤ 2 * M + 2 * K := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases n with _ | m
  · simp only [Finset.range_zero, sum_empty, CharP.cast_eq_zero, log_zero,
      intervalIntegral.integral_same, sub_self, abs_zero]
    positivity
  have hadj : ∑ j ∈ range m, ∫ u in Real.log ((j : ℝ) + 1)..Real.log ((j : ℝ) + 1 + 1), η u =
      ∫ u in (0 : ℝ)..Real.log ((m + 1 : ℕ) : ℝ), η u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := η) (a := fun (k : ℕ) => Real.log ((k : ℝ) + 1)) (n := m)
      (fun k _ => hη.continuous.intervalIntegrable _ _)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, Real.log_one] at h ⊢
    exact h
  rw [← hadj, sum_range_succ]
  have hsum : |∑ j ∈ range m, (η (Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1)⁻¹ -
      ∫ u in Real.log ((j : ℝ) + 1)..Real.log ((j : ℝ) + 1 + 1), η u)| ≤ M + 2 * K := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun j _ => abs_div_sub_intervalIntegral_le hη hM j).trans ?_
    rw [← mul_sum]
    have htel : ∑ j ∈ range m, (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 1 + 1)⁻¹) ≤ 1 := by
      have h := sum_range_sub' (fun j : ℕ => ((j : ℝ) + 1)⁻¹) m
      simp only [Nat.cast_add, Nat.cast_one] at h
      rw [h, Nat.cast_zero, zero_add, inv_one]
      have : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
      linarith
    calc (M + 2 * K) * ∑ j ∈ range m, (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 1 + 1)⁻¹)
        ≤ (M + 2 * K) * 1 := mul_le_mul_of_nonneg_left htel (by positivity)
      _ = M + 2 * K := mul_one _
  have hlast : |η (Real.log ((m : ℝ) + 1)) * ((m : ℝ) + 1)⁻¹| ≤ M := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity)]
    calc |η (Real.log ((m : ℝ) + 1))| * ((m : ℝ) + 1)⁻¹ ≤ M * 1 := by
          gcongr
          · exact hM _
          · exact inv_le_one_of_one_le₀ (by have := (m.cast_nonneg : (0 : ℝ) ≤ m); linarith)
      _ = M := mul_one M
  rw [sum_sub_distrib] at hsum
  calc _ = |(∑ j ∈ range m, η (Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1)⁻¹ -
          ∑ j ∈ range m, ∫ u in Real.log ((j : ℝ) + 1)..Real.log ((j : ℝ) + 1 + 1), η u) +
          η (Real.log ((m : ℝ) + 1)) * ((m : ℝ) + 1)⁻¹| := by
        congr 1
        ring
    _ ≤ (M + 2 * K) + M := (abs_add_le _ _).trans (add_le_add hsum hlast)
    _ = 2 * M + 2 * K := by ring

end Real

namespace Function.Periodic

/-- **The integral of a periodic function grows at its mean**: for `η` periodic with period
`P > 0`, integrable on every interval and bounded by `M`, `∫₀^x η` lies within `2MP` of `m x`,
`m = P⁻¹ ∫₀^P η` the mean over a period, at every real `x`. -/
theorem abs_intervalIntegral_sub_mul_le {η : ℝ → ℝ} {P M : ℝ} (hper : Periodic η P)
    (hP : 0 < P) (hint : ∀ a b, IntervalIntegrable η MeasureTheory.volume a b)
    (hM : ∀ u, |η u| ≤ M) (x : ℝ) :
    |(∫ u in (0 : ℝ)..x, η u) - (P⁻¹ * ∫ u in (0 : ℝ)..P, η u) * x| ≤ 2 * M * P := by
  set k : ℤ := ⌊x / P⌋
  set r : ℝ := x - k * P
  have hr0 : 0 ≤ r := by
    have h := Int.floor_le (x / P)
    rw [le_div_iff₀ hP] at h
    simp only [r]
    linarith
  have hrP : r ≤ P := by
    have h := Int.lt_floor_add_one (x / P)
    rw [div_lt_iff₀ hP] at h
    simp only [r]
    nlinarith
  set I := ∫ u in (0 : ℝ)..P, η u
  have hI : |I| ≤ M * P := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := P) (f := η) (C := M) fun u _ => by rw [Real.norm_eq_abs]; exact hM u
    rwa [Real.norm_eq_abs, sub_zero, abs_of_pos hP] at h
  have hfull : ∫ u in (0 : ℝ)..k * P, η u = k * I := by
    have h := hper.intervalIntegral_add_zsmul_eq k 0 hint
    simpa [zsmul_eq_mul] using h
  have hpart : ∫ u in k * P..x, η u = ∫ u in (0 : ℝ)..r, η u := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := r) η (k * P)
    rw [zero_add, show r + k * P = x by simp only [r]; ring] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun u _ => (hper.int_mul k) u
  have hr : |∫ u in (0 : ℝ)..r, η u| ≤ M * P := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := r) (f := η) (C := M) fun u _ => by rw [Real.norm_eq_abs]; exact hM u
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hr0] at h
    exact h.trans (mul_le_mul_of_nonneg_left hrP ((abs_nonneg _).trans (hM 0)))
  have hsplit : ∫ u in (0 : ℝ)..x, η u = k * I + ∫ u in (0 : ℝ)..r, η u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (k * P)) (hint _ x), hfull,
      hpart]
  have hmean : |r * P⁻¹ * I| ≤ M * P := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc r * P⁻¹ * |I| ≤ 1 * |I| := by
          gcongr
          rw [mul_inv_le_iff₀ hP]
          linarith
      _ ≤ M * P := by rw [one_mul]; exact hI
  have hx : x = k * P + r := by simp only [r]; ring
  rw [hsplit]
  calc |k * I + (∫ u in (0 : ℝ)..r, η u) - P⁻¹ * I * x|
      = |(∫ u in (0 : ℝ)..r, η u) - r * P⁻¹ * I| := by
        congr 1
        rw [hx]
        field_simp
        ring
    _ ≤ |∫ u in (0 : ℝ)..r, η u| + |r * P⁻¹ * I| := abs_sub _ _
    _ ≤ M * P + M * P := add_le_add hr hmean
    _ = 2 * M * P := by ring

end Function.Periodic

namespace Real

/-- **The Abel sums of a log-periodic sequence of index zero are logarithmic.** For `η` Lipschitz
and periodic with period `P > 0`, with mean `m = P⁻¹ ∫₀^P η` over a period, there is a constant
`C` such that on `[0, 1)` the series `∑ⱼ η(log (j+1))/(j+1) · zʲ` converges and lies within `C` of
`m · log (1 - z)⁻¹`. -/
theorem exists_abs_tsum_logPeriodic_sub_mul_log_le {η : ℝ → ℝ} {K : NNReal} {P : ℝ}
    (hη : LipschitzWith K η) (hper : Function.Periodic η P) (hP : 0 < P) :
    ∃ C, ∀ z, 0 ≤ z → z < 1 →
      Summable (fun j : ℕ => η (Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1)⁻¹ * z ^ j) ∧
      |∑' j : ℕ, η (Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1)⁻¹ * z ^ j -
          (P⁻¹ * ∫ u in (0 : ℝ)..P, η u) * Real.log (1 - z)⁻¹| ≤ C := by
  -- a Lipschitz periodic function is bounded
  set M := |η 0| + K * P
  have hM : ∀ u, |η u| ≤ M := by
    intro u
    set k : ℤ := ⌊u / P⌋
    have hu0 : 0 ≤ u - k * P := by
      have h := Int.floor_le (u / P)
      rw [le_div_iff₀ hP] at h
      linarith
    have huP : u - k * P ≤ P := by
      have h := Int.lt_floor_add_one (u / P)
      rw [div_lt_iff₀ hP] at h
      nlinarith
    have heq : η u = η (u - k * P) := (hper.sub_int_mul_eq k).symm
    have hd := hη.dist_le_mul (u - k * P) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hu0] at hd
    rw [heq]
    calc |η (u - k * P)| ≤ |η 0| + |η (u - k * P) - η 0| := by
          have := abs_sub_abs_le_abs_sub (η (u - k * P)) (η 0)
          linarith
      _ ≤ |η 0| + K * P := by
          gcongr
          exact hd.trans (mul_le_mul_of_nonneg_left huP K.coe_nonneg)
  have hint : ∀ a b, IntervalIntegrable η MeasureTheory.volume a b :=
    fun a b => hη.continuous.intervalIntegrable a b
  set m := P⁻¹ * ∫ u in (0 : ℝ)..P, η u
  refine ⟨(2 * M + 2 * K + 2 * M * P) + 2 * |m|, fun z hz0 hz1 => ?_⟩
  refine exists_abs_tsum_mul_pow_sub_mul_log_le (fun n => ?_) hz0 hz1
  calc |∑ j ∈ range n, η (Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1)⁻¹ - m * Real.log n|
      = |(∑ j ∈ range n, η (Real.log ((j : ℝ) + 1)) * ((j : ℝ) + 1)⁻¹ -
          ∫ u in (0 : ℝ)..Real.log n, η u) +
          ((∫ u in (0 : ℝ)..Real.log n, η u) - m * Real.log n)| := by
        congr 1
        ring
    _ ≤ (2 * M + 2 * K) + 2 * M * P := (abs_add_le _ _).trans (add_le_add
          (abs_sum_range_div_sub_intervalIntegral_le hη hM n)
          (hper.abs_intervalIntegral_sub_mul_le hP hint hM _))

end Real
