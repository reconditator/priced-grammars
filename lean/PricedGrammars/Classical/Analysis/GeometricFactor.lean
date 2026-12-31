/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A geometric factor and a Cauchy–Schwarz bound

For `ρ > 1` the number `τ = (1 + ρ) / (2 ρ)` lies in `(0, 1)` and has `τ² ρ > 1`. This module
records these facts, bounds the sum of a sequence by its sum of squares against the geometric
factors `τ ^ (-2 k)` by Cauchy–Schwarz, and records one cancellation of quotients.

## Main definitions

* `Real.geometricFactor` — the number `(1 + ρ) / (2 ρ)`.

## Main results

* `Real.one_lt_geometricFactor_sq_mul` — `τ² ρ > 1` for `ρ > 1`.
* `Real.summable_abs_and_sq_tsum_le` — a sequence whose squares are summable against `τ ^ (-2 k)`,
  `0 < τ < 1`, is absolutely summable, with `(∑ |a k|)² ≤ (1 - τ²)⁻¹ ∑ τ ^ (-2 k) (a k)²`.

## Modeling decisions

* `geometricFactor` is defined at every real `ρ`; the bounds ask `ρ > 1`.

## Scope

* Facts about real numbers and real sequences.

## Tags

geometric series, Cauchy–Schwarz
-/

@[expose] public section

namespace Real

/-- The number `τ = (1 + ρ) / (2 ρ)`; for `ρ > 1` it lies in `(0, 1)` and `τ² ρ > 1`; at `ρ = 0` it
is `0`. -/
noncomputable def geometricFactor (ρ : ℝ) : ℝ := (1 + ρ) / (2 * ρ)

/-- The geometric factor is positive at `ρ > 1`. -/
theorem geometricFactor_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < geometricFactor ρ := by
  unfold geometricFactor
  have : 0 < ρ := by linarith
  positivity

/-- The geometric factor is below one at `ρ > 1`. -/
theorem geometricFactor_lt_one {ρ : ℝ} (hρ : 1 < ρ) : geometricFactor ρ < 1 := by
  unfold geometricFactor
  have : 0 < ρ := by linarith
  rw [div_lt_one (by positivity)]
  linarith

/-- The square of the geometric factor times `ρ` exceeds one at `ρ > 1`. -/
theorem one_lt_geometricFactor_sq_mul {ρ : ℝ} (hρ : 1 < ρ) : 1 < geometricFactor ρ ^ 2 * ρ := by
  unfold geometricFactor
  have h0 : 0 < ρ := by linarith
  have e : ((1 + ρ) / (2 * ρ)) ^ 2 * ρ = (1 + ρ) ^ 2 / (4 * ρ) := by
    field_simp
    ring
  rw [e, lt_div_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos (sub_pos.2 hρ)]

/-- Cauchy–Schwarz with a geometric factor: for `0 < τ < 1`, a sequence `a` with
`τ ^ (-2k) (a k) ^ 2` summable is absolutely summable, and
`(∑ |a k|) ^ 2 ≤ (1 - τ ^ 2)⁻¹ ∑ τ ^ (-2k) (a k) ^ 2`. -/
theorem summable_abs_and_sq_tsum_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {a : ℕ → ℝ}
    (hq : Summable fun k => (τ⁻¹) ^ (2 * k) * a k ^ 2) :
    Summable (fun k => |a k|) ∧
      (∑' k, |a k|) ^ 2 ≤ (1 - τ ^ 2)⁻¹ * ∑' k, (τ⁻¹) ^ (2 * k) * a k ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑' k, (τ⁻¹) ^ (2 * k) * a k ^ 2 := ⟨_, rfl⟩
  rw [← hT]
  have hτ2 : τ ^ 2 < 1 := by nlinarith
  have hτ20 : 0 ≤ τ ^ 2 := sq_nonneg _
  have hc : 0 < (1 - τ ^ 2)⁻¹ := inv_pos.2 (by linarith)
  have hq0 : ∀ k, 0 ≤ (τ⁻¹) ^ (2 * k) * a k ^ 2 := fun k =>
    mul_nonneg (pow_nonneg (inv_nonneg.2 hτ0.le) _) (sq_nonneg _)
  have hT0 : 0 ≤ T := by rw [hT]; exact tsum_nonneg hq0
  have hpart : ∀ n, (∑ k ∈ Finset.range n, |a k|) ^ 2 ≤ (1 - τ ^ 2)⁻¹ * T := fun n => by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun k => τ ^ k)
      (fun k => (τ⁻¹) ^ k * |a k|)
    have e1 : ∑ k ∈ Finset.range n, τ ^ k * ((τ⁻¹) ^ k * |a k|) =
        ∑ k ∈ Finset.range n, |a k| :=
      Finset.sum_congr rfl fun k _ => by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hτ0.ne', one_pow, one_mul]
    have e2 : ∑ k ∈ Finset.range n, (τ ^ k) ^ 2 ≤ (1 - τ ^ 2)⁻¹ := by
      have hs := summable_geometric_of_lt_one hτ20 hτ2
      have := hs.sum_le_tsum (Finset.range n) fun k _ => pow_nonneg hτ20 k
      rw [tsum_geometric_of_lt_one hτ20 hτ2] at this
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
      rw [← pow_mul, ← pow_mul, mul_comm]
    have e3 : ∑ k ∈ Finset.range n, ((τ⁻¹) ^ k * |a k|) ^ 2 ≤ T := by
      have := hq.sum_le_tsum (Finset.range n) fun k _ => hq0 k
      rw [← hT] at this
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm k 2]
    rw [e1] at h1
    exact h1.trans (mul_le_mul e2 e3 (Finset.sum_nonneg fun k _ => sq_nonneg _) hc.le)
  have hB : ∀ n, ∑ k ∈ Finset.range n, |a k| ≤ Real.sqrt ((1 - τ ^ 2)⁻¹ * T) := fun n =>
    (le_abs_self _).trans (Real.abs_le_sqrt (hpart n))
  have hsum := summable_of_sum_range_le (fun k => abs_nonneg (a k)) hB
  refine ⟨hsum, ?_⟩
  have h3 := Real.tsum_le_of_sum_range_le (fun k => abs_nonneg (a k)) hB
  calc (∑' k, |a k|) ^ 2 ≤ Real.sqrt ((1 - τ ^ 2)⁻¹ * T) ^ 2 :=
        pow_le_pow_left₀ (tsum_nonneg fun k => abs_nonneg _) h3 2
    _ = _ := Real.sq_sqrt (mul_nonneg hc.le hT0)

/-- For `b ≠ 0`, `a / (b c) · (b / d) = a / (d c)`. -/
theorem div_mul_mul_div_eq_div_mul {a b c d : ℝ} (hb : b ≠ 0) : a / (b * c) * (b / d) =
    a / (d * c) := by
  rw [div_mul_div_comm, mul_assoc, mul_comm a b, mul_div_mul_left _ _ hb, mul_comm c d]

end Real
