/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The Bhatia–Davis bound for countably many weights

For nonnegative weights `w` summing to one on any index type and a family `g` with values in
`[a, b]`, the variance `Σ_i w_i g_i² − (Σ_i w_i g_i)²` is at most `(b − 𝔼g)(𝔼g − a)`, with
`𝔼g = Σ_i w_i g_i`, and equality holds exactly when `g` takes only the values `a` and `b` at the
indices of positive weight. The gap is `Σ_i w_i (b − g_i)(g_i − a)`, a series of nonnegative terms.

## Main results

* `Real.tsum_variance_le_sub_mul_sub` — the bound.
* `Real.tsum_variance_eq_sub_mul_sub_iff` — equality exactly when `g_i ∈ {a, b}` wherever
  `w_i ≠ 0`.

## Modeling decisions

* Weights and values are real; the series are `tsum`s, all convergent here because `g` is
  bounded and `w` summable. The variance is written out as the second moment minus the squared
  mean.
* Mathlib's `ProbabilityTheory.variance_le_sub_mul_sub` states the bound for a random variable on
  a probability space; this is its discrete form on a countable family, with the equality case.

## Scope

* Only bounded families; the bound says nothing when `g` is unbounded.

## Tags

Bhatia–Davis inequality, variance, bounded random variable
-/

@[expose] public section

namespace Real

variable {ι : Type*} {w g : ι → ℝ} {a b : ℝ}

/-- A bounded family is summable against summable nonnegative weights. -/
theorem summable_mul_of_mem_Icc (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w)
    (hg : ∀ i, g i ∈ Set.Icc a b) : Summable fun i => w i * g i := by
  refine Summable.of_norm_bounded (hw.mul_right (max |a| |b|)) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 i)]
  exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs (hg i).1 (hg i).2) (hw0 i)

/-- The variance gap `(b − 𝔼g)(𝔼g − a) − Var(g)` is the mean of `(b − g)(g − a)`. Here the weights
`w_i` are nonnegative and sum to one, and `g` takes values in `[a, b]`. -/
theorem hasSum_mul_sub_mul_sub (hw0 : ∀ i, 0 ≤ w i) (hw : HasSum w 1)
    (hg : ∀ i, g i ∈ Set.Icc a b) :
    HasSum (fun i => w i * ((b - g i) * (g i - a)))
      ((b - ∑' i, w i * g i) * (∑' i, w i * g i - a) -
        (∑' i, w i * (g i * g i) - (∑' i, w i * g i) * (∑' i, w i * g i))) := by
  have h1 := (summable_mul_of_mem_Icc hw0 hw.summable hg).hasSum
  have hg2 : ∀ i, g i * g i ∈ Set.Icc 0 (max |a| |b| ^ 2) := fun i => by
    have h := abs_le_max_abs_abs (hg i).1 (hg i).2
    refine ⟨mul_self_nonneg _, ?_⟩
    rw [← abs_mul_abs_self, sq]
    exact mul_le_mul h h (abs_nonneg _) ((abs_nonneg _).trans h)
  have h2 := (summable_mul_of_mem_Icc hw0 hw.summable hg2).hasSum
  have h := ((h1.mul_left (a + b)).sub h2).sub (hw.mul_left (a * b))
  have e1 : (fun i => w i * ((b - g i) * (g i - a))) =
      fun i => (a + b) * (w i * g i) - w i * (g i * g i) - a * b * w i := funext fun i => by ring
  have e2 : (a + b) * ∑' i, w i * g i - ∑' i, w i * (g i * g i) - a * b * 1 =
      (b - ∑' i, w i * g i) * (∑' i, w i * g i - a) -
        (∑' i, w i * (g i * g i) - (∑' i, w i * g i) * (∑' i, w i * g i)) := by ring
  rw [e2] at h
  rw [e1]
  exact h

/-- **The Bhatia–Davis bound**: for nonnegative weights summing to one and values in `[a, b]`,
`Var(g) ≤ (b − 𝔼g)(𝔼g − a)`. -/
theorem tsum_variance_le_sub_mul_sub (hw0 : ∀ i, 0 ≤ w i) (hw : HasSum w 1)
    (hg : ∀ i, g i ∈ Set.Icc a b) :
    ∑' i, w i * (g i * g i) - (∑' i, w i * g i) * (∑' i, w i * g i) ≤
      (b - ∑' i, w i * g i) * (∑' i, w i * g i - a) := by
  have h := (hasSum_mul_sub_mul_sub hw0 hw hg).nonneg fun i =>
    mul_nonneg (hw0 i) (mul_nonneg (sub_nonneg.2 (hg i).2) (sub_nonneg.2 (hg i).1))
  linarith

/-- **The equality case of the Bhatia–Davis bound**: equality holds exactly when `g` takes only the
values `a` and `b` at the indices of positive weight. Here the weights `w_i` are nonnegative and sum
to one, and `g` takes values in `[a, b]`. -/
theorem tsum_variance_eq_sub_mul_sub_iff (hw0 : ∀ i, 0 ≤ w i) (hw : HasSum w 1)
    (hg : ∀ i, g i ∈ Set.Icc a b) :
    ∑' i, w i * (g i * g i) - (∑' i, w i * g i) * (∑' i, w i * g i) =
        (b - ∑' i, w i * g i) * (∑' i, w i * g i - a) ↔
      ∀ i, w i ≠ 0 → g i = a ∨ g i = b := by
  have h := hasSum_mul_sub_mul_sub hw0 hw hg
  have hnn : ∀ i, 0 ≤ w i * ((b - g i) * (g i - a)) := fun i =>
    mul_nonneg (hw0 i) (mul_nonneg (sub_nonneg.2 (hg i).2) (sub_nonneg.2 (hg i).1))
  constructor
  · intro heq i hi
    have h0 : HasSum (fun i => w i * ((b - g i) * (g i - a))) 0 := by
      rw [heq, sub_self] at h; exact h
    have := congrFun ((hasSum_zero_iff_of_nonneg hnn).1 h0) i
    simp only [Pi.zero_apply, mul_eq_zero, sub_eq_zero] at this
    rcases this with h | h | h
    · exact absurd h hi
    · exact Or.inr h.symm
    · exact Or.inl h
  · intro hall
    have h0 : HasSum (fun i => w i * ((b - g i) * (g i - a))) 0 := by
      have : (fun i => w i * ((b - g i) * (g i - a))) = fun _ => 0 := funext fun i => by
        by_cases hi : w i = 0
        · rw [hi, zero_mul]
        · rcases hall i hi with h | h <;> rw [h] <;> ring
      rw [this]; exact hasSum_zero
    linarith [h.unique h0]

end Real
