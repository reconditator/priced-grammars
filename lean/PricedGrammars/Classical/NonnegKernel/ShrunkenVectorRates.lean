/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.GeometricDecay

/-!
# The row growth rate below the factor by which a kernel shrinks a vector

If a nonnegative kernel `K` takes a vector `x` to at most `r·x`, its iterates take `x` to at most
`r^n·x`. So the row growth rate is at most `r` at every index where `x` is finite, as soon as `x` is
bounded below by a positive constant. No upper bound of `x` is asked.

## Main results

* `NonnegKernel.rowGrowthRate_le_of_smul_le` — the row growth, at a vector bounded below.

## Modeling decisions

* The rate is read at one index; nothing is asked of the vector at the others but `K x ≤ r·x` and
  the lower bound.

## Scope

* A kernel on any index set, with entries in `[0, ∞]`; an upper bound of the rate.

## Tags

nonnegative kernel, row growth rate, growth rate, supersolution, Collatz–Wielandt
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace NonnegKernel

variable {ι : Type*} {K : NonnegKernel ι} {x : ι → ℝ≥0∞} {r : ℝ≥0∞}

/-- **A vector bounded below that the kernel shrinks bounds the row growth**: if `K x ≤ r·x`,
`x ≥ c` at every index with `c ≠ 0`, and `x` is finite at `i`, the row growth rate at `i` is at
most `r`. -/
theorem rowGrowthRate_le_of_smul_le (hx : K • x ≤ r • x) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hcx : ∀ j, c ≤ x j) {i : ι} (htop : x i ≠ ⊤) : rowGrowthRate K i ≤ r := by
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top htop (hcx i)
  have h0 : x i ≠ 0 := fun h => hc (le_zero_iff.mp (h ▸ hcx i))
  have hC0 : x i / c ≠ 0 := (ENNReal.div_pos h0 hct).ne'
  have hCt : x i / c ≠ ⊤ := ENNReal.div_ne_top htop hc
  have hle : ∀ n : ℕ, 1 ≤ n → ((K ^ n • fun _ => (1 : ℝ≥0∞)) i) ^ (1 / (n : ℝ)) ≤
      (x i / c) ^ (1 / (n : ℝ)) * r := by
    intro n hn
    have h1 : c * (K ^ n • fun _ => (1 : ℝ≥0∞)) i ≤ r ^ n * x i := by
      refine le_trans ?_ (pow_smul_le_pow_smul_of_smul_le hx n i)
      rw [smul_apply, smul_apply, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun j => ?_
      rw [mul_one, mul_comm]
      gcongr
      exact hcx j
    have h2 : (K ^ n • fun _ => (1 : ℝ≥0∞)) i ≤ x i / c * r ^ n := by
      rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hct),
        mul_comm, mul_comm (x i)]
      exact h1
    refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel (by positivity),
      ENNReal.rpow_one]
  have hlim : Tendsto (fun n : ℕ => (x i / c) ^ (1 / (n : ℝ)) * r) atTop (𝓝 r) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_rpow_one_div_nat hC0 hCt)
      (Or.inl one_ne_zero)
  calc rowGrowthRate K i
      ≤ limsup (fun n : ℕ => (x i / c) ^ (1 / (n : ℝ)) * r) atTop :=
        limsup_le_limsup (eventually_atTop.2 ⟨1, hle⟩)
    _ = r := hlim.limsup_eq

end NonnegKernel

end

end
