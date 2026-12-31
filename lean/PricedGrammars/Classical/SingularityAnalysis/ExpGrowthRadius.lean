/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup

/-!
# The radius of convergence of a power series is the exponential of its negated growth rate

For a sequence `a : ℕ → [0, ∞]` of finite terms, the supremum of the `x` at which `Σ a n · x ^ n`
is finite is `exp (−b)`, where `b` is Mathlib's upper exponential growth rate
`ExpGrowth.expGrowthSup a`: the Cauchy–Hadamard formula in `[0, ∞]`.

## Main results

* `ExpGrowth.biSup_tsum_mul_pow_ne_top_eq_exp_neg` — for finite terms,
  `sup {x : Σ a n · x ^ n < ∞} = exp (−expGrowthSup a)`.

## Modeling decisions

* The rate lives in `EReal`, the terms and the radius in `[0, ∞]`, as in Mathlib's `ExpGrowth`;
  `exp ⊥ = 0` and `exp ⊤ = ∞` are the two ends.

## Scope

* The terms are finite.
* Nothing is said of the convergence at the radius itself.

## Tags

exponential growth rate, radius of convergence, power series, Cauchy–Hadamard
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace ExpGrowth

/-- **The radius of convergence through the growth rate**: for a sequence of finite terms in
`[0, ∞]`, the supremum of the `x` with `Σ a n · x ^ n` finite is `exp (−expGrowthSup a)`. -/
theorem biSup_tsum_mul_pow_ne_top_eq_exp_neg {a : ℕ → ℝ≥0∞} (ha : ∀ n, a n ≠ ⊤) :
    ⨆ (x : ℝ≥0∞) (_ : ∑' n, a n * x ^ n ≠ ⊤), x = EReal.exp (-expGrowthSup a) := by
  refine le_antisymm (iSup₂_le fun x hx => ?_) (le_of_forall_lt fun y hy => ?_)
  · by_contra hlt
    obtain ⟨z, hz, hzx⟩ := exists_between (not_le.1 hlt)
    refine ne_top_of_le_ne_top hx (ENNReal.tsum_le_tsum fun n => ?_)
      (tsum_mul_pow_eq_top (u := a) (zero_le.trans_lt hz).ne' (ne_top_of_lt hzx) ?_)
    · gcongr
    · rw [← EReal.log_exp (-expGrowthSup a)]
      exact ENNReal.log_lt_log_iff.2 hz
  · obtain ⟨z, hyz, hz⟩ := exists_between hy
    refine hyz.trans_le (le_iSup₂_of_le z (tsum_mul_pow_ne_top ha (zero_le.trans_lt hyz).ne'
      (ne_top_of_lt hz) ?_) le_rfl)
    rw [← EReal.log_exp (-expGrowthSup a)]
    exact ENNReal.log_lt_log_iff.2 hz

end ExpGrowth
