/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.Lattice.Nat

/-!
# A sequence of natural numbers converging in the reals is eventually constant

## Main results

* `Nat.exists_forall_ge_eq_of_tendsto_cast` — if `(a n : ℝ) → L`, then `a n = a N` for all
  `n ≥ N`, for some `N`.

## Modeling decisions

* The limit is taken in `ℝ` along `atTop`; the integer values force distinct terms at least `1`
  apart.

## Scope

* Only the eventual constancy; that the limit `L` is then the natural number `a N` is not stated
  here.

## Tags

natural numbers, convergent sequence, eventually constant
-/

@[expose] public section

open Filter Topology

/-- **A sequence of natural numbers converging in `ℝ` is eventually constant.** -/
theorem Nat.exists_forall_ge_eq_of_tendsto_cast {a : ℕ → ℕ} {L : ℝ}
    (h : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 L)) : ∃ N, ∀ n ≥ N, a n = a N := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1 / 2) (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 := hN N le_rfl
  rw [Real.dist_eq] at h1 h2
  have h3 : |(a n : ℝ) - a N| < 1 := by
    calc |(a n : ℝ) - a N| = |((a n : ℝ) - L) - ((a N : ℝ) - L)| := by ring_nf
      _ ≤ |(a n : ℝ) - L| + |(a N : ℝ) - L| := abs_sub _ _
      _ < 1 := by linarith
  rw [abs_lt] at h3
  have h4 : (a n : ℤ) - a N < 1 := by exact_mod_cast h3.2
  have h5 : -1 < (a n : ℤ) - a N := by exact_mod_cast h3.1
  omega

end
