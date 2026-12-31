/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bounds with a geometrically vanishing error

A real number that is at most `c + B·q^k` for every `k`, with `0 ≤ q < 1`, is at most `c`: the
error term vanishes in the limit.

## Main results

* `le_of_forall_le_add_mul_pow` — if `0 ≤ q < 1` and `x ≤ c + B·q^k` for every natural `k`,
  then `x ≤ c`.

## Modeling decisions

* The error is the geometric sequence `B·q^k` with real `B` of either sign; no rate other than a
  geometric one is named.

## Scope

* Only the upper bound, over the reals, is stated.

## Tags

geometric sequence, limit, upper bound
-/

@[expose] public section

open Filter Topology

/-- If `0 ≤ q < 1` and `x ≤ c + B·q^k` for every natural `k`, then `x ≤ c`. -/
theorem le_of_forall_le_add_mul_pow {x c B q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ k : ℕ, x ≤ c + B * q ^ k) : x ≤ c := by
  have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul B).const_add c
  rw [mul_zero, add_zero] at h1
  exact ge_of_tendsto' h1 h
