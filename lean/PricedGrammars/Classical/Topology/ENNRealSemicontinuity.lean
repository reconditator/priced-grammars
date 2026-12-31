/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower semicontinuity of a constant multiple in `[0, ∞]`

Multiplication by a constant `a` of `[0, ∞]` is continuous when `a` is finite; at `a = ∞` it is
not, but it is still lower semicontinuous. This module proves the consequence used for limits of
nonnegative functions: `x ↦ a * g x` is lower semicontinuous for every `a`, infinite included, and
every continuous `g`.

## Main results

* `ENNReal.lowerSemicontinuous_const_mul` — `a : [0, ∞]` any constant, `g` continuous.

## Modeling decisions

* The constant is approximated from below by the finite truncations `min a n`, each giving a
  continuous product; the supremum of continuous functions is lower semicontinuous.

## Scope

* Only the product with a constant on the left; products of two lower semicontinuous functions
  are not treated.

## Tags

lower semicontinuous, extended nonnegative reals, constant multiple
-/

@[expose] public section

open scoped ENNReal

namespace ENNReal

/-- Multiplication by a constant of `[0, ∞]`, infinite included, after a continuous function is
lower semicontinuous. -/
theorem lowerSemicontinuous_const_mul {X : Type*} [TopologicalSpace X] (a : ℝ≥0∞)
    {g : X → ℝ≥0∞} (hg : Continuous g) : LowerSemicontinuous fun x => a * g x := by
  have ha : a = ⨆ n : ℕ, min a n := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast]
    exact (inf_top_eq a).symm
  have h : (fun x => a * g x) = fun x => ⨆ n : ℕ, min a n * g x := by
    funext x
    conv_lhs => rw [ha]
    exact ENNReal.iSup_mul _ _
  rw [h]
  refine lowerSemicontinuous_iSup fun n => ?_
  have hn : min a n ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
  exact ((ENNReal.continuous_const_mul hn).comp hg).lowerSemicontinuous

end ENNReal
