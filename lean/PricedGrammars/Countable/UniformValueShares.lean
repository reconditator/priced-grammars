/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# No uniform shares on infinitely many values

Give every value of an infinite set the same share. The shares then sum to zero or to infinity,
never to one. So a refinement of a rule by infinitely many values has no uniform value share vector.

## Main results

* `CountableSkeleton.tsum_const_ne_one_of_infinite` — equal shares on an infinite set do not sum to
  one.

## Modeling decisions

* A share is a number in `[0, ∞]`, and the sum is taken there.

## Scope

* The set may have any infinite size.

## Tags

value shares, uniform shares, refinement
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **Equal shares on infinitely many values do not sum to one.** -/
theorem tsum_const_ne_one_of_infinite {Φ : Type*} [Infinite Φ] (c : ℝ≥0∞) :
    ∑' _ : Φ, c ≠ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero hc]
    exact ENNReal.top_ne_one

end CountableSkeleton

end PricedGrammars
