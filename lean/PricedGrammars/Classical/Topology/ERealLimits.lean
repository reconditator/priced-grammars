/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Order.Real

/-!
# Convergence to a real value in the extended reals

A family in `EReal` that is eventually above every real below `r` and eventually below every real
above `r` converges to `r`.

## Main results

* `EReal.tendsto_coe_ereal_of_eventually_lt`.

## Modeling decisions

* The family is indexed along an arbitrary filter.

## Scope

* Only convergence to a real (finite) value is treated.

## Tags

extended reals, limit, filter
-/

@[expose] public section

namespace EReal

open Filter Topology in
open scoped ENNReal in
/-- **A criterion for convergence to a real value in the extended reals.** A family that is
eventually above every real below the value and eventually below every real above it converges to
that value. -/
theorem tendsto_coe_ereal_of_eventually_lt {ι : Type*} {l : Filter ι} {f : ι → EReal} {r : ℝ}
    (hlow : ∀ z < r, ∀ᶠ (i : ι) in l, (↑z : EReal) < f i)
    (hhigh : ∀ (z : ℝ), r < z → ∀ᶠ (i : ι) in l, f i < (↑z : EReal)) : Filter.Tendsto f l (nhds (↑r
    : EReal)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨z, hz1, hz2⟩ := EReal.lt_iff_exists_real_btwn.mp ha
    filter_upwards [hlow z (EReal.coe_lt_coe_iff.mp hz2)] with i hi
    exact hz1.trans hi
  · obtain ⟨z, hz1, hz2⟩ := EReal.lt_iff_exists_real_btwn.mp hb
    filter_upwards [hhigh z (EReal.coe_lt_coe_iff.mp hz1)] with i hi
    exact hi.trans hz2

end EReal
