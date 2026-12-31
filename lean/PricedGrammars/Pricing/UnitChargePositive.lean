/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput

/-!
# The unit charge is a positive charge

On every finite skeleton the unit charge `γ ≡ 1` (`Skeleton.unitCharge`) is positive at every
production.

## Main results

* `Skeleton.isPositiveCharge_unitCharge` — `G.IsPositiveCharge G.unitCharge` on every finite
  skeleton `G`.

## Modeling decisions

* The unit charge is the library's `Skeleton.unitCharge`, the constant `1` on every production;
  positivity is `Skeleton.IsPositiveCharge`, a positive value at every production.

## Scope

* Only the unit charge is treated in this module; no other constant charge is named here.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- **The unit charge is positive** at every production of every finite skeleton. -/
theorem isPositiveCharge_unitCharge (G : Skeleton V) : G.IsPositiveCharge G.unitCharge :=
  fun _ _ => one_pos

end Skeleton

end PricedGrammars
