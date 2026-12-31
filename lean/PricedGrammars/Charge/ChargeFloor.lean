/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.PositiveCharge

/-!
# The step charge is at least one, and the least value of a constant charge

The positive charges `Skeleton.IsPositiveCharge`, the least charge
`Skeleton.leastCharge` of a skeleton, and the positivity of the step charge `1 + κ`
(`Skeleton.isPositiveCharge_stepCharge`) are in
`PricedGrammars.Skeleton.PositiveCharge`. This module records that the step
charge is at least `1`, with least value at least `1`, and that the least value of a constant
charge is the constant.

## Main results

* `Skeleton.one_le_stepCharge` — the step charge is at least `1` on every production.
* `Skeleton.one_le_leastCharge_stepCharge` — the least value of the step charge is at
  least `1`.
* `Skeleton.leastCharge_const` — on a skeleton with at least one production, the least value
  of the constant charge `a` is `a`.

## Modeling decisions

* **The step charge.** `G.stepCharge` is `1 + cost` production by production, with the cost
  nonnegative by the definition of a skeleton.
* **The least value needs a production.** The least-value statements take the nonemptiness of
  the production type as an instance argument, as `Skeleton.leastCharge` does.

## Scope

* Only the step charge and the constant charges are treated here; positivity of other charge
  families is proved where the families are defined.
* On a skeleton with no productions the least value is not defined and the least-value statements
  say nothing.
-/

@[expose] public section
section PositiveCharge

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- The step charge `1 + cost` is at least `1` on every production, since the cost is
nonnegative. -/
theorem one_le_stepCharge (R : V) (p : G.Production R) : 1 ≤ G.stepCharge R p :=
  le_add_of_nonneg_right (G.cost_nonneg R p)

section Step

variable [Nonempty ((R : V) × G.Production R)]

/-- The least step charge is at least `1`. -/
theorem one_le_leastCharge_stepCharge : 1 ≤ G.leastCharge G.stepCharge :=
  (le_leastCharge_iff G.stepCharge).2 fun R p => le_add_of_nonneg_right (G.cost_nonneg R p)

end Step

end Skeleton

end PricedGrammars

end PositiveCharge

section ConstantChargeFloor

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

variable {G}

section Const

variable (G) [Nonempty ((R : V) × G.Production R)]

/-- The least value of a constant charge is the constant. -/
theorem leastCharge_const (a : ℝ) : G.leastCharge (fun _ _ => a) = a := by
  obtain ⟨R, p, hp⟩ := exists_leastCharge_eq (G := G) (fun _ _ => a)
  exact hp.symm

end Const

end Skeleton

end PricedGrammars

end ConstantChargeFloor
