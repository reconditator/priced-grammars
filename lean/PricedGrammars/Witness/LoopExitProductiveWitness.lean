/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.BottleneckWitness

/-!
# The loop with an exit is productive

The one-rule skeleton `A → ⟨A⟩ | a` (`BottleneckWitness.loopExit`) is productive: its exit
references nothing.

## Main results

* `BottleneckWitness.loopExit_productive` — the statement that `loopExit` is productive.

## Modeling decisions

* Productivity is the library's `Skeleton.Productive`: every rule is productive, here the one
  rule `()`, through its exit production `true`.

## Scope

* Only productivity of this one skeleton is proved in this module.

## Tags

witness
-/

@[expose] public section

namespace PricedGrammars

namespace BottleneckWitness

open Skeleton

/-- **The loop with an exit is productive**: its exit production references no rule. -/
theorem loopExit_productive : loopExit.Productive := fun _ =>
  IsProductive.step (G := loopExit) (true : Bool) fun _ h => absurd rfl h

end BottleneckWitness

end PricedGrammars
