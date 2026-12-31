/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableTwoFatesCoreClimbWitness

/-!
# The two-fates core climb has finitely many productions at every rule

The skeleton `CountableSkeleton.TwoFatesCoreClimbWitness.coreClimb` has three productions at the
core rule and five at every climb rule: its rows are finite.

## Main results

* `CountableSkeleton.TwoFatesCoreClimbWitness.hasFiniteProductions_coreClimb` — finitely many
  productions at every rule.

## Modeling decisions

* Finitely many productions at every rule is `CountableSkeleton.HasFiniteProductions`.

## Scope

* A witness: one skeleton.

## Tags

witness, countable skeleton, core climb, finitely many productions
-/

@[expose] public section

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoFatesCoreClimbWitness

/-- **The two-fates core climb has finitely many productions at every rule**: three productions at
the core rule, five at every climb rule. -/
theorem hasFiniteProductions_coreClimb : coreClimb.HasFiniteProductions := fun n => match n with
  | 0 => inferInstanceAs (Finite (Fin 3))
  | _ + 1 => inferInstanceAs (Finite (Fin 5))

end TwoFatesCoreClimbWitness

end CountableSkeleton

end PricedGrammars
