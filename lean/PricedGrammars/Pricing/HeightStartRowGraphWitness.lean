/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Basic

/-!
# The one-rule grammar `s → a | ⟨s⟩^r`

The one-rule skeleton `HeightStartWitness.graph r`: production `0` is terminal, production `1`
references the rule `r` times. At `r = 2` it is the branching grammar `R → t | ⟨R⟩⟨R⟩` of the
witness `Skeleton.branchingSelfLoop_rungOp_no_fixedPoint` (no rung `r ≥ 0` has a nonnegative fixed
point, so the bracket of `Skeleton.rungOp_fixedPoint_harmonic_bracket` needs a given fixed point);
at `r = 1` and `r = 2` it is the grammar of the start-row witnesses of
`PricedGrammars.Witness.HeightStartRowWitness`.

## Main definitions

* `HeightStartWitness.graph` — the one-rule grammar `s → a | ⟨s⟩^r`.

## Main results

None: the file defines the grammar only.

## Modeling decisions

* **Skeletons as multiplicities.** Tokens are not part of a skeleton; a production is recorded by
  its multiplicities. The `cost` field is `0` and is never read; charges are separate arguments
  of the statements that use the grammar.

## Scope

One family of one-rule grammars indexed by `r`; a witness grammar, not a general statement.

## Tags

witness, one-rule grammar, branching grammar
-/

@[expose] public section

namespace PricedGrammars

namespace HeightStartWitness

open Skeleton

/-- **The one-rule witness** `s → a | ⟨s⟩^r`: one rule `0`; production `0` is terminal, production
`1` references the rule `r` times. -/
abbrev graph (r : ℕ) : Skeleton (Fin 1) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun _ p _ => if p.val = 1 then r else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

end HeightStartWitness

end PricedGrammars
