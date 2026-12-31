/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.YieldImages
public import PricedGrammars.Witness.YieldAutomatonWitness
import PricedGrammars.StructureChange.YieldParseCount

/-!
# The token-free cycle has infinitely many parses

On `s → ⟨s⟩ | a` (`YieldAutomatonWitness.cycleGraph` with `YieldAutomatonWitness.cycleBody`) the
production `s → ⟨s⟩` reads its reference and no token. The word `a` has infinitely many parses,
`s` lies on a yield-neutral cycle, and the parse forest of `a` has no acyclic reach.

## Main results

* `YieldAutomatonWitness.cycle_parseCount_theory` — the three facts above.

## Modeling decisions

* The grammar and its bodies are `YieldAutomatonWitness.cycleGraph` and
  `YieldAutomatonWitness.cycleBody`; the forest clause is read through
  `Skeleton.BodyAssignment.parseCount_ne_top_iff_isAcyclicBelow`.

## Scope

A witness: every statement is about the named grammar alone.

## Tags

witness, parse count, yield-neutral cycle, parse forest
-/

@[expose] public section

namespace PricedGrammars

namespace YieldAutomatonWitness

open Skeleton

/-- **The token-free cycle, read through parse counts**: on `s → ⟨s⟩ | a` the word `a` has
infinitely many parses, `s` lies on a yield-neutral cycle, and the parse forest of `a` is formed
(its start derives) and has no acyclic reach from its start. -/
theorem cycle_parseCount_theory :
    cycleBody.parseCount 0 ['a'] = ⊤ ∧
    cycleBody.OnYieldNeutralCycle 0 ∧
    ∃ hs, ¬ Condensation.IsAcyclicBelow (cycleBody.parseForest 0 ['a'] hs)
      (cycleBody.parseForestStart 0 ['a'] hs) := by
  have hinf := cycle_theory.1
  have htop : cycleBody.parseCount 0 ['a'] = ⊤ := hinf.encard_eq
  have hlang : cycleBody.InLanguage 0 ['a'] := hinf.nonempty
  refine ⟨htop, .single ⟨⟨0, by decide⟩, ⟨0, by decide⟩, fun x hx hne => ?_⟩,
    cycleBody.not_isConstrainRefused_sentenceChecker hlang, fun h => ?_⟩
  · exact absurd (List.mem_singleton.1 hx) hne
  · exact ((cycleBody.parseCount_ne_top_iff_isAcyclicBelow hlang).2 h) htop

end YieldAutomatonWitness

end PricedGrammars
