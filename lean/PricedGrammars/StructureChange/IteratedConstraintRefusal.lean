/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ConstraintProduct
import PricedGrammars.StructureChange.IteratedConstraint

/-!
# Refusal of the iterated constraint, at every skeleton

Constraining a grammar `G` by an automaton `𝒜` and then by a second automaton `ℬ` read on the
constrained grammar `G_𝒜` (`TreeAutomaton.readOn`) is refused exactly when constraining `G` by
the product `𝒜 × ℬ` is: either the first step is refused (no derivation from the start is
accepted by `𝒜`), or `G_𝒜` is formed and the second step is refused on it.

## Main results

* `TreeAutomaton.isConstrainRefused_or_readOn_iff_prod` — `𝒜` refuses at `s`, or `G_𝒜` is formed
  (some proof `hs` that it is not refused) and `ℬ` read on `G_𝒜` refuses at its start
  `constrainedStart s hs`, iff the product `𝒜.prod ℬ` refuses at `s`.

## Modeling decisions

* **The second step exists only when the first is formed.** `G_𝒜` (`constrainedGrammar`) and its
  start are formed only under `hs : ¬ 𝒜.IsConstrainRefused s`, so the second refusal is stated
  under `∃ hs`; the refusal predicates are those of `PricedGrammars.StructureChange.GrammarOps`
  (non-generation of the fresh start of `productStart` along the kept family `constraintKept`).

## Scope

Refusal only, at every skeleton and every pair of automata on finite state types with decidable
equality, both nonempty (an automaton has a state: the product skeleton has a fresh production per
state). The relation of the two constrained
grammars themselves (their state grammars, generation of copies) is in
`PricedGrammars.StructureChange.IteratedConstraint` and
`PricedGrammars.StructureChange.IteratedConstraintIso`.

## Tags

tree automaton, product automaton, iterated constraint, refusal
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

variable {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Nonempty Q₁] [Fintype Q₂] [DecidableEq Q₂]
  [Nonempty Q₂]

/-- **The iterated constraint is refused exactly when the product constraint is.** Constraining by
the tree automaton `𝒜` is refused at `s`, or it is formed and constraining its grammar by a second
tree automaton `ℬ` read on it is refused at its start, iff constraining by the product `𝒜.prod ℬ` is
refused at `s`. -/
theorem isConstrainRefused_or_readOn_iff_prod (s : V) (𝒜 : G.TreeAutomaton Q₁)
    (ℬ : G.TreeAutomaton Q₂) :
    (𝒜.IsConstrainRefused s ∨
        ∃ hs, (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs)) ↔
      (𝒜.prod ℬ).IsConstrainRefused s := by
  constructor
  · rintro (h | ⟨hs, h⟩)
    · exact 𝒜.isConstrainRefused_prod_of_isConstrainRefused ℬ s h
    · exact (𝒜.isConstrainRefused_readOn_iff ℬ s hs).1 h
  · intro h
    by_cases hA : 𝒜.IsConstrainRefused s
    · exact Or.inl hA
    · exact Or.inr ⟨hA, (𝒜.isConstrainRefused_readOn_iff ℬ s hA).2 h⟩

end TreeAutomaton

end Skeleton

end PricedGrammars
