/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.StructureChange.ConstrainRefusal

/-!
# The grammar constrained by a tree automaton is admissible

The grammar constrained by a deterministic bottom-up tree automaton is the restriction, along the
transition kept family, of the product skeleton with a fresh start, which has one production to each
copy of the start and keeps those of the accepting states. This file proves that it is refused
exactly when no derivation from the start is accepted, and that otherwise it is preconditioned and
productive, hence an admissible grammar at the charge of every cost family holding the skeleton
ticket, fresh start productions included.

## Main results

* `TreeAutomaton.constrained_admissible` — refusal iff no accepted derivation; otherwise the
  constrained grammar is preconditioned at its start and productive, and it is admissible at the
  charge of every family with the skeleton ticket on every type of rules.

## Modeling decisions

* **The family charges the constrained grammar.** No charge of the input grammar is carried: the
  charge of the constrained grammar is the family's charge on it, read after preconditioning.

## Scope

Admissibility only; nothing about the pricing, the law or the derivations of the constrained
grammar. The automaton has a state (`[Nonempty Q]`), which the product skeleton's formation needs.

## Tags

tree automaton, constraint, admissible grammar, skeleton ticket, cost family
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **The constrained grammar is refused exactly when no derivation is accepted; otherwise it is
admissible** at the charge of every cost family holding the skeleton ticket. -/
theorem constrained_admissible (s : V) :
    (𝒜.IsConstrainRefused s ↔ ¬ ∃ τ : G.Derivation s, 𝒜.IsAcceptedBy τ) ∧
    ∀ h : ¬ 𝒜.IsConstrainRefused s,
      ((𝒜.constrainedGrammar s (h)).IsPreconditioned
          (𝒜.constrainedStart s (h)) ∧
        (𝒜.constrainedGrammar s (h)).Productive) ∧
      ∀ 𝓕 : UniformCostFamily.{0}, 𝓕.HasSkeletonTickets →
        (𝒜.constrainedGrammar s (h)).IsAdmissibleGrammar
          (𝒜.constrainedStart s (h))
          ((𝓕.family _).charge
            (𝒜.constrainedGrammar s (h))) := by
  refine ⟨𝒜.isConstrainRefused_iff s, fun h => ?_⟩
  obtain ⟨h2, h3⟩ := restrictToKept_isPreconditioned_productive
    (productStart G Q s) (𝒜.constraintKept s) (𝒜.isMaskProductive_of_not_isConstrainRefused h)
  exact ⟨⟨h2, h3⟩, fun 𝓕 h𝓕 => (h𝓕 _).isAdmissibleGrammar h2 h3⟩

end TreeAutomaton

end Skeleton

end PricedGrammars
