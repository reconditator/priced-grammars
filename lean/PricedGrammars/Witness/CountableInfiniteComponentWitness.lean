/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Countable.Components
public import PricedGrammars.Witness.CountableCoreLineWitness
public import PricedGrammars.Witness.CountableLadderWitness
public import PricedGrammars.Witness.CountableOscillatingTailWitness
public import PricedGrammars.Witness.CountableSurvivingOutputWitness
public import PricedGrammars.Witness.CountableUnboundedRefsWitness
import PricedGrammars.Witness.CountableBranchingWalkWallWitness

/-!
# One infinite component, or an infinite descending chain: five witnesses

A skeleton one of whose laws has an irreducible mean matrix has one component, the set of all rules.
So with infinitely many rules it has an infinite component. Four witness grammars are of this kind;
a fifth, the chain of looped rules `R_n → a | ⟨R_n⟩ | ⟨R_{n+1}⟩`, has every component a single rule
and an infinite descending chain of components.

## Main results

* `CountableSkeleton.component_eq_univ_of_isIrreducible_meanMatrix` — an irreducible mean matrix, of
  any row function, makes every component the set of all rules.
* `CountableSkeleton.InfiniteComponentWitness.component_infinite` — four grammars with an infinite
  component.
* `CountableSkeleton.InfiniteComponentWitness.ladder_component_strictAnti` — the looped chain.

## Modeling decisions

* Irreducibility is `NonnegKernel.IsIrreducible`: every rule reaches every rule along positive
  entries. A positive entry of the mean matrix is a reference in a production of positive mass.

## Scope

* The converse, from one component to an irreducible mean matrix, asks a positive law and is
  `CountableSkeleton.isIrreducible_meanMatrix_iff`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **An irreducible mean matrix makes one component**: every component is the set of all rules. -/
theorem component_eq_univ_of_isIrreducible_meanMatrix {V : Type*} {G : CountableSkeleton V}
    {Q : ∀ R, G.Production R → ℝ≥0∞} (h : (G.meanMatrix Q).IsIrreducible) (R : V) :
    G.component R = Set.univ := by
  have hr : ∀ S T, G.Reach S T := fun S T => by
    refine ((h S T).lift id fun A B hAB => ?_).to_reflTransGen
    obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff Q A B).1 hAB
    exact ⟨p, hp⟩
  exact Set.eq_univ_of_forall fun S => ⟨hr R S, hr S R⟩

namespace InfiniteComponentWitness

/-- **Four grammars with an infinite component**, that of rule `0`: the climb with unboundedly many
references and returns, the branching walk on `ℤ`, the core rule with a climb, and the chain with an
oscillating tail. -/
theorem component_infinite :
    (UnboundedRefsWitness.returnClimb.component 0).Infinite ∧
      (SurvivingOutputWitness.binaryWalk.component 0).Infinite ∧
      (CoreLineWitness.coreLine.component 0).Infinite ∧
      (OscillatingTailWitness.oscillating.component 0).Infinite := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [component_eq_univ_of_isIrreducible_meanMatrix
      (UnboundedRefsWitness.isIrreducible_meanMatrix (Or.inl rfl))]
    exact Set.infinite_univ
  · rw [component_eq_univ_of_isIrreducible_meanMatrix
      BranchingWalkWallWitness.isIrreducible_meanMatrix_law]
    exact Set.infinite_univ
  · rw [component_eq_univ_of_isIrreducible_meanMatrix CoreLineWitness.isIrreducible_meanMatrix]
    exact Set.infinite_univ
  · rw [component_eq_univ_of_isIrreducible_meanMatrix
      OscillatingTailWitness.isIrreducible_meanMatrix_oscillating]
    exact Set.infinite_univ

open LadderWitness in
/-- **The chain of looped rules descends**: every component is one rule, and each lies strictly
below the one before. -/
theorem ladder_component_strictAnti :
    (∀ k, ladder.component k = {k}) ∧
      ∀ k, ladder.toComponent (k + 1) < ladder.toComponent k := by
  have hc := mem_image_componentRadii_tendsto_one.2.2.1
  refine ⟨hc, fun k => lt_of_le_of_ne (toComponent_le_toComponent_iff.2
    (Relation.ReflTransGen.single ⟨(2 : Fin 3), ?_⟩)) fun h => ?_⟩
  · change (Finsupp.single (k + 1) 1 : ℕ →₀ ℕ) (k + 1) ≠ 0
    simp
  · have hm : k + 1 ∈ ladder.component k := (toComponent_eq_toComponent_iff.1 h).symm
    rw [hc k] at hm
    exact absurd hm (by simp)

end InfiniteComponentWitness

end CountableSkeleton

end PricedGrammars
