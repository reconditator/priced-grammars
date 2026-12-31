/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeletonDrawLaw

/-!
# The finite rooted labelled copy read at countable size: the isomorphisms and their maps

On a finite skeleton `G`, with finite nonempty value sets `Φ`, the rooted labelled copy built on `G`
(one root production for every start value) is isomorphic, read as a countable skeleton, to the
rooted labelled copy of the countable skeleton of `G` (`ReplicatingDuplication.toRootedCopyIso`).
For a table `ω` on it whose live part is formed, the live part is isomorphic to the narrowed live
part of the countable table `LabeledCopy.toCountableTable Φ s ω`
(`LabeledCopy.toCountableNarrowPartIso`). This file states the fact for the rooted copies as a
theorem that also says WHICH map the isomorphism is: every rule goes to itself (the same copy) and
every production `p` at a rule `x` to `LabeledCopy.toCountableProduction` of `p` (the root
production of a start value `a` to that of `a`, a replicated production `⟨p, c⟩` to `⟨p, c⟩`); the
same statement for the narrowed live part is
`LabeledCopy.exists_skeletonRuleIso_narrowPart_toCountableSkeleton` (`FiniteSkeletonDrawLaw`).

## Main results

* `LabeledCopy.exists_skeletonRuleIso_rootedCopy_toCountableSkeleton` — a rule isomorphism of the
  two rooted labelled copies whose map on (rule, production) pairs is
  `⟨x, p⟩ ↦ ⟨x, toCountableProduction … x p⟩`.

## Modeling decisions

* An isomorphism is `CountableSkeleton.SkeletonRuleIso`: bijections of the rules, of the
  productions of each rule onto those of its image, and of the references of each production at
  each rule onto those of the corresponding production, so the reference multisets correspond.
* The maps are pinned on (rule, production) pairs, as an equation in a sigma type: the image of a
  production lives over the image rule, so "the rule goes to itself and the production to
  `toCountableProduction`" is said as the equality of the two pairs, which needs no cast.

## Scope

* The bijections of the references are not pinned: they are the order-preserving matching of the
  references of corresponding productions, and nothing here states which reference goes where.
* The rooted-copy statement takes no hypothesis beyond `G` having a production at every rule. The
  live part is not read here; its statement is in `FiniteSkeletonDrawLaw`.

## Tags

labelled copy, live part, countable skeleton, isomorphism
-/

@[expose] public section

namespace PricedGrammars

namespace LabeledCopy

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The finite rooted labelled copy is the countable one, by the stated maps.** The finite rooted
labelled copy, read as a countable skeleton, is isomorphic to the rooted labelled copy of the
countable skeleton of `G`, by an isomorphism that sends every rule to itself and every production
`p` at `x` to `toCountableProduction Φ s x p`. -/
theorem exists_skeletonRuleIso_rootedCopy_toCountableSkeleton (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (s : V) :
    ∃ e : CountableSkeleton.SkeletonRuleIso ((LabeledCopy.rootedCopy G Φ s).toCountableSkeleton)
      (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s),
      ∀ x (p : (LabeledCopy.rootedCopy G Φ s).Production x),
        (⟨e.ruleEquiv x, e.productionEquiv x p⟩ : Σ y,
          (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).Production y) =
          ⟨x, LabeledCopy.toCountableProduction Φ s x p⟩ :=
  ⟨ReplicatingDuplication.toRootedCopyIso Φ s, fun _ _ => rfl⟩

end LabeledCopy

end PricedGrammars
