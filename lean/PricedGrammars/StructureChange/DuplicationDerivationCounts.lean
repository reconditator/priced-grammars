/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.Duplication
public import PricedGrammars.StructureChange.ReplicatingAnnotation
import PricedGrammars.StructureChange.BisimulationMergeTransport

/-!
# Duplications read on derivations

Two relabellings of derivations, each read node by node.

* A copy-aware duplication `G.duplicate A F featOut featSelf` of a rule `A` other than the start:
  forgetting the copy indices (the derivation map of the forgetting merge
  `G.duplicationMerge A F featOut featSelf hs`) is a bijection at every rule of the duplicated
  grammar, keeps the node count, and splits the visits to a rule `B` (and the uses of each of
  `B`'s productions) of the image derivation among the rules of the duplicated grammar over `B`.
* A replicating duplication by a node annotation `φ` at a root value `j` that `φ` gives every
  root: the relabelling `ReplicatingAnnotation.annotateDerivAt φ j` is injective, is undone by
  erasing the values, keeps the node count, has as image the `φ`-consistent derivations, and
  sends to the copy `⟨S, k⟩` exactly the `S`-nodes of value `k`.

## Main results

* `Skeleton.prodCount_duplicationMerge_forget` — the production counts of a duplication
  under forgetting the copies, at every `A ≠ s`, every finite nonempty copy set `F` and every
  occurrence assignment (with the bijection `Merge.forget_bijective` of the bisimulation merge
  `Skeleton.duplicationMerge_isBisimulation`, `Coarsening.nodeCount_forget` and
  `Coarsening.visitCount_forget`).
* `ReplicatingAnnotation.nodeCount_annotateDerivAt` — the relabelling by a node annotation keeps the
  node count (with `ReplicatingAnnotation.annotateDerivAt_injective`,
  `ReplicatingAnnotation.eraseValues_annotateDerivAt`, and, under the hypothesis that the roots
  carry the chosen root value, `ReplicatingAnnotation.range_annotateDerivAt` and
  `ReplicatingAnnotation.card_rule_annotateWith`).

## Modeling decisions

* "Forgetting the copy indices" is `Coarsening.forget` along the forgetting merge
  `Skeleton.duplicationMerge`, whose rule map is `Skeleton.forgetCopies` and whose
  production maps are identities; node counts are `DerivationLaw.nodeCount`; visits and uses are
  `ResidualLedger.visitCount` and `ResidualLedger.prodCount`.
* The production split is written as a double sum over the rule fiber and the productions of
  each fine rule, filtered by the image production; this avoids a sum over a dependent pair
  type indexed by a rule only propositionally equal to `B`. The regrouping of the fiber sum is
  `GrammarCoarsening.Coarsening.sum_prodFiber_eq_sum_ruleFiber` (module `GrammarCoarsening`).
* The relabelling is taken at a fixed root value `j`, so that its image is a set of derivations
  from the single copy `⟨s, j⟩`.

## Scope

* The results are combinatorial statements about derivations; no charge, share vector or law
  appears, so nothing here depends on an admissibility hypothesis.
* The duplication results need `A ≠ s` (the forgetting merge is defined only then) and a nonempty
  copy set; among the relabelling results only the image and the per-copy count need the root-value
  hypothesis.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening SplitGrammar

open scoped Classical in
/-- **Forgetting the copies of a duplication counts the productions over each production**: along
the forgetting merge, the image derivation uses a production `p` of a rule `B` as often as the
derivation uses the productions `p` of the rules over `B`, summed. Here the duplicated rule is not
the start.
-/
theorem prodCount_duplicationMerge_forget {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) {s : V} (A : V) (hs : s ≠ A) (F : Type) [Fintype F] [DecidableEq F]
    [Nonempty F] (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) (B : V)
    (p : G.Production B) (R' : SplitGrammar.SplitRule V A F)
    (τ' : (G.duplicate A F featOut featSelf).Derivation R') :
    ResidualLedger.prodCount G p ((G.duplicationMerge A F featOut featSelf hs).forget R' τ') =
      ∑ j ∈ (G.duplicationMerge A F featOut featSelf hs).ruleFiber B,
        ∑ q : (G.duplicate A F featOut featSelf).Production j,
          (if (⟨forgetCopies A F j, q⟩ : Prods G) = ⟨B, p⟩ then
            ResidualLedger.prodCount (G.duplicate A F featOut featSelf) q τ' else 0) :=
  (Coarsening.prodCount_forget _ ⟨B, p⟩ τ').trans
    (Coarsening.sum_prodFiber_eq_sum_ruleFiber _ ⟨B, p⟩ _)

end Skeleton

namespace ReplicatingAnnotation

open DerivationNodes GrammarCoarsening

/-- **The relabelling by a node annotation keeps the node count.** -/
theorem nodeCount_annotateDerivAt {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    {Φ : V → Type} [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] {s : V}
    (φ : NodeAnnotation G Φ s) (j : Φ s) (τ : G.Derivation s) :
    DerivationLaw.nodeCount (annotateDerivAt φ j τ) = DerivationLaw.nodeCount τ :=
  (Coarsening.nodeCount_forget (eraseCoarsening G Φ) (annotateDerivAt φ j τ)).symm.trans
    (congrArg DerivationLaw.nodeCount
      ((forget_eraseCoarsening _).trans (eraseValues_annotateDerivAt φ j τ)))

end ReplicatingAnnotation

end PricedGrammars
