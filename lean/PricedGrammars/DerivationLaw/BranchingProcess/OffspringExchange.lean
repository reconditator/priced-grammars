/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Entropy.SiblingInformation
public import PricedGrammars.Skeleton.NodeSubtree
import PricedGrammars.DerivationLaw.BranchingProcess.GradedStrata

/-!
# Exchanging the offspring of a selected node

Pick a node of the derivation from `s` by a selection that reads only the outside of the subtree it
selects (`NodeSelection`), and look at the event that the selected node applies a production `p`.
This module replaces the offspring of that node, the sub-derivations hanging from its references
`(S, k)`, by any other offspring of `p`. Because the selection reads only the outside, the
replacement moves between the events of two offspring tuples and back (`replaceOffspring_mem`). The
weight of a derivation factors as a factor reading only the outside of an address times the weight
of the sub-derivation at that address (`Derivation.weight_replaceAt`), so the replacement exchanges
the weights of the two tuples (`weight_replaceOffspring`).

## Main definitions

* `Skeleton.NodeSelection.replaceOffspring` — the derivation with the offspring of the selected node
  replaced by a given offspring of `p`.
* `Skeleton.selectedOffspringIs` — the event that the selected node applies `p` with a given
  offspring.
* `Skeleton.selectedOffspring` — the offspring of the selected node, reference by reference, as a
  random variable.

## Main results

* `Skeleton.replaceOffspring_mem` — replacing the offspring moves between the events of two
  offspring tuples, and back.
* `Skeleton.weight_replaceOffspring` — the weight after the replacement, times the weights of the
  old offspring, is the weight before, times the weights of the new one.
* `Skeleton.selectedApplies_eq_iUnion`, `Skeleton.pairwise_disjoint_selectedOffspringIs` — the event
  that the selected node applies `p` is the disjoint union of the events of its offspring tuples.
* `Skeleton.selectedApplies_inter_preimage_selectedOffspring` — on that event, reading the offspring
  `t` is the event of the offspring `t`.

## Modeling decisions

* **Weights.** The exchange is proved with the `DerivationLaw.derivMass` of an offspring law, in
  `[0, ∞]`, at any proper law of the branching process, subcritical or not.
* **The offspring as a random variable.** `selectedOffspring` reads each reference through the
  `selectedChild`, with values in `Σ T, Derivation T`, and takes a junk value off the event that the
  selected node applies `p`.

## Scope

Selections that read the subtree they select are not treated. No probability is computed here: the
module has the exchange of weights and the events, not the law of the offspring.

## Tags

sibling, selection rule, stopping node, branching process, exchange
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Replacing the offspring of the selected node -/

variable {s : V}

/-- **The derivation with the offspring of the selected node replaced**: the node chosen by the
selection `sel` is replaced by the node applying `p` with the offspring `c` (one derivation for
every reference `(S, k)` of `p`). Nothing changes when no node is selected. -/
def NodeSelection.replaceOffspring (sel : G.NodeSelection s) {R : V} (p : G.Production R)
    (c : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1) (τ : G.Derivation s) :
    G.Derivation s :=
  match sel.select τ with
  | some a => τ.replaceAt a ⟨R, .node p fun S i => c ⟨S, i⟩⟩
  | none => τ

/-- The replacement at a selected address. -/
lemma NodeSelection.replaceOffspring_of_select (sel : G.NodeSelection s) {R : V} (p : G.Production
    R)
    (c : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1) {τ : G.Derivation s}
    {a : List (V × ℕ)} (ha : sel.select τ = some a) :
    sel.replaceOffspring p c τ = τ.replaceAt a ⟨R, .node p fun S i => c ⟨S, i⟩⟩ := by
  rw [NodeSelection.replaceOffspring, ha]

variable (G) in
/-- **The event that the selected node applies `p` with the offspring `c`.** -/
def selectedOffspringIs (sel : G.NodeSelection s) {R : V} (p : G.Production R)
    (c : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1) : Set (G.Derivation s) :=
  {τ | ∃ a, sel.select τ = some a ∧ τ.subAt a = some ⟨R, .node p fun S i => c ⟨S, i⟩⟩}

/-- **Replacing the selected offspring moves between the events of two offspring tuples, and back.**
On the event of the offspring `t`, installing the offspring `c` lands in the event of `c`, and
installing `t` again returns the derivation. -/
theorem replaceOffspring_mem (sel : G.NodeSelection s) {R : V} (p : G.Production R)
    {t : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1} {τ : G.Derivation s}
    (hτ : τ ∈ G.selectedOffspringIs sel p t)
    (c : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1) :
    sel.replaceOffspring p c τ ∈ G.selectedOffspringIs sel p c ∧
      sel.replaceOffspring p t (sel.replaceOffspring p c τ) = τ := by
  obtain ⟨a, ha, hsub⟩ := hτ
  have hsel := sel.reads_outside τ a ha R p _ (fun S i => c ⟨S, i⟩) hsub
  rw [sel.replaceOffspring_of_select p c ha]
  refine ⟨⟨a, hsel, Derivation.subAt_replaceAt a τ hsub _⟩, ?_⟩
  rw [sel.replaceOffspring_of_select p t hsel, Derivation.replaceAt_replaceAt a τ hsub,
    Derivation.replaceAt_self a τ hsub]

/-- **The exchange of offspring tuples at the selected node, for weights.** On the event of the
offspring `t`, the weight after installing the offspring `c`, times the weights of `t`, is the
weight before, times the weights of `c`. -/
theorem weight_replaceOffspring (L : DerivationLaw.ProperLaw G) (sel : G.NodeSelection s)
    {R : V} (p : G.Production R) {t : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1}
    {τ : G.Derivation s} (hτ : τ ∈ G.selectedOffspringIs sel p t)
    (c : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1) :
    DerivationLaw.derivMass L (sel.replaceOffspring p c τ) *
        ∏ z, DerivationLaw.derivMass L (t z) =
      DerivationLaw.derivMass L τ * ∏ z, DerivationLaw.derivMass L (c z) := by
  obtain ⟨a, ha, hsub⟩ := hτ
  obtain ⟨K, hK, hK'⟩ := Derivation.weight_replaceAt L a τ hsub
  rw [sel.replaceOffspring_of_select p c ha, hK', hK, DerivationLaw.weight_node,
    DerivationLaw.weight_node]
  ring

/-- **The event of the selected node splits over its offspring tuples.** -/
theorem selectedApplies_eq_iUnion (sel : G.NodeSelection s) {R : V} (p : G.Production R) :
    G.selectedApplies sel p = ⋃ c, G.selectedOffspringIs sel p c := by
  ext τ
  rw [mem_selectedApplies, Set.mem_iUnion]
  constructor
  · rintro ⟨a, ha, ch, hsub⟩
    exact ⟨fun z => ch z.1 z.2, a, ha, hsub⟩
  · rintro ⟨c, a, ha, hsub⟩
    exact ⟨a, ha, _, hsub⟩

/-- **The events of distinct offspring tuples are disjoint.** -/
theorem pairwise_disjoint_selectedOffspringIs (sel : G.NodeSelection s) {R : V} (p : G.Production R)
    :
    Pairwise (Function.onFun Disjoint (G.selectedOffspringIs sel p)) := by
  intro c c' hne
  rw [Function.onFun, Set.disjoint_left]
  rintro τ ⟨a, ha, hsub⟩ ⟨a', ha', hsub'⟩
  rw [ha, Option.some.injEq] at ha'
  subst ha'
  rw [hsub, Option.some.injEq] at hsub'
  exact hne (RootConditioning.node_injective p (eq_of_heq (Sigma.mk.inj_iff.mp hsub').2))

/-! ### The offspring of the selected node as a random variable -/

variable (G) in
/-- **The offspring of the selected node**: at every reference `z` of `p`, the sub-derivation at
that reference of the node chosen by `sel`, with its rule (`selectedChild`; JUNK VALUE: the whole
derivation `⟨s, τ⟩` when no node is selected or the selected node has no child at `z`). -/
def selectedOffspring (sel : G.NodeSelection s) {R : V} (p : G.Production R) (τ : G.Derivation s) :
    (z : Σ S : V, Fin (G.mult R p S)) → Σ T : V, G.Derivation T :=
  fun z => G.selectedChild sel z τ

/-- **On the event, reading the offspring `t` is the event of the offspring `t`.** -/
theorem selectedApplies_inter_preimage_selectedOffspring (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) (t : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1) :
    G.selectedApplies sel p ∩ G.selectedOffspring sel p ⁻¹' {fun z => ⟨z.1, t z⟩} =
      G.selectedOffspringIs sel p t := by
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, ha, ch, hsub⟩, hb⟩
    refine ⟨a, ha, ?_⟩
    have hch : ∀ z : Σ S : V, Fin (G.mult R p S), ch z.1 z.2 = t z := by
      intro z
      have hz := congrFun hb z
      rw [selectedOffspring, selectedChild_eq_of_subAt G sel z ha hsub] at hz
      exact eq_of_heq (Sigma.mk.inj_iff.mp hz).2
    rw [hsub]
    congr
    funext S i
    exact hch ⟨S, i⟩
  · rintro ⟨a, ha, hsub⟩
    refine ⟨⟨a, ha, _, hsub⟩, ?_⟩
    funext z
    rw [selectedOffspring, selectedChild_eq_of_subAt G sel z ha hsub]

/-- **On the event, the offspring read is well formed**: a family whose member at some reference is
not a derivation from the rule of that reference is never read. -/
theorem selectedApplies_inter_preimage_selectedOffspring_of_not (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) {w : (z : Σ S : V, Fin (G.mult R p S)) → Σ T : V, G.Derivation T}
    {z : Σ S : V, Fin (G.mult R p S)} (hz : ∀ x : G.Derivation z.1, w z ≠ ⟨z.1, x⟩) :
    G.selectedApplies sel p ∩ G.selectedOffspring sel p ⁻¹' {w} = ∅ := by
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨a, ha, ch, hsub⟩ hb
  apply hz (ch z.1 z.2)
  rw [← hb, selectedOffspring, selectedChild_eq_of_subAt G sel z ha hsub]

end Skeleton

end PricedGrammars
