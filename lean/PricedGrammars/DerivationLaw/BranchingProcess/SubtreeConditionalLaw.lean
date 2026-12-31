/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Entropy.SiblingInformation
public import PricedGrammars.Skeleton.NodeSubtree
public import PricedGrammars.StructureChange.ReplicatingAnnotation
import PricedGrammars.DerivationLaw.BranchingProcess.SiblingIndependenceMasses

/-!
# The law of the sub-derivation below a node, given the node

Fix a grammar `G`, a start `s` and a law `μ` on the derivations from `s`. A node of a derivation is
named by its *root path* `π`: the list of steps from the root, each step recording the rule and
production applied at the current node and the reference `(S, i)` taken. The event that the
derivation has a node at `π`, the sub-derivation hanging there, and the law of that sub-derivation
under `μ` conditioned on the event are defined here. Under the derivation law of any proper rows
`Q`, and when the event has positive probability, this conditional law is `Q`'s own derivation law
from the rule at the end of `π`: what happens below a node does not depend on how the derivation got
there (the branching, or Markov, property of a context-free law), for every path, every grammar and
every proper `Q`.

## Main definitions

* `DerivationNodes.pathEnd` — the rule at the end of a root path.
* `DerivationNodes.pathAddress` — the address (list of references) of a root path.
* `Skeleton.nodeAtEvent` — the event that a derivation has a node at `π`.
* `Skeleton.subtreeAtPath` — the sub-derivation at `π`, with its rule.
* `Skeleton.subtreeLaw` — the law of the sub-derivation at `π` given the event, a measure
  on the derivations from the rule at the end of `π`.
* `Skeleton.pathSelection` — the node at `π`, as a selection that reads only the outside
  of the subtree it selects.

## Main results

* `DerivationNodes.exists_path_append_singleton` — a node at `π` followed by the step
  `⟨⟨R, p⟩, c⟩` exists exactly when the node at `π` exists and applies `p`.
* `Skeleton.map_subtreeAtPath_cond` — **the Markov property along a path**: under the
  derivation law of proper rows `Q`, given a node at `π` (an event of positive probability), the
  sub-derivation at `π` is distributed as `Q`'s derivation law from the rule at the end of `π`.
* `Skeleton.subtreeLaw_derivationMeasure` — the same, as an equality of laws on the
  derivations from that rule.
* `ReplicatingAnnotation.map_eraseValues_subtreeLaw` — on a replicated grammar
  (`ReplicatingDuplication.replicateGraph`, every rule paired with a label), the label-forgetting
  image of the conditional law at a labelled path is the label-forgetting image of the labelled
  derivation law from the copy at its end.

## Modeling decisions

* **Paths, not addresses.** A root path is a `List (DerivationNodes.Stepdata G)`, the type of
  `DerivationNodes.Node.path`; a step carries the parent's rule and production, so the event of a
  node at `π` also asks that every node along `π` applies the production the path names. A path
  inconsistent with the start has an empty event. The address `pathAddress π` forgets the
  productions and is used to read the sub-derivation with `Skeleton.Derivation.subAt`.
* **The law as a measure on one rule.** The sub-derivation is read as a dependent pair
  `Σ T, Derivation T` (JUNK VALUE `⟨s, τ⟩` off the event); `subtreeLaw` pulls the conditioned
  image back along `Sigma.mk` at the end rule `pathEnd s π`, so it is a measure on
  `Derivation (pathEnd s π)`. On the event the pair sits at the end rule, so nothing is lost
  there.
* **Conditioning** is Mathlib's `ProbabilityTheory.cond`. JUNK VALUE: on a null event the
  conditioned law is zero, and so is `subtreeLaw`; the identification with a derivation law is
  stated when the event has positive probability.
* **Any proper rows.** The derivation law is the `Skeleton.derivationMeasure`; no
  subcriticality, positivity or admissibility is assumed (a law charging the event comes from
  subcritical rows). Every grammar is covered: cyclic or acyclic, linear or branching.
* **Measurement only.** `subtreeLaw` is a law read off a given law `μ`; it is not a generator
  and installs nothing. Where a conditional law names a target law for a grammar, the installed
  object is the share vector the chart reads off that law, never the rows.
* **The proof route** reads the node at `π` as the selection framework
  (`Skeleton.NodeSelection`): the node at the parent path is selected by
  `pathSelection`, which reads only the outside of its subtree, and the
  `Skeleton.map_selectedChild_cond` gives the law of the child at the last step.

## Scope

Proved: the definitions (the event of a node is read through `DerivationNodes.Node.path`), and
the Markov property along a fixed root path under the derivation law of proper rows, on any
grammar, including a replicated one whose rules carry labels. That the sub-derivation at `π` is the
subtree `DerivationNodes.Node.subtree` of the node at `π`, and that it sits at the end rule, are not
stated as lemmas here. Not proved here: the conditional law given a node chosen by a random rule
other than a fixed path (beyond the selections); the joint law of the sub-derivations at
several paths; and any statement that the label-forgetting image of the conditional law at a
labelled path equals an unlabelled derivation law — neither for rows that depend on the label nor
for replica rows (`ReplicatingLaw.IsReplicaLaw`), whose unconditioned identity is
`ReplicatingLaw.map_eraseValues_derivationMeasure`. In particular the law of the part of a
sub-derivation down to the next entry into a cyclic component is not defined here: no truncation
of a derivation at the entries is built.

## Tags

conditional law, sub-derivation, subtree, Markov property, branching property, root path,
replicated grammar
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory

namespace PricedGrammars

namespace DerivationNodes

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The rule at the end of a root path** started at `R`: the child rule of the last step, or
`R` for the empty path. The path's recorded parent rules are not checked against `R`. -/
def pathEnd : V → List (Stepdata G) → V
  | R, [] => R
  | _, z :: π => pathEnd z.2.1 π

/-- **The address of a root path**: its references `(S, i)`, the productions forgotten. -/
def pathAddress (π : List (Stepdata G)) : List (V × ℕ) :=
  π.map fun z => (z.2.1, z.2.2.val)

/-- The empty path ends at its start. -/
@[simp] lemma pathEnd_nil (R : V) : pathEnd R ([] : List (Stepdata G)) = R := rfl

/-- A path read from its first step. -/
@[simp] lemma pathEnd_cons (R : V) (z : Stepdata G) (π : List (Stepdata G)) :
    pathEnd R (z :: π) = pathEnd z.2.1 π := rfl

/-- A path ends at the child rule of its last step. -/
lemma pathEnd_append_singleton (R : V) (π : List (Stepdata G)) (z : Stepdata G) :
    pathEnd R (π ++ [z]) = z.2.1 := by
  induction π generalizing R with
  | nil => rfl
  | cons y π ih => exact ih y.2.1

/-- The address of a path extended by one step. -/
lemma pathAddress_append_singleton (π : List (Stepdata G)) (z : Stepdata G) :
    pathAddress (π ++ [z]) = pathAddress π ++ [(z.2.1, z.2.2.val)] := by
  simp [pathAddress]

/-- Every derivation has a node at the empty path, its root. -/
lemma exists_path_nil {R : V} (t : G.Derivation R) : ∃ n : Node t, n.path = [] :=
  ⟨.root t, rfl⟩

/-- **A node at a nonempty path of a node derivation** is a node of the child the first step
names, at the rest of the path; the first step must record the root's rule and production. -/
theorem exists_path_cons_node {R : V} (p : G.Production R)
    (ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S) (z : Stepdata G)
    (π : List (Stepdata G)) :
    (∃ n : Node (Skeleton.Derivation.node p ch), n.path = z :: π) ↔
      ∃ (S : V) (i : Fin (G.mult R p S)), z = ⟨⟨R, p⟩, ⟨S, i⟩⟩ ∧
        ∃ n : Node (ch S i), n.path = π := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | root _ => cases hn
    | child S i n =>
      obtain ⟨h1, h2⟩ := List.cons.inj hn
      exact ⟨S, i, h1.symm, n, h2⟩
  · rintro ⟨S, i, rfl, n, hn⟩
    exact ⟨.child S i n, by rw [Node.path, hn]⟩

/-- Replacing the sub-derivation at the address of a root path keeps a node at that path. -/
theorem exists_path_replaceAt [DecidableEq V] (π : List (Stepdata G)) :
    ∀ {R : V} (t : G.Derivation R) (x : Σ T : V, G.Derivation T),
      (∃ n : Node (t.replaceAt (pathAddress π) x), n.path = π) ↔ ∃ n : Node t, n.path = π := by
  induction π with
  | nil => intro R t x; exact ⟨fun _ => exists_path_nil t, fun _ => exists_path_nil _⟩
  | cons z π ih =>
    intro R t x
    cases t with
    | node p ch =>
      change (∃ n : Node ((Skeleton.Derivation.node p ch).replaceAt
        ((z.2.1, z.2.2.val) :: pathAddress π) x), n.path = z :: π) ↔ _
      rw [Skeleton.Derivation.replaceAt_cons_node, exists_path_cons_node,
        exists_path_cons_node]
      have key : ∀ {S : V} (c : Prop) [Decidable c], c → ∀ A B : G.Derivation S,
          (∃ n : Node (if c then A else B), n.path = π) ↔ ∃ n : Node A, n.path = π := by
        intro S c _ hc A B
        rw [if_pos hc]
      constructor
      · rintro ⟨S, i, rfl, h⟩
        exact ⟨S, i, rfl, (ih (ch S i) x).mp ((key _ ⟨rfl, rfl⟩ _ _).mp h)⟩
      · rintro ⟨S, i, rfl, h⟩
        exact ⟨S, i, rfl, (key _ ⟨rfl, rfl⟩ _ _).mpr ((ih (ch S i) x).mpr h)⟩

/-- **A node at `π` followed by one step**: the derivation has a node at `π ++ [⟨⟨R, p⟩, c⟩]`
exactly when it has a node at `π` and the sub-derivation at its address applies `p`. -/
theorem exists_path_append_singleton (π : List (Stepdata G)) {R : V} (p : G.Production R)
    (c : Σ S : V, Fin (G.mult R p S)) :
    ∀ {T : V} (t : G.Derivation T),
      (∃ n : Node t, n.path = π ++ [⟨⟨R, p⟩, c⟩]) ↔
        (∃ n : Node t, n.path = π) ∧
          ∃ ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S,
            t.subAt (pathAddress π) = some ⟨R, .node p ch⟩ := by
  induction π with
  | nil =>
    intro T t
    cases t with
    | node q ch =>
      simp only [List.nil_append, exists_path_cons_node]
      constructor
      · rintro ⟨S, i, h, -⟩
        cases h
        exact ⟨exists_path_nil _, ch, rfl⟩
      · rintro ⟨-, ch', hch⟩
        rw [pathAddress, List.map_nil, Skeleton.Derivation.subAt_nil,
          Option.some.injEq] at hch
        obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp hch
        cases h2
        exact ⟨c.1, c.2, rfl, exists_path_nil _⟩
  | cons y π ih =>
    intro T t
    cases t with
    | node q ch =>
      rw [List.cons_append, exists_path_cons_node, exists_path_cons_node]
      constructor
      · rintro ⟨S, i, rfl, h⟩
        obtain ⟨h1, ch', h2⟩ := (ih _).mp h
        refine ⟨⟨S, i, rfl, h1⟩, ch', ?_⟩
        change (Skeleton.Derivation.node q ch).subAt ((S, i.val) :: pathAddress π) = _
        rw [Skeleton.Derivation.subAt_cons_ref]
        exact h2
      · rintro ⟨⟨S, i, rfl, h1⟩, ch', h2⟩
        change (Skeleton.Derivation.node q ch).subAt ((S, i.val) :: pathAddress π) = _
          at h2
        rw [Skeleton.Derivation.subAt_cons_ref] at h2
        exact ⟨S, i, rfl, (ih _).mpr ⟨h1, ch', h2⟩⟩

end DerivationNodes

namespace Skeleton

open DerivationNodes

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The event of a node at a root path** `π`: the derivations from `s` with a node whose path
from the root is `π` (every node along `π` applying the production the path records). -/
def nodeAtEvent (s : V) (π : List (Stepdata G)) : Set (G.Derivation s) :=
  {τ | ∃ n : Node τ, n.path = π}

/-- **The sub-derivation at a root path** `π`, with its rule: on the event of a node at `π`, the
derivation hanging from that node. JUNK VALUE: the whole derivation
`⟨s, τ⟩` when the address of `π` leaves the derivation. -/
def subtreeAtPath {s : V} (π : List (Stepdata G)) (τ : G.Derivation s) :
    Σ T : V, G.Derivation T :=
  (τ.subAt (pathAddress π)).getD ⟨s, τ⟩

/-- **The law of the sub-derivation at `π`, given a node at `π`**: the image of `μ` conditioned
on `nodeAtEvent s π` under `subtreeAtPath π`, as a measure on the derivations from the end rule
`pathEnd s π`. A law read off `μ`, not a generator. JUNK VALUE: the zero measure when the event is
`μ`-null. -/
noncomputable def subtreeLaw {s : V} (μ : Measure (G.Derivation s)) (π : List (Stepdata G)) :
    Measure (G.Derivation (pathEnd s π)) :=
  Measure.comap (Sigma.mk (pathEnd s π))
    (Measure.map (G.subtreeAtPath π) (ProbabilityTheory.cond μ (G.nodeAtEvent s π)))

variable {G}

/-- Membership in the event of a node at `π`. -/
lemma mem_nodeAtEvent {s : V} (π : List (Stepdata G)) (τ : G.Derivation s) :
    τ ∈ G.nodeAtEvent s π ↔ ∃ n : Node τ, n.path = π := Iff.rfl

/-- Every derivation has a node at the empty path. -/
lemma nodeAtEvent_nil (s : V) : G.nodeAtEvent s [] = Set.univ :=
  Set.eq_univ_of_forall fun τ => exists_path_nil τ

variable [DecidableEq V]

open Classical in
/-- **The selection of the node at a root path** `π`: the address of `π` when the derivation
has a node at `π`, nothing otherwise. It reads only the outside of the selected subtree, since
replacing what hangs below the node keeps the node (`DerivationNodes.exists_path_replaceAt`). -/
noncomputable def pathSelection (s : V) (π : List (Stepdata G)) : G.NodeSelection s where
  select τ := if ∃ n : Node τ, n.path = π then some (pathAddress π) else none
  reads_outside τ a ha T q ch ch' _ := by
    by_cases h : ∃ n : Node τ, n.path = π
    · rw [if_pos h, Option.some.injEq] at ha
      subst ha
      rw [if_pos ((exists_path_replaceAt π τ _).mpr h)]
    · rw [if_neg h] at ha
      cases ha

/-- On the event, the selection returns the address of `π`. -/
lemma pathSelection_select_of_mem {s : V} {π : List (Stepdata G)} {τ : G.Derivation s}
    (h : τ ∈ G.nodeAtEvent s π) : (G.pathSelection s π).select τ = some (pathAddress π) := by
  classical
  exact if_pos h

/-- **The node at `π` applies `p` exactly when there is a node at `π` followed by a step of
`p`.** -/
theorem selectedApplies_pathSelection (s : V) (π : List (Stepdata G)) {R : V} (p : G.Production R)
    (c : Σ S : V, Fin (G.mult R p S)) :
    G.selectedApplies (G.pathSelection s π) p = G.nodeAtEvent s (π ++ [⟨⟨R, p⟩, c⟩]) := by
  classical
  ext τ
  rw [mem_selectedApplies, mem_nodeAtEvent, exists_path_append_singleton]
  constructor
  · rintro ⟨a, ha, ch, hch⟩
    simp only [pathSelection] at ha
    split_ifs at ha with h
    · cases ha
      exact ⟨h, ch, hch⟩
  · rintro ⟨h, ch, hch⟩
    exact ⟨_, pathSelection_select_of_mem h, ch, hch⟩

/-- On the event, the reference `c` of the node at `π` carries the sub-derivation at `π` extended by
the step to `c`. -/
theorem selectedChild_pathSelection {s : V} (π : List (Stepdata G)) {R : V} {p : G.Production R}
    (c : Σ S : V, Fin (G.mult R p S)) {τ : G.Derivation s} (h : τ ∈ G.nodeAtEvent s π) :
    G.selectedChild (G.pathSelection s π) c τ = G.subtreeAtPath (π ++ [⟨⟨R, p⟩, c⟩]) τ := by
  rw [selectedChild, pathSelection_select_of_mem h, Option.bind_some, subtreeAtPath,
    pathAddress_append_singleton]

/-- **The Markov property along a root path.** Under the derivation law of proper rows `Q` from
`s`, given that the derivation has a node at `π` (an event of positive probability), the
sub-derivation at `π` is distributed as `Q`'s derivation law from the rule at the end of `π`.
By induction on the last step, through `map_selectedChild_cond`. -/
theorem map_subtreeAtPath_cond (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V)
    (π : List (Stepdata G)) (h : G.derivationMeasure Q hQ s (G.nodeAtEvent s π) ≠ 0) :
    Measure.map (G.subtreeAtPath π)
        (ProbabilityTheory.cond (G.derivationMeasure Q hQ s) (G.nodeAtEvent s π)) =
      Measure.map (Sigma.mk (pathEnd s π)) (G.derivationMeasure Q hQ (pathEnd s π)) := by
  induction π using List.reverseRecOn with
  | nil =>
    have := isProbabilityMeasure_derivationMeasure_of_ne_zero h s
    rw [nodeAtEvent_nil, ProbabilityTheory.cond_univ, pathEnd_nil]
    rfl
  | append_singleton π z _ =>
    obtain ⟨⟨R, p⟩, c⟩ := z
    rw [pathEnd_append_singleton, ← selectedApplies_pathSelection s π p c] at *
    rw [← map_selectedChild_cond Q hQ (G.pathSelection s π) p h c]
    refine Measure.map_congr ?_
    filter_upwards [ProbabilityTheory.ae_cond_mem (MeasurableSet.of_discrete)] with τ hτ
    rw [selectedApplies_pathSelection s π p c, mem_nodeAtEvent,
      exists_path_append_singleton] at hτ
    exact (selectedChild_pathSelection π c hτ.1).symm

omit [DecidableEq V] in
/-- Placing a derivation under its rule is a measurable embedding. -/
theorem measurableEmbedding_sigmaMk (T : V) :
    MeasurableEmbedding (Sigma.mk T : G.Derivation T → Σ T : V, G.Derivation T) where
  injective := sigma_mk_injective
  measurable := Measurable.of_discrete
  measurableSet_image' _ _ := MeasurableSet.of_discrete

/-- **The conditional law below a node is the derivation law from its rule**: under proper rows
`Q`, given a node at `π` (an event of positive probability), `subtreeLaw` is `Q`'s derivation law
from `pathEnd s π`. -/
theorem subtreeLaw_derivationMeasure (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V)
    (π : List (Stepdata G)) (h : G.derivationMeasure Q hQ s (G.nodeAtEvent s π) ≠ 0) :
    G.subtreeLaw (G.derivationMeasure Q hQ s) π = G.derivationMeasure Q hQ (pathEnd s π) := by
  rw [subtreeLaw, map_subtreeAtPath_cond Q hQ s π h,
    (measurableEmbedding_sigmaMk (pathEnd s π)).comap_map]

end Skeleton

namespace ReplicatingAnnotation

open Skeleton DerivationNodes ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

/-- **On a replicated grammar**: under proper rows `Q'` of the replicated grammar (every rule
paired with a label), given a node at the
labelled path `π` (an event of positive probability), the label-forgetting image of the
conditional law of the sub-derivation there is the label-forgetting image of `Q'`'s derivation law
from the copy at the end of `π`. -/
theorem map_eraseValues_subtreeLaw (Q' : (replicateGraph G Φ).ProdFun)
    (hQ' : (replicateGraph G Φ).IsProperLaw Q') (y : Σ S : V, Φ S)
    (π : List (Stepdata (replicateGraph G Φ)))
    (h : (replicateGraph G Φ).derivationMeasure Q' hQ' y
      ((replicateGraph G Φ).nodeAtEvent y π) ≠ 0) :
    Measure.map (fun u => eraseValues u)
        ((replicateGraph G Φ).subtreeLaw ((replicateGraph G Φ).derivationMeasure Q' hQ' y) π) =
      Measure.map (fun u => eraseValues u)
        ((replicateGraph G Φ).derivationMeasure Q' hQ' (pathEnd y π)) := by
  rw [subtreeLaw_derivationMeasure Q' hQ' y π h]

end ReplicatingAnnotation

end PricedGrammars
