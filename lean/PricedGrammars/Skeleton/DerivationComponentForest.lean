/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Skeleton.DerivationNodes
public import PricedGrammars.Skeleton.GrammarCoarsening
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Skeleton.DownClosureSize

/-!
# The nodes of a derivation that are labelled in one component

Fix a skeleton over a finite rule type with decidable equality, a component `component G T`
of its
dependency graph, and a complete derivation `τ`. This file gives the nodes of `τ` a parent, and
then describes how the nodes labelled in the component sit under one another.

Everything here is structural: no production law, no solved charges and no charge enter, only the
multiplicities of the skeleton and the tree structure of the derivation.

## The parent of a node

The parent of a node, and the production a node applies, are supplied with the node type itself.
What is added here is that a parent references its child (`Node.refs_of_mem_parent`), so the rule
at any node is the root's rule or is reachable from it (`Node.rule_eq_or_reach`) — the first
statements about the nodes that read the dependency graph.

## Entries, and the pieces

A node labelled in the component is an **entry** when it is the root or its parent is labelled
outside the component (`IsEntry`), and the **ascent** inside the component follows parents upwards
through nodes labelled in the component (`ComponentAscent`). The two statements that describe the
nodes labelled in the component are then:

* each of them has exactly as many children labelled in the component as the production it applies
  keeps inside the component (`card_componentChildren_eq_stayMult`);
* the ascent from each of them reaches exactly one entry
  (`existsUnique_isEntry_componentAscent`) — the forest, with one piece per entry.

By the shape of the component, the piece at an entry is then a point, a path or a tree: at an
acyclic component every node labelled in the component is already an entry and the ascent goes
nowhere (`isEntry_of_isAcyclicComponent`, `eq_of_componentAscent_of_isAcyclicComponent`); at a
linear component each node
has at most one child labelled in the component
(`card_componentChildren_le_one_of_isLinearComponent`); and a node has two or more children labelled
in
the component exactly when the production it applies keeps two or more occurrences there
(`two_le_card_componentChildren_iff_two_le_stayMult`).

If the root of the derivation is labelled in the component it is an entry (`isEntry_root`) and the
only one (`eq_root_of_isEntry`), so every node labelled in the component ascends to it
(`componentAscent_root_of_mem_component`): one piece, a single path at a linear component and a
single tree
at a branching one.

## Main definitions

* `componentChildren` — the children of a node whose rule lies in a given finset of rules.
* `IsEntry` — a node labelled in a component whose parent, if any, is labelled outside it.
* `ComponentAscent` — reaching a node from below by parent steps that stay inside a component.

## Main results

* `DerivationNodes.Node.refs_of_mem_parent`, `DerivationNodes.Node.rule_eq_or_reach` — a parent
  references its child, and every rule carried in a derivation is the root's or is reachable
  from it.
* `card_componentChildren_eq_stayMult` — the child count inside the component;
  `DerivationNodes.Node.prod_ne_none` — every node applies a production.
* `existsUnique_isEntry_componentAscent` — one piece per entry.
* `isEntry_of_isAcyclicComponent`, `eq_of_componentAscent_of_isAcyclicComponent`,
  `card_componentChildren_le_one_of_isLinearComponent`,
  `two_le_card_componentChildren_iff_two_le_stayMult` — the piece by the shape of the
  component.
* `isEntry_root`, `eq_root_of_isEntry`, `componentAscent_root_of_mem_component` — a derivation whose
  root
  is labelled in the component has that root as its only entry, and one piece.

## Modeling decisions

* **The forest is stated as a unique entry, not as a graph object.** A derivation's nodes carry
  no relation of their own, and the content of "a forest with one piece per entry" is that the
  ascent from a node of the component reaches one and only one entry; that is what
  `existsUnique_isEntry_componentAscent` says. The pieces themselves need no name: the piece at `e`
  is the set of nodes whose ascent reaches `e`, and the uniqueness is its disjointness from the
  others.
* **"A path" and "a tree" are the per-node child counts.** A piece that is rooted at its entry
  and has at most one child at every node is a path; one that is rooted at its entry with no
  bound on the children is a tree. So the linear and branching halves are stated as the child
  counts `card_componentChildren_le_one_of_isLinearComponent` and
  `two_le_card_componentChildren_iff_two_le_stayMult` together with the one-piece statement, and no
  list or graph is built.
* **The child count is stated at a given production.** `Node.prod` is an option; every node of a
  complete derivation returns a production (`DerivationNodes.Node.prod_ne_none`), so the count is
  stated for a node whose production is given.
* **Children are counted by `Nat.card` of a subtype of the nodes.** A derivation has finitely
  many nodes, so this is the ordinary count; nothing here needs a decidable equality on nodes.
* **A component is named by a rule.** The component of `T` is `component G T`, and a statement about
  a node labelled in it carries `n.rule ∈ component G T`; the stay multiplicity of a production sums
  over its own rule's component, and the two readings agree because membership in a component
  determines it.
* **The branch criterion is an equivalence at a node, not an implication from the component.** A
  branching component only says that *some* production of *some* of its rules keeps two occurrences
  inside it; whether a given derivation applies that production is a different question. So the
  criterion is stated at a node, and no implication between a branch point and the shape of
  the component is stated here.

## Scope

* No inhabitant of the linear or branching shape is exhibited here, so non-vacuity of those
  hypotheses rests on witnesses built elsewhere.
* Nothing here counts derivations or bounds their size; the file describes the arrangement of
  the nodes labelled in one component inside a single derivation.
* The ascent is a relation, not data: no function returning the entry of a node, and no list of
  the nodes of a piece, is produced.

## Tags

derivation, node, parent, component, shape, entry, forest, path, tree, skeleton
-/

@[expose] public section

namespace PricedGrammars

namespace DerivationNodes

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.GrammarCoarsening

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The rule of a node is the root's rule or is reachable from it.** -/
theorem Node.rule_eq_or_reach (G : Skeleton V) :
    ∀ {R : V} {t : G.Derivation R} (n : Node t),
      n.rule = R ∨ Condensation.ReachByStep G R n.rule := by
  intro R t n
  induction n with
  | root t => exact Or.inl rfl
  | @child R p ch S i n₀ ih =>
      rcases ih with h | h
      · refine Or.inr ?_
        change Condensation.ReachByStep G R n₀.rule
        rw [h]
        exact Condensation.reach_of_mult_ne_zero G p i.pos.ne'
      · exact Or.inr ((Condensation.reach_of_mult_ne_zero G p i.pos.ne').trans h)

/-- **A parent references its child**: the rule at a node is referenced by some production of its
parent's rule. -/
theorem Node.refs_of_mem_parent (G : Skeleton V) :
    ∀ {R : V} {t : G.Derivation R} (n m : Node t), m ∈ n.parent →
      Condensation.Refs G m.rule n.rule := by
  intro R t n
  induction n with
  | root t => intro m hm; simp at hm
  | @child R p ch S i n₀ ih =>
      intro m hm
      have hm' : (Node.child S i n₀).parent = some m := Option.mem_def.mp hm
      rw [Node.parent] at hm'
      rcases hn : n₀.parent with _ | k
      · rw [hn] at hm'
        simp only [Option.elim, Option.some.injEq] at hm'
        subst hm'
        have hroot : n₀ = Node.root (ch S i) := (Node.parent_eq_none_iff_eq_root n₀).mp hn
        subst hroot
        exact ⟨p, i.pos.ne'⟩
      · rw [hn] at hm'
        simp only [Option.elim, Option.some.injEq] at hm'
        subst hm'
        exact ih k (Option.mem_def.mpr hn)

end DerivationNodes
namespace DerivationComponentForest

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.Condensation PricedGrammars.DerivationNodes

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The children of a node that are labelled in a component**: the nodes of the derivation whose
parent is the given node and whose rule lies in the component. -/
abbrev componentChildren (G : Skeleton V) (C : Finset V) {R : V} {t : G.Derivation R}
    (n : Node t) : Type _ :=
  {m : Node t // m.parent = some n ∧ m.rule ∈ C}

theorem card_componentChildren_root (G : Skeleton V) (C : Finset V) {R : V} {p : G.Production
    R}
    (ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S) :
    Nat.card (componentChildren G C (Node.root (Derivation.node p ch)))
      = ∑ S ∈ C, G.mult R p S := by
  have hb : Function.Bijective
      (fun x : {x : (Σ S : V, Fin (G.mult R p S)) // x.1 ∈ C} =>
        (⟨Node.child x.1.1 x.1.2 (Node.root (ch x.1.1 x.1.2)),
            Node.parent_child_root x.1.1 x.1.2, x.2⟩ :
          componentChildren G C (Node.root (Derivation.node p ch)))) := by
    refine ⟨fun a b hab => ?_, fun m => ?_⟩
    · exact Subtype.ext (Node.ref_eq_of_child_root_eq (Subtype.ext_iff.mp hab))
    · obtain ⟨m, hm1, hm2⟩ := m
      obtain ⟨S, i, rfl⟩ := Node.exists_eq_child_root_of_parent_eq_root hm1
      exact ⟨⟨⟨S, i⟩, hm2⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb)]
  have e : {x : (Σ S : V, Fin (G.mult R p S)) // x.1 ∈ C}
      ≃ Σ S : {S : V // S ∈ C}, Fin (G.mult R p S.1) :=
    { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      invFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
      left_inv := by rintro ⟨⟨S, i⟩, h⟩; rfl
      right_inv := by rintro ⟨⟨S, h⟩, i⟩; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp [Finset.sum_attach C fun S => G.mult R p S]

theorem card_componentChildren_child (G : Skeleton V) (C : Finset V) {R : V} {p : G.Production
    R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} (S : V) (i : Fin (G.mult R p S))
    (n : Node (ch S i)) :
    Nat.card (componentChildren G C (Node.child S i n)) = Nat.card (componentChildren G C n) := by
  have hb : Function.Bijective
      (fun m : componentChildren G C n =>
        (⟨Node.child S i m.1, Node.parent_child_of_parent_eq_some S i m.2.1, m.2.2⟩ :
          componentChildren G C (Node.child S i n))) := by
    refine ⟨fun a b hab => ?_, fun m => ?_⟩
    · exact Subtype.ext (Node.child_injective S i (Subtype.ext_iff.mp hab))
    · obtain ⟨m, hm1, hm2⟩ := m
      obtain ⟨k, hk, rfl⟩ := Node.exists_eq_child_of_parent_eq_child S i hm1
      exact ⟨⟨k, hk, hm2⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hb)).symm

/-- The children of a node inside a finset of rules are counted by the reference
occurrences of its production that land in that finset. -/
theorem card_componentChildren_eq_sum (G : Skeleton V) (C : Finset V) {Q : V} (q :
    G.Production Q) :
    ∀ {R : V} {t : G.Derivation R} (n : Node t), n.prod = some ⟨Q, q⟩ →
      Nat.card (componentChildren G C n) = ∑ S ∈ C, G.mult Q q S := by
  intro R t n
  induction n with
  | root t =>
      cases t with
      | node p ch =>
          intro hq
          simp only [Node.prod_root_node, Option.some.injEq] at hq
          injection hq with h1 h2
          subst h1
          have h2' : p = q := eq_of_heq h2
          subst h2'
          exact card_componentChildren_root G C ch
  | child S i n₀ ih =>
      intro hq
      rw [card_componentChildren_child]
      exact ih (by simpa using hq)

/-! ### Entries, and the ascent inside a component -/

/-- **An entry of a component**: a node labelled in the component which is either the root of the
derivation or has its parent labelled outside the component. -/
def IsEntry (G : Skeleton V) (C : Finset V) {R : V} {t : G.Derivation R}
    (n : Node t) : Prop :=
  n.rule ∈ C ∧ ∀ m ∈ n.parent, m.rule ∉ C

/-- **The ascent inside a component**: `ComponentAscent G C n e` holds when `e` is reached from `n`
by finitely many steps to the parent, possibly none, every step landing on a node whose rule lies in
the set of rules `C` (in use, a component). The node `n` itself is not asked to lie there. -/
inductive ComponentAscent (G : Skeleton V) (C : Finset V) :
    ∀ {R : V} {t : G.Derivation R}, Node t → Node t → Prop
  | refl {R : V} {t : G.Derivation R} (n : Node t) : ComponentAscent G C n n
  | step {R : V} {t : G.Derivation R} {n m e : Node t} (hm : m ∈ n.parent)
      (hC : m.rule ∈ C) (h : ComponentAscent G C m e) : ComponentAscent G C n e

/-- **The root of a derivation labelled in a component is an entry of it.** -/
theorem isEntry_root (G : Skeleton V) (C : Finset V) {R : V} (t : G.Derivation R)
    (hR : R ∈ C) : IsEntry G C (Node.root t) :=
  ⟨hR, fun m hm => by simp at hm⟩

/-- **The nodes labelled in a component form a forest with one piece per entry**: from any node
labelled in the component the ascent inside the component reaches exactly one entry. -/
theorem existsUnique_isEntry_componentAscent (G : Skeleton V) (C : Finset V) :
    ∀ {R : V} {t : G.Derivation R} (n : Node t), n.rule ∈ C →
      ∃! e : Node t, ComponentAscent G C n e ∧ IsEntry G C e := by
  suffices H : ∀ d : ℕ, ∀ {R : V} {t : G.Derivation R} (n : Node t), n.depth = d →
      n.rule ∈ C → ∃! e : Node t, ComponentAscent G C n e ∧ IsEntry G C e by
    intro R t n hn
    exact H n.depth n rfl hn
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      intro R t n hd hn
      by_cases hE : IsEntry G C n
      · refine ⟨n, ⟨ComponentAscent.refl n, hE⟩, ?_⟩
        rintro e ⟨hasc, -⟩
        cases hasc with
        | refl _ => rfl
        | step hm hC _ => exact absurd hC (hE.2 _ hm)
      · obtain ⟨m, hm, hmC⟩ : ∃ m, m ∈ n.parent ∧ m.rule ∈ C := by
          by_contra hc
          push Not at hc
          exact hE ⟨hn, fun k hk => hc k hk⟩
        have hlt : m.depth < d := by
          have := Node.depth_add_one_eq_of_mem_parent n m hm
          omega
        obtain ⟨e, ⟨hasc, hent⟩, huniq⟩ := ih m.depth hlt m rfl hmC
        refine ⟨e, ⟨ComponentAscent.step hm hmC hasc, hent⟩, ?_⟩
        rintro e' ⟨hasc', hent'⟩
        cases hasc' with
        | refl _ => exact absurd hent' hE
        | step hm' hC' h' =>
            have hmm := Node.eq_of_mem_parent hm' hm
            subst hmm
            exact huniq e' ⟨h', hent'⟩

section Modality

variable [DecidableEq V]

/-! ### The piece at an entry, by the shape of the component -/

/-- **At an acyclic component every node labelled in it is an entry.** -/
theorem isEntry_of_isAcyclicComponent (G : Skeleton V) {T R : V} {t : G.Derivation R}
    (hT : Condensation.IsAcyclicComponent G T) {n : Node t} (hn : n.rule ∈ component G T) :
    IsEntry G (component G T) n := by
  refine ⟨hn, fun m hm hmC => ?_⟩
  obtain ⟨q, hq⟩ := Node.refs_of_mem_parent G n m hm
  have hacyc : Condensation.IsAcyclicComponent G m.rule :=
    (isAcyclicComponent_congr_of_mem_component G hmC).mpr hT
  have hnot := Skeleton.not_mem_component_of_mult_ne_zero_of_isAcyclicComponent G hacyc hq
  rw [component_eq_of_mem G hmC] at hnot
  exact hnot hn

/-- **At an acyclic component the piece at an entry is the entry alone.** -/
theorem eq_of_componentAscent_of_isAcyclicComponent (G : Skeleton V) {T R : V}
    {t : G.Derivation R} (hT : Condensation.IsAcyclicComponent G T) {n e : Node t}
    (hn : n.rule ∈ component G T) (h : ComponentAscent G (component G T) n e) : n = e := by
  cases h with
  | refl _ => rfl
  | step hm hC _ => exact absurd hC ((isEntry_of_isAcyclicComponent G hT hn).2 _ hm)

/-- **A node labelled in a component has exactly as many children labelled in it as its production
keeps inside the component.** -/
theorem card_componentChildren_eq_stayMult (G : Skeleton V) {T R : V} {t : G.Derivation R}
    (n : Node t) (hn : n.rule ∈ component G T) {q : G.Production n.rule}
    (hq : n.prod = some ⟨n.rule, q⟩) :
    Nat.card (componentChildren G (component G T) n) = stayMult G n.rule q := by
  rw [card_componentChildren_eq_sum G (component G T) q n hq, stayMult, component_eq_of_mem G hn]

/-- **At a linear component a node labelled in it has at most one child labelled in it**, so the
piece at an entry descends one node at a time. -/
theorem card_componentChildren_le_one_of_isLinearComponent (G : Skeleton V) {T R : V}
    {t : G.Derivation R} (hT : IsLinearComponent G T) {n : Node t} (hn : n.rule ∈ component G T) :
    Nat.card (componentChildren G (component G T) n) ≤ 1 := by
  rcases hp : n.prod with _ | e
  · exact absurd hp n.prod_ne_none
  · obtain ⟨Q, q⟩ := e
    have hQ : Q = n.rule := Node.fst_prod_eq_rule G n ⟨Q, q⟩ hp
    subst hQ
    rw [card_componentChildren_eq_stayMult G n hn hp]
    exact hT.2 n.rule hn q

/-- **A node has two or more children labelled in its component exactly when the production it
applies keeps two or more occurrences inside the component.** -/
theorem two_le_card_componentChildren_iff_two_le_stayMult (G : Skeleton V) {T R : V}
    {t : G.Derivation R} (n : Node t) (hn : n.rule ∈ component G T) {q : G.Production n.rule}
    (hq : n.prod = some ⟨n.rule, q⟩) :
    2 ≤ Nat.card (componentChildren G (component G T) n) ↔ 2 ≤ stayMult G n.rule q := by
  rw [card_componentChildren_eq_stayMult G n hn hq]

/-! ### A derivation whose root is labelled in the component -/

/-- **When the root of a derivation is labelled in a component it is the component's only
entry.** -/
theorem eq_root_of_isEntry (G : Skeleton V) {T R : V} {t : G.Derivation R}
    (hR : R ∈ component G T) {n : Node t} (h : IsEntry G (component G T) n) : n = Node.root t := by
  by_contra hne
  rcases hp : n.parent with _ | m
  · exact hne ((Node.parent_eq_none_iff_eq_root n).mp hp)
  · have hmC : m.rule ∉ component G T := h.2 m (Option.mem_def.mpr hp)
    rcases Node.rule_eq_or_reach G m with hEq | hreach
    · exact hmC (by rw [hEq]; exact hR)
    · have h1 : Condensation.ReachByStep G m.rule n.rule :=
        Relation.TransGen.single (Node.refs_of_mem_parent G n m (Option.mem_def.mpr hp))
      have h2 : Condensation.ReachByStep G m.rule R := by
        by_cases hEq2 : n.rule = R
        · rw [hEq2] at h1
          exact h1
        · exact h1.trans (reach_of_mem_component_of_ne G h.1 hR hEq2)
      exact hmC (mem_component_of_reach_of_reach G hR hR hreach h2)

/-- **When the root of a derivation is labelled in a component, every node labelled in the component
ascends to the root**: the nodes labelled in the component form a single piece, rooted there. -/
theorem componentAscent_root_of_mem_component (G : Skeleton V) {T R : V} {t : G.Derivation R}
    (hR : R ∈ component G T) {n : Node t} (hn : n.rule ∈ component G T) :
    ComponentAscent G (component G T) n (Node.root t) := by
  obtain ⟨e, ⟨hasc, hent⟩, -⟩ := existsUnique_isEntry_componentAscent G (component G T) n hn
  exact eq_root_of_isEntry G hR hent ▸ hasc

end Modality

end DerivationComponentForest

end PricedGrammars
