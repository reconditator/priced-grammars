/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Derivations
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Block lifts: fragments, the lifted skeleton, its charge and the unfold

A *fragment* is a finite piece of a derivation cut out at some node: a tree of
productions whose open child occurrences are *holes*. A *block* is a fragment with
at least two production nodes. Lifting a finite set of blocks adds to each root rule one
new production per block, whose references are the holes of the block (its *frontier*,
multiplicity counted) and whose charge is the sum of the base charges over the block's
production nodes. The *unfold* maps a derivation of the lifted skeleton back to a
derivation of the base skeleton by expanding every lifted node into its block.

## Main definitions

* `BlockLift.Fragment` — fragments rooted at a rule; `Fragment.order` (number of
  production nodes), `Fragment.IsBlock` (order at least two), `Fragment.frontierMult`
  (holes per rule), `Fragment.Hole` and `Fragment.holeEquiv` (the holes as a type, and
  their enumeration), and `Fragment.nodeSum` (the charge summed over the nodes).
* `Fragment.fill`, `Fragment.graft` — plugging derivations, resp. fragments, into the
  holes.
* `Fragment.order_graft`, `Fragment.frontierMult_graft` — the order of a graft is the
  order of the fragment plus the orders of the grafted fragments, and its frontier
  multiplicity at each rule is the sum of theirs.
* `Fragment.Matches`, `Fragment.OccursIn`, `Fragment.IsBlockOf` — a fragment agrees with a
  derivation at its root, occurs at some node of a derivation, and is a block of it.
* `Fragment.matches_graft_fill`, `Fragment.occursIn_fill` — a graft matches a fill when
  every grafted fragment matches the derivation filled at the same hole, and a fragment
  occurring in a derivation placed at a hole occurs in the fill.
* `BlockLift.derivCharge` — the accumulated charge of a derivation (its number of production
  nodes is `DerivationLaw.nodeCount`).
* `BlockLift.BlockSet`, `BlockLift.blocksAt`, `BlockLift.RespectsBudget`,
  `BlockLift.IsBlocksOf` — finite sets of fragments, their blocks rooted at a rule, the
  per-rule budget, and block sets drawn from a set of derivations.
* `BlockLift.liftGraph`, `BlockLift.blockProduction`, `BlockLift.liftCharge` — the lifted skeleton,
  the lifted production of a block, and the lifted-block charge.
* `BlockLift.unfold`, `BlockLift.embed`, `BlockLift.IsBlockFree`, `BlockLift.fiber` — the
  unfold, the block-free embedding, block-free derivations, and the fibres of the unfold.
* `BlockLift.unfold_embed` — the block-free embedding is a section of the unfold.
* `BlockLift.baseFragment`, `BlockLift.chainBase` — a fragment of a lifted skeleton read
  as a base fragment (every lifted node expanded), and the base block set of a lift of a
  lift.

## Main results

* `BlockLift.unfold_embed` — the unfold undoes the block-free embedding.
* `Fragment.order_graft`, `Fragment.frontierMult_graft` — order and frontier are additive
  under grafting.
* `Fragment.matches_graft_fill`, `Fragment.occursIn_fill` — matching and occurrence carry
  over through grafting and filling.
* `BlockLift.liftGraph_n` — the lifted skeleton adds one production per block at its root.
* `BlockLift.card_blocksAt_le` — a block set roots at most as many blocks at a rule as it has
  members.
* `BlockLift.nodeSum_nonneg` — a node sum of a nonnegative function in place of the charge is
  nonnegative.
* `BlockLift.mem_blocksAt_chainBase_of_mem` — the blocks of the first lift are blocks of the
  base block set of a lift of a lift.

## Modeling decisions

* **Fragments are compared as labelled trees.** A fragment records the production at every
  node, the tree shape and the reference of every child (`Σ S, Fin (mult R p S)`, as in
  `Skeleton.Derivation`). Two occurrences of one fragment, in one derivation or in
  two, are the same fragment; a set of blocks is a `Finset` of fragments.
* **Holes.** A hole of a fragment is kept in the frontier and the lifted production
  references its rule. `order` counts production nodes only; `DerivationLaw.nodeCount`
  likewise.
* **One lifted production per block, never deduplicated.** The lifted productions at `R`
  are the elements of `blocksAt G ℬ R`; two distinct blocks give two distinct productions
  even when their frontiers and charges agree.
* **Non-blocks in a block set are ignored.** `blocksAt G ℬ R` keeps only the members of
  `ℬ` rooted at `R` of order at least two (junk tolerance: a hole or a single-node member
  of `ℬ` adds no production). `chainBase` likewise reads only the blocks of the second
  set.
* **The charge is a separate function.** `liftCharge γ ℬ` is `γ` on base productions and
  `Fragment.nodeSum γ β` (the sum of `γ` over the production nodes of `β`, multiplicity
  counted) on the production of `β`. Nothing is assumed about `γ`.
* **A lifted production carries its block's content.** Besides its frontier (the
  references, multiplicity counted), the production of `β` carries the block's production
  data: its `cost` field is the base `cost` summed over the block's production nodes
  (`Fragment.nodeSum G.cost β`), nonnegative as a sum of nonnegative surcharges. A family
  reading production data reads the block's; nothing here reads the field.
* **Frontier order.** The holes of a block form the type `β.Hole S` (a path to the hole);
  the lifted production's child occurrences at `S` are `Fin (β.frontierMult S)`. The two
  are matched by one fixed enumeration `β.holeEquiv S`, chosen once per fragment and rule
  (the rules carry no order, so no canonical enumeration exists). `unfold` and
  `baseFragment` read through this enumeration.
* **Universes.** Fragments, their frontiers and block sets are stated for rules in any
  universe. The lifted skeleton needs its production types in `Type`, and a fragment
  quantifies over rules, so `liftGraph` and everything built on it take `V : Type`, with
  `DecidableEq V`.
* **Derivations and fibres.** Derivations are `Skeleton.Derivation`. The fiber of
  `τ` is the set of lifted derivations unfolding to `τ`.

## Scope

Objects and elementary lemmas only. Nothing here proves that the lifted skeleton is admissible,
keeps the condensation or the shape of every component, that the unfold is finite-to-one, that the
base fragment of a block is a block with the same frontier and node sum, that a lift of a lift is
the lift of the base block set, that lifts commute, or any fiber bound. The only lemmas are
unfolding equations, the out-degree of the lifted skeleton, the bound of the blocks at a rule by the
size of the block set, the cardinality of the type of holes, the additivity of order and of frontier
multiplicity under grafting, the transfer of matching and of occurrence through grafting and
filling, the nonnegativity of a node sum (which makes the lifted surcharge a surcharge), the
finiteness of the set of fragments of bounded order (`BlockLift.Fragment.finite_setOf_order_le`),
the section identity `unfold_embed`, and the inclusion `mem_blocksAt_chainBase_of_mem` of the first
block set in the base block set of a lift of a lift.

## Tags

grammar, derivation, fragment, block, lift, unfold, frontier, charge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

open Skeleton

universe u

/-! ### Fragments -/

section Fragments

variable {V : Type u} [Fintype V] (G : Skeleton V)

/-- A **fragment** rooted at `R`: either a *hole* at `R` (an occurrence of `R` left open),
or a production `p ∈ out(R)` together with a sub-fragment at every child occurrence of `p`
(occurrences indexed as in `Derivation`). -/
inductive Fragment : V → Type u
  /-- The hole at `R`: an occurrence of `R` left open. -/
  | hole (R : V) : Fragment R
  /-- A production node: `p ∈ out(R)` with a sub-fragment at every child occurrence. -/
  | node {R : V} (p : G.Production R) (children : ∀ S, Fin (G.mult R p S) → Fragment S) :
      Fragment R

/-- A **block set**: a finite set of fragments, each with its root rule. -/
abbrev BlockSet : Type u := Finset (Σ R : V, Fragment G R)

namespace Fragment

variable {G}

/-- The **order** of a fragment: its number of production nodes (holes count `0`). -/
def order : ∀ {R : V}, Fragment G R → ℕ
  | _, .hole _ => 0
  | _, .node _ ch => 1 + ∑ S, ∑ i, (ch S i).order

/-- A hole has order `0`. -/
@[simp]
theorem order_hole (R : V) : (Fragment.hole R : Fragment G R).order = 0 := rfl

/-- A production node has order one plus the orders of its children. -/
@[simp]
theorem order_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → Fragment G S) :
    (Fragment.node p ch).order = 1 + ∑ S, ∑ i, (ch S i).order := rfl

/-- A fragment is a **block** when it has at least two production nodes. -/
def IsBlock {R : V} (β : Fragment G R) : Prop := 2 ≤ β.order

/-- Being a block is decidable (a comparison of natural numbers). -/
instance instDecidableIsBlock {R : V} (β : Fragment G R) : Decidable β.IsBlock :=
  inferInstanceAs (Decidable (2 ≤ β.order))

/-- The **node sum** of a production function `γ` over a fragment: the sum of `γ` over its
production nodes, multiplicity counted (holes contribute `0`). -/
def nodeSum (γ : ∀ R : V, G.Production R → ℝ) : ∀ {R : V}, Fragment G R → ℝ
  | _, .hole _ => 0
  | _, .node p ch => γ _ p + ∑ S, ∑ i, (ch S i).nodeSum γ

/-- A hole has node sum `0`. -/
@[simp]
theorem nodeSum_hole (γ : ∀ R : V, G.Production R → ℝ) (R : V) :
    (Fragment.hole R : Fragment G R).nodeSum γ = 0 := rfl

/-- The node sum at a production node is its charge plus the children's node sums. -/
@[simp]
theorem nodeSum_node (γ : ∀ R : V, G.Production R → ℝ) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → Fragment G S) :
    (Fragment.node p ch).nodeSum γ = γ R p + ∑ S, ∑ i, (ch S i).nodeSum γ := rfl

/-- The **holes of a fragment `β` at the rule `S`, as a type**: at a hole, one element when the
hole's rule is `S` and none otherwise; at a production node, a child occurrence together with a hole
of that child at `S`. -/
def Hole : ∀ {R : V}, Fragment G R → V → Type u
  | _, .hole R, S => {_u : PUnit.{u + 1} // R = S}
  | _, .node p ch, S => Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S

/-- **Plugging derivations into the holes.** Given a derivation at every hole of a fragment `β`, the
derivation that applies `β`'s productions at its nodes and places the given derivations at its
holes. -/
def fill : ∀ {R : V} (β : Fragment G R), (∀ S, β.Hole S → G.Derivation S) →
    G.Derivation R
  | _, .hole R, f => f R ⟨PUnit.unit, rfl⟩
  | _, .node p ch, f => .node p fun T i => (ch T i).fill fun S s => f S ⟨T, i, s⟩

/-- Filling a hole returns the derivation given for it. -/
@[simp]
theorem fill_hole (R : V) (f : ∀ S, (Fragment.hole R : Fragment G R).Hole S → G.Derivation S) :
    (Fragment.hole R : Fragment G R).fill f = f R ⟨PUnit.unit, rfl⟩ := rfl

/-- Filling a production node applies its production and fills every child. -/
@[simp]
theorem fill_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → Fragment G S)
    (f : ∀ S, (Fragment.node p ch).Hole S → G.Derivation S) :
    (Fragment.node p ch).fill f = .node p fun T i => (ch T i).fill fun S s => f S ⟨T, i, s⟩ :=
  rfl

/-- **Plugging fragments into the holes.** Given a fragment at every hole of a fragment `β`, the
fragment that keeps `β`'s production nodes and places the given fragments at its holes. -/
def graft : ∀ {R : V} (β : Fragment G R), (∀ S, β.Hole S → Fragment G S) → Fragment G R
  | _, .hole R, f => f R ⟨PUnit.unit, rfl⟩
  | _, .node p ch, f => .node p fun T i => (ch T i).graft fun S s => f S ⟨T, i, s⟩

/-- Grafting into a hole returns the fragment given for it. -/
@[simp]
theorem graft_hole (R : V) (f : ∀ S, (Fragment.hole R : Fragment G R).Hole S → Fragment G S) :
    (Fragment.hole R : Fragment G R).graft f = f R ⟨PUnit.unit, rfl⟩ := rfl

/-- Grafting into a production node keeps the production and grafts into every child. -/
@[simp]
theorem graft_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → Fragment G S)
    (f : ∀ S, (Fragment.node p ch).Hole S → Fragment G S) :
    (Fragment.node p ch).graft f = .node p fun T i => (ch T i).graft fun S s => f S ⟨T, i, s⟩ :=
  rfl

variable [DecidableEq V]

/-- The **frontier multiplicity** `c_β(S)`: the number of holes of a fragment `β` at the rule `S`.
-/
def frontierMult : ∀ {R : V}, Fragment G R → V → ℕ
  | _, .hole R, S => if R = S then 1 else 0
  | _, .node _ ch, S => ∑ T, ∑ i, (ch T i).frontierMult S

/-- A hole at `R` has one frontier occurrence, at `R`. -/
@[simp]
theorem frontierMult_hole (R S : V) :
    (Fragment.hole R : Fragment G R).frontierMult S = if R = S then 1 else 0 := rfl

/-- The frontier multiplicity of a production node is the sum of its children's. -/
@[simp]
theorem frontierMult_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → Fragment G S)
    (S : V) : (Fragment.node p ch).frontierMult S = ∑ T, ∑ i, (ch T i).frontierMult S := rfl

/-- The holes of a fragment at a rule form a finite type. -/
instance instFintypeHole : ∀ {R : V} (β : Fragment G R) (S : V), Fintype (β.Hole S)
  | _, .hole R, S => inferInstanceAs (Fintype {_u : PUnit.{u + 1} // R = S})
  | _, .node p ch, S =>
      have := fun T i => instFintypeHole (ch T i) S
      inferInstanceAs (Fintype (Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S))

/-- The type of holes has `frontierMult` elements. -/
theorem card_hole : ∀ {R : V} (β : Fragment G R) (S : V),
    Fintype.card (β.Hole S) = β.frontierMult S
  | _, .hole R, S => by
      change Fintype.card {_u : PUnit.{u + 1} // R = S} = if R = S then 1 else 0
      by_cases h : R = S
      · subst h
        rw [if_pos rfl, Fintype.card_eq_one_iff]
        exact ⟨⟨PUnit.unit, rfl⟩, fun _ => Subtype.ext rfl⟩
      · rw [if_neg h, Fintype.card_eq_zero_iff]
        exact ⟨fun x => h x.2⟩
  | _, .node p ch, S => by
      change Fintype.card (Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S) =
        ∑ T, ∑ i, (ch T i).frontierMult S
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun T _ =>
        Fintype.card_sigma.trans (Finset.sum_congr rfl fun i _ => card_hole (ch T i) S)

/-- The **enumeration of the holes** of a fragment `β` at the rule `S` by `Fin (β.frontierMult S)`:
one fixed bijection, chosen once per fragment and rule (noncomputable; no order on the rules is
available to make it canonical). -/
noncomputable def holeEquiv {R : V} (β : Fragment G R) (S : V) :
    β.Hole S ≃ Fin (β.frontierMult S) :=
  Fintype.equivFinOfCardEq (card_hole β S)

/-- **The order of a graft** is the order of the fragment plus the orders of the fragments
grafted at its holes. -/
theorem order_graft :
    ∀ {R : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S),
      (β.graft f).order = β.order + ∑ S, ∑ s : β.Hole S, (f S s).order := by
  intro R β
  induction β with
  | hole R =>
    intro f
    rw [Fragment.graft_hole, Fragment.order_hole, zero_add,
      Finset.sum_eq_single R (fun S _ hS => ?_) (fun h => absurd (Finset.mem_univ R) h)]
    · rw [Fintype.sum_eq_single ⟨PUnit.unit, rfl⟩ fun x hx => absurd (Subtype.ext rfl) hx]
    · have : IsEmpty ((Fragment.hole R : Fragment G R).Hole S) := ⟨fun x => hS x.2.symm⟩
      exact Finset.sum_of_isEmpty _
  | node p ch ih =>
    intro f
    rw [Fragment.graft_node, Fragment.order_node, Fragment.order_node, add_assoc]
    congr 1
    have key : ∀ S, ∑ s : (Fragment.node p ch).Hole S, (f S s).order =
        ∑ T, ∑ i, ∑ s : (ch T i).Hole S, (f S ⟨T, i, s⟩).order := fun S =>
      (Fintype.sum_sigma (fun x : (Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S) =>
        (f S x).order)).trans (Finset.sum_congr rfl fun T _ => Fintype.sum_sigma _)
    calc ∑ T, ∑ i, ((ch T i).graft fun S s => f S ⟨T, i, s⟩).order
        = ∑ T, ∑ i, ((ch T i).order +
            ∑ S, ∑ s : (ch T i).Hole S, (f S ⟨T, i, s⟩).order) :=
          Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun i _ => ih T i _
      _ = ∑ T, ∑ i, (ch T i).order +
            ∑ T, ∑ i, ∑ S, ∑ s : (ch T i).Hole S, (f S ⟨T, i, s⟩).order := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun T _ => Finset.sum_add_distrib
      _ = ∑ T, ∑ i, (ch T i).order + ∑ S, ∑ s : (Fragment.node p ch).Hole S,
            (f S s).order := by
          congr 1
          simp_rw [key]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ => Finset.sum_comm

/-- **The frontier of a graft**: its multiplicity at each rule is the sum of the frontier
multiplicities of the fragments grafted at the holes. -/
theorem frontierMult_graft :
    ∀ {R : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S) (U : V),
      (β.graft f).frontierMult U = ∑ S, ∑ s : β.Hole S, (f S s).frontierMult U := by
  intro R β
  induction β with
  | hole R =>
    intro f U
    rw [Fragment.graft_hole,
      Finset.sum_eq_single R (fun S _ hS => ?_) (fun h => absurd (Finset.mem_univ R) h)]
    · rw [Fintype.sum_eq_single ⟨PUnit.unit, rfl⟩ fun x hx => absurd (Subtype.ext rfl) hx]
    · have : IsEmpty ((Fragment.hole R : Fragment G R).Hole S) := ⟨fun x => hS x.2.symm⟩
      exact Finset.sum_of_isEmpty _
  | node p ch ih =>
    intro f U
    rw [Fragment.graft_node, Fragment.frontierMult_node]
    have key : ∀ S, ∑ s : (Fragment.node p ch).Hole S, (f S s).frontierMult U =
        ∑ T, ∑ i, ∑ s : (ch T i).Hole S, (f S ⟨T, i, s⟩).frontierMult U := fun S =>
      (Fintype.sum_sigma (fun x : (Σ T, Σ i : Fin (G.mult _ p T), (ch T i).Hole S) =>
        (f S x).frontierMult U)).trans (Finset.sum_congr rfl fun T _ => Fintype.sum_sigma _)
    calc ∑ T, ∑ i, ((ch T i).graft fun S s => f S ⟨T, i, s⟩).frontierMult U
        = ∑ T, ∑ i, ∑ S, ∑ s : (ch T i).Hole S, (f S ⟨T, i, s⟩).frontierMult U :=
          Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun i _ => ih T i _ U
      _ = ∑ S, ∑ s : (Fragment.node p ch).Hole S, (f S s).frontierMult U := by
          simp_rw [key]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ => Finset.sum_comm

omit [DecidableEq V]

/-- A fragment **matches** a derivation at its root: every production node of the fragment
carries the production the derivation applies at the same position (holes match
anything). -/
inductive Matches : ∀ {R : V}, Fragment G R → G.Derivation R → Prop
  /-- A hole matches every derivation. -/
  | hole {R : V} (τ : G.Derivation R) : Matches (.hole R) τ
  /-- A production node matches a node applying the same production whose children are
  matched by the fragment's children. -/
  | node {R : V} (p : G.Production R) {ch : ∀ S, Fin (G.mult R p S) → Fragment G S}
      {ch' : ∀ S, Fin (G.mult R p S) → G.Derivation S}
      (h : ∀ S i, Matches (ch S i) (ch' S i)) : Matches (.node p ch) (.node p ch')

/-- A fragment **occurs in** a derivation when it matches the sub-derivation at some node
(the root included). -/
inductive OccursIn {R : V} (β : Fragment G R) : ∀ {S : V}, G.Derivation S → Prop
  /-- The fragment matches the derivation at its root. -/
  | here {τ : G.Derivation R} (h : β.Matches τ) : OccursIn β τ
  /-- The fragment occurs in the sub-derivation at some child occurrence. -/
  | child {S : V} (p : G.Production S) (ch : ∀ T, Fin (G.mult S p T) → G.Derivation T) (T : V)
      (i : Fin (G.mult S p T)) (h : OccursIn β (ch T i)) : OccursIn β (.node p ch)

/-- **A graft matches a fill** when every grafted fragment matches the derivation filled at the
same hole. -/
theorem matches_graft_fill :
    ∀ {R : V} (β : Fragment G R) (f : ∀ S, β.Hole S → Fragment G S)
      (g : ∀ S, β.Hole S → G.Derivation S),
      (∀ S s, (f S s).Matches (g S s)) → (β.graft f).Matches (β.fill g) := by
  intro R β
  induction β with
  | hole R => exact fun f g h => h R ⟨PUnit.unit, rfl⟩
  | node p ch ih =>
    exact fun f g h => Matches.node p fun T i =>
      ih T i _ _ fun S s => h S ⟨T, i, s⟩

/-- **A fragment occurring in a filled derivation**: a fragment occurring in the derivation placed
at some hole of a fragment `β` occurs in the fill of `β`. -/
theorem occursIn_fill {Q : V} (α : Fragment G Q) :
    ∀ {R : V} (β : Fragment G R) (g : ∀ S, β.Hole S → G.Derivation S) (S : V)
      (s : β.Hole S), α.OccursIn (g S s) → α.OccursIn (β.fill g) := by
  intro R β
  induction β with
  | hole R =>
    intro g S s h
    obtain ⟨u, rfl⟩ := s
    exact h
  | node p ch ih =>
    intro g S s h
    obtain ⟨T, i, s⟩ := s
    exact OccursIn.child p _ T i (ih T i _ S s h)

/-- `β` is a **block of** the derivation `τ`: a block that occurs in `τ`. -/
def IsBlockOf {R S : V} (β : Fragment G R) (τ : G.Derivation S) : Prop :=
  β.IsBlock ∧ β.OccursIn τ

end Fragment

variable {G}

/-- The node sum of a nonnegative production function is nonnegative. -/
theorem nodeSum_nonneg {γ : ∀ R : V, G.Production R → ℝ} (hγ : ∀ (R : V) (p : G.Production R), 0 ≤ γ
    R p) :
    ∀ {R : V} (β : Fragment G R), 0 ≤ β.nodeSum γ := by
  intro R β
  induction β with
  | hole T => simp
  | node p ch ih =>
    rw [Fragment.nodeSum_node]
    exact add_nonneg (hγ _ p)
      (Finset.sum_nonneg fun T _ => Finset.sum_nonneg fun i _ => ih T i)

/-! ### Derivations: size and accumulated charge -/

/-- The **accumulated charge** of a derivation under a production function `γ`: the sum of `γ` over
its production nodes, multiplicity counted. -/
def derivCharge (γ : ∀ R : V, G.Production R → ℝ) : ∀ {R : V}, G.Derivation R → ℝ
  | _, .node p ch => γ _ p + ∑ S, ∑ i, derivCharge γ (ch S i)

/-- A node accumulates its production's charge and its children's accumulated charges. -/
@[simp]
theorem derivCharge_node (γ : ∀ R : V, G.Production R → ℝ) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    derivCharge γ (.node p ch) = γ R p + ∑ S, ∑ i, derivCharge γ (ch S i) := rfl

/-! ### Block sets and budgets -/

variable (G)

/-- The **blocks of a block set `ℬ` rooted at the rule `R`** (the set `ℬ_R`): the fragments `β` with
`⟨R, β⟩ ∈ ℬ` that are blocks. Members of `ℬ` of order below two are dropped (junk tolerance). -/
noncomputable def blocksAt (ℬ : BlockSet G) (R : V) : Finset (Fragment G R) :=
  (ℬ.preimage (Sigma.mk R) sigma_mk_injective.injOn).filter Fragment.IsBlock

/-- Membership in `blocksAt`: a member of the block set at that root, of order at least
two. -/
@[simp]
theorem mem_blocksAt {ℬ : BlockSet G} {R : V} {β : Fragment G R} :
    β ∈ blocksAt G ℬ R ↔ (⟨R, β⟩ : Σ R : V, Fragment G R) ∈ ℬ ∧ β.IsBlock := by
  simp [blocksAt]

/-- A block set **respects the budget** `L` when every rule is the root of at most `L` of
its blocks. -/
def RespectsBudget (ℬ : BlockSet G) (L : ℕ) : Prop := ∀ R : V, (blocksAt G ℬ R).card ≤ L

/-- `ℬ` is a **set of blocks of** the derivations `D` (from a common start rule `s`): every
member is a block occurring in some derivation of `D`. -/
def IsBlocksOf {s : V} (ℬ : BlockSet G) (D : Set (G.Derivation s)) : Prop :=
  ∀ β ∈ ℬ, β.2.IsBlock ∧ ∃ τ ∈ D, β.2.OccursIn τ

end Fragments

/-! ### The lifted skeleton and its charge -/

section Lift

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (ℬ : BlockSet G)

/-- The **lifted skeleton** `G[ℬ]`: the rules of `G`; at `R`, the productions of `G` and one
new production for every block of `ℬ` rooted at `R` (distinct blocks give distinct
productions). A base production keeps its multiplicities and its surcharge; the production of
a block `β` references every rule `S` `β.frontierMult S` times and carries the block's
surcharge, the base `cost` summed over the block's production nodes. -/
noncomputable def liftGraph : Skeleton V where
  Production R := G.Production R ⊕ blocksAt G ℬ R
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R e S := match e with
    | .inl p => G.mult R p S
    | .inr β => β.1.frontierMult S
  cost R e := match e with
    | .inl p => G.cost R p
    | .inr β => β.1.nodeSum G.cost
  cost_nonneg R e := by
    cases e with
    | inl p => exact G.cost_nonneg R p
    | inr β => exact nodeSum_nonneg G.cost_nonneg β.1

/-- The productions of the lifted skeleton at `R`: base productions and blocks rooted at
`R`. -/
@[simp]
theorem liftGraph_production (R : V) : (liftGraph G ℬ).Production R = (G.Production R ⊕ blocksAt G ℬ
    R) := rfl

/-- A base production keeps its multiplicities in the lifted skeleton. -/
@[simp]
theorem liftGraph_mult_inl {R : V} (p : G.Production R) (S : V) :
    (liftGraph G ℬ).mult R (.inl p) S = G.mult R p S := rfl

/-- The production of a block references the block's frontier. -/
@[simp]
theorem liftGraph_mult_inr {R : V} (β : blocksAt G ℬ R) (S : V) :
    (liftGraph G ℬ).mult R (.inr β) S = β.1.frontierMult S := rfl

/-- A base production keeps its surcharge in the lifted skeleton. -/
@[simp]
theorem liftGraph_cost_inl {R : V} (p : G.Production R) :
    (liftGraph G ℬ).cost R (.inl p) = G.cost R p := rfl

/-- The production of a block carries the block's surcharge: the base surcharge summed over
the block's production nodes. -/
@[simp]
theorem liftGraph_cost_inr {R : V} (β : blocksAt G ℬ R) :
    (liftGraph G ℬ).cost R (.inr β) = β.1.nodeSum G.cost := rfl

/-- **Per-rule count**: at every rule `R` the lifted skeleton has `n'_R = n_R + |ℬ_R|` productions,
the `n_R` of `G` and one for every block of the block set `ℬ` rooted at `R`. -/
theorem liftGraph_n (R : V) : (liftGraph G ℬ).n R = G.n R + (blocksAt G ℬ R).card := by
  simp only [Skeleton.n]
  rw [← Fintype.card_coe (blocksAt G ℬ R), ← Fintype.card_sum]
  rfl

/-- The **lifted production** of a block `β` of the block set `ℬ` rooted at the rule `R`. -/
def blockProduction {R : V} (β : Fragment G R) (hβ : β ∈ blocksAt G ℬ R) : (liftGraph G
    ℬ).Production R :=
  .inr ⟨β, hβ⟩

/-- The **lifted-block charge** of a production function `γ` on the lifted skeleton `G[ℬ]`: `γ` on
base productions and, on the production of a block `β`, the node sum `Σ_{u ∈ β} γ(p_u)`
(multiplicity counted). -/
noncomputable def liftCharge (γ : ∀ R : V, G.Production R → ℝ) :
    ∀ R : V, (liftGraph G ℬ).Production R → ℝ
  | R, .inl p => γ R p
  | _, .inr β => β.1.nodeSum γ

/-- The lifted-block charge of a base production is its base charge. -/
@[simp]
theorem liftCharge_inl (γ : ∀ R : V, G.Production R → ℝ) {R : V} (p : G.Production R) :
    liftCharge G ℬ γ R (.inl p) = γ R p := rfl

/-- The lifted-block charge of a block's production is the block's node sum. -/
@[simp]
theorem liftCharge_inr (γ : ∀ R : V, G.Production R → ℝ) {R : V} (β : blocksAt G ℬ R) :
    liftCharge G ℬ γ R (.inr β) = β.1.nodeSum γ := rfl


/-! ### Unfold, embedding, fibres -/

/-- The **unfold** `U`: a derivation of the lifted skeleton `G[ℬ]` read as a derivation of `G`,
copying every base node and replacing every node of a block's production by the block, with the
unfolds of the node's children placed at the block's holes (through `holeEquiv`). -/
noncomputable def unfold : ∀ {R : V}, (liftGraph G ℬ).Derivation R → G.Derivation R
  | _, .node (.inl p) ch => .node p fun S i => unfold (ch S i)
  | _, .node (.inr β) ch => β.1.fill fun S s => unfold (ch S (β.1.holeEquiv S s))

/-- The unfold copies a base node and unfolds its children. -/
@[simp]
theorem unfold_inl {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → (liftGraph G ℬ).Derivation S) :
    unfold G ℬ (.node (.inl p) ch) = .node p fun S i => unfold G ℬ (ch S i) := rfl

/-- The unfold replaces a node of a block's production by the block, filled with the
unfolds of the node's children. -/
@[simp]
theorem unfold_inr {R : V} (β : blocksAt G ℬ R)
    (ch : ∀ S, Fin (β.1.frontierMult S) → (liftGraph G ℬ).Derivation S) :
    unfold G ℬ (.node (.inr β) ch) =
      β.1.fill fun S s => unfold G ℬ (ch S (β.1.holeEquiv S s)) := rfl

/-- The **block-free embedding** `ι`: a derivation of `G` read verbatim as a derivation of the
lifted skeleton `G[ℬ]` using base productions only. -/
noncomputable def embed : ∀ {R : V}, G.Derivation R → (liftGraph G ℬ).Derivation R
  | _, .node p ch => .node (.inl p) fun S i => embed (ch S i)

/-- The embedding tags every node with its base production. -/
@[simp]
theorem embed_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    embed G ℬ (.node p ch) = .node (.inl p) fun S i => embed G ℬ (ch S i) := rfl

/-- **The embedding is a section of the unfold**: unfolding the block-free reading of a derivation
of `G` gives the derivation back. -/
theorem unfold_embed : ∀ {R : V} (τ : G.Derivation R), unfold G ℬ (embed G ℬ τ) = τ := by
  intro R τ
  induction τ with
  | node p ch ih =>
    exact congrArg (Derivation.node p) (funext fun S => funext fun i => ih S i)

/-- A derivation of the lifted skeleton `G[ℬ]` is **block-free** when no node applies a block's
production. -/
def IsBlockFree : ∀ {R : V}, (liftGraph G ℬ).Derivation R → Prop
  | _, .node (.inl _) ch => ∀ S i, IsBlockFree (ch S i)
  | _, .node (.inr _) _ => False

/-- A base node is block-free iff all its children are. -/
@[simp]
theorem isBlockFree_inl {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → (liftGraph G ℬ).Derivation S) :
    IsBlockFree G ℬ (.node (.inl p) ch) ↔ ∀ S i, IsBlockFree G ℬ (ch S i) := Iff.rfl

/-- A node of a block's production is not block-free. -/
@[simp]
theorem not_isBlockFree_inr {R : V} (β : blocksAt G ℬ R)
    (ch : ∀ S, Fin (β.1.frontierMult S) → (liftGraph G ℬ).Derivation S) :
    ¬ IsBlockFree G ℬ (.node (.inr β) ch) := id

/-- The **fiber** of the unfold over a derivation `τ` of `G`: the derivations of the lifted skeleton
`G[ℬ]` unfolding to `τ`. -/
def fiber {R : V} (τ : G.Derivation R) : Set ((liftGraph G ℬ).Derivation R) :=
  {τ' | unfold G ℬ τ' = τ}

/-- Membership in a fiber is unfolding to its base derivation. -/
@[simp]
theorem mem_fiber {R : V} {τ : G.Derivation R} {τ' : (liftGraph G ℬ).Derivation R} :
    τ' ∈ fiber G ℬ τ ↔ unfold G ℬ τ' = τ := Iff.rfl

/-! ### Lifts of lifts: base fragments -/

/-- The **base fragment** `U(β')` of a fragment `β'` of the lifted skeleton `G[ℬ]`: holes and base
nodes are kept, and every node of a block's production is replaced by the block, with the base
fragments of the node's children grafted at the block's holes (through `holeEquiv`). -/
noncomputable def baseFragment : ∀ {R : V}, Fragment (liftGraph G ℬ) R → Fragment G R
  | _, .hole R => .hole R
  | _, .node (.inl p) ch => .node p fun S i => baseFragment (ch S i)
  | _, .node (.inr β) ch => β.1.graft fun S s => baseFragment (ch S (β.1.holeEquiv S s))

/-- The base fragment of a hole is the hole. -/
@[simp]
theorem baseFragment_hole (R : V) :
    baseFragment G ℬ (.hole R : Fragment (liftGraph G ℬ) R) = .hole R := rfl

/-- The base fragment copies a base node and takes base fragments of its children. -/
@[simp]
theorem baseFragment_inl {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → Fragment (liftGraph G ℬ) S) :
    baseFragment G ℬ (.node (.inl p) ch) = .node p fun S i => baseFragment G ℬ (ch S i) := rfl

/-- The base fragment replaces a node of a block's production by the block, grafted with the
base fragments of the node's children. -/
@[simp]
theorem baseFragment_inr {R : V} (β : blocksAt G ℬ R)
    (ch : ∀ S, Fin (β.1.frontierMult S) → Fragment (liftGraph G ℬ) S) :
    baseFragment G ℬ (.node (.inr β) ch) =
      β.1.graft fun S s => baseFragment G ℬ (ch S (β.1.holeEquiv S s)) := rfl

open Classical in
/-- The **base block set of a lift of a lift**: the block set `ℬ` of `G` together with the base
fragments of the blocks of `ℬ'` (a block set of the lifted skeleton `G[ℬ]`); members of `ℬ'` of
order below two are dropped, as in `blocksAt`. Formed with classical decidability. -/
noncomputable def chainBase (ℬ' : BlockSet (liftGraph G ℬ)) : BlockSet G :=
  ℬ ∪ (ℬ'.filter fun β => β.2.IsBlock).image fun β => ⟨β.1, baseFragment G ℬ β.2⟩

/-- A block of the block set `ℬ` of the first lift is a block of the base block set of a lift of a
lift. -/
theorem mem_blocksAt_chainBase_of_mem {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V)
    (ℬ : PricedGrammars.BlockLift.BlockSet G)
    (ℬ' : PricedGrammars.BlockLift.BlockSet
      (PricedGrammars.BlockLift.liftGraph G ℬ))
    {R : V} {β : PricedGrammars.BlockLift.Fragment G R}
    (h : β ∈ PricedGrammars.BlockLift.blocksAt G ℬ R) : β ∈
    PricedGrammars.BlockLift.blocksAt G (PricedGrammars.BlockLift.chainBase G ℬ
    ℬ') R := by
  classical
  rw [mem_blocksAt] at h ⊢
  exact ⟨Finset.mem_union_left _ h.1, h.2⟩

/-- A block set roots at most as many blocks at a rule as it has members. -/
theorem card_blocksAt_le {V : Type} [Fintype V] (G : PricedGrammars.Skeleton V)
    (ℬ : PricedGrammars.BlockLift.BlockSet G) (R : V) :
    (PricedGrammars.BlockLift.blocksAt G ℬ R).card ≤ Finset.card ℬ := by
  unfold blocksAt
  refine (Finset.card_filter_le _ _).trans ?_
  exact Finset.card_le_card_of_injOn (Sigma.mk R) (fun β hβ => Finset.mem_preimage.1 hβ)
    sigma_mk_injective.injOn

section

open PricedGrammars.BlockLift.Fragment
variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Finitely many fragments have at most `B` production nodes**, at every root rule. -/
theorem Fragment.finite_setOf_order_le (B : ℕ) :
    ∀ X : V, {β : Fragment G X | β.order ≤ B}.Finite := by
  induction B with
  | zero =>
      intro X
      refine (Set.finite_singleton (Fragment.hole X)).subset ?_
      intro β hβ
      cases β with
      | hole _ => rfl
      | node p ch => exact absurd hβ (by simp [order_node])
  | succ B ih =>
      intro X
      have hch : ∀ p : G.Production X,
          {ch : ∀ S, Fin (G.mult X p S) → Fragment G S | ∀ S i, ch S i ∈
            {β : Fragment G S | β.order ≤ B}}.Finite := fun p =>
        Set.Finite.pi' fun S => Set.Finite.pi' fun _ => ih S
      refine ((Set.finite_singleton (Fragment.hole X)).union
        (Set.finite_iUnion fun p => (hch p).image (Fragment.node p))).subset ?_
      intro β hβ
      cases β with
      | hole _ => exact Or.inl rfl
      | node p ch =>
          refine Or.inr (Set.mem_iUnion.2 ⟨p, ch, fun S i => ?_, rfl⟩)
          have h : (Fragment.node p ch).order ≤ B + 1 := hβ
          rw [order_node] at h
          have h1 : (ch S i).order ≤ ∑ j, (ch S j).order :=
            Finset.single_le_sum (f := fun j => (ch S j).order) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i)
          have h2 : ∑ j, (ch S j).order ≤ ∑ S', ∑ j, (ch S' j).order :=
            Finset.single_le_sum (f := fun S' => ∑ j, (ch S' j).order) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ S)
          change (ch S i).order ≤ B
          omega

end

end Lift

end BlockLift

namespace BlockLift

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

end BlockLift

end PricedGrammars
