/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.Skeleton.DerivationNodes

/-!
# The sub-derivation at a node

`DerivationNodes.Node t` names the nodes of a derivation `t`, with the rule `Node.rule`, the
depth `Node.depth` and the production `Node.prod` each node carries. This file adds the
sub-derivation hanging from a node, the operations that move between a derivation and the
sub-derivation at one of its nodes, and families on the nodes of a leaf or a branching node.

## Main definitions

* `Node.subtree` — the sub-derivation rooted at a node, a derivation from its rule.
* `Node.graft` — a node of the sub-derivation at `n`, read as a node of the whole derivation.
* `Node.restrict` — a family indexed by the nodes of a derivation, restricted to the nodes of
  the sub-derivation at `n`.
* `Node.nodeFamily` — a family on the nodes of a branching derivation, from its value at the
  root and on the children.
* `Skeleton.Derivation.subAt` — the sub-derivation at an address (a list of steps
  `(S, k)`: go to the `k`-th child of rule `S`), if the address is in the derivation.
* `Skeleton.Derivation.replaceAt` — the derivation with the sub-derivation at an address
  replaced by another derivation from the same rule.

## Main results

Structural equations and two bounds on node counts:

* `Node.subtree_root`, `Node.subtree_child` — the sub-derivation at the root is the derivation,
  and at a child node it is the sub-derivation at the node inside the child.
* `Node.graft_root` — grafting at the root does nothing.
* `Skeleton.Derivation.subAt_nil`, `Skeleton.Derivation.subAt_cons_node`,
  `Skeleton.Derivation.subAt_append` — the empty address is the root, a step from a node
  goes to a child, and an address followed by another is read in two steps.
* `Skeleton.Derivation.replaceAt_nil_self`,
  `Skeleton.Derivation.replaceAt_cons_node`,
  `Skeleton.Derivation.subAt_replaceAt` — replacement at the root, below a node, and reading
  at the address just replaced returns the replacement.
* `Node.prod_eq_prod_root_subtree` — the production a node applies is the production at the root of
  its sub-derivation.
* `Node.nodeCount_subtree_le`, `Node.nodeCount_subtree_lt` — the sub-derivation at a node has at
  most as many nodes as the derivation, and strictly fewer at a node other than the root.

## Modeling decisions

* **Structural recursion on the node.** Every operation recurses on the node, so each has
  definitional equations at `Node.root` and `Node.child`.
* **No finiteness instance.** `Node.finite` already gives `Finite (Node t)`.
* **Addresses.** Besides the nodes of one fixed derivation, a node is addressed by the list of
  steps from the root, each step `(S, k)` naming the reference `(S, k)` of the production at the
  current node; `subAt` returns `none` at an address that leaves the derivation, and addresses
  compare nodes of two different derivations.

## Scope

This file is vocabulary on top of `DerivationNodes`: sub-derivations, grafting, restriction,
families on nodes and addresses, with their structural equations. It proves nothing about the rule
carried by a grafted node or about coarsenings, and of counts only the two node-count bounds above;
the node correspondence along a coarsening is `NodeTransport.nodeDownEquiv`.

## Tags

derivation, node, sub-derivation, subtree, graft, child node
-/

@[expose] public section

namespace PricedGrammars

namespace DerivationNodes

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The sub-derivation at a node**: the derivation rooted at that node, a derivation from the
rule it carries. -/
def Node.subtree : ∀ {R : V} {t : G.Derivation R} (n : Node t), G.Derivation n.rule
  | _, t, .root _ => t
  | _, _, .child _ _ n => n.subtree

/-- The sub-derivation at the root is the derivation. -/
@[simp] theorem Node.subtree_root {R : V} (t : G.Derivation R) : (Node.root t).subtree = t :=
  rfl

/-- The sub-derivation at a child node is the sub-derivation at the node inside the child. -/
@[simp] theorem Node.subtree_child {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} (S : V) (i : Fin (G.mult R p S))
    (n : Node (ch S i)) : (Node.child (ch := ch) S i n).subtree = n.subtree := rfl

/-- A node of the sub-derivation at `n`, read as a node of the whole derivation. -/
def Node.graft : ∀ {R : V} {t : G.Derivation R} (n : Node t), Node n.subtree → Node t
  | _, _, .root _, m => m
  | _, _, .child S i n, m => .child S i (n.graft m)

/-- A family indexed by the nodes of a derivation, restricted to the nodes of the sub-derivation
at `n`. -/
def Node.restrict {F : V → Sort*} :
    ∀ {R : V} {t : G.Derivation R} (n : Node t), (∀ m : Node t, F m.rule) →
      ∀ k : Node n.subtree, F k.rule
  | _, _, .root _, ψ => ψ
  | _, _, .child S i n, ψ => n.restrict fun m => ψ (.child S i m)

/-- Grafting at the root does nothing. -/
@[simp] theorem Node.graft_root {R : V} (t : G.Derivation R) (m : Node t) :
    (Node.root t).graft m = m := rfl

/-- A family on the nodes of a branching derivation, given by its value at the root and a family
on the nodes of every child. -/
def Node.nodeFamily {F : V → Sort*} {R : V} {p : G.Production R}
    {ch : ∀ S, Fin (G.mult R p S) → G.Derivation S} (a : F R)
    (f : ∀ (S : V) (i : Fin (G.mult R p S)) (n : Node (ch S i)), F n.rule) :
    ∀ n : Node (Derivation.node p ch), F n.rule
  | .root _ => a
  | .child S i n => f S i n

/-- The subtree at a node is no larger than the derivation. -/
theorem Node.nodeCount_subtree_le {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V} {t : G.Derivation R}
    (n : PricedGrammars.DerivationNodes.Node t) :
    PricedGrammars.DerivationLaw.nodeCount n.subtree ≤
    PricedGrammars.DerivationLaw.nodeCount t := by
  induction n with
  | root _ => exact le_rfl
  | @child A p ch S i n ih =>
      rw [subtree_child, DerivationLaw.nodeCount_node]
      refine ih.trans ?_
      have hS : DerivationLaw.nodeCount (ch S i) ≤ ∑ c : Σ U : V, Fin (G.mult _ p U),
          DerivationLaw.nodeCount (ch c.1 c.2) :=
        Finset.single_le_sum (f := fun c : Σ U : V, Fin (G.mult _ p U) =>
          DerivationLaw.nodeCount (ch c.1 c.2)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨S, i⟩ : Σ U : V, Fin (G.mult _ p U)))
      omega

/-- **The subtree at a node other than the root is strictly smaller than the derivation.** -/
theorem Node.nodeCount_subtree_lt {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V} {t : G.Derivation R}
    (n : PricedGrammars.DerivationNodes.Node t)
    (hn : n ≠ PricedGrammars.DerivationNodes.Node.root t) :
    PricedGrammars.DerivationLaw.nodeCount n.subtree <
    PricedGrammars.DerivationLaw.nodeCount t := by
  cases n with
  | root _ => exact absurd rfl hn
  | @child A p ch S i n =>
      rw [subtree_child, DerivationLaw.nodeCount_node]
      refine Nat.lt_of_le_of_lt (nodeCount_subtree_le n) ?_
      have hS : DerivationLaw.nodeCount (ch S i) ≤ ∑ c : Σ U : V, Fin (G.mult _ p U),
          DerivationLaw.nodeCount (ch c.1 c.2) :=
        Finset.single_le_sum (f := fun c : Σ U : V, Fin (G.mult _ p U) =>
          DerivationLaw.nodeCount (ch c.1 c.2)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨S, i⟩ : Σ U : V, Fin (G.mult _ p U)))
      omega

/-- **The production a node applies is the production at the root of its sub-derivation.** -/
theorem Node.prod_eq_prod_root_subtree : ∀ {R : V} {t : G.Derivation R} (u : Node t),
    u.prod = (Node.root u.subtree).prod
  | _, _, .root _ => rfl
  | _, _, .child _ _ n => Node.prod_eq_prod_root_subtree n

end DerivationNodes

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### Addresses in a derivation -/

namespace Derivation

variable {G : Skeleton V}

/-- **The sub-derivation at an address**: follow the steps `(S, k)` from the root, each going to
the `k`-th child of rule `S` of the current node; `none` when a step leaves the derivation (a leaf,
or `k ≥ c_p(S)`). -/
def subAt : List (V × ℕ) → ∀ {R : V}, G.Derivation R → Option (Σ T : V, G.Derivation T)
  | [], R, τ => some ⟨R, τ⟩
  | (S, k) :: a, R, .node p ch => if h : k < G.mult R p S then subAt a (ch S ⟨k, h⟩) else none

/-- The empty address is the root. -/
@[simp]
lemma subAt_nil {R : V} (τ : G.Derivation R) : τ.subAt [] = some ⟨R, τ⟩ := by
  cases τ
  rfl

/-- A step from a node. -/
lemma subAt_cons_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    (S : V) (k : ℕ) (a : List (V × ℕ)) :
    (Derivation.node p ch).subAt ((S, k) :: a)
      = if h : k < G.mult R p S then (ch S ⟨k, h⟩).subAt a else none := rfl

/-- **An address followed by another is read in two steps.** -/
theorem subAt_append (a b : List (V × ℕ)) :
    ∀ {R : V} (τ : G.Derivation R), τ.subAt (a ++ b) = (τ.subAt a).bind fun x => x.2.subAt b := by
  induction a with
  | nil => intro R τ; simp
  | cons st a ih =>
    intro R τ
    obtain ⟨S, k⟩ := st
    cases τ with
    | node p ch =>
      rw [List.cons_append, subAt_cons_node, subAt_cons_node]
      split_ifs with hk
      · exact ih _
      · rfl

variable [DecidableEq V]

/-- **The derivation with the sub-derivation at an address replaced** by `σ`, a derivation together
with its rule. Nothing changes when the address leaves the derivation or when the rule of `σ` is not
the rule at the address. -/
def replaceAt : List (V × ℕ) → ∀ {R : V}, G.Derivation R → (Σ T : V, G.Derivation T) →
    G.Derivation R
  | [], R, τ, σ => if h : σ.1 = R then h ▸ σ.2 else τ
  | (S, k) :: a, _, .node p ch, σ =>
      .node p fun S' i => if S' = S ∧ i.val = k then replaceAt a (ch S' i) σ else ch S' i

/-- Replacing at the root by a derivation from the same rule. -/
@[simp]
lemma replaceAt_nil_self {R : V} (τ σ : G.Derivation R) : τ.replaceAt [] ⟨R, σ⟩ = σ := by
  cases τ
  simp [replaceAt]

/-- Replacing below a node. -/
lemma replaceAt_cons_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation
    S)
    (S : V) (k : ℕ) (a : List (V × ℕ)) (σ : Σ T : V, G.Derivation T) :
    (Derivation.node p ch).replaceAt ((S, k) :: a) σ
      = .node p fun S' i => if S' = S ∧ i.val = k then (ch S' i).replaceAt a σ else ch S' i :=
  rfl

end Derivation

end Skeleton

section

open PricedGrammars.Skeleton MeasureTheory
    PricedGrammars.Skeleton.Derivation
open scoped BigOperators ENNReal
variable {V : Type*} [Fintype V]
variable [DecidableEq V]
variable (G : Skeleton V) {s : V}
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {s : V}
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {s : V}

/-- **Reading at the address just replaced returns the replacement.** -/
theorem Skeleton.Derivation.subAt_replaceAt (a : List (V × ℕ)) :
    ∀ {T : V} (τ : G.Derivation T) {U : V} {σ : G.Derivation U}, τ.subAt a = some ⟨U, σ⟩ →
      ∀ σ' : G.Derivation U, (τ.replaceAt a ⟨U, σ'⟩).subAt a = some ⟨U, σ'⟩ := by
  induction a with
  | nil =>
    intro T τ U σ h σ'
    rw [subAt_nil, Option.some.injEq] at h
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp h
    rw [replaceAt_nil_self, subAt_nil]
  | cons st a ih =>
    intro T τ U σ h σ'
    obtain ⟨S, k⟩ := st
    cases τ with
    | node q ch =>
      rw [subAt_cons_node] at h
      split_ifs at h with hk
      rw [replaceAt_cons_node, subAt_cons_node, dif_pos hk, if_pos ⟨rfl, rfl⟩]
      exact ih _ h σ'

end

end PricedGrammars
