/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.DerivationNodes

/-!
# The nodes of an image derivation are the nodes of the derivation

An arrow relabels a derivation node by node: `Coarsening.forget` rewrites every rule and
production and reshuffles the references, but it neither creates nor destroys a
node. This module makes that a bijection, for every arrow `c : Coarsening G' G` and every
fine derivation, and records what the bijection does to two pieces of data a node
carries — its rule and its depth.

## Main definitions

* `nodeEquivOption` — the nodes of a branching derivation: its root, or a reference
  together with a node there.
* `nodeRelabelEquiv`, `nodeCongr` — transporting the node type.
* `nodeDownEquiv`, `forgetNodeEquiv` — the node correspondence, both directions.

## Main results

* `nodeDownEquiv` — **the node correspondence**: the nodes of `Coarsening.forget c R' t'`
  are the nodes of `t'`; `forgetNodeEquiv` is the same bijection written in the
  other direction.
* `nodeDownEquiv_root`, `nodeDownEquiv_child` — its two computation rules, both
  definitional.
* `depth_nodeDownEquiv` — **depth is preserved**; `vmap_rule_nodeDownEquiv` —
  **the rule of an image node is the image of the corresponding rule**.
* `DerivationNodes.Node.tsum_node` — a sum over the nodes of a branching derivation is the
  root's term plus, reference by reference, the sum over the nodes of the derivation there (read
  off `nodeEquivOption`).

## Modeling decisions

* Derivations are the finite trees `G.Derivation R`; nodes are `DerivationNodes.Node`, carrying a
  rule, a depth and a path of `Stepdata` (production plus reference).
* The equivalence is built downward — from a node of the image to a node of the
  derivation — because that direction needs no transport: a reference of the image
  is carried to a reference of the original by the arrow's own reference bijection `c.ref`,
  applied forward. The upward direction is the inverse, and the results are stated for the
  downward map.

## Scope

* The results are combinatorial facts about one arrow; composition along several arrows is not
  treated here.
* Only the rule and the depth are transported; nothing is stated about the path of an image
  node, and no law, charge or count over nodes is stated here.

## Tags

derivation node, node correspondence, coarsening, transport
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace NodeTransport

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.GrammarCoarsening PricedGrammars.DerivationNodes

variable {V V' V'' : Type*} [Fintype V] [Fintype V'] [Fintype V'']
variable {G : Skeleton V} {G' : Skeleton V'} {G'' : Skeleton V''}

/-! ### The two shapes of a node -/

/-- **The nodes of a branching derivation**: its root, or a reference together
with a node of the derivation sitting there. -/
def nodeEquivOption {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} :
    Node (Derivation.node p ch)
      ≃ Option (Σ x : (Σ S : V, Fin (G.mult R p S)), Node (ch x.1 x.2)) where
  toFun := nodeEncode
  invFun := nodeDecode
  left_inv := nodeDecode_encode
  right_inv := by rintro (_ | ⟨⟨S, i⟩, n⟩) <;> rfl

section ChildEquations

variable {R : V} {p : G.Production R} {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S}

/-- The rule of a root node. -/
@[simp] theorem rule_root {R : V} (t : G.Derivation R) :
    (Node.root t).rule = R := rfl

/-- The path to a root node. -/
@[simp] theorem path_root {R : V} (t : G.Derivation R) :
    (Node.root t).path = ([] : List (Stepdata G)) := rfl

/-- The depth of a child node. -/
@[simp] theorem depth_child (S : V) (i : Fin (G.mult R p S)) (n : Node (ch S i)) :
    (Node.child (ch := ch) S i n).depth = n.depth + 1 := rfl

/-- The rule of a child node. -/
@[simp] theorem rule_child (S : V) (i : Fin (G.mult R p S)) (n : Node (ch S i)) :
    (Node.child (ch := ch) S i n).rule = n.rule := rfl

/-- The path to a child node. -/
@[simp] theorem path_child (S : V) (i : Fin (G.mult R p S)) (n : Node (ch S i)) :
    (Node.child (ch := ch) S i n).path
      = (⟨⟨R, p⟩, ⟨S, i⟩⟩ : Stepdata G) :: n.path := rfl

end ChildEquations

/-! ### Transporting the node type -/

/-- Transporting a derivation along an equality of its root rule relabels its
nodes. -/
def nodeRelabelEquiv : ∀ {U S : V} (h : U = S) (t : G.Derivation U),
    Node (relabel h t) ≃ Node t
  | _, _, rfl, _ => Equiv.refl _

/-- Relabelling along `rfl` is the identity on nodes. -/
@[simp] theorem nodeRelabelEquiv_rfl {U : V} (t : G.Derivation U) :
    nodeRelabelEquiv (rfl : U = U) t = Equiv.refl _ := rfl

/-- Relabelling takes the root to the root. -/
@[simp] theorem nodeRelabelEquiv_root {U S : V} (h : U = S) (t : G.Derivation U) :
    nodeRelabelEquiv h t (.root (relabel h t)) = .root t := by
  cases h; rfl

/-- Relabelling preserves the depth of a node. -/
@[simp] theorem depth_nodeRelabelEquiv {U S : V} (h : U = S) (t : G.Derivation U)
    (n : Node (relabel h t)) : (nodeRelabelEquiv h t n).depth = n.depth := by
  cases h; rfl

/-- Relabelling preserves the rule of a node. -/
@[simp] theorem rule_nodeRelabelEquiv {U S : V} (h : U = S) (t : G.Derivation U)
    (n : Node (relabel h t)) : (nodeRelabelEquiv h t n).rule = n.rule := by
  cases h; rfl

/-- Relabelling preserves the path of a node. -/
@[simp] theorem path_nodeRelabelEquiv {U S : V} (h : U = S) (t : G.Derivation U)
    (n : Node (relabel h t)) : (nodeRelabelEquiv h t n).path = n.path := by
  cases h; rfl

/-- Transporting the node type along an equality of derivations. -/
def nodeCongr : ∀ {R : V} {t₁ t₂ : G.Derivation R}, t₁ = t₂ → (Node t₁ ≃ Node t₂)
  | _, _, _, rfl => Equiv.refl _

/-- Transporting along an equality of derivations preserves depth. -/
@[simp] theorem depth_nodeCongr {R : V} {t₁ t₂ : G.Derivation R} (h : t₁ = t₂)
    (n : Node t₁) : (nodeCongr h n).depth = n.depth := by cases h; rfl

/-- Transporting along an equality of derivations preserves the rule. -/
@[simp] theorem rule_nodeCongr {R : V} {t₁ t₂ : G.Derivation R} (h : t₁ = t₂)
    (n : Node t₁) : (nodeCongr h n).rule = n.rule := by cases h; rfl

/-- Transporting along an equality of derivations preserves the path. -/
@[simp] theorem path_nodeCongr {R : V} {t₁ t₂ : G.Derivation R} (h : t₁ = t₂)
    (n : Node t₁) : (nodeCongr h n).path = n.path := by cases h; rfl

/-! ### The node correspondence -/

/-- **The nodes of the image of a derivation are the nodes of the derivation.**
The root goes to the root, and a reference of the image goes to the reference
the arrow's own reference bijection names — forward, so no transport appears. -/
def nodeDownEquiv (c : Coarsening G' G) :
    ∀ {R' : V'} (t' : G'.Derivation R'), Node (Coarsening.forget c R' t') ≃ Node t'
  | R', .node p' ch' =>
      nodeEquivOption.trans
        ((Equiv.optionCongr
            (Equiv.sigmaCongr (c.ref R' p') fun x =>
              (nodeRelabelEquiv (c.ref_fst R' p' x)
                  (Coarsening.forget c (c.ref R' p' x).1
                    (ch' (c.ref R' p' x).1 (c.ref R' p' x).2))).trans
                (nodeDownEquiv c (ch' (c.ref R' p' x).1 (c.ref R' p' x).2)))).trans
          nodeEquivOption.symm)

/-- **The node correspondence, in the upward direction.** -/
noncomputable def forgetNodeEquiv (c : Coarsening G' G) {R' : V'}
    (t' : G'.Derivation R') : Node t' ≃ Node (Coarsening.forget c R' t') :=
  (nodeDownEquiv c t').symm

/-- The upward correspondence inverts the downward one. -/
@[simp] theorem forgetNodeEquiv_symm (c : Coarsening G' G) {R' : V'}
    (t' : G'.Derivation R') : (forgetNodeEquiv c t').symm = nodeDownEquiv c t' :=
  (nodeDownEquiv c t').symm_symm

/-- At a branching derivation the correspondence takes the root to the root,
definitionally. -/
@[simp] theorem nodeDownEquiv_root (c : Coarsening G' G) {R' : V'} (p' : G'.Production R')
    (ch' : ∀ S' : V', Fin (G'.mult R' p' S') → G'.Derivation S') :
    nodeDownEquiv c (Derivation.node p' ch') (.root _)
      = .root (Derivation.node p' ch') := rfl

/-- **The correspondence takes the root to the root**, at every derivation. -/
@[simp] theorem nodeDownEquiv_root_apply (c : Coarsening G' G) {R' : V'}
    (t' : G'.Derivation R') :
    nodeDownEquiv c t' (.root (Coarsening.forget c R' t')) = .root t' := by
  cases t' with
  | node p' ch' => rfl

/-- **The computation rule at a child.** The image's child at a coarse reference
corresponds to the child at the fine reference the arrow names. -/
@[simp] theorem nodeDownEquiv_child (c : Coarsening G' G) {R' : V'} (p' : G'.Production R')
    (ch' : ∀ S' : V', Fin (G'.mult R' p' S') → G'.Derivation S')
    (S : V) (i : Fin (G.mult (c.vmap R') (c.emap R' p') S))
    (m : Node (relabel (c.ref_fst R' p' ⟨S, i⟩)
      (Coarsening.forget c (c.ref R' p' ⟨S, i⟩).1
        (ch' (c.ref R' p' ⟨S, i⟩).1 (c.ref R' p' ⟨S, i⟩).2)))) :
    nodeDownEquiv c (Derivation.node p' ch') (.child S i m)
      = .child (c.ref R' p' ⟨S, i⟩).1 (c.ref R' p' ⟨S, i⟩).2
          (nodeDownEquiv c (ch' (c.ref R' p' ⟨S, i⟩).1 (c.ref R' p' ⟨S, i⟩).2)
            (nodeRelabelEquiv (c.ref_fst R' p' ⟨S, i⟩) _ m)) := rfl

/-! ### What the correspondence preserves -/

/-- **The correspondence preserves depth.** -/
@[simp] theorem depth_nodeDownEquiv (c : Coarsening G' G) :
    ∀ {R' : V'} (t' : G'.Derivation R') (n : Node (Coarsening.forget c R' t')),
      (nodeDownEquiv c t' n).depth = n.depth := by
  intro R' t'
  induction t' with
  | @node R₀ p' ch' ih =>
      intro n
      cases n with
      | root _ => rfl
      | child S i m =>
          rw [nodeDownEquiv_child, depth_child,
            ih (c.ref R₀ p' ⟨S, i⟩).1 (c.ref R₀ p' ⟨S, i⟩).2]
          exact congrArg (· + 1) (depth_nodeRelabelEquiv (c.ref_fst R₀ p' ⟨S, i⟩) _ m)

/-- **The rule of a node of the image is the image of the rule of the
corresponding node.** -/
@[simp] theorem vmap_rule_nodeDownEquiv (c : Coarsening G' G) :
    ∀ {R' : V'} (t' : G'.Derivation R') (n : Node (Coarsening.forget c R' t')),
      c.vmap (nodeDownEquiv c t' n).rule = n.rule := by
  intro R' t'
  induction t' with
  | @node R₀ p' ch' ih =>
      intro n
      cases n with
      | root _ => rfl
      | child S i m =>
          rw [nodeDownEquiv_child, rule_child,
            ih (c.ref R₀ p' ⟨S, i⟩).1 (c.ref R₀ p' ⟨S, i⟩).2]
          exact rule_nodeRelabelEquiv (c.ref_fst R₀ p' ⟨S, i⟩) _ m

end NodeTransport

namespace DerivationNodes

open Skeleton
open scoped ENNReal

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A sum over the nodes of a branching derivation** is the root's term plus, reference by
reference, the sum over the nodes of the derivation at that reference. -/
theorem Node.tsum_node {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S}
    (f : Node (Derivation.node p ch) → ℝ≥0∞) :
    ∑' u, f u = f (Node.root _) +
      ∑ c : Σ S : V, Fin (G.mult R p S), ∑' n : Node (ch c.1 c.2), f (Node.child c.1 c.2 n) := by
  classical
  rw [← NodeTransport.nodeEquivOption.symm.tsum_eq]
  have h : ∀ x : Option (Σ x : (Σ S : V, Fin (G.mult R p S)), Node (ch x.1 x.2)),
      f (NodeTransport.nodeEquivOption.symm x) =
        (if x = none then f (Node.root _) else 0) +
          Option.elim x 0 (fun a => f (Node.child a.1.1 a.1.2 a.2)) := by
    rintro (_ | ⟨⟨S, i⟩, n⟩)
    · simp; rfl
    · simp; rfl
  rw [tsum_congr h, ENNReal.tsum_add, tsum_ite_eq]
  congr 1
  rw [← (Option.some_injective _).tsum_eq, ENNReal.tsum_sigma', tsum_fintype]
  · rfl
  · rintro (_ | a) hx
    · simp at hx
    · exact ⟨a, rfl⟩

end DerivationNodes

end PricedGrammars
