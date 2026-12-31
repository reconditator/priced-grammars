/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.NodeSubtree
public import PricedGrammars.Skeleton.NodeTransport
public import PricedGrammars.StructureChange.ReplicatingDuplication

/-!
# Annotating derivations into the replicating duplication

A *node annotation* of the derivations from a rule `s` gives a value at every node of every
complete derivation from `s`, the value at a node being chosen with knowledge of the whole
derivation (the parity of a node's depth, the production at its parent, and so on). Relabelling
every node `x` of a derivation `w` as the copy `⟨x.rule, φ w x⟩`, and every production `p` as
the replicated production `⟨p, c⟩` with `c` the values of its child occurrences, turns `w` into
a derivation of the replicating duplication `ReplicatingDuplication.replicateGraph G Φ`. This
file builds that relabelling, shows that forgetting the values undoes it, identifies its image
(the derivations of the duplication whose values agree, node by node, with the annotation of
the derivation they forget to), relates the nodes on both sides, and packages the forgetting as
a coarsening. Nodes are `DerivationNodes.Node`.

## Main definitions

* `NodeAnnotation G Φ s` — a value in `Φ x.rule` at every node `x : Node w` of every derivation
  `w` from `s`.
* `childValues` — the value tuple on the child occurrences at a node.
* `occIndex`, `occEquiv` — the child occurrences of `p` against the references of a replicated
  production `⟨p, c⟩` over it.
* `annotateWith w ψ j` — the relabelling of a derivation carrying a value at every node, with root
  copy `⟨R, j⟩`; `annotateDerivAt φ j`, `annotateDeriv φ` — its instances at a node annotation.
* `eraseValues` — the forgetful map on derivations of the duplication; `nodeValues u` — the
  values `u` carries, read on the nodes of `eraseValues u`.
* `eraseCoarsening G Φ` — the coarsening of the duplication onto `G` whose reference bijection is
  `occEquiv`: **the coarsening whose forgetting inverts the relabelling**. Its
  `Coarsening.forget` is `eraseValues` (`forget_eraseCoarsening`).
* `mapValuesCoarsening G π` — forgetting some of the values: along maps `π R : Φ R → Ψ R` to the
  values kept, the coarsening of the annotation by `Φ` onto the annotation by `Ψ`.
* `IsAnnotatedBy φ u` — every value `u` carries is the value `φ` gives the forgotten derivation
  at the corresponding node.
* `liftNodeEquiv`, `annotateNodeEquiv` — the correspondence of nodes between a derivation of the
  duplication and its forgotten derivation, and between a derivation and its relabelling.

## Main results

* `eraseValues_annotateWith`, `eraseValues_annotateDerivAt`, `eraseValues_annotateDeriv`,
  `annotateDerivAt_injective` — forgetting the values of a relabelling returns the derivation, so
  the relabelling at a fixed root value is injective.
* `annotateWith_eraseValues` — every derivation of the duplication is the relabelling of its
  forgotten derivation by the values it carries.
* `sigma_eraseValues_annotateWith` — when the root copy carries the root value, the forgotten
  derivation of a relabelling, with the values it carries, is the derivation with its values.
* `isAnnotatedBy_annotateDerivAt`, `annotateDerivAt_eraseValues` — relabellings whose root copy
  carries the root value are annotated, and annotated derivations are relabellings.
* `range_annotateDerivAt` — when every derivation has the root value `j`, the image of the
  relabelling at the root copy `⟨s, j⟩` is the set of derivations annotated by `φ`.
* `subtree_liftNodeEquiv` — along `liftNodeEquiv`, the sub-derivation at the corresponding node
  is the relabelling of the sub-derivation of the forgotten derivation.
* `rule_annotateNodeEquiv`, `subtree_annotateNodeEquiv` — when the root copy carries the root value,
  shape is preserved: the node over `x` sits at the copy `⟨x.rule, ψ x⟩` and its sub-derivation is
  the relabelled sub-derivation.
* `card_rule_annotateWith` — when the root copy carries the root value, the copy `⟨S, k⟩` receives
  exactly the `S`-nodes of value `k`.
* `prod_pow_mult_eq_prod_occ` — a product over the copies with the multiplicities of a replicated
  production as exponents, regrouped by child occurrence through `occEquiv`.
* `forget_eraseCoarsening` — the tree map of `eraseCoarsening` is `eraseValues`.
* `forget_comp_eraseCoarsening` — for the annotation of `G` by values `Φ` and the annotation of
  that grammar by second values `Ψ` (all value sets nonempty), forgetting a derivation along the
  composite of the two value-erasing coarsenings is erasing its values twice.
* `mapValuesCoarsening_comp_eraseCoarsening`, `eraseValues_forget_mapValuesCoarsening` — forgetting
  some of the values and then the others is forgetting all of them, as coarsenings and on
  derivations.

## Modeling decisions

* **Annotations read the whole derivation.** `NodeAnnotation G Φ s` is
  `∀ w : G.Derivation s, ∀ x : Node w, Φ x.rule`, not a function of the sub-derivation at a
  node, so top-down features are annotations.
* **A free root value.** `annotateWith w ψ j` puts the root at the copy `⟨R, j⟩` and uses `ψ`
  everywhere below; this keeps the recursion free of transport (the child at the reference
  `⟨⟨S, k⟩, m⟩` is relabelled with root value `k`). The value `ψ (root w)` is used only through
  the hypothesis `ψ (root w) = j` where it matters. `annotateDeriv φ w` takes `j := φ w (root w)`;
  `annotateDerivAt φ j` fixes `j`, which is what makes `Set.range` typecheck. The image theorem
  assumes every derivation has root value `j`; without that assumption the image is not
  described here.
* **The forgetful map and its coarsening.** `eraseValues` places the child at the occurrence
  `⟨S, i⟩` on the reference numbered by `occIndex`, an enumeration of `{i // c ⟨S, i⟩ = k}` chosen
  here, and `eraseCoarsening` is the coarsening with that reference bijection and the rule and
  production maps of `replicateCoarsening`. `replicateCoarsening` enumerates the same fibers by
  another choice, so it agrees with `eraseCoarsening` only up to the order of children; no equality
  with it is proved, and its forgetting is not claimed to return `w`.
* **Values on forgotten nodes.** `nodeValues u` is indexed by the nodes of `eraseValues u`, so
  `IsAnnotatedBy φ u` compares values in one type, `Φ x.rule`, with no transport.
* **Two annotations.** The second annotation is `replicateGraph (replicateGraph G Φ) Ψ`, the
  annotation of the annotated grammar, with second value sets `Ψ` that may depend on the first
  value; the flat annotation of `G` by pairs of values is not treated.
* **Hypotheses.** `[∀ R, Nonempty (Φ R)]` is carried throughout: the replicating duplication
  `replicateGraph G Φ` is formed only when every rule has a value, so every statement naming it
  takes the instance.

## Scope

This file builds the relabelling, its inverse on the image, correspondences of nodes and the
coarsening `eraseCoarsening` that inverts it. It does not relate `eraseCoarsening` to
`replicateCoarsening` (they differ by child order), does not identify its node correspondences
with the node transport of a coarsening, describes the image only at a fixed root value, does not
transport visit or production counts beyond the node count per copy (`card_rule_annotateWith`),
and proves nothing about laws, gains, mutual information or statelessness.

## Tags

annotation, relabelling, replicating duplication, derivation, node, coarsening
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ReplicatingAnnotation

open PricedGrammars.Skeleton PricedGrammars.ReplicatingDuplication
open PricedGrammars.DerivationNodes PricedGrammars.NodeTransport
open PricedGrammars.GrammarCoarsening

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

/-! ### Enumerating the occurrences carrying a value -/

/-- The occurrences of `S` among the children of `p` that the tuple `c` sends to `k`,
enumerated by the references of the replicated production to the copy `⟨S, k⟩`. -/
noncomputable def occIndex {R : V} {p : G.Production R} (c : ValueTuple G Φ p) (S : V) (k : Φ S) :
    {i : Fin (G.mult R p S) // c ⟨S, i⟩ = k} ≃
      Fin (Finset.univ.filter fun i : Fin (G.mult R p S) => c ⟨S, i⟩ = k).card :=
  (Equiv.subtypeEquivRight fun i => by simp).trans (Finset.univ.filter _).equivFin

omit [DecidableEq V] [∀ R, Fintype (Φ R)] [∀ R, Nonempty (Φ R)] in
/-- An occurrence carrying the value `k`, placed at the copy of its own value, is the same
reference as placed at the copy `⟨S, k⟩`. -/
theorem sigma_occIndex_eq {R : V} {p : G.Production R} (c : ValueTuple G Φ p) (S : V) (k : Φ S)
    (z : {i : Fin (G.mult R p S) // c ⟨S, i⟩ = k}) :
    (⟨⟨S, c ⟨S, z.1⟩⟩, occIndex c S _ ⟨z.1, rfl⟩⟩ : Σ y : (Σ T : V, Φ T),
        Fin (Finset.univ.filter fun i : Fin (G.mult R p y.1) => c ⟨y.1, i⟩ = y.2).card)
      = ⟨⟨S, k⟩, occIndex c S k z⟩ := by
  obtain ⟨i, rfl⟩ := z
  rfl

/-- The child occurrences of a base production `p` correspond to the references of a replicated
production `⟨p, c⟩` over it: the occurrence `⟨S, i⟩` goes to the copy `⟨S, c ⟨S, i⟩⟩`, at its rank
among the occurrences of `S` carrying that value. -/
noncomputable def occEquiv {R : V} (j : Φ R) {p : G.Production R} (c : ValueTuple G Φ p) :
    (Σ S : V, Fin (G.mult R p S))
      ≃ Σ y : (Σ S : V, Φ S), Fin ((replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ y) where
  toFun o := ⟨⟨o.1, c o⟩, occIndex c o.1 (c o) ⟨o.2, rfl⟩⟩
  invFun o := ⟨o.1.1, ((occIndex c o.1.1 o.1.2).symm o.2).1⟩
  left_inv o := by
    rcases o with ⟨S, i⟩
    simp
  right_inv o := by
    rcases o with ⟨⟨S, k⟩, j'⟩
    obtain ⟨z, rfl⟩ := (occIndex c S k).surjective j'
    exact (congrArg (fun z' : {i : Fin (G.mult R p S) // c ⟨S, i⟩ = k} =>
      (⟨⟨S, c ⟨S, z'.1⟩⟩, occIndex c S _ ⟨z'.1, rfl⟩⟩ : Σ y : (Σ T : V, Φ T),
        Fin (Finset.univ.filter fun i : Fin (G.mult R p y.1) => c ⟨y.1, i⟩ = y.2).card))
      (Equiv.symm_apply_apply (occIndex c S k) z)).trans (sigma_occIndex_eq c S k z)

/-- **Regrouping a product over the child copies by occurrence**: a product over the copies `y` of
`f y` to the multiplicity of `y` in `⟨p, c⟩` is the product over the child occurrences `o` of `p` of
`f` at the copy `⟨S, c o⟩`, `S` the rule of the occurrence `o`. -/
theorem prod_pow_mult_eq_prod_occ {M : Type*} [CommMonoid M] {R : V} (j : Φ R)
    {p : G.Production R} (c : ValueTuple G Φ p) (f : (Σ S : V, Φ S) → M) :
    ∏ y, f y ^ (replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ y =
      ∏ o : (Σ S : V, Fin (G.mult R p S)), f ⟨o.1, c o⟩ := by
  have h2 : ∏ z : (Σ y : (Σ S : V, Φ S), Fin ((replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ y)),
      f z.1 = ∏ y, f y ^ (replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ y := by
    rw [Fintype.prod_sigma]
    simp
  rw [← h2, Fintype.prod_equiv (occEquiv j c) (fun o => f ⟨o.1, c o⟩) (fun z => f z.1)
    fun _ => rfl]

/-! ### Annotations and the relabelling -/

/-- A **node annotation** of the derivations from `s`: a value at every node of every
complete derivation from `s`, the value at a node being chosen with knowledge of the whole
derivation. -/
def NodeAnnotation (G : Skeleton V) (Φ : V → Type) (s : V) : Type :=
  ∀ w : G.Derivation s, ∀ x : Node w, Φ x.rule

/-- The **child value tuple** at the root of a derivation: the values a node-indexed family gives
the child occurrences of the production applied there. -/
def childValues {R : V} {p : G.Production R} {ch : ∀ S, Fin (G.mult R p S) → G.Derivation S}
    (ψ : ∀ x : Node (Derivation.node p ch), Φ x.rule) : ValueTuple G Φ p :=
  fun o => ψ (.child (ch := ch) o.1 o.2 (.root _))

/-- **The relabelling of a derivation carrying node values.** The root becomes the copy `⟨R, j⟩`,
every other node the copy of its rule at its value, and every production `p` the replicated
production `⟨p, c⟩` with `c` the values of its child occurrences. -/
noncomputable def annotateWith : ∀ {R : V} (w : G.Derivation R), (∀ x : Node w, Φ x.rule) →
    (j : Φ R) → (replicateGraph G Φ).Derivation ⟨R, j⟩
  | _, .node p ch, ψ, _ => .node ⟨p, childValues ψ⟩ fun y k =>
      annotateWith (ch y.1 ((occIndex (childValues ψ) y.1 y.2).symm k).1)
        (fun x => ψ (.child (ch := ch) _ _ x)) y.2

/-- The relabelling of a derivation from `s` by a node annotation, with root copy `⟨s, j⟩`. -/
noncomputable def annotateDerivAt {s : V} (φ : NodeAnnotation G Φ s) (j : Φ s)
    (w : G.Derivation s) : (replicateGraph G Φ).Derivation ⟨s, j⟩ :=
  annotateWith w (φ w) j

/-- **The relabelling of a derivation by a node annotation**: every node `x` becomes the copy
`⟨x.rule, φ w x⟩`, every production `p` the replicated production `⟨p, c⟩` with `c` the values
of its child occurrences. -/
noncomputable def annotateDeriv {s : V} (φ : NodeAnnotation G Φ s) (w : G.Derivation s) :
    (replicateGraph G Φ).Derivation ⟨s, φ w (.root w)⟩ :=
  annotateDerivAt φ _ w

/-! ### Forgetting the values -/

/-- **Forgetting the values** of a derivation of the replicated grammar: every copy goes to its
rule, every replicated production to its base production, and the child at the occurrence
`⟨S, i⟩` is the child at the reference `occEquiv` assigns it. -/
noncomputable def eraseValues :
    ∀ {y : Σ S : V, Φ S}, (replicateGraph G Φ).Derivation y → G.Derivation y.1
  | _, .node e ch' => .node e.1 fun S i =>
      eraseValues (ch' ⟨S, e.2 ⟨S, i⟩⟩ (occIndex e.2 S _ ⟨i, rfl⟩))

/-- The values a derivation of the replicated grammar carries, read at the nodes of the
forgotten derivation: the value of the copy at the corresponding node. -/
noncomputable def nodeValues : ∀ {y : Σ S : V, Φ S} (u : (replicateGraph G Φ).Derivation y),
    ∀ x : Node (eraseValues u), Φ x.rule
  | y, .node e ch' => Node.nodeFamily (ch := fun S i =>
      eraseValues (ch' ⟨S, e.2 ⟨S, i⟩⟩ (occIndex e.2 S _ ⟨i, rfl⟩))) y.2
      fun S i x => nodeValues (ch' ⟨S, e.2 ⟨S, i⟩⟩ (occIndex e.2 S _ ⟨i, rfl⟩)) x

/-- The value at the root of the forgotten derivation is the value of the root copy. -/
@[simp] theorem nodeValues_root {y : Σ S : V, Φ S} (u : (replicateGraph G Φ).Derivation y) :
    nodeValues u (.root _) = y.2 := by
  cases u
  rfl

/-- Relabelling and then forgetting the values returns the derivation. -/
theorem eraseValues_annotateWith {R : V} (w : G.Derivation R) :
    ∀ (ψ : ∀ x : Node w, Φ x.rule) (j : Φ R), eraseValues (annotateWith w ψ j) = w := by
  induction w with
  | node p ch ih =>
    intro ψ j
    refine congrArg (Derivation.node p) (funext fun S => funext fun i => ?_)
    exact (congrArg (fun z : {i' : Fin (G.mult _ p S) // childValues ψ ⟨S, i'⟩
        = childValues ψ ⟨S, i⟩} =>
      eraseValues (annotateWith (ch S z.1) (fun x => ψ (.child (ch := ch) S z.1 x))
        (childValues ψ ⟨S, i⟩))) (Equiv.symm_apply_apply _ _)).trans (ih S i _ _)

/-- Two replicated nodes over the same base production agree when their value tuples agree and
their children agree reference by reference. -/
theorem node_eq_of_childValues {R : V} {j : Φ R} {p : G.Production R} {c₁ c₂ : ValueTuple G Φ p}
    (hc : c₁ = c₂)
    {ch₁ : ∀ y : (Σ S : V, Φ S), Fin ((replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c₁⟩ y) →
      (replicateGraph G Φ).Derivation y}
    {ch₂ : ∀ y : (Σ S : V, Φ S), Fin ((replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c₂⟩ y) →
      (replicateGraph G Φ).Derivation y}
    (h : ∀ (S : V) (i : Fin (G.mult R p S)),
      ch₁ ⟨S, c₂ ⟨S, i⟩⟩ (occIndex c₁ S (c₂ ⟨S, i⟩) ⟨i, congrFun hc ⟨S, i⟩⟩)
        = ch₂ ⟨S, c₂ ⟨S, i⟩⟩ (occIndex c₂ S (c₂ ⟨S, i⟩) ⟨i, rfl⟩)) :
    (Derivation.node ⟨p, c₁⟩ ch₁ : (replicateGraph G Φ).Derivation ⟨R, j⟩)
      = (Derivation.node ⟨p, c₂⟩ ch₂ : (replicateGraph G Φ).Derivation ⟨R, j⟩) := by
  subst hc
  refine congrArg (Derivation.node _) (funext fun y => funext fun k => ?_)
  rcases y with ⟨S, k'⟩
  obtain ⟨⟨i, hi⟩, rfl⟩ := (occIndex c₁ S k').surjective k
  subst hi
  exact h S i

/-- **Every derivation of the replicated grammar is a relabelling**: relabelling the forgotten
derivation by the values it carried returns it. -/
theorem annotateWith_eraseValues {y : Σ S : V, Φ S} (u : (replicateGraph G Φ).Derivation y) :
    annotateWith (eraseValues u) (nodeValues u) y.2 = u := by
  induction u with
  | @node y e ch' ih =>
    rcases e with ⟨p, c⟩
    refine node_eq_of_childValues (funext fun o => nodeValues_root _) fun S i => ?_
    refine Eq.trans ?_ (ih ⟨S, c ⟨S, i⟩⟩ (occIndex c S _ ⟨i, rfl⟩))
    exact congrArg (β := (replicateGraph G Φ).Derivation ⟨S, c ⟨S, i⟩⟩)
      (fun z : {i' : Fin (G.mult y.1 p S) //
        childValues (nodeValues (Derivation.node ⟨p, c⟩ ch')) ⟨S, i'⟩ = c ⟨S, i⟩} =>
      annotateWith (eraseValues (ch' ⟨S, c ⟨S, z.1⟩⟩ (occIndex c S _ ⟨z.1, rfl⟩)))
        (nodeValues (ch' ⟨S, c ⟨S, z.1⟩⟩ (occIndex c S _ ⟨z.1, rfl⟩))) (c ⟨S, i⟩))
      (Equiv.symm_apply_apply _ _)

omit [DecidableEq V] [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] in
/-- Two derivations applying the same production at the root and carrying node values agree, with
their values, when their root values agree and every child, with the values below it, agrees. -/
theorem sigma_node_ext {R : V} {p : G.Production R}
    {ch₁ ch₂ : ∀ S, Fin (G.mult R p S) → G.Derivation S}
    {ψ₁ : ∀ x : Node (Derivation.node p ch₁), Φ x.rule}
    {ψ₂ : ∀ x : Node (Derivation.node p ch₂), Φ x.rule}
    (hroot : ψ₁ (.root _) = ψ₂ (.root _))
    (hch : ∀ (S : V) (i : Fin (G.mult R p S)),
      (⟨ch₁ S i, fun x => ψ₁ (.child (ch := ch₁) S i x)⟩ :
          Σ t : G.Derivation S, ∀ x : Node t, Φ x.rule)
        = ⟨ch₂ S i, fun x => ψ₂ (.child (ch := ch₂) S i x)⟩) :
    (⟨.node p ch₁, ψ₁⟩ : Σ t : G.Derivation R, ∀ x : Node t, Φ x.rule)
      = ⟨.node p ch₂, ψ₂⟩ := by
  obtain rfl : ch₁ = ch₂ := funext fun S => funext fun i => congrArg Sigma.fst (hch S i)
  obtain rfl : ψ₁ = ψ₂ := by
    funext x
    cases x with
    | root => exact hroot
    | child S i x => exact congrFun (eq_of_heq (Sigma.mk.inj_iff.mp (hch S i)).2) x
  rfl

/-- **Forgetting the values of a relabelling returns the derivation and its values**: when the root
copy carries the root value, the forgotten derivation of `annotateWith w ψ j` is `w` and the
values it carries are `ψ`. -/
theorem sigma_eraseValues_annotateWith {R : V} (w : G.Derivation R) :
    ∀ (ψ : ∀ x : Node w, Φ x.rule) (j : Φ R), ψ (.root w) = j →
      (⟨eraseValues (annotateWith w ψ j), nodeValues (annotateWith w ψ j)⟩ :
        Σ t : G.Derivation R, ∀ x : Node t, Φ x.rule) = ⟨w, ψ⟩ := by
  induction w with
  | node p ch ih =>
    intro ψ j hj
    refine sigma_node_ext hj.symm fun S i => ?_
    have hi : ((occIndex (childValues ψ) S (childValues ψ ⟨S, i⟩)).symm
        (occIndex (childValues ψ) S _ ⟨i, rfl⟩)).1 = i := by
      rw [Equiv.symm_apply_apply]
    have key := ih S ((occIndex (childValues ψ) S (childValues ψ ⟨S, i⟩)).symm
        (occIndex (childValues ψ) S _ ⟨i, rfl⟩)).1
    refine (key (fun x => ψ (.child (ch := ch) S _ x)) (childValues ψ ⟨S, i⟩) ?_).trans ?_
    · exact congrArg (β := Φ S) (fun i' => ψ (.child (ch := ch) S i' (.root _))) hi
    · exact congrArg (fun i' => (⟨ch S i', fun x => ψ (.child (ch := ch) S i' x)⟩ :
        Σ t : G.Derivation S, ∀ x : Node t, Φ x.rule)) hi

/-! ### The image of the relabelling -/

/-- A derivation `u` of the replicated grammar **is annotated by** a node annotation `φ` when, at
every node of the forgotten derivation, the value `u` carries there is the value `φ` assigns. -/
def IsAnnotatedBy {s : V} (φ : NodeAnnotation G Φ s) {j : Φ s}
    (u : (replicateGraph G Φ).Derivation ⟨s, j⟩) : Prop :=
  ∀ x : Node (eraseValues u), nodeValues u x = φ (eraseValues u) x

/-- Forgetting the values of a relabelling returns the derivation. -/
@[simp] theorem eraseValues_annotateDerivAt {s : V} (φ : NodeAnnotation G Φ s) (j : Φ s)
    (w : G.Derivation s) : eraseValues (annotateDerivAt φ j w) = w :=
  eraseValues_annotateWith w _ _

/-- Forgetting the values of the relabelling returns the derivation. -/
@[simp] theorem eraseValues_annotateDeriv {s : V} (φ : NodeAnnotation G Φ s)
    (w : G.Derivation s) : eraseValues (annotateDeriv φ w) = w :=
  eraseValues_annotateWith w _ _

/-- The relabelling at a fixed root copy is injective. -/
theorem annotateDerivAt_injective {s : V} (φ : NodeAnnotation G Φ s) (j : Φ s) :
    Function.Injective (annotateDerivAt φ j) := fun w₁ w₂ h =>
  (eraseValues_annotateDerivAt φ j w₁).symm.trans
    ((congrArg eraseValues h).trans (eraseValues_annotateDerivAt φ j w₂))

omit [DecidableEq V] [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] in
/-- A family on the nodes of `t` paired with `t` equals a family `φ₀ t'` paired with `t'`
only if it is `φ₀ t`. -/
theorem eq_of_sigma_eq {R : V} (φ₀ : ∀ t : G.Derivation R, ∀ x : Node t, Φ x.rule)
    {t t' : G.Derivation R} {V₁ : ∀ x : Node t, Φ x.rule}
    (h : (⟨t, V₁⟩ : Σ t : G.Derivation R, ∀ x : Node t, Φ x.rule) = ⟨t', φ₀ t'⟩) :
    V₁ = φ₀ t := by
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp h
  exact eq_of_heq h₂

/-- A relabelling by a node annotation `φ` whose root copy carries the root value is annotated by
`φ`. -/
theorem isAnnotatedBy_annotateDerivAt {s : V} (φ : NodeAnnotation G Φ s) {j : Φ s}
    {w : G.Derivation s} (hj : φ w (.root w) = j) : IsAnnotatedBy φ (annotateDerivAt φ j w) :=
  congrFun (eq_of_sigma_eq φ (sigma_eraseValues_annotateWith w (φ w) j hj))

/-- A derivation annotated by a node annotation `φ` is the relabelling by `φ` of its forgotten
derivation. -/
theorem annotateDerivAt_eraseValues {s : V} (φ : NodeAnnotation G Φ s) {j : Φ s}
    {u : (replicateGraph G Φ).Derivation ⟨s, j⟩} (hu : IsAnnotatedBy φ u) :
    annotateDerivAt φ j (eraseValues u) = u := by
  have h : φ (eraseValues u) = nodeValues u := funext fun x => (hu x).symm
  unfold annotateDerivAt
  rw [h]
  exact annotateWith_eraseValues u

/-- **The image of the relabelling** at a root copy carried by every derivation's root value is the
set of derivations annotated by the node annotation `φ`. -/
theorem range_annotateDerivAt {s : V} (φ : NodeAnnotation G Φ s) {j : Φ s}
    (hj : ∀ w : G.Derivation s, φ w (.root w) = j) :
    Set.range (annotateDerivAt φ j) = {u | IsAnnotatedBy φ u} := by
  ext u
  constructor
  · rintro ⟨w, rfl⟩
    exact isAnnotatedBy_annotateDerivAt φ (hj w)
  · intro hu
    exact ⟨eraseValues u, annotateDerivAt_eraseValues φ hu⟩

/-! ### Nodes correspond -/

/-- **The nodes of the forgotten derivation are the nodes of the derivation**: at a
node, the root goes to the root and the child occurrence `⟨S, i⟩` to the reference `occEquiv`
assigns it. -/
noncomputable def liftNodeEquiv :
    ∀ {y : Σ S : V, Φ S} (u : (replicateGraph G Φ).Derivation y), Node (eraseValues u) ≃ Node u
  | y, .node e ch' =>
      (nodeEquivOption (R := y.1) (p := e.1) (ch := fun S i =>
          eraseValues (ch' ⟨S, e.2 ⟨S, i⟩⟩ (occIndex e.2 S _ ⟨i, rfl⟩)))).trans
        ((Equiv.optionCongr (Equiv.sigmaCongr (β₂ := fun o => Node (ch' o.1 o.2))
            (occEquiv y.2 e.2) fun o =>
              liftNodeEquiv (ch' ⟨o.1, e.2 o⟩ (occIndex e.2 o.1 _ ⟨o.2, rfl⟩)))).trans
          nodeEquivOption.symm)

/-- The sub-derivation at the corresponding node of the derivation is the relabelling of the
sub-derivation at the node of the forgotten derivation, by the values carried below it. -/
theorem subtree_liftNodeEquiv {y : Σ S : V, Φ S} (u : (replicateGraph G Φ).Derivation y)
    (x : Node (eraseValues u)) :
    (⟨(liftNodeEquiv u x).rule, (liftNodeEquiv u x).subtree⟩ :
        Σ z : (Σ S : V, Φ S), (replicateGraph G Φ).Derivation z)
      = ⟨⟨x.rule, nodeValues u x⟩,
          annotateWith x.subtree (x.restrict (nodeValues u)) (nodeValues u x)⟩ := by
  induction u with
  | node e ch' ih =>
    cases x with
    | root => exact congrArg (Sigma.mk _) (annotateWith_eraseValues _).symm
    | child S i x => exact ih _ _ x

omit [DecidableEq V] [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] in
/-- A statement about a derivation, a family on its nodes and a node transfers along an
equality of derivation-family pairs. -/
theorem transport_apply {γ : Sort*} {R : V}
    (F : ∀ t : G.Derivation R, (∀ x : Node t, Φ x.rule) → Node t → γ)
    {t t' : G.Derivation R} {V₁ : ∀ x : Node t, Φ x.rule} {V₂ : ∀ x : Node t', Φ x.rule}
    (h : (⟨t, V₁⟩ : Σ t : G.Derivation R, ∀ x : Node t, Φ x.rule) = ⟨t', V₂⟩)
    (e : t' = t) (x : Node t') :
    F t V₁ (nodeCongr e x) = F t' V₂ x := by
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp h
  obtain rfl := eq_of_heq h₂
  rfl

/-- **Shape is preserved**: the nodes of a derivation correspond to the nodes of its
relabelling. -/
noncomputable def annotateNodeEquiv {R : V} (w : G.Derivation R) (ψ : ∀ x : Node w, Φ x.rule)
    (j : Φ R) : Node w ≃ Node (annotateWith w ψ j) :=
  (nodeCongr (eraseValues_annotateWith w ψ j).symm).trans (liftNodeEquiv _)

/-- When the root copy carries the root value, the sub-derivation at the node of the relabelling
corresponding to a node `x` is the relabelling of the sub-derivation at `x`, rooted at the copy
`⟨x.rule, ψ x⟩`, `ψ x` the value at `x`. -/
theorem subtree_annotateNodeEquiv {R : V} {w : G.Derivation R} {ψ : ∀ x : Node w, Φ x.rule}
    {j : Φ R} (hj : ψ (.root w) = j) (x : Node w) :
    (⟨(annotateNodeEquiv w ψ j x).rule, (annotateNodeEquiv w ψ j x).subtree⟩ :
        Σ z : (Σ S : V, Φ S), (replicateGraph G Φ).Derivation z)
      = ⟨⟨x.rule, ψ x⟩, annotateWith x.subtree (x.restrict ψ) (ψ x)⟩ :=
  (subtree_liftNodeEquiv _ _).trans
    (transport_apply (fun _ V₀ x => (⟨⟨x.rule, V₀ x⟩, annotateWith x.subtree (x.restrict V₀)
      (V₀ x)⟩ : Σ z : (Σ S : V, Φ S), (replicateGraph G Φ).Derivation z))
      (sigma_eraseValues_annotateWith w ψ j hj) (eraseValues_annotateWith w ψ j).symm x)

/-- **Every node is relabelled `⟨rule, value⟩`**: when the root copy carries the root value, the
node of the relabelling corresponding to a node `x` sits at the copy `⟨x.rule, ψ x⟩`, `ψ x` the
value at `x`. -/
theorem rule_annotateNodeEquiv {R : V} {w : G.Derivation R} {ψ : ∀ x : Node w, Φ x.rule}
    {j : Φ R} (hj : ψ (.root w) = j) (x : Node w) :
    (annotateNodeEquiv w ψ j x).rule = ⟨x.rule, ψ x⟩ :=
  congrArg Sigma.fst (subtree_annotateNodeEquiv hj x)

/-- **The copy `⟨S, k⟩` receives exactly the `S`-nodes of value `k`**: when the root copy carries
the root value, the nodes of the relabelling at a copy are as many as the nodes of the derivation at
its rule carrying its value. -/
theorem card_rule_annotateWith {R : V} {w : G.Derivation R} {ψ : ∀ x : Node w, Φ x.rule}
    {j : Φ R} (hj : ψ (.root w) = j) (z : Σ S : V, Φ S) :
    Nat.card {y : Node (annotateWith w ψ j) // y.rule = z}
      = Nat.card {x : Node w // (⟨x.rule, ψ x⟩ : Σ S : V, Φ S) = z} :=
  (Nat.card_congr (Equiv.subtypeEquiv (annotateNodeEquiv w ψ j) fun x => by
    rw [rule_annotateNodeEquiv hj x])).symm

/-! ### The coarsening whose forgetting inverts the relabelling -/

/-- **The forgetful coarsening matched to the relabelling**: a copy goes to its rule, a replicated
production to its base production, and the child occurrences are matched by `occEquiv`. Its
derivation map is `eraseValues`, so it inverts the relabelling exactly. -/
noncomputable def eraseCoarsening (G : Skeleton V) (Φ : V → Type) [∀ R, Fintype (Φ R)]
    [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] :
    Coarsening (replicateGraph G Φ) G where
  vmap := Sigma.fst
  emap := fun _ e => e.1
  ref := fun x e => occEquiv x.2 e.2
  ref_fst := fun _ _ _ => rfl

/-- **Forgetting along `eraseCoarsening` is `eraseValues`.** -/
theorem forget_eraseCoarsening {y : Σ S : V, Φ S} (u : (replicateGraph G Φ).Derivation y) :
    (eraseCoarsening G Φ).forget y u = eraseValues u := by
  induction u with
  | node e ch' ih =>
    exact congrArg (Derivation.node e.1) (funext fun S => funext fun i => ih _ _)

section

open MeasureTheory
open scoped ENNReal

/-- A derivation of the duplication rooted at a node over `p'` does not forget to a node applying
another production `p`. -/
theorem eraseValues_node_ne_of_ne {R : V} {j : Φ R} {p p' : G.Production R} (hp : p' ≠ p)
    (c : ValueTuple G Φ p')
    (ch' : ∀ y, Fin ((replicateGraph G Φ).mult ⟨R, j⟩ ⟨p', c⟩ y) →
      (replicateGraph G Φ).Derivation y)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (eraseValues (Derivation.node (⟨p', c⟩ : (replicateGraph G Φ).Production ⟨R, j⟩) ch') :
      G.Derivation R) ≠ Derivation.node p ch := by
  intro h
  simp only [eraseValues] at h
  exact hp (Derivation.node.inj h).1

/-- A derivation of the duplication rooted at a node over `p` forgets to the node applying `p`
with children `ch` exactly when, child occurrence by child occurrence (`occEquiv`), its children
forget to those of `ch`. -/
theorem eraseValues_node_eq_node_iff {R : V} {j : Φ R} {p : G.Production R} (c : ValueTuple G Φ p)
    (c' : ∀ x : (Σ y, Fin ((replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ y)),
      (replicateGraph G Φ).Derivation x.1)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (eraseValues (Derivation.node (⟨p, c⟩ : (replicateGraph G Φ).Production ⟨R, j⟩)
        fun y k => c' ⟨y, k⟩) : G.Derivation R) = Derivation.node p ch ↔
      ∀ o : Σ S, Fin (G.mult R p S), eraseValues (c' (occEquiv j c o)) = ch o.1 o.2 := by
  simp only [eraseValues]
  constructor
  · intro h o
    have h2 := eq_of_heq (Derivation.node.inj h).2
    exact congrFun (congrFun h2 o.1) o.2
  · intro h
    congr 1
    funext S i
    exact h ⟨S, i⟩

end

end ReplicatingAnnotation

namespace ReplicatingAnnotation

open PricedGrammars.Skeleton PricedGrammars.ReplicatingDuplication
open PricedGrammars.GrammarCoarsening

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Forgetting both values at once erases them twice**: along the composite of the coarsening
erasing the second values `Ψ` and the coarsening erasing the first values `Φ`, the image of a
derivation of the doubly annotated grammar is the derivation with both values erased. -/
theorem forget_comp_eraseCoarsening (G : Skeleton V) (Φ : V → Type) [∀ R, Fintype (Φ R)]
    [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (Ψ : (Σ R, Φ R) → Type)
    [∀ x, Fintype (Ψ x)] [∀ x, DecidableEq (Ψ x)] [∀ x, Nonempty (Ψ x)]
    (x : Σ y : (Σ R, Φ R), Ψ y) (u : (replicateGraph (replicateGraph G Φ) Ψ).Derivation x) :
    ((eraseCoarsening (replicateGraph G Φ) Ψ).comp (eraseCoarsening G Φ)).forget x u =
      eraseValues (eraseValues u) :=
  (Coarsening.forget_comp _ _ x u).trans
    ((congrArg _ (forget_eraseCoarsening u)).trans (forget_eraseCoarsening _))

/-! ### Forgetting some of the values -/

section PartialForgetting

variable (G : Skeleton V) {Φ Ψ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
  [∀ R, Fintype (Ψ R)] [∀ R, DecidableEq (Ψ R)] [∀ R, Nonempty (Ψ R)]

/-- **Forgetting some of the values, as a coarsening**: along maps `π R : Φ R → Ψ R` of the values,
the copy `⟨R, j⟩` goes to `⟨R, π R j⟩`, the replicated production `⟨p, c⟩` to `⟨p, π ∘ c⟩`, and the
references are matched through the child occurrences of `p`. -/
noncomputable def mapValuesCoarsening (π : ∀ R, Φ R → Ψ R) :
    Coarsening (replicateGraph G Φ) (replicateGraph G Ψ) where
  vmap x := ⟨x.1, π x.1 x.2⟩
  emap _ e := ⟨e.1, fun o => π o.1 (e.2 o)⟩
  ref x e := (occEquiv (π x.1 x.2) fun o => π o.1 (e.2 o)).symm.trans (occEquiv x.2 e.2)
  ref_fst x e z := by
    obtain ⟨o, rfl⟩ := (occEquiv (π x.1 x.2) fun o => π o.1 (e.2 o)).surjective z
    exact congrArg (fun w : (Σ y : (Σ R, Φ R), Fin ((replicateGraph G Φ).mult x e y)) =>
      (⟨w.1.1, π w.1.1 w.1.2⟩ : Σ R, Ψ R))
      (congrArg (occEquiv x.2 e.2)
        (Equiv.symm_apply_apply (occEquiv (π x.1 x.2) fun o => π o.1 (e.2 o)) o))

/-- The rule map of forgetting some of the values. -/
@[simp]
theorem mapValuesCoarsening_vmap (π : ∀ R, Φ R → Ψ R) (x : Σ R, Φ R) :
    (mapValuesCoarsening G π).vmap x = ⟨x.1, π x.1 x.2⟩ := rfl

/-- **Forgetting some of the values and then the kept ones is forgetting all of them.** -/
theorem mapValuesCoarsening_comp_eraseCoarsening (π : ∀ R, Φ R → Ψ R) :
    (mapValuesCoarsening G π).comp (eraseCoarsening G Ψ) = eraseCoarsening G Φ := by
  have h : ∀ (x : Σ R, Φ R) (e : (replicateGraph G Φ).Production x),
      (occEquiv (π x.1 x.2) fun o => π o.1 (e.2 o)).trans
        ((occEquiv (π x.1 x.2) fun o => π o.1 (e.2 o)).symm.trans (occEquiv x.2 e.2)) =
        occEquiv x.2 e.2 := fun x e => by
    rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  unfold Coarsening.comp eraseCoarsening mapValuesCoarsening
  congr 1
  funext x e
  exact h x e

/-- **Forgetting some of the values keeps the derivation of `G`**: a derivation of the annotation by
`Φ` and its image in the annotation by `Ψ` forget to the same derivation of `G`. -/
theorem eraseValues_forget_mapValuesCoarsening (π : ∀ R, Φ R → Ψ R) {x : Σ R, Φ R}
    (u : (replicateGraph G Φ).Derivation x) :
    eraseValues ((mapValuesCoarsening G π).forget x u) = eraseValues u := by
  have h1 := Coarsening.forget_comp (mapValuesCoarsening G π) (eraseCoarsening G Ψ) x u
  rw [← forget_eraseCoarsening, ← forget_eraseCoarsening u]
  exact h1.symm.trans (eq_of_heq (congr_arg_heq (fun c => c.forget x u)
    (mapValuesCoarsening_comp_eraseCoarsening G π)))

end PartialForgetting

end ReplicatingAnnotation

end PricedGrammars
