/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarCoarsening

/-!
# The nodes of a derivation and their paths

An operation that renames the nodes of a fixed finite family of derivations — a
split giving a node a finer name, a merge a coarser one — changes no derivation's
shape. The states such renamings can produce are therefore, up to the names
themselves, *labellings of a fixed finite set of nodes by a fixed finite
alphabet*. This file supplies the nodes of one derivation and proves that set finite;
the renaming operations and the labellings themselves are not defined here.

A node of a derivation is either its root or a node of one of its children. So
"the parent" is not a field of the type but something to be built: `Node.parent` is
`none` at the root and otherwise the node one step closer to it, and `Node.prod` is
the production a node applies. The
definition is enough: the type of nodes of a derivation is finite by induction on the
derivation.

Each node also carries a *path*: the list, from the root down, of the rule and
production its parent applied and the reference it fills. The path's length is
the node's depth.

## Main definitions

* `Node` — the nodes of a derivation; `Node.rule` — the rule a node carries.
* `Stepdata` — one step of a path: the parent's rule and production and the reference.
* `Node.path`, `Node.depth` — the path from the root and its length.
* `Node.parent` — the node one step closer to the root, `none` at the root;
  `Node.prod` — the production a node applies.
* `nodeEncode`, `nodeDecode` — the encoding of a node of a compound derivation
  used to transport finiteness through the induction.
* `Laps.nodeSubtypeEquiv` — the nodes of a branching derivation meeting a predicate of
  their rule and production, split into the root and the children's.
* `Skeleton.BodyItem`, `Skeleton.BodyItem.ref?`, `Skeleton.BodyItem.fill` —
  one position of the body of a production (a token, or a reference), the reference it names, and
  its token word given a word for every reference.
* `Skeleton.Body`, `Skeleton.Body.fill` — a body of a production (a list of
  positions in which every reference occurs, the references to one rule in increasing index order),
  and the token word obtained by filling every reference.
* `Skeleton.BodyAssignment`, `Skeleton.BodyAssignment.yield`,
  `Skeleton.BodyAssignment.InLanguage` — a body for every production, the ordered yield of
  a complete derivation, and the words some derivation from a rule yields.

## Main results

* `Node.finite` — **a derivation has finitely many nodes**.
* `Node.parent_eq_none_iff_eq_root` — a node has no parent exactly when it is the
  root; `Node.eq_of_mem_parent` — and at most one parent.
* `Node.depth_add_one_eq_of_mem_parent` — every step up the derivation lowers the
  depth by one.
* `Node.exists_eq_child_root_of_parent_eq_root`,
  `Node.exists_eq_child_of_parent_eq_child`, `Node.child_injective`,
  `Node.ref_eq_of_child_root_eq` — the shape of a child of a given node, and the
  injectivity of the child constructor in the node and in the reference.
* `Node.prod_ne_none` — every node applies a production.
* `Node.fst_prod_eq_rule` — the rule a node carries is the rule of the production
  it applies.
* `DerivationNodes.Node.prod_root_eq_some_iff` — the root applies `p` exactly when the
  derivation is `p` applied to children.
* `Skeleton.Body.ref_mem_items` — every reference of a production stands at some position of
  its body.

## Modeling decisions

* **Objects.** A grammar is a `Skeleton` on a finite type of rules; a derivation is a
  complete derivation from a rule, and `Node` is an inductive type (the root, or a node of a child),
  so the parent and the applied production are computed, not stored.
* **Paths read the parent side.** A path step records the parent's rule, its production and the
  reference; the node's own rule is not recorded.
* **Bodies are extra data.** A `Skeleton` carries no tokens and no order of references; a
  body is supplied by a `BodyAssignment` over any token type `T`. The yield is defined by
  structural recursion on the derivation: at a node expanded by `p` the body of `p` is read left
  to right, a token giving itself and a reference giving the yield of the child standing there.

## Scope

The module is purely combinatorial: no charge, share vector or law enters, and it holds on every
`Skeleton` without further hypotheses. Its finiteness result is qualitative — a `Finite`
instance per derivation — and gives no bound on the number of nodes; nothing here is stated
about the nodes of a family of derivations or about labellings of them. The operations that
relabel nodes are not defined here. Bodies and yields are definitions with one membership fact
(`Skeleton.Body.ref_mem_items`): nothing here relates a body assignment to a charge or a share
vector, or says anything about ambiguity.

## Implementation notes

* The path records the parent's rule and production together with the reference, which
  is exactly the data a parent-production feature may read. It does not record the
  node's own rule: that rule is a function of the last step.

## Tags

derivation, node, parent, production, path, finiteness, skeleton
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace DerivationNodes

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.GrammarCoarsening

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The nodes of a derivation**: its root, or a node of one of its children. -/
inductive Node : ∀ {R : V}, G.Derivation R → Type _
  | root : ∀ {R : V} (t : G.Derivation R), Node t
  | child : ∀ {R : V} {p : G.Production R} {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S}
      (S : V) (i : Fin (G.mult R p S)), Node (ch S i) → Node (Derivation.node p ch)

/-- The rule a node carries. -/
def Node.rule : ∀ {R : V} {t : G.Derivation R}, Node t → V
  | R, _, .root _ => R
  | _, _, .child _ _ n => Node.rule n

/-- One step of the path to a node: the parent's rule and production, and the
reference the step takes. -/
abbrev Stepdata (G : Skeleton V) : Type _ :=
  Σ e : Prods G, Σ S : V, Fin (G.mult e.1 e.2 S)

/-- **The path to a node**, from the root down. -/
def Node.path : ∀ {R : V} {t : G.Derivation R}, Node t → List (Stepdata G)
  | _, _, .root _ => []
  | R, _, @Node.child _ _ _ _ p _ S i n => (⟨⟨R, p⟩, ⟨S, i⟩⟩ : Stepdata G) :: n.path

/-- **The depth of a node**: how many steps separate it from the root. -/
def Node.depth : ∀ {R : V} {t : G.Derivation R}, Node t → ℕ
  | _, _, .root _ => 0
  | _, _, .child _ _ n => n.depth + 1

/-! ### The parent of a node, and the production it applies -/

/-- **The parent of a node**: the node one step closer to the root of the derivation, and `none`
at the root itself. -/
def Node.parent : ∀ {R : V} {t : G.Derivation R}, Node t → Option (Node t)
  | _, _, .root _ => none
  | _, _, @Node.child _ _ _ _ p ch S i n =>
      some ((Node.parent n).elim (Node.root (Derivation.node p ch)) (fun m => Node.child S i m))

@[simp] theorem Node.parent_root {R : V} (t : G.Derivation R) :
    (Node.root t).parent = none := rfl

theorem Node.parent_child_root {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} (S : V) (i : Fin (G.mult R p S)) :
    (Node.child S i (Node.root (ch S i))).parent
      = some (Node.root (Derivation.node p ch)) := rfl

theorem Node.parent_child_of_parent_eq_some {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} (S : V) (i : Fin (G.mult R p S))
    {n k : Node (ch S i)} (h : n.parent = some k) :
    (Node.child S i n).parent = some (Node.child S i k) := by
  rw [Node.parent, h]
  rfl

/-- A node has no parent exactly when it is the root. -/
theorem Node.parent_eq_none_iff_eq_root : ∀ {R : V} {t : G.Derivation R} (n : Node t),
    n.parent = none ↔ n = Node.root t
  | _, _, .root _ => by simp
  | _, _, .child _ _ _ => by rw [Node.parent]; simp

/-- **The production a node applies**: the rule it carries together with the production chosen
there. -/
def Node.prod : ∀ {R : V} {t : G.Derivation R}, Node t → Option (Prods G)
  | _, _, .child _ _ n => Node.prod n
  | R, t, .root _ =>
      match t with
      | .node p _ => some ⟨R, p⟩

@[simp] theorem Node.prod_child {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} (S : V) (i : Fin (G.mult R p S))
    (n : Node (ch S i)) : (Node.child S i n).prod = n.prod := rfl

@[simp] theorem Node.prod_root_node {R : V} (p : G.Production R)
    (ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S) :
    (Node.root (Derivation.node p ch)).prod = some ⟨R, p⟩ := rfl

/-- Every node of a derivation applies a production. -/
theorem Node.prod_ne_none {R : V} {t : G.Derivation R} (n : Node t) :
    n.prod ≠ none := by
  induction n with
  | root t => cases t with | node p ch => simp
  | child S i n₀ ih => simpa using ih

/-- Every step up the derivation lowers the depth by one. -/
theorem Node.depth_add_one_eq_of_mem_parent : ∀ {R : V} {t : G.Derivation R} (n m : Node t),
    m ∈ n.parent → m.depth + 1 = n.depth
  | _, _, .root _, m, hm => by simp at hm
  | _, _, @Node.child _ _ _ _ p ch S i n, m, hm => by
      rw [Node.parent] at hm
      rcases hn : n.parent with _ | k
      · rw [hn] at hm
        simp only [Option.elim, Option.mem_def, Option.some.injEq] at hm
        subst hm
        have : n = Node.root (ch S i) := (Node.parent_eq_none_iff_eq_root n).mp hn
        subst this
        rfl
      · rw [hn] at hm
        simp only [Option.elim, Option.mem_def, Option.some.injEq] at hm
        subst hm
        have := Node.depth_add_one_eq_of_mem_parent n k (by rw [hn]; rfl)
        simpa [Node.depth] using this

/-- A child of the root of a derivation sits at one of its references and is the root of the
derivation there. -/
theorem Node.exists_eq_child_root_of_parent_eq_root {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} {m : Node (Derivation.node p ch)}
    (h : m.parent = some (Node.root (Derivation.node p ch))) :
    ∃ (S : V) (i : Fin (G.mult R p S)), m = Node.child S i (Node.root (ch S i)) := by
  cases m with
  | root _ => simp at h
  | child S i n =>
      refine ⟨S, i, ?_⟩
      rw [Node.parent] at h
      rcases hn : n.parent with _ | k
      · have : n = Node.root (ch S i) := (Node.parent_eq_none_iff_eq_root n).mp hn
        subst this
        rfl
      · rw [hn] at h
        simp at h

/-- Below the root, a child of a node sits at the same reference as that node. -/
theorem Node.exists_eq_child_of_parent_eq_child {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} (S : V) (i : Fin (G.mult R p S))
    {n : Node (ch S i)} {m : Node (Derivation.node p ch)}
    (h : m.parent = some (Node.child S i n)) :
    ∃ k : Node (ch S i), k.parent = some n ∧ m = Node.child S i k := by
  cases m with
  | root _ => simp at h
  | child S' i' m₀ =>
      rw [Node.parent] at h
      rcases hm : m₀.parent with _ | k
      · rw [hm] at h
        simp at h
      · rw [hm] at h
        simp only [Option.elim, Option.some.injEq] at h
        injection h with _ _ _ hS hi hk
        subst hS
        have hi' : i' = i := eq_of_heq hi
        subst hi'
        have hk' : k = n := eq_of_heq hk
        subst hk'
        exact ⟨m₀, hm, rfl⟩

/-- Two parents of the same node coincide: a node has at most one parent. -/
theorem Node.eq_of_mem_parent {R : V} {t : G.Derivation R} {n m k : Node t}
    (hm : m ∈ n.parent) (hk : k ∈ n.parent) : m = k :=
  Option.some_inj.mp ((Option.mem_def.mp hm).symm.trans (Option.mem_def.mp hk))

/-- **The child constructor is injective in the node.** At a fixed reference `⟨S, i⟩` of the
production `p`, two nodes of the sub-derivation there that give the same node of `p` applied to the
children are equal. -/
theorem Node.child_injective {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} (S : V) (i : Fin (G.mult R p S)) :
    Function.Injective (Node.child (p := p) (ch := ch) S i) := by
  intro a b h
  injection h

/-- **A child root determines its reference.** If the roots of the sub-derivations at the references
`⟨S, i⟩` and `⟨S', i'⟩` of the production `p` give the same node of `p` applied to the children,
then the two references are equal. -/
theorem Node.ref_eq_of_child_root_eq {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} {S S' : V}
    {i : Fin (G.mult R p S)} {i' : Fin (G.mult R p S')}
    (h : Node.child S i (Node.root (ch S i)) = Node.child S' i' (Node.root (ch S' i'))) :
    (⟨S, i⟩ : Σ S : V, Fin (G.mult R p S)) = ⟨S', i'⟩ := by
  injection h with _ _ _ hS hi _
  subst hS
  have hi' : i = i' := eq_of_heq hi
  subst hi'
  rfl

/-- The rule a node carries is the rule of the production it applies. -/
theorem Node.fst_prod_eq_rule (G : Skeleton V) :
    ∀ {R : V} {t : G.Derivation R} (n : Node t) (e : Prods G),
      n.prod = some e → e.1 = n.rule := by
  intro R t n
  induction n with
  | root t =>
      cases t with
      | node p ch =>
          intro e he
          simp only [Node.prod_root_node, Option.some.injEq] at he
          exact congrArg Sigma.fst he.symm
  | child S i n₀ ih => intro e he; exact ih e he

/-! ### A derivation has finitely many nodes -/

/-- The encoding of a node of a branching derivation: the root, or a reference
together with a node of the derivation there. -/
def nodeEncode {R : V} {p : G.Production R} {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} :
    Node (Derivation.node p ch) →
      Option (Σ x : (Σ S : V, Fin (G.mult R p S)), Node (ch x.1 x.2))
  | .root _ => none
  | .child S i n => some ⟨⟨S, i⟩, n⟩

/-- The decoding, which is a left inverse of the encoding. -/
def nodeDecode {R : V} {p : G.Production R} {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} :
    Option (Σ x : (Σ S : V, Fin (G.mult R p S)), Node (ch x.1 x.2)) →
      Node (Derivation.node p ch)
  | none => .root _
  | some ⟨⟨S, i⟩, n⟩ => .child S i n

/-- `nodeDecode` is a left inverse of `nodeEncode`. -/
theorem nodeDecode_encode {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S}
    (n : Node (Derivation.node p ch)) : nodeDecode (nodeEncode n) = n := by
  cases n with
  | root _ => rfl
  | child S i m => rfl

/-- `nodeEncode` is injective, which is what transports finiteness of the nodes
through the induction on the derivation. -/
theorem nodeEncode_injective {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} :
    Function.Injective (nodeEncode (p := p) (ch := ch)) :=
  Function.LeftInverse.injective nodeDecode_encode

/-- **A derivation has finitely many nodes.** -/
theorem Node.finite : ∀ {R : V} (t : G.Derivation R), Finite (Node t) := by
  intro R t
  induction t with
  | @node R₀ p ch ih =>
      have : ∀ x : Σ S : V, Fin (G.mult R₀ p S), Finite (Node (ch x.1 x.2)) :=
        fun x => ih x.1 x.2
      exact Finite.of_injective _ (nodeEncode_injective (p := p) (ch := ch))

variable {s : V}

end DerivationNodes

section

open PricedGrammars.Skeleton PricedGrammars.DerivationNodes
open scoped ENNReal
variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The nodes of a branching derivation satisfying a predicate of their rule and production are
the root, when it does, and those of the children that do. -/
def Laps.nodeSubtypeEquiv {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    (pr : V → Option (Σ T, G.Production T) → Prop) :
    {n : Node (Derivation.node p ch) // pr n.rule n.prod} ≃
      {_u : Unit // pr R (some ⟨R, p⟩)} ⊕
        Σ o : Σ S, Fin (G.mult R p S), {n : Node (ch o.1 o.2) // pr n.rule n.prod} where
  toFun n := match n with
    | ⟨.root _, h⟩ => .inl ⟨(), h⟩
    | ⟨.child S i n, h⟩ => .inr ⟨⟨S, i⟩, ⟨n, h⟩⟩
  invFun x := match x with
    | .inl ⟨_, h⟩ => ⟨.root _, h⟩
    | .inr ⟨⟨S, i⟩, ⟨n, h⟩⟩ => ⟨.child S i n, h⟩
  left_inv n := by
    rcases n with ⟨n, h⟩
    cases n <;> rfl
  right_inv x := by
    rcases x with ⟨⟨⟩, h⟩ | ⟨⟨S, i⟩, ⟨n, h⟩⟩ <;> rfl

open PricedGrammars.GrammarCoarsening in
/-- A node determines its children, once its production is known. -/
theorem Skeleton.node_children_inj {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V} (q : G.Production R)
    {f g : (S : V) → Fin (G.mult R q S) → G.Derivation S}
    (h : PricedGrammars.Skeleton.Derivation.node q f
        = PricedGrammars.Skeleton.Derivation.node q g) :
    f = g := by
  injection h with _ hch

end

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {T : Type*}

/-! ### Production bodies and the ordered yield -/

/-- **A position of a body** of the production `p` of `R`: a token, or a reference `⟨S, k⟩` of
`p` (the `k`-th one to the rule `S`, counted from `0`). -/
inductive BodyItem (G : Skeleton V) (T : Type*) {R : V} (p : G.Production R)
  | token (a : T)
  | ref (x : Σ S : V, Fin (G.mult R p S))

namespace BodyItem

variable {R : V} {p : G.Production R}

/-- The reference named by a position, if it names one. -/
def ref? : G.BodyItem T p → Option (Σ S : V, Fin (G.mult R p S))
  | token _ => none
  | ref x => some x

/-- The token word of a position, given a token word for every reference. -/
def fill (f : ∀ S, Fin (G.mult R p S) → List T) : G.BodyItem T p → List T
  | token a => [a]
  | ref x => f x.1 x.2

end BodyItem

/-- **A body of the production `p` of `R`**: the positions of the word `p` expands to, in order.
Every reference of `p` occurs among them, and the references to one rule occur in increasing index
order, so the `k`-th reference to the rule `S`, read left to right and counted from `0`, is
`⟨S, k⟩`. -/
structure Body (G : Skeleton V) (T : Type*) {R : V} (p : G.Production R) where
  /-- The positions of the body, left to right. -/
  items : List (G.BodyItem T p)
  /-- Every reference occurs in the body. -/
  mem_refs : ∀ x : Σ S : V, Fin (G.mult R p S), x ∈ items.filterMap BodyItem.ref?
  /-- Two references to the same rule occur in increasing index order. -/
  ordered : (items.filterMap BodyItem.ref?).Pairwise fun x y => x.1 = y.1 → (x.2 : ℕ) < y.2

namespace Body

variable {R : V} {p : G.Production R}

/-- **Filling a body**: the token word read left to right, a token giving itself and a reference
`⟨S, k⟩` giving the word `f S k`. -/
def fill (b : G.Body T p) (f : ∀ S, Fin (G.mult R p S) → List T) : List T :=
  b.items.flatMap (BodyItem.fill f)

end Body

/-- **A body assignment** over the token type `T`: a body for every production of the grammar. -/
structure BodyAssignment (G : Skeleton V) (T : Type*) where
  /-- The body of each production. -/
  body : ∀ {R : V} (p : G.Production R), G.Body T p

namespace BodyAssignment

variable (β : G.BodyAssignment T)

/-- **The ordered yield** of a complete derivation: at a node expanded by `p`, the body of `p` read
left to right, each reference replaced by the yield of the child standing there. -/
def yield : {R : V} → G.Derivation R → List T
  | _, .node p ch => (β.body p).fill fun S i => yield (ch S i)

/-- A token word is **in the language** of `s` when some complete derivation from `s` yields it. -/
def InLanguage (s : V) (w : List T) : Prop :=
  ∃ τ : G.Derivation s, β.yield τ = w

end BodyAssignment

end Skeleton

section

open PricedGrammars.DerivationNodes PricedGrammars.Skeleton
open scoped ENNReal
variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The root applies `p` exactly on the event that the derivation is `p` applied to children.** -/
theorem DerivationNodes.Node.prod_root_eq_some_iff {R : V} (σ : G.Derivation R)
    (p : G.Production R) :
    (Node.root σ).prod = some ⟨R, p⟩ ↔ ∃ ch, σ = Derivation.node p ch := by
  cases σ with
  | node q ch =>
      simp only [Node.prod_root_node, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and,
        Derivation.node.injEq]
      constructor
      · rintro rfl; exact ⟨ch, rfl, HEq.rfl⟩
      · rintro ⟨_, rfl, _⟩; rfl

/-- Every reference of `p` stands at some position of its body. -/
theorem Skeleton.Body.ref_mem_items {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {T : Type*} {R : V} {p : G.Production R} (b : G.Body T p) (x : (S : V) × Fin (G.mult R p S)) :
    PricedGrammars.Skeleton.BodyItem.ref x ∈ b.items := by
  obtain ⟨y, hy, hyx⟩ := List.mem_filterMap.1 (b.mem_refs x)
  cases y with
  | token a => exact absurd hyx (by simp [BodyItem.ref?])
  | ref z =>
    simp only [BodyItem.ref?, Option.some.injEq] at hyx
    exact hyx ▸ hy

end

end PricedGrammars
