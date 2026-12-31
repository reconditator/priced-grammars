/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Entropy.ResidualLedger

/-!
# Coarsening morphisms of grammars, and the derivations they carry

A *coarsening* is an arrow from a fine grammar to a coarse one. The data is small and
entirely structural.

* a map `vmap` from fine rules to coarse rules;
* for each fine rule, a map `emap` from its productions to the productions of its
  image;
* for each fine production, a bijection `ref` between the references of its
  coarse image and its own references, matching each fine reference's rule to the
  coarse reference's rule (`ref_fst`).

The bijection on references is what makes the arrow act on *derivations*: a fine
derivation is relabelled node by node, and `Coarsening.forget` is that relabelling. The
refinement of a grammar by a labelling of references coarsens back to it
(`SplitGrammar.refineCoarsening`, `SplitGrammar.splitCoarsening`), and a grammar coarsens to
its quotient by a class map on rules (`QuotientGrammar.quotientCoarsening`).

## Main definitions

* `Coarsening` — the arrow: a rule map, per-rule production maps, and a
  bijection on references.
* `Prods` — the productions of a grammar gathered into one type.
* `fiberFinEquiv` — a finite type as the sum of the fibers of a labelling, each presented
  by its cardinality (`label_fiberFinEquiv_symm`: the inverse lands in its fiber).
* `relabel` — transport of a derivation along an equality of root rules.
* `Coarsening.forget` — the action of a coarsening on complete derivations.
* `Coarsening.imgProd`, `Coarsening.prodFiber`, `Coarsening.ruleFiber` — the image of a
  production and the fibers of the arrow.
* `Coarsening.comp` — composition of coarsenings.
* `Coarsening.productionEquivOfEq` — the production bijection of a coarsening with bijective
  production
  maps, read at any name of the image rule.
* `Skeleton.refCast` — the correspondence of the references of two equal productions.

## Main results

* `Coarsening`, `Coarsening.forget` — the arrow and its action on complete derivations.
* `Coarsening.prodCount_forget`, `Coarsening.visitCount_forget` — **node-by-node count
  aggregation**: a coarse production is used by the image exactly as often as the fine
  productions over it are used by the derivation, and likewise for rules; no hypothesis.
* `Coarsening.forget_inj` — **the annotation is recoverable when the rows are**: if every
  fine rule's production map is injective then `Coarsening.forget` is injective. This is the
  downward reconstruction — the root's rule is known, a rule plus the coarse
  production determines the fine production, and the reference bijection then names
  the children's fine rules.
* `Coarsening.comp` — coarsenings compose; `Coarsening.forget_comp` — forgetting along a
  composite `d.comp c` is forgetting along `d`, then along `c`; no hypothesis.
* `Coarsening.forget_node_child_eq` — two nodes applying the same fine production with equal
  images have children with equal images, reference by reference;
  `Coarsening.relabel_forget_relabel` — transporting a derivation, taking its image and
  transporting the image is transporting the image once.
* `Coarsening.sigma_productionEquivOfEq` — for a coarsening with bijective production maps, the
  production bijection read at a name of the image rule is the image production;
  `Skeleton.refCast_fst` — the correspondence keeps each reference's rule.
* `Coarsening.sum_prodFiber_eq_sum_ruleFiber` — a sum over the fine productions above a coarse
  production `e` is the sum over the fine rules above `e`'s rule of the sum over their productions
  whose image is `e`; no hypothesis.

## Modeling decisions

* **Objects.** Grammars are `Skeleton`s on finite rule types; derivations are the finite trees
  `Skeleton.Derivation`. A `Coarsening` is purely structural data — no charge, share vector or
  law is part of it.
* **Orientation.** Arrows go from the fine grammar to the coarse one; a split is read through the
  annotation bijection back to the grammar it split.
* **Composites.** The rule map of `Coarsening.comp` is definitionally the composite of the rule
  maps (`Coarsening.comp_vmap`), so both sides of `Coarsening.forget_comp` live in the same type
  and the statement needs no transport.

## Scope

The counting statements are unconditional; injectivity of `Coarsening.forget` needs every
production map injective. No law on derivations is pushed forward here, and no expectation or
entropy statement is made. No statement relates a coarsening to the charges, solved charges or
pricing output of either grammar.

## Implementation notes

* The fine grammar is the primitive and the coarse grammar its image. That
  orientation is uniform: for a merge it is the natural one directly, and for a
  split it is the natural one read through the inverse of the
  annotation bijection, which the injectivity statement supplies.
* `relabel` transports a derivation along an equality of root rules. It appears
  only because `ref` matches rules propositionally rather than definitionally;
  `Coarsening.relabel_forget_relabel` carries it through `Coarsening.forget`.

## Tags

coarsening, grammar morphism, derivation, count aggregation
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace GrammarCoarsening

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.ResidualLedger

variable {V V' V'' : Type*} [Fintype V] [Fintype V'] [Fintype V'']

/-! ### Transporting a derivation along an equality of rules -/

/-- Transport a complete derivation along an equality of its root rule. -/
def relabel {G : Skeleton V} {U S : V} (h : U = S) (t : G.Derivation U) :
    G.Derivation S := h ▸ t

/-- Relabelling along `rfl` is the identity. -/
@[simp] theorem relabel_rfl {G : Skeleton V} {U : V} (t : G.Derivation U) :
    relabel (rfl : U = U) t = t := rfl

/-- Relabelling is injective. -/
theorem relabel_inj {G : Skeleton V} {U S : V} (h : U = S)
    {a b : G.Derivation U} (hab : relabel h a = relabel h b) : a = b := by
  subst h; exact hab

/-- Relabelling twice is relabelling along the composite equality. -/
theorem relabel_relabel {G : Skeleton V} {U S T : V} (h : U = S) (h' : S = T)
    (t : G.Derivation U) : relabel h' (relabel h t) = relabel (h.trans h') t := by
  subst h; subst h'; rfl

/-- Production counts are invariant under relabelling. -/
@[simp] theorem prodCount_relabel (G : Skeleton V) {U S : V} (h : U = S)
    (t : G.Derivation U) {T : V} (q : G.Production T) :
    prodCount G q (relabel h t) = prodCount G q t := by
  subst h; rfl

/-- Visit counts are invariant under relabelling. -/
@[simp] theorem visitCount_relabel (G : Skeleton V) {U S : V} (h : U = S)
    (t : G.Derivation U) (X : V) :
    visitCount G X (relabel h t) = visitCount G X t := by
  subst h; rfl

/-! ### Counting the fibers of a labelling -/

/-- **A finite type is the sum of the fibers of any labelling**, each fiber
presented by its cardinality. The quotient of a grammar by a class map on rules
(`QuotientGrammar`) builds its reference bijections from this equivalence. -/
noncomputable def fiberFinEquiv {α : Type*} [Fintype α] {β : Type*} [DecidableEq β]
    (L : α → β) : α ≃ Σ b : β, Fin (Fintype.card {a : α // L a = b}) :=
  (Equiv.sigmaFiberEquiv L).symm.trans (Equiv.sigmaCongrRight fun _ => Fintype.equivFin _)

/-- The first component of `fiberFinEquiv` is the label. -/
@[simp] theorem fiberFinEquiv_fst {α : Type*} [Fintype α] {β : Type*} [DecidableEq β]
    (L : α → β) (a : α) : (fiberFinEquiv L a).1 = L a := rfl

/-- The inverse of `fiberFinEquiv` lands in the fiber it is indexed by. -/
theorem label_fiberFinEquiv_symm {α : Type*} [Fintype α] {β : Type*} [DecidableEq β]
    (L : α → β) (y : Σ b : β, Fin (Fintype.card {a : α // L a = b})) :
    L ((fiberFinEquiv L).symm y) = y.1 := by
  rw [← fiberFinEquiv_fst L, Equiv.apply_symm_apply]

/-! ### The arrow -/

/-- The productions of a grammar, gathered into a single type. -/
abbrev Prods (G : Skeleton V) : Type _ := Σ R : V, G.Production R

/-- A **coarsening** of a fine grammar to a coarse one: a map on rules, a map on each rule's
productions, and for every fine production, a bijection between the references of its image and its
own references, respecting rules. -/
structure Coarsening (G' : Skeleton V') (G : Skeleton V) where
  /-- The image of a fine rule. -/
  vmap : V' → V
  /-- The image of a fine production. -/
  emap : ∀ R' : V', G'.Production R' → G.Production (vmap R')
  /-- The references of a fine production's image correspond one for one to its own references. -/
  ref : ∀ (R' : V') (p' : G'.Production R'),
    (Σ S : V, Fin (G.mult (vmap R') (emap R' p') S)) ≃ Σ S' : V', Fin (G'.mult R' p' S')
  /-- The rule map carries a fine reference's rule to the rule of the coarse reference it
corresponds to. -/
  ref_fst : ∀ (R' : V') (p' : G'.Production R')
      (x : Σ S : V, Fin (G.mult (vmap R') (emap R' p') S)), vmap (ref R' p' x).1 = x.1

variable {G : Skeleton V} {G' : Skeleton V'} {G'' : Skeleton V''}

namespace Coarsening

/-- The image of a fine production, as an element of the coarse production type. -/
def imgProd (c : Coarsening G' G) (e' : Prods G') : Prods G :=
  ⟨c.vmap e'.1, c.emap e'.1 e'.2⟩

/-- **The image of a fine derivation**: relabel every node by the image of its rule
and of its production, and place its children at the corresponding coarse references. -/
def forget (c : Coarsening G' G) :
    ∀ (R' : V'), G'.Derivation R' → G.Derivation (c.vmap R')
  | R', .node p' ch' => .node (c.emap R' p') fun S i =>
      relabel (c.ref_fst R' p' ⟨S, i⟩)
        (forget c (c.ref R' p' ⟨S, i⟩).1 (ch' (c.ref R' p' ⟨S, i⟩).1 (c.ref R' p' ⟨S, i⟩).2))

/-- `forget` at a node applies `emap` and recurses through the reference bijection. -/
theorem forget_node (c : Coarsening G' G) {R' : V'} (p' : G'.Production R')
    (ch' : ∀ S' : V', Fin (G'.mult R' p' S') → G'.Derivation S') :
    forget c R' (.node p' ch')
      = .node (c.emap R' p') fun S i =>
          relabel (c.ref_fst R' p' ⟨S, i⟩)
            (forget c (c.ref R' p' ⟨S, i⟩).1
              (ch' (c.ref R' p' ⟨S, i⟩).1 (c.ref R' p' ⟨S, i⟩).2)) := rfl

/-! ### The fibers of a coarsening -/

open scoped Classical in
/-- The fine productions lying over a coarse production. -/
noncomputable def prodFiber (c : Coarsening G' G) (e : Prods G) : Finset (Prods G') :=
  Finset.univ.filter fun e' => imgProd c e' = e

open scoped Classical in
/-- The fine rules lying over a coarse rule. -/
noncomputable def ruleFiber (c : Coarsening G' G) (S : V) : Finset V' :=
  Finset.univ.filter fun S' => c.vmap S' = S

/-- Membership in a production fiber is `imgProd`-equality. -/
@[simp] theorem mem_prodFiber (c : Coarsening G' G) (e : Prods G) (e' : Prods G') :
    e' ∈ prodFiber c e ↔ imgProd c e' = e := by
  classical simp [prodFiber]

/-- Membership in a rule fiber is `vmap`-equality. -/
@[simp] theorem mem_ruleFiber (c : Coarsening G' G) (S : V) (S' : V') :
    S' ∈ ruleFiber c S ↔ c.vmap S' = S := by
  classical simp [ruleFiber]

/-! ### Node-by-node count aggregation -/

/-- **Production counts aggregate over fibers.** The image of a derivation uses a
coarse production exactly as often as the derivation uses the fine productions over
it. The induction is over nodes, so no property of the tree shape enters. -/
theorem prodCount_forget (c : Coarsening G' G) (e : Prods G) :
    ∀ {R' : V'} (t' : G'.Derivation R'),
      prodCount G e.2 (forget c R' t') = ∑ e' ∈ prodFiber c e, prodCount G' e'.2 t' := by
  classical
  intro R' t'
  induction t' with
  | @node R₀ p' ch' ih =>
      rw [forget_node, prodCount]
      have hchild : ∀ x : Σ S : V, Fin (G.mult (c.vmap R₀) (c.emap R₀ p') S),
          prodCount G e.2
              (relabel (c.ref_fst R₀ p' x)
                (forget c (c.ref R₀ p' x).1 (ch' (c.ref R₀ p' x).1 (c.ref R₀ p' x).2)))
            = ∑ e' ∈ prodFiber c e,
                prodCount G' e'.2 (ch' (c.ref R₀ p' x).1 (c.ref R₀ p' x).2) := by
        intro x
        rw [prodCount_relabel, ih (c.ref R₀ p' x).1 (c.ref R₀ p' x).2]
      rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hchild x]
      have hre : ∑ x : Σ S : V, Fin (G.mult (c.vmap R₀) (c.emap R₀ p') S),
            ∑ e' ∈ prodFiber c e,
              prodCount G' e'.2 (ch' (c.ref R₀ p' x).1 (c.ref R₀ p' x).2)
          = ∑ y : Σ S' : V', Fin (G'.mult R₀ p' S'),
              ∑ e' ∈ prodFiber c e, prodCount G' e'.2 (ch' y.1 y.2) :=
        Equiv.sum_comp (c.ref R₀ p')
          (fun y => ∑ e' ∈ prodFiber c e, prodCount G' e'.2 (ch' y.1 y.2))
      rw [hre, Finset.sum_comm]
      have hrhs : ∀ e' ∈ prodFiber c e,
          prodCount G' e'.2 (.node p' ch')
            = (if (⟨R₀, p'⟩ : Prods G') = e' then 1 else 0)
              + ∑ y : Σ S' : V', Fin (G'.mult R₀ p' S'), prodCount G' e'.2 (ch' y.1 y.2) := by
        intro e' _
        rw [prodCount]
      rw [Finset.sum_congr rfl hrhs, Finset.sum_add_distrib]
      congr 1
      by_cases hmem : imgProd c (⟨R₀, p'⟩ : Prods G') = e
      · have hzero : ∀ e' ∈ prodFiber c e, e' ≠ (⟨R₀, p'⟩ : Prods G') →
            (if (⟨R₀, p'⟩ : Prods G') = e' then (1 : ℕ) else 0) = 0 :=
          fun e' _ hne => if_neg fun hcon => hne hcon.symm
        rw [Finset.sum_eq_single_of_mem (⟨R₀, p'⟩ : Prods G')
          ((mem_prodFiber c e _).mpr hmem) hzero, if_pos rfl]
        exact if_pos hmem
      · rw [Finset.sum_eq_zero fun e' he' => if_neg fun hcon => hmem
          (by rw [hcon]; exact (mem_prodFiber c e e').mp he')]
        exact if_neg hmem

/-- **Visit counts aggregate over fibers.** The image of a derivation visits a
coarse rule exactly as often as the derivation visits the fine rules over it. -/
theorem visitCount_forget (c : Coarsening G' G) (S : V) :
    ∀ {R' : V'} (t' : G'.Derivation R'),
      visitCount G S (forget c R' t') = ∑ S' ∈ ruleFiber c S, visitCount G' S' t' := by
  classical
  intro R' t'
  induction t' with
  | @node R₀ p' ch' ih =>
      rw [forget_node, visitCount]
      have hchild : ∀ x : Σ T : V, Fin (G.mult (c.vmap R₀) (c.emap R₀ p') T),
          visitCount G S
              (relabel (c.ref_fst R₀ p' x)
                (forget c (c.ref R₀ p' x).1 (ch' (c.ref R₀ p' x).1 (c.ref R₀ p' x).2)))
            = ∑ S' ∈ ruleFiber c S,
                visitCount G' S' (ch' (c.ref R₀ p' x).1 (c.ref R₀ p' x).2) := by
        intro x
        rw [visitCount_relabel, ih (c.ref R₀ p' x).1 (c.ref R₀ p' x).2]
      rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hchild x]
      have hre : ∑ x : Σ T : V, Fin (G.mult (c.vmap R₀) (c.emap R₀ p') T),
            ∑ S' ∈ ruleFiber c S, visitCount G' S' (ch' (c.ref R₀ p' x).1 (c.ref R₀ p' x).2)
          = ∑ y : Σ S' : V', Fin (G'.mult R₀ p' S'),
              ∑ S' ∈ ruleFiber c S, visitCount G' S' (ch' y.1 y.2) :=
        Equiv.sum_comp (c.ref R₀ p')
          (fun y => ∑ S' ∈ ruleFiber c S, visitCount G' S' (ch' y.1 y.2))
      rw [hre, Finset.sum_comm]
      have hrhs : ∀ S' ∈ ruleFiber c S,
          visitCount G' S' (.node p' ch')
            = (if S' = R₀ then 1 else 0)
              + ∑ y : Σ U' : V', Fin (G'.mult R₀ p' U'), visitCount G' S' (ch' y.1 y.2) := by
        intro S' _
        rw [visitCount]
      rw [Finset.sum_congr rfl hrhs, Finset.sum_add_distrib]
      congr 1
      by_cases hmem : c.vmap R₀ = S
      · have hzero : ∀ S' ∈ ruleFiber c S, S' ≠ R₀ →
            (if S' = R₀ then (1 : ℕ) else 0) = 0 := fun S' _ hne => if_neg hne
        rw [Finset.sum_eq_single_of_mem R₀ ((mem_ruleFiber c S R₀).mpr hmem) hzero, if_pos rfl]
        exact if_pos hmem.symm
      · rw [Finset.sum_eq_zero fun S' hS' => if_neg fun hcon => hmem
          (by rw [← hcon]; exact (mem_ruleFiber c S S').mp hS')]
        exact if_neg fun hcon => hmem hcon.symm

/-! ### Recovering the fine derivation -/

/-- **Row-injectivity reconstructs the fine derivation.** If every fine rule's
production map is injective, the image determines the derivation: the root's rule
is given, its rule and the coarse production determine the fine production, and
the reference bijection then names the fine rule of each child. -/
theorem forget_inj (c : Coarsening G' G) (hemap : ∀ R' : V', Function.Injective (c.emap R')) :
    ∀ {R' : V'} (t₁ t₂ : G'.Derivation R'),
      forget c R' t₁ = forget c R' t₂ → t₁ = t₂ := by
  intro R' t₁
  induction t₁ with
  | @node R₀ p₁ ch₁ ih =>
      intro t₂ heq
      cases t₂ with
      | node p₂ ch₂ =>
          rw [forget_node, forget_node] at heq
          obtain ⟨hp, hch⟩ := Derivation.node.inj heq
          have hp' : p₁ = p₂ := hemap R₀ hp
          subst hp'
          have hch' :
              (fun (S : V) (i : Fin (G.mult (c.vmap R₀) (c.emap R₀ p₁) S)) =>
                relabel (c.ref_fst R₀ p₁ ⟨S, i⟩)
                  (forget c (c.ref R₀ p₁ ⟨S, i⟩).1
                    (ch₁ (c.ref R₀ p₁ ⟨S, i⟩).1 (c.ref R₀ p₁ ⟨S, i⟩).2)))
                = fun (S : V) (i : Fin (G.mult (c.vmap R₀) (c.emap R₀ p₁) S)) =>
                    relabel (c.ref_fst R₀ p₁ ⟨S, i⟩)
                      (forget c (c.ref R₀ p₁ ⟨S, i⟩).1
                        (ch₂ (c.ref R₀ p₁ ⟨S, i⟩).1 (c.ref R₀ p₁ ⟨S, i⟩).2)) :=
            eq_of_heq hch
          have hstep : ∀ x : Σ S : V, Fin (G.mult (c.vmap R₀) (c.emap R₀ p₁) S),
              forget c (c.ref R₀ p₁ x).1 (ch₁ (c.ref R₀ p₁ x).1 (c.ref R₀ p₁ x).2)
                = forget c (c.ref R₀ p₁ x).1 (ch₂ (c.ref R₀ p₁ x).1 (c.ref R₀ p₁ x).2) :=
            fun x => relabel_inj _ (congrFun (congrFun hch' x.1) x.2)
          have href : ∀ y : Σ S' : V', Fin (G'.mult R₀ p₁ S'),
              forget c y.1 (ch₁ y.1 y.2) = forget c y.1 (ch₂ y.1 y.2) := by
            intro y
            have hx := hstep ((c.ref R₀ p₁).symm y)
            rwa [Equiv.apply_symm_apply] at hx
          have hchfun : ch₁ = ch₂ := by
            funext S' j
            exact ih S' j (ch₂ S' j) (href ⟨S', j⟩)
          rw [hchfun]

variable {s' : V'}

/-! ### Composition -/

/-- **Coarsenings compose.** -/
def comp (d : Coarsening G'' G') (c : Coarsening G' G) : Coarsening G'' G where
  vmap := fun R'' => c.vmap (d.vmap R'')
  emap := fun R'' p'' => c.emap (d.vmap R'') (d.emap R'' p'')
  ref := fun R'' p'' => (c.ref (d.vmap R'') (d.emap R'' p'')).trans (d.ref R'' p'')
  ref_fst := fun R'' p'' x => by
    rw [Equiv.trans_apply, d.ref_fst, c.ref_fst]

/-- The rule map of a composite coarsening is the composite of the rule maps. -/
@[simp] theorem comp_vmap (d : Coarsening G'' G') (c : Coarsening G' G) (R'' : V'') :
    (comp d c).vmap R'' = c.vmap (d.vmap R'') := rfl

/-- **Equal images of two nodes with the same production have equal images of every child**:
the image of a node places the image of each fine child at the coarse reference the coarsening
matches with it, so equal images force equal images child by child. -/
theorem forget_node_child_eq {V V' : Type} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G) {R' : V'} (p' : G'.Production
        R')
    (ch ch' : (S' : V') → Fin (G'.mult R' p' S') → G'.Derivation S')
    (h : c.forget R' (PricedGrammars.Skeleton.Derivation.node p' ch) =
      c.forget R' (PricedGrammars.Skeleton.Derivation.node p' ch'))
    (a : (S' : V') × Fin (G'.mult R' p' S')) :
    c.forget a.fst (ch a.fst a.snd) = c.forget a.fst (ch' a.fst a.snd) := by
  rw [forget_node, forget_node] at h
  obtain ⟨-, hch⟩ := Skeleton.Derivation.node.inj h
  have hf := eq_of_heq hch
  have key : ∀ b, c.forget (c.ref R' p' b).1 (ch (c.ref R' p' b).1 (c.ref R' p' b).2)
      = c.forget (c.ref R' p' b).1 (ch' (c.ref R' p' b).1 (c.ref R' p' b).2) := fun b =>
    relabel_inj _ (congrFun (congrFun hf b.1) b.2)
  have := key ((c.ref R' p').symm a)
  rwa [Equiv.apply_symm_apply] at this

/-- Transporting a fine derivation, taking its image and transporting the image is transporting
the image once. -/
theorem relabel_forget_relabel {V V' : Type} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G) {U S : V'} (h : U = S)
    (t : G'.Derivation U) {T : V} (h' : c.vmap S = T) :
    PricedGrammars.GrammarCoarsening.relabel h' (c.forget S
    (PricedGrammars.GrammarCoarsening.relabel h t)) =
    PricedGrammars.GrammarCoarsening.relabel (Eq.trans (congrArg c.vmap h) h') (c.forget U
    t) := by
  subst h; rfl

/-- The production bijection of a coarsening `c` with bijective production maps at a rule `R`,
onto the productions of any rule `A` equal to the image of `R`. -/
noncomputable def productionEquivOfEq {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G G')
    (hc : ∀ (R : V), Function.Bijective (c.emap R)) {R : V} {A : V'} (h : c.vmap R = A) :
        G.Production R ≃
    G'.Production A := by
  subst h
  exact Equiv.ofBijective _ (hc R)

section

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}

/-- The production bijection read at a name of the image rule is the image production. -/
theorem sigma_productionEquivOfEq (c : Coarsening G G') (hc : ∀ R, Function.Bijective (c.emap R))
    {R : V} {A : V'} (h : c.vmap R = A) (p : G.Production R) :
    (⟨A, c.productionEquivOfEq hc h p⟩ : Prods G') = c.imgProd ⟨R, p⟩ := by
  subst h
  rfl

end

end Coarsening

end GrammarCoarsening

open PricedGrammars.GrammarCoarsening in
/-- The references of two equal productions correspond, keeping each reference's rule. -/
def Skeleton.refCast {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    {x y : PricedGrammars.GrammarCoarsening.Prods G} (h : x = y) : (S : V) × Fin (G.mult
    x.fst x.snd S) ≃ (S : V) × Fin (G.mult y.fst y.snd S) :=
  Equiv.cast (by rw [h])

open PricedGrammars.GrammarCoarsening in
/-- The correspondence of the references of two equal productions keeps each reference's rule. -/
theorem Skeleton.refCast_fst {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V)
    {x y : PricedGrammars.GrammarCoarsening.Prods G} (h : x = y)
    (z : (S : V) × Fin (G.mult x.fst x.snd S)) : ((G.refCast h : (S : V) × Fin (G.mult x.fst x.snd
    S) → (S : V) × Fin (G.mult y.fst y.snd S)) z).fst = z.fst := by
  subst h
  rfl

/-- A sum over the fine productions above a coarse production `e` is the sum over the fine rules
above `e`'s rule of the sum over their productions whose image is `e`. -/
theorem GrammarCoarsening.Coarsening.sum_prodFiber_eq_sum_ruleFiber {V : Type*} {V' : Type*}
    [Fintype V] [Fintype V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} {M : Type*} [AddCommMonoid M]
    [DecidableEq (PricedGrammars.GrammarCoarsening.Prods G)]
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G)
    (e : PricedGrammars.GrammarCoarsening.Prods G)
    (f : PricedGrammars.GrammarCoarsening.Prods G' → M) :
    ∑ e' ∈ c.prodFiber e, f e' =
      ∑ S' ∈ c.ruleFiber e.fst,
        ∑ q, if c.imgProd (Sigma.mk S' q) = e then f (Sigma.mk S' q) else (0 : M) := by
  classical
  rw [prodFiber, Finset.sum_filter, Fintype.sum_sigma, ruleFiber, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S' _ => ?_
  split_ifs with h
  · exact Finset.sum_congr rfl fun q _ => by split_ifs <;> rfl
  · refine Finset.sum_eq_zero fun q _ => if_neg fun hq => h ?_
    rw [← hq]
    rfl

open PricedGrammars.Skeleton in
/-- **Forgetting along a composite coarsening is forgetting twice**: the image of a derivation
along `d.comp c` is the image along `c` of its image along `d`. -/
theorem GrammarCoarsening.Coarsening.forget_comp {V : Type*} {V' : Type*} {V'' : Type*} [Fintype V]
    [Fintype V'] [Fintype V''] {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    {G'' : PricedGrammars.Skeleton V''} (d : PricedGrammars.GrammarCoarsening.Coarsening G'' G')
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G) (R'' : V'') (u : G''.Derivation R'') :
    (d.comp c).forget R'' u = c.forget (d.vmap R'') (d.forget R'' u) := by
  have key : ∀ {U S : V'} (h : U = S) (t : G'.Derivation U) {T : V} (h' : c.vmap S = T),
      relabel h' (c.forget S (relabel h t)) = relabel ((congrArg c.vmap h).trans h')
        (c.forget U t) := by
    intro U S h t T h'
    subst h
    rfl
  induction u with
  | node p'' ch'' ih =>
    refine congrArg (Derivation.node (c.emap (d.vmap _) (d.emap _ p''))) ?_
    funext S i
    exact (congrArg (relabel _) (ih _ _)).trans (key _ _ _).symm

end PricedGrammars
