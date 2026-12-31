/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ChangeCorrespondences
public import PricedGrammars.StructureChange.GrammarProduct
public import PricedGrammars.StructureChange.ProductionGrouping
public import PricedGrammars.StructureChange.ReferenceInlining
import PricedGrammars.StructureChange.ChangeEmphasisVanishing

/-!
# The production correspondence of a grouping, an inlining and a product

Three changes of skeleton build a new grammar out of an old one production by production: a
grouping gathers some productions of a rule `R` under a fresh rule `X` and leaves `R → ⟨X⟩` in
their place; an inlining replaces one reference of a production by the bodies of the referenced
rule's productions; a product runs two grammars in lock-step and has one production per pair of
synchronised productions. This file reads off, for each, which production of the new skeleton
comes from which production of the old one (`ProdCorrespondence`), and shows that a charge read
off the production data keeps its value at every pair.

## Main definitions

* `ProdCorrespondence.grouping` — a copy under the fresh rule comes from the production it
  copies, a kept production from itself; `R → ⟨X⟩` is new.
* `ProdCorrespondence.inline`, `ProdCorrespondence.inlineAt` — a production the inlining does not
  touch comes from itself; every lifted production (the referencing production rewritten through a
  production of the inlined rule) is new; before and after the pruning at a start.
* `ProdCorrespondence.product`, `ProdCorrespondence.productSnd` — the product seen from its first
  and from its second factor: no pair at all, every pair production is new.

## Main results

* `ProdCorrespondence.grouping_pairs`, `grouping_pairs_copy`, `grouping_pairs_kept`,
  `isNew_grouping_groupProduction` — the pairs of a grouping.
* `ProdCorrespondence.inline_pairs`, `inline_pairs_baseProduction`, `isNew_inline_liftedProduction`,
  `inlineAt_pairs` — the pairs of an inlining.
* `ProdCorrespondence.product_pairs`, `productSnd_pairs`, `isNew_product`, `isNew_productSnd` —
  the product relates nothing.
* `ProdCorrespondence.keepsData_grouping`, `keepsData_inline`, `keepsData_inlineAt`,
  `keepsData_product`, `keepsData_productSnd` — every pair has the same surcharge and the same
  number of references on both sides.
* `ProdCorrespondence.dataCharge_keepsCharge_grouping_inline_product` — under a family charging
  every production by a fixed function `φ` of its surcharge and of its number of references, the two
  charges agree and the emphasis is zero at every pair of a grouping, of an inlining (before and
  after the pruning) and of a product that is not refused (from either factor). No admissibility or
  positivity is assumed.

## Modeling decisions

* **Read off the library's constructions.** The grouping is `Skeleton.Grouping.graph`, read
  through its production origin `Grouping.prodOrigin`; the inlining is
  `Skeleton.InlineSite.graph`, a lift of the two-node blocks followed by a mask of the
  inlined production, so its correspondence is the composite of `ProdCorrespondence.lift` and
  `ProdCorrespondence.mask`; the product is `Synchronization.product`.
* **What is new.** A production whose body differs from every old production's body is new: the
  grouping's `R → ⟨X⟩` (one reference to the fresh rule, surcharge `0`), the inlining's lifted
  productions (the body of the referencing production with the reference replaced), and every
  pair production of a product (its rules are pairs of rules, none of them an old rule). New
  productions carry no emphasis; their charges are what the change registers.
* **The product from each factor.** A product has two old grammars; its correspondence is stated
  from each factor separately, as a union is stated from each summand. Both are empty. The
  product is formed only under the proof that its start derives (`¬ IsProductRefused`), and so
  are its correspondences.

## Scope

Objects, their pairs, the keeping of production data, and the vanishing of the emphasis under a
charge read off the production data only. Nothing here reads the charge of a new production,
treats a family whose charge reads more than the surcharge and the reference count, or says anything
about pricing, derivations or laws. The correspondences are those of the library's constructions and
are not claimed to be independent of them.

## Tags

structure change, production correspondence, grouping, inlining, product, emphasis, data charge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ProdCorrespondence

open GrammarCoarsening Skeleton

/-! ### Grouping -/

section Grouping

variable {V : Type} [Fintype V] {G : Skeleton V} (g : G.Grouping)

/-- **The correspondence of a grouping** (`Skeleton.Grouping.graph`): a copy under the fresh rule
comes from the production it copies, a kept production from itself, and the production `R → ⟨X⟩`
from the grouped rule `R` to the fresh rule `X` is new. -/
noncomputable def grouping : ProdCorrespondence G g.graph := ofPartialMap g.prodOrigin

/-- Unfolding the correspondence of a grouping. -/
@[simp]
theorem grouping_pairs (e' : Prods g.graph) (e : Prods G) :
    (grouping g).Pairs e' e ↔ g.prodOrigin e' = some e := Iff.rfl

/-- A copy under the fresh rule comes exactly from the production it copies. -/
theorem grouping_pairs_copy (c : g.graph.Production none) (e : Prods G) :
    (grouping g).Pairs ⟨none, c⟩ e ↔ c.1 = e := by
  rw [grouping_pairs, Grouping.prodOrigin_copy, Option.some.injEq]

/-- A kept production comes exactly from itself. -/
theorem grouping_pairs_kept {R : V} (q : G.Production R) (h : ¬ g.IsGrouped R q) (e : Prods G) :
    (grouping g).Pairs ⟨some R, g.keptProduction q h⟩ e ↔ (⟨R, q⟩ : Prods G) = e := by
  rw [grouping_pairs, Grouping.prodOrigin_kept, Option.some.injEq]

/-- The production `R → ⟨X⟩` of a grouping, from the grouped rule `R` to the fresh rule `X`, is new.
-/
theorem isNew_grouping_groupProduction : (grouping g).IsNew ⟨some g.rule, g.groupProduction⟩ := by
  rw [grouping, isNew_ofPartialMap_iff]
  rfl

/-- **A grouping keeps the data**: a copy and a kept production have the surcharge and the number
of references of the production they come from. -/
theorem keepsData_grouping : (grouping g).KeepsData := by
  refine keepsData_ofPartialMap ?_
  rintro ⟨_ | R, c⟩ e he
  · obtain rfl := Option.some.inj he
    refine ⟨rfl, ?_⟩
    rw [Fintype.sum_option]
    simp
  · rcases c with q | u
    · obtain rfl := Option.some.inj he
      refine ⟨rfl, ?_⟩
      rw [Fintype.sum_option]
      exact (zero_add _).trans rfl
    · exact absurd he (by simp [Grouping.prodOrigin])

end Grouping

/-! ### Inlining -/

section Inline

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (ι : G.InlineSite)

/-- **The correspondence of an inlining** (`Skeleton.InlineSite.graph`, before pruning):
the lift of the two-node blocks, then the mask of the inlined production. A production the
inlining does not touch comes from itself; a lifted production is new. -/
noncomputable def inline : ProdCorrespondence G ι.graph :=
  (lift G ι.blocks).comp (mask _ ι.keptSet)

/-- Unfolding the correspondence of an inlining: a production comes from `⟨R, q⟩` exactly when it
is the base production `q` of `R`. -/
theorem inline_pairs (e' : Prods ι.graph) (e : Prods G) :
    (inline ι).Pairs e' e ↔
      (⟨e.1, Sum.inl e.2⟩ : Prods (BlockLift.liftGraph G ι.blocks)) = ⟨e'.1, e'.2.1⟩ := by
  constructor
  · rintro ⟨e₁, h₂, h₁⟩
    obtain rfl := (mask_pairs _ _ e' e₁).1 h₂
    exact (lift_pairs G _ _ e).1 h₁
  · intro h
    exact ⟨_, rfl, h⟩

/-- A production the inlining does not touch comes exactly from itself. -/
theorem inline_pairs_baseProduction {R : V} (q : G.Production R)
    (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩) (e : Prods G) :
    (inline ι).Pairs ⟨R, ι.baseProduction q hq⟩ e ↔ (⟨R, q⟩ : Prods G) = e := by
  rw [inline_pairs]
  constructor
  · intro h
    obtain ⟨S, p⟩ := e
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    have := Sum.inl_injective (eq_of_heq h')
    subst this
    rfl
  · rintro rfl
    rfl

/-- A lifted production is new. -/
theorem isNew_inline_liftedProduction (x : G.Production ι.target) :
    (inline ι).IsNew ⟨ι.rule, ι.liftedProduction x⟩ := by
  intro e he
  have h := (inline_pairs ι _ e).1 he
  obtain ⟨S, p⟩ := e
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  exact Sum.inl_ne_inr (eq_of_heq h')

/-- **An inlining keeps the data** of every production it does not touch. -/
theorem keepsData_inline : (inline ι).KeepsData :=
  (keepsData_lift G ι.blocks).comp (keepsData_mask _ _)

/-- **The correspondence of an inlining at a start `s`** (`Skeleton.InlineSite.graph`
pruned at `s`): the inlining, then the pruning at `s`. -/
noncomputable def inlineAt (s : V) : ProdCorrespondence G (ι.graph.precondition s) :=
  (inline ι).comp (precondition ι.graph s)

/-- Unfolding the correspondence of an inlining at a start. -/
theorem inlineAt_pairs (s : V) (e' : Prods (ι.graph.precondition s)) (e : Prods G) :
    (inlineAt ι s).Pairs e' e ↔
      (⟨e.1, Sum.inl e.2⟩ : Prods (BlockLift.liftGraph G ι.blocks)) = ⟨e'.1.1, e'.2.1⟩ := by
  constructor
  · rintro ⟨e₁, h₂, h₁⟩
    obtain rfl := (precondition_pairs _ s e' e₁).1 h₂
    exact (inline_pairs ι _ e).1 h₁
  · intro h
    exact ⟨_, rfl, (inline_pairs ι _ e).2 h⟩

/-- **An inlining at a start keeps the data** of every production it does not touch. -/
theorem keepsData_inlineAt (s : V) : (inlineAt ι s).KeepsData :=
  (keepsData_inline ι).comp (keepsData_precondition _ s)

end Inline

/-! ### Product -/

section Product

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  {G₁ : Skeleton V₁} {G₂ : Skeleton V₂} (sy : Synchronization G₁ G₂) (s₁ : V₁)
  (s₂ : V₂) (hr : ¬ sy.IsProductRefused s₁ s₂)

/-- **The correspondence of a product seen from its first factor**
(`Skeleton.Synchronization.product`): empty, every pair production is new. Here the product is not
refused at the two starts. -/
def product : ProdCorrespondence G₁ (sy.product s₁ s₂ hr) := ⟨fun _ _ => False⟩

/-- The product relates no production of the first factor. Here the product is not refused at the
two starts. -/
@[simp]
theorem product_pairs (e' : Prods (sy.product s₁ s₂ hr)) (e : Prods G₁) :
    ¬ (product sy s₁ s₂ hr).Pairs e' e := id

/-- Every production of the product is new from the first factor. Here the product is not refused at
the two starts. -/
theorem isNew_product (e' : Prods (sy.product s₁ s₂ hr)) : (product sy s₁ s₂ hr).IsNew e' :=
  fun e => product_pairs sy s₁ s₂ hr e' e

/-- **The correspondence of a product seen from its second factor**: empty, every pair production is
new. Here the product is not refused at the two starts. -/
def productSnd : ProdCorrespondence G₂ (sy.product s₁ s₂ hr) := ⟨fun _ _ => False⟩

/-- The product relates no production of the second factor. Here the product is not refused at the
two starts. -/
@[simp]
theorem productSnd_pairs (e' : Prods (sy.product s₁ s₂ hr)) (e : Prods G₂) :
    ¬ (productSnd sy s₁ s₂ hr).Pairs e' e := id

/-- Every production of the product is new from the second factor. Here the product is not refused
at the two starts. -/
theorem isNew_productSnd (e' : Prods (sy.product s₁ s₂ hr)) :
    (productSnd sy s₁ s₂ hr).IsNew e' :=
  fun e => productSnd_pairs sy s₁ s₂ hr e' e

/-- The product keeps the data, vacuously: it relates nothing. Here the product is not refused at
the two starts. -/
theorem keepsData_product : (product sy s₁ s₂ hr).KeepsData :=
  fun e' e he => absurd he (product_pairs sy s₁ s₂ hr e' e)

/-- The product seen from the second factor keeps the data, vacuously. Here the product is not
refused at the two starts. -/
theorem keepsData_productSnd : (productSnd sy s₁ s₂ hr).KeepsData :=
  fun e' e he => absurd he (productSnd_pairs sy s₁ s₂ hr e' e)

end Product

/-! ### A charge read off the production data -/

/-- **Under a charge read off the production data, a grouping, an inlining and a product keep the
charge**: for a family charging every production by `φ` of its surcharge and its number of
references, the two charges agree and the emphasis is zero at every pair of a grouping, of an
inlining (before and after the pruning at a start) and of a product that is not refused (from either
factor). -/
theorem dataCharge_keepsCharge_grouping_inline_product (𝓕 : UniformCostFamily.{0})
    (φ : ℝ → ℕ → ℝ)
    (hdata : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Skeleton W) (R : W)
      (p : H.Production R), (𝓕.family W).charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)) :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (g : G.Grouping),
      KeepsCharge (ProdCorrespondence.grouping g) ((𝓕.family V).charge G)
        ((𝓕.family (Option V)).charge g.graph)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : Skeleton V) (ι : G.InlineSite),
      KeepsCharge (ProdCorrespondence.inline ι) ((𝓕.family V).charge G)
          ((𝓕.family V).charge ι.graph) ∧
        ∀ s : V, KeepsCharge (ProdCorrespondence.inlineAt ι s) ((𝓕.family V).charge G)
          ((𝓕.family _).charge (ι.graph.precondition s))) ∧
    ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
      (G₁ : Skeleton V₁) (G₂ : Skeleton V₂) (sy : Synchronization G₁ G₂) (s₁ : V₁)
      (s₂ : V₂) (hr : ¬ sy.IsProductRefused s₁ s₂),
      KeepsCharge (ProdCorrespondence.product sy s₁ s₂ hr) ((𝓕.family V₁).charge G₁)
          ((𝓕.family _).charge (sy.product s₁ s₂ hr)) ∧
        KeepsCharge (ProdCorrespondence.productSnd sy s₁ s₂ hr) ((𝓕.family V₂).charge G₂)
          ((𝓕.family _).charge (sy.product s₁ s₂ hr)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ G g
    exact (keepsData_grouping g).keepsCharge (hdata V G) (hdata _ _)
  · intro V _ _ G ι
    exact ⟨(keepsData_inline ι).keepsCharge (hdata V G) (hdata V _), fun s =>
      (keepsData_inlineAt ι s).keepsCharge (hdata V G) (hdata _ _)⟩
  · intro V₁ V₂ _ _ _ _ G₁ G₂ sy s₁ s₂ hr
    exact ⟨(keepsData_product sy s₁ s₂ hr).keepsCharge (hdata V₁ G₁) (hdata _ _),
      (keepsData_productSnd sy s₁ s₂ hr).keepsCharge (hdata V₂ G₂) (hdata _ _)⟩

end ProdCorrespondence

end PricedGrammars
