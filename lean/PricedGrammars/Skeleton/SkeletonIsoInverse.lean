/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarIsoCompose
public import PricedGrammars.StructureChange.Merge

/-!
# Isomorphisms of skeletons with starts: from grammar isomorphisms, and inverses

An isomorphism of skeletons with starts matches the rules, the productions of each rule, the
references and the surcharge field, and sends the start to the start. An isomorphism of grammars
(`GrammarIso.Iso`) that sends the start to the start and keeps the surcharge field is one, and
every isomorphism of skeletons with starts has an inverse, read back as an isomorphism of
skeletons with starts in the opposite direction. Shares read along an isomorphism of grammars are
read back along its inverse.

## Main definitions

* `Skeleton.SkeletonIso.ofIso` — an isomorphism of grammars keeping the start and the
  surcharge field, as an isomorphism of skeletons with starts.
* `Skeleton.SkeletonIso.toIso` — the isomorphism of grammars underlying an isomorphism of
  skeletons with starts (the start and the surcharges forgotten).
* `Skeleton.SkeletonIso.symm` — the inverse of an isomorphism of skeletons with starts.

## Main results

* `Skeleton.SkeletonIso.symm_cost_eq` — the surcharges agree through the inverse maps; no
  hypothesis beyond the isomorphism.
* `GrammarIso.Iso.symm_pullProdFun_eq` — if `f` reads `g` along an isomorphism of grammars `φ`,
  then `f` pulled back along the inverse of `φ` is `g`; no hypothesis beyond the agreement.

The transport of the pricing at corresponding shares along an isomorphism
(`Skeleton.SkeletonIso.chargedLfp_chart_eq`,
`Skeleton.SkeletonIso.familyPricing_transport_shares`,
`Skeleton.SkeletonIso.familyPricing_at_pair`) is in `SkeletonIsoPricing`.

## Modeling decisions

* **The inverse reads productions across the rule bijection.** The production bijection of the
  inverse at a rule `R'` of the target goes through the rule `ruleEquiv.symm R'`, read across the
  equality `ruleEquiv (ruleEquiv.symm R') = R'` (as `GrammarIso.Iso.symm` does).
* **The inverse is built from the grammar isomorphism.** `symm` is `ofIso` applied to the inverse
  of `toIso`, the start sent back across the rule bijection and the surcharges given by
  `symm_cost_eq`.

## Scope

Constructions, and one statement on shares: a function on productions pulled back along the
inverse of an isomorphism of grammars. No charge or pricing is read in this file, and the share
statement asks no share-vector property. That `symm` is a two-sided inverse of the original
isomorphism (as an isomorphism of skeletons with starts) is not stated.

## Tags

isomorphism, skeleton, start, surcharge, inverse
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

namespace SkeletonIso

section Constructions

variable {V W : Type} [Fintype V] [Fintype W] {G : Skeleton V} {H : Skeleton W}
  {s : V} {s' : W}

/-- An **isomorphism of grammars keeping the start and the surcharge field**, as an isomorphism
of skeletons with starts. -/
def ofIso (φ : GrammarIso.Iso G H) (hs : φ.vmap s = s')
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (φ.vmap R) (φ.emap R p) = G.cost R p) :
    G.SkeletonIso H s s' where
  ruleEquiv := φ.vmap
  ruleEquiv_start := hs
  productionEquiv := φ.emap
  mult_eq := φ.mult_eq
  cost_eq := hcost

/-- The isomorphism of grammars underlying an isomorphism of skeletons with starts. -/
def toIso (e : G.SkeletonIso H s s') : GrammarIso.Iso G H where
  vmap := e.ruleEquiv
  emap := e.productionEquiv
  mult_eq := e.mult_eq

/-- Surcharges agree through the inverse maps. -/
theorem symm_cost_eq (e : G.SkeletonIso H s s') (R' : W) (p : H.Production R') :
    G.cost (e.ruleEquiv.symm R') (e.toIso.symmEmap R' p) = H.cost R' p := by
  have key : ∀ (R : V) (h : e.ruleEquiv R = R') (p : H.Production R'),
      G.cost R ((e.productionEquiv R).symm (cast (congrArg H.Production h.symm) p)) = H.cost R' p
          := by
    intro R h p
    subst h
    rw [← e.cost_eq R, Equiv.apply_symm_apply]
    rfl
  exact key _ (e.ruleEquiv.apply_symm_apply R') p

/-- The **inverse of an isomorphism of skeletons with starts**. -/
def symm (e : G.SkeletonIso H s s') : H.SkeletonIso G s' s :=
  ofIso e.toIso.symm (e.ruleEquiv.symm_apply_eq.2 e.ruleEquiv_start.symm) e.symm_cost_eq

end Constructions

end SkeletonIso

end Skeleton

/-- **Shares carried back along an inverse isomorphism.** If `f` reads `g` along the isomorphism
`φ`, then pulling `f` back along the inverse of `φ` gives `g`. -/
theorem GrammarIso.Iso.symm_pullProdFun_eq {V W : Type} [Fintype V] [Fintype W]
    {G : PricedGrammars.Skeleton V} {H : PricedGrammars.Skeleton W}
    (φ : PricedGrammars.GrammarIso.Iso G H) {f : G.ProdFun} {g : H.ProdFun}
    (h : ∀ (R : V) (p : G.Production R),
      f R p = g ((φ.vmap : V → W) R) ((φ.emap R : G.Production R → H.Production ((φ.vmap : V → W)
          R)) p)) :
    φ.symm.coarsening.pullProdFun f = g := by
  funext R' p
  have key : ∀ (a b : W) (hab : a = b) (q : H.Production b),
      g a (cast (congrArg H.Production hab.symm) q) = g b q := by
    rintro a _ rfl q
    rfl
  change f (φ.vmap.symm R') ((φ.emap (φ.vmap.symm R')).symm
    (cast (congrArg H.Production (φ.vmap.apply_symm_apply R').symm) p)) = g R' p
  rw [h, Equiv.apply_symm_apply (φ.emap (φ.vmap.symm R'))]
  exact key _ _ (φ.vmap.apply_symm_apply R') p

end PricedGrammars
