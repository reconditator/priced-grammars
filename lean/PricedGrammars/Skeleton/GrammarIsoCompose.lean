/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.Skeleton.Masks

/-!
# Isomorphisms of grammars compose, invert, and restrict to masks

An isomorphism of grammars (`GrammarIso.Iso`) is a bijection on rules, a bijection on each rule's
productions, and equal multiplicities across both. This file supplies the inverse and the
composite of isomorphisms, and the restriction of an isomorphism to masked
subgraphs: kept sets on the two sides that keep corresponding productions give isomorphic masked
subgraphs.

## Main definitions

* `GrammarIso.Iso.symm` — the inverse of an isomorphism.
* `GrammarIso.Iso.trans` — the composite of two isomorphisms.
* `GrammarIso.Iso.maskSub` — an isomorphism restricted to masked subgraphs, along kept sets
  (`Skeleton.KeptSet`) that keep corresponding productions.

## Main results

* `GrammarIso.Iso.symm_mult_eq` — multiplicities agree through the inverse rule and production
  maps, which makes `GrammarIso.Iso.symm` an isomorphism.

## Modeling decisions

* **Masks are kept sets.** The masked subgraph `Skeleton.maskSub` is formed on a kept set (a
  family keeping a production at every rule), so `Iso.maskSub` takes two kept
  sets, one on each side.
* **Masks are related by a membership condition.** `Iso.maskSub` takes the two masks and the
  statement that a production is kept on one side exactly when its image is kept on the other,
  rather than pulling a mask back along the isomorphism: a mask given in another form (a filter by
  a different predicate) is then used as it is.
* **Surcharges are not part of the notion**, as for `GrammarIso.Iso` itself.

## Scope

The inverse, the composite and the mask restriction only (no identity isomorphism is declared
here); no statement about laws, charges or pricing.

## Tags

grammar isomorphism, inverse, composition, mask
-/

@[expose] public section

namespace PricedGrammars

namespace GrammarIso

namespace Iso

variable {V : Type} [Fintype V] {W : Type} [Fintype W] {U : Type} [Fintype U]

variable {G : Skeleton V} {H : Skeleton W} {K : Skeleton U}

/-- The production bijection of an isomorphism read at any rule `R'` of the target, through the
inverse rule map. -/
def symmEmap (φ : Iso G H) (R' : W) : H.Production R' ≃ G.Production (φ.vmap.symm R') :=
  (Equiv.cast (congrArg H.Production (φ.vmap.apply_symm_apply R').symm)).trans
    (φ.emap (φ.vmap.symm R')).symm

/-- Multiplicities agree through the inverse maps. -/
theorem symm_mult_eq (φ : Iso G H) (R' : W) (p : H.Production R') (S' : W) :
    G.mult (φ.vmap.symm R') (φ.symmEmap R' p) (φ.vmap.symm S') = H.mult R' p S' := by
  have key : ∀ (R : V) (h : φ.vmap R = R') (p : H.Production R'),
      G.mult R ((φ.emap R).symm (cast (congrArg H.Production h.symm) p)) (φ.vmap.symm S') =
        H.mult R' p S' := by
    intro R h p
    subst h
    rw [← φ.mult_eq R _ (φ.vmap.symm S'), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  exact key _ (φ.vmap.apply_symm_apply R') p

/-- The **inverse of an isomorphism** of grammars. -/
def symm (φ : Iso G H) : Iso H G where
  vmap := φ.vmap.symm
  emap := φ.symmEmap
  mult_eq R' p S' := φ.symm_mult_eq R' p S'

/-- The **composite of two isomorphisms** of grammars. -/
def trans (φ : Iso G H) (ψ : Iso H K) : Iso G K where
  vmap := φ.vmap.trans ψ.vmap
  emap R := (φ.emap R).trans (ψ.emap (φ.vmap R))
  mult_eq R p S := by
    change K.mult (ψ.vmap (φ.vmap R)) (ψ.emap (φ.vmap R) (φ.emap R p)) (ψ.vmap (φ.vmap S)) = _
    rw [ψ.mult_eq, φ.mult_eq]

/-- **An isomorphism restricted to masked subgraphs**: when a production is kept by the kept set
`A` on `G` exactly when its image is kept by the kept set `B` on `H`, the masked subgraphs are
isomorphic, through the same rule map and the restricted production maps. -/
def maskSub (φ : Iso G H) (A : G.KeptSet) (B : H.KeptSet)
    (hAB : ∀ (R : V) (p : G.Production R), p ∈ A R ↔ φ.emap R p ∈ B (φ.vmap R)) :
    Iso (G.maskSub A) (H.maskSub B) where
  vmap := φ.vmap
  emap R := (φ.emap R).subtypeEquiv fun p => hAB R p
  mult_eq R p S := φ.mult_eq R p.1 S

end Iso

end GrammarIso

end PricedGrammars
