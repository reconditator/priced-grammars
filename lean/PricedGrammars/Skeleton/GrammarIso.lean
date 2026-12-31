/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarCoarsening
public import PricedGrammars.Skeleton.ReachProductivity
public import PricedGrammars.Skeleton.ReferenceComponents

/-!
# Isomorphisms of grammars

A `Coarsening` is a one-way arrow. Asking whether an operation and its inverse
return the grammar one started from is a two-way question, and it needs a
two-way notion: a bijection on rules, a bijection on each rule's productions,
and equality of multiplicities across both. This file supplies that notion, the arrow it
induces, the facts that an isomorphism matches references, reachability and components, and
transport lemmas for `Skeleton.SkeletonIso` and `Skeleton.ReachAgreement`. The
production clause of the split-then-merge round trip is in
`PricedGrammars.StructureChange.QuotientRoundTrip`.

## Main definitions

* `Iso` — a bijection on rules, a bijection on each rule's productions, and
  equality of multiplicities across both.
* `Iso.coarsening` — the arrow an isomorphism induces.
* `Skeleton.ReachAgreement` (with `Skeleton.reachRoot`) — two skeletons, on possibly
  different types of rules, agree on the sub-skeletons reachable from `R₀` and `R₀'`: a bijection
  of the reachable rules sending `R₀` to `R₀'` and, at every reachable rule, a bijection of the
  productions transporting every multiplicity and preserving the surcharge field;
  `Skeleton.ReachAgreement.rootEquiv`, `Skeleton.ReachAgreement.symm`,
  `Skeleton.ReachAgreement.restrict` — the bijection at the root, the reverse agreement, and the
  restriction to a reachable rule.
* `Skeleton.SkeletonIso` — an isomorphism of skeletons with starts, on possibly different
  types of rules: a rule bijection sending start to start, production bijections at every rule,
  multiplicities and surcharge fields transported.
* `Skeleton.SkeletonMerge` — a merge of a skeleton with a start onto another: a coarsening
  whose rule map is surjective with the start alone over the image start, whose production maps
  are bijections, and which keeps the surcharge field.

## Main results

* `Iso`, `Iso.coarsening` — the notion, and the arrow it induces.
* `Iso.refs_iff`, `Iso.reach_iff`, `Iso.mem_component_iff` — an isomorphism matches references,
  reachability and components.
* `Skeleton.ReachAgreement.reach_image`, `Skeleton.ReachAgreement.reach_preimage`
  (with `reach_image_of`, `reach_root_of`, `reach_preimage_of`) — the rule bijection of an
  agreement matches the rules reachable from a reachable rule with those reachable from its
  image; `Skeleton.ReachAgreement.apply_rootEquiv` — the root bijection reads as the
  bijection at the root.
* `Skeleton.ReachAgreement.symm_read` — a reading of productions that an agreement
  transports is transported back by its inverse.
* `Skeleton.SkeletonIso.reach_map`, `Skeleton.SkeletonIso.reach_map_iff`,
  `Skeleton.SkeletonIso.reach_symm` — an isomorphism of skeletons matches reachability;
  `Skeleton.SkeletonIso.toReachAgreement` — it is an agreement from every rule and its
  image.

## Modeling decisions

* **Structure only.** An `Iso` matches rules, productions and multiplicities; the cost field is
  not part of it, so two grammars with the same rule shapes and different costs are
  isomorphic here. `SkeletonIso`, `SkeletonMerge` and `ReachAgreement` do keep the surcharge
  field, carry starts, and live on rule types in any universe.
* **Agreement across types of rules.** A `ReachAgreement` relates only the rules reachable from
  the two roots (subtypes of `G.Reach R₀`, `G'.Reach R₀'`); the rules outside may differ in number
  as in content.

## Scope

Because charges are ignored, an isomorphism says nothing about the solved charges or the
pricing output of the two grammars, and no law on derivations is transported here. The
agreements, skeleton isomorphisms and merges are structural: nothing here says that two agreeing
skeletons have corresponding components, solved charges or pricing outputs, or that a merge
preserves productivity.

## Implementation notes

* The per-production cost field of a `Skeleton` is not part of the notion. The quotient
  (`QuotientGrammar.quotientGraph`) has cost `0`, so an isomorphism that demanded equal costs would
  fail for a reason with nothing to do with structure.

## Tags

grammar isomorphism, coarsening
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

universe u v

variable {V : Type u} [Fintype V] {V' : Type v} [Fintype V']

/-! ### Agreement on the sub-skeleton reachable from a rule -/

/-- The rule `R₀` as a rule reachable from itself. -/
abbrev reachRoot (G : Skeleton V) (R₀ : V) : {S : V // G.Reach R₀ S} :=
  ⟨R₀, CountFlow.UsedReaches.refl⟩

/-- An **agreement** of `G` on its sub-skeleton reachable from the rule `R₀` with `G'` on its
sub-skeleton reachable from the rule `R₀'` (the two skeletons may have different types of rules): a
bijection between the reachable rules sending `R₀` to `R₀'`, and at every reachable rule a bijection
of its productions that transports the multiplicity towards every reachable rule (through the rule
bijection) and preserves the surcharge field. -/
structure ReachAgreement (G : Skeleton V) (G' : Skeleton V') (R₀ : V) (R₀' : V') where
  /-- The bijection of the reachable rules. -/
  ruleEquiv : {S : V // G.Reach R₀ S} ≃ {S' : V' // G'.Reach R₀' S'}
  /-- The rule bijection sends `R₀` to `R₀'`. -/
  ruleEquiv_root : (ruleEquiv (G.reachRoot R₀)).1 = R₀'
  /-- The bijection of the productions at a reachable rule. -/
  productionEquiv : ∀ S : {S : V // G.Reach R₀ S}, G.Production S.1 ≃ G'.Production (ruleEquiv S).1
  /-- Multiplicities are transported at every reachable rule, towards every reachable rule. -/
  mult_eq : ∀ (S : {S : V // G.Reach R₀ S}) (p : G.Production S.1) (T : {T : V // G.Reach R₀ T}),
    G'.mult (ruleEquiv S).1 (productionEquiv S p) (ruleEquiv T).1 = G.mult S.1 p T.1
  /-- The surcharge field is preserved at every reachable rule. -/
  cost_eq : ∀ (S : {S : V // G.Reach R₀ S}) (p : G.Production S.1),
    G'.cost (ruleEquiv S).1 (productionEquiv S p) = G.cost S.1 p

namespace ReachAgreement

variable {G : Skeleton V} {G' : Skeleton V'} {R₀ : V} {R₀' : V'}

/-- Reading a function of productions of `G'` across an equality of rules. -/
theorem apply_cast_production {X : Type*} (f : ∀ S' : V', G'.Production S' → X) {x y : V'} (hxy : x
    = y)
    (e : G'.Production x) : f y (Equiv.cast (congrArg G'.Production hxy) e) = f x e := by
  subst hxy
  rfl

/-- The bijection of the productions of `R₀` onto those of `R₀'` given by the agreement. -/
def rootEquiv (a : G.ReachAgreement G' R₀ R₀') : G.Production R₀ ≃ G'.Production R₀' :=
  (a.productionEquiv (G.reachRoot R₀)).trans (Equiv.cast (congrArg G'.Production a.ruleEquiv_root))

/-- A function of productions of `G'` read at the root bijection is read at the bijection of
the productions of the root. -/
theorem apply_rootEquiv {X : Type*} (a : G.ReachAgreement G' R₀ R₀')
    (f : ∀ S' : V', G'.Production S' → X) (p : G.Production R₀) :
    f R₀' (a.rootEquiv p) = f (a.ruleEquiv (G.reachRoot R₀)).1 (a.productionEquiv (G.reachRoot R₀)
        p) :=
  apply_cast_production f a.ruleEquiv_root _

/-- The image of a rule reachable from `R` (itself reachable from `R₀`) is reachable from the
image of `R`. -/
theorem reach_image (a : G.ReachAgreement G' R₀ R₀') {R S : V} (h : G.Reach R₀ R)
    (hRS : G.Reach R S) :
    G'.Reach (a.ruleEquiv ⟨R, h⟩).1 (a.ruleEquiv ⟨S, CountFlow.UsedReaches.trans h hRS⟩).1 := by
  induction hRS with
  | refl => exact CountFlow.UsedReaches.refl
  | @step T S hT q _ hm ih =>
    refine ih.step (a.productionEquiv ⟨T, CountFlow.UsedReaches.trans h hT⟩ q) trivial ?_
    rw [a.mult_eq ⟨T, _⟩ q ⟨S, CountFlow.UsedReaches.trans h (hT.step q trivial hm)⟩]
    exact hm

/-- **An agreement read backwards**: `G'` from `R₀'` agrees with `G` from `R₀`, through the
inverse bijections. -/
noncomputable def symm {V : Type*} [Fintype V] {V' : Type*} [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    {R₀ : V} {R₀' : V'} (a : G.ReachAgreement G' R₀ R₀') : G'.ReachAgreement G R₀' R₀ where
  ruleEquiv := a.ruleEquiv.symm
  ruleEquiv_root := by
    have h : a.ruleEquiv (G.reachRoot R₀) = G'.reachRoot R₀' := Subtype.ext a.ruleEquiv_root
    rw [← h, Equiv.symm_apply_apply]
  productionEquiv S' := ((a.productionEquiv (a.ruleEquiv.symm S')).trans
    (Equiv.cast (congrArg G'.Production (congrArg Subtype.val (a.ruleEquiv.apply_symm_apply
        S'))))).symm
  mult_eq S' p' T' := by
    have hS := congrArg Subtype.val (a.ruleEquiv.apply_symm_apply S')
    have hT := congrArg Subtype.val (a.ruleEquiv.apply_symm_apply T')
    rw [← a.mult_eq, Equiv.symm_trans_apply,
      Equiv.apply_symm_apply (a.productionEquiv (a.ruleEquiv.symm S')), hT]
    exact apply_cast_production (fun X e => G'.mult X e T'.1) hS.symm p'
  cost_eq S' p' := by
    have hS := congrArg Subtype.val (a.ruleEquiv.apply_symm_apply S')
    rw [← a.cost_eq, Equiv.symm_trans_apply,
      Equiv.apply_symm_apply (a.productionEquiv (a.ruleEquiv.symm S'))]
    exact apply_cast_production (fun X e => G'.cost X e) hS.symm p'

/-- **The inverse of an agreement transports a reading back**: if reading `f'` at the image of every
reachable rule and production under `c` gives `f`, then reading `f` at the image under the inverse
agreement gives `f'`. -/
theorem symm_read {V V' X : Type*} [Fintype V] [Fintype V']
    {G : Skeleton V} {G' : Skeleton V'} {R₀ : V} {R₀' : V'}
    (c : G.ReachAgreement G' R₀ R₀') (f : ∀ S, G.Production S → X)
    (f' : ∀ S', G'.Production S' → X)
    (h : ∀ S p, f' (c.ruleEquiv S).1 (c.productionEquiv S p) = f S.1 p)
    (S' : {S' : V' // G'.Reach R₀' S'}) (p' : G'.Production S'.1) :
    f (c.symm.ruleEquiv S').1 (c.symm.productionEquiv S' p') = f' S'.1 p' := by
  have hS := congrArg Subtype.val (c.ruleEquiv.apply_symm_apply S')
  have h2 := h (c.ruleEquiv.symm S') ((c.productionEquiv (c.ruleEquiv.symm S')).symm
    ((Equiv.cast (congrArg G'.Production hS)).symm p'))
  rw [Equiv.apply_symm_apply (c.productionEquiv (c.ruleEquiv.symm S'))] at h2
  change f (c.ruleEquiv.symm S').1 ((c.productionEquiv (c.ruleEquiv.symm S')).symm
    ((Equiv.cast (congrArg G'.Production hS)).symm p')) = _
  rw [← h2]
  exact ReachAgreement.apply_cast_production f' hS.symm p'

/-- Under an agreement, the preimage of a rule reachable from the image of `R` (itself reachable
from `R₀`) is reachable from `R`. -/
theorem reach_preimage (a : G.ReachAgreement G' R₀ R₀') {R : V} (h : G.Reach R₀ R) {S' : V'}
    (hS' : G'.Reach (a.ruleEquiv ⟨R, h⟩).1 S') (h₀ : G'.Reach R₀' S') :
    G.Reach R (a.ruleEquiv.symm ⟨S', h₀⟩).1 := by
  induction hS' with
  | refl =>
    have hroot : (⟨_, h₀⟩ : {S' : V' // G'.Reach R₀' S'}) = a.ruleEquiv ⟨R, h⟩ := Subtype.ext rfl
    rw [hroot, Equiv.symm_apply_apply]
    exact CountFlow.UsedReaches.refl
  | @step T' S' hT' q' _ hm ih =>
    have hT'₀ : G'.Reach R₀' T' := CountFlow.UsedReaches.trans (a.ruleEquiv ⟨R, h⟩).2 hT'
    obtain ⟨T, hT⟩ : ∃ T, a.ruleEquiv T = ⟨T', hT'₀⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
    obtain ⟨S, hS⟩ : ∃ S, a.ruleEquiv S = ⟨S', h₀⟩ := ⟨_, Equiv.apply_symm_apply _ _⟩
    have ihT := ih hT'₀
    rw [← hT, Equiv.symm_apply_apply] at ihT
    rw [← hS, Equiv.symm_apply_apply]
    have hT1 : (a.ruleEquiv T).1 = T' := congrArg Subtype.val hT
    have hS1 : (a.ruleEquiv S).1 = S' := congrArg Subtype.val hS
    subst hT1 hS1
    refine ihT.step ((a.productionEquiv T).symm q') trivial ?_
    rw [← a.mult_eq T, Equiv.apply_symm_apply]
    exact hm

/-- Under an agreement, the image of a rule reachable from `R` (itself reachable from `R₀`) is
reachable from `R'`, the image of `R`. -/
theorem reach_image_of (a : G.ReachAgreement G' R₀ R₀') {R S : V} (h : G.Reach R₀ R) {R' : V'}
    (hR' : (a.ruleEquiv ⟨R, h⟩).1 = R') (hRS : G.Reach R S) :
    G'.Reach R' (a.ruleEquiv ⟨S, CountFlow.UsedReaches.trans h hRS⟩).1 := by
  rw [← hR']
  exact a.reach_image h hRS

/-- Under an agreement, a rule reachable from `R'`, the image of `R` (itself reachable from `R₀`),
is reachable from `R₀'`. -/
theorem reach_root_of (a : G.ReachAgreement G' R₀ R₀') {R : V} (h : G.Reach R₀ R) {R' : V'}
    (hR' : (a.ruleEquiv ⟨R, h⟩).1 = R') {S' : V'} (hS' : G'.Reach R' S') : G'.Reach R₀' S' := by
  rw [← hR'] at hS'
  exact CountFlow.UsedReaches.trans (a.ruleEquiv ⟨R, h⟩).2 hS'

/-- Under an agreement, the preimage of a rule reachable from `R'`, the image of `R` (itself
reachable from `R₀`), is reachable from `R`. -/
theorem reach_preimage_of (a : G.ReachAgreement G' R₀ R₀') {R : V} (h : G.Reach R₀ R) {R' : V'}
    (hR' : (a.ruleEquiv ⟨R, h⟩).1 = R') {S' : V'} (hS' : G'.Reach R' S') :
    G.Reach R (a.ruleEquiv.symm ⟨S', a.reach_root_of h hR' hS'⟩).1 := by
  subst hR'
  exact a.reach_preimage h hS' _

/-- The **restriction** of an agreement to a rule `R` reachable from `R₀` and its image `R'`:
the rules reachable from `R` correspond to the rules reachable from `R'`. -/
def restrict (a : G.ReachAgreement G' R₀ R₀') {R : V} (h : G.Reach R₀ R) (R' : V')
    (hR' : (a.ruleEquiv ⟨R, h⟩).1 = R') : G.ReachAgreement G' R R' where
  ruleEquiv :=
    { toFun := fun S => ⟨(a.ruleEquiv ⟨S.1, CountFlow.UsedReaches.trans h S.2⟩).1,
        a.reach_image_of h hR' S.2⟩
      invFun := fun S' => ⟨(a.ruleEquiv.symm ⟨S'.1, a.reach_root_of h hR' S'.2⟩).1,
        a.reach_preimage_of h hR' S'.2⟩
      left_inv := fun S => by
        apply Subtype.ext
        simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun S' => by
        apply Subtype.ext
        simp only [Subtype.coe_eta, Equiv.apply_symm_apply] }
  ruleEquiv_root := hR'
  productionEquiv S := a.productionEquiv ⟨S.1, CountFlow.UsedReaches.trans h S.2⟩
  mult_eq S p T := a.mult_eq ⟨S.1, CountFlow.UsedReaches.trans h S.2⟩ p
    ⟨T.1, CountFlow.UsedReaches.trans h T.2⟩
  cost_eq S p := a.cost_eq ⟨S.1, CountFlow.UsedReaches.trans h S.2⟩ p

end ReachAgreement

/-! ### Isomorphisms of skeletons -/

/-- An **isomorphism of skeletons with starts** `(G, s)` and `(G', s')`, on possibly different
types of rules: a bijection of the rules sending `s` to `s'`, at every rule a bijection of its
productions onto those of the image rule, transporting every multiplicity through the rule
bijection and keeping the surcharge field. -/
structure SkeletonIso (G : Skeleton V) (G' : Skeleton V') (s : V) (s' : V') where
  /-- The bijection of the rules. -/
  ruleEquiv : V ≃ V'
  /-- The start goes to the start. -/
  ruleEquiv_start : ruleEquiv s = s'
  /-- The bijection of the productions of a rule onto those of its image. -/
  productionEquiv : ∀ R : V, G.Production R ≃ G'.Production (ruleEquiv R)
  /-- Multiplicities are transported. -/
  mult_eq : ∀ (R : V) (p : G.Production R) (S : V),
    G'.mult (ruleEquiv R) (productionEquiv R p) (ruleEquiv S) = G.mult R p S
  /-- The surcharge field is kept. -/
  cost_eq : ∀ (R : V) (p : G.Production R), G'.cost (ruleEquiv R) (productionEquiv R p) = G.cost R p

namespace SkeletonIso

variable {G : Skeleton V} {G' : Skeleton V'} {s : V} {s' : V'}

/-- An isomorphism sends a rule reachable from `R` to a rule reachable from the image of `R`. -/
theorem reach_map (e : G.SkeletonIso G' s s') {R S : V} (h : G.Reach R S) :
    G'.Reach (e.ruleEquiv R) (e.ruleEquiv S) := by
  induction h with
  | refl => exact CountFlow.UsedReaches.refl
  | @step T S _ q _ hm ih =>
    refine ih.step (e.productionEquiv T q) trivial ?_
    rw [e.mult_eq]
    exact hm

/-- An isomorphism reflects reachability: a rule reachable from the image of `R` is the image of
a rule reachable from `R`. -/
theorem reach_symm (e : G.SkeletonIso G' s s') {R : V} {S' : V'}
    (h : G'.Reach (e.ruleEquiv R) S') : G.Reach R (e.ruleEquiv.symm S') := by
  induction h with
  | refl =>
    rw [Equiv.symm_apply_apply]
    exact CountFlow.UsedReaches.refl
  | @step T' S' _ q' _ hm ih =>
    obtain ⟨T, rfl⟩ := e.ruleEquiv.surjective T'
    obtain ⟨S, rfl⟩ := e.ruleEquiv.surjective S'
    rw [Equiv.symm_apply_apply] at ih ⊢
    refine ih.step ((e.productionEquiv T).symm q') trivial ?_
    rw [← e.mult_eq, Equiv.apply_symm_apply]
    exact hm

/-- An isomorphism matches reachability exactly. -/
theorem reach_map_iff (e : G.SkeletonIso G' s s') (R S : V) :
    G.Reach R S ↔ G'.Reach (e.ruleEquiv R) (e.ruleEquiv S) :=
  ⟨e.reach_map, fun h => by simpa using e.reach_symm h⟩

/-- **An isomorphism is an agreement** from every rule `R` and its image: the rule bijection
restricts to the rules reachable from `R` and from its image, and the production bijections
are those of the isomorphism. -/
def toReachAgreement (e : G.SkeletonIso G' s s') (R : V) :
    G.ReachAgreement G' R (e.ruleEquiv R) where
  ruleEquiv := e.ruleEquiv.subtypeEquiv fun S => e.reach_map_iff R S
  ruleEquiv_root := rfl
  productionEquiv S := e.productionEquiv S.1
  mult_eq S p T := e.mult_eq S.1 p T.1
  cost_eq S p := e.cost_eq S.1 p

end SkeletonIso

/-! ### Merges of skeletons -/

/-- A **merge** of a skeleton `G` with start `s` onto a skeleton `G'` with start `s'`: a
coarsening of `G` onto `G'` (rule map, production maps, and a bijection of the references of
every production with those of its image respecting the rule map — the references relabelled
one by one) whose rule map is surjective, sends `s` to `s'` with `s` alone over `s'`, whose
production map at every rule is a bijection onto the productions of the image rule, and which
keeps the surcharge field. -/
structure SkeletonMerge (G : Skeleton V) (G' : Skeleton V') (s : V) (s' : V')
    extends GrammarCoarsening.Coarsening G G' where
  /-- Every rule of `G'` is the image of a rule of `G`. -/
  vmap_surjective : Function.Surjective vmap
  /-- The start goes to the start. -/
  vmap_start : vmap s = s'
  /-- Only the start goes to the start. -/
  start_fiber : ∀ R : V, vmap R = s' → R = s
  /-- At every rule the production map is a bijection onto the productions of the image. -/
  emap_bijective : ∀ R : V, Function.Bijective (emap R)
  /-- The surcharge field is kept. -/
  cost_eq : ∀ (R : V) (p : G.Production R), G'.cost (vmap R) (emap R p) = G.cost R p

end Skeleton

namespace GrammarIso

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.ResidualLedger PricedGrammars.GrammarCoarsening

variable {V : Type} [Fintype V] {W : Type} [Fintype W]

/-- An **isomorphism of grammars**: a bijection on rules, a bijection on each
rule's productions, and equal multiplicities across both. -/
structure Iso (G : Skeleton V) (H : Skeleton W) where
  /-- The bijection on rules. -/
  vmap : V ≃ W
  /-- The bijection on a rule's productions. -/
  emap : ∀ R : V, G.Production R ≃ H.Production (vmap R)
  /-- Multiplicities agree. -/
  mult_eq : ∀ (R : V) (p : G.Production R) (S : V),
    H.mult (vmap R) (emap R p) (vmap S) = G.mult R p S

namespace Iso

variable {G : Skeleton V} {H : Skeleton W}

/-- **An isomorphism is a coarsening**, with every one of its maps a bijection. -/
noncomputable def coarsening (φ : Iso G H) : Coarsening G H where
  vmap := fun R => φ.vmap R
  emap := fun R p => φ.emap R p
  ref := fun R p =>
    Equiv.sigmaCongr φ.vmap.symm fun T => finCongr (by
      rw [← φ.mult_eq R p (φ.vmap.symm T), Equiv.apply_symm_apply])
  ref_fst := fun R p x => by
    change φ.vmap (φ.vmap.symm x.1) = x.1
    exact φ.vmap.apply_symm_apply x.1

/-- The induced coarsening has the isomorphism's rule map. -/
@[simp] theorem coarsening_vmap (φ : Iso G H) (R : V) : φ.coarsening.vmap R = φ.vmap R := rfl

/-- The induced coarsening has the isomorphism's production map. -/
@[simp] theorem coarsening_emap (φ : Iso G H) (R : V) (p : G.Production R) :
    φ.coarsening.emap R p = φ.emap R p := rfl

variable {s : V} (φ : Iso G H) (τ : Finset (G.Derivation s)) (ν : G.Derivation s → ℝ)

end Iso

variable {F : Type} [Fintype F] [DecidableEq F]

/-- **An isomorphism matches references**: a rule references another exactly when its image
references the other's image. -/
theorem Iso.refs_iff {V : Type} [Fintype V] {W : Type} [Fintype W]
    {G : PricedGrammars.Skeleton V} {H : PricedGrammars.Skeleton W}
    (φ : PricedGrammars.GrammarIso.Iso G H) (R S : V) :
    PricedGrammars.Condensation.Refs G R S ↔ PricedGrammars.Condensation.Refs H
    ((φ.vmap : V → W) R) ((φ.vmap : V → W) S) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨φ.emap R p, by rw [φ.mult_eq]; exact hp⟩
  · rintro ⟨q, hq⟩
    refine ⟨(φ.emap R).symm q, ?_⟩
    rw [← φ.mult_eq, Equiv.apply_symm_apply]
    exact hq

/-- **An isomorphism matches reachability** in the dependency graph. -/
theorem Iso.reach_iff {V : Type} [Fintype V] {W : Type} [Fintype W]
    {G : PricedGrammars.Skeleton V} {H : PricedGrammars.Skeleton W}
    (φ : PricedGrammars.GrammarIso.Iso G H) (R S : V) :
    PricedGrammars.Condensation.ReachByStep G R S ↔ PricedGrammars.Condensation.ReachByStep H
    ((φ.vmap : V → W) R) ((φ.vmap : V → W) S) := by
  constructor
  · exact fun h => Relation.TransGen.lift φ.vmap (fun a b h => (φ.refs_iff a b).1 h) _ _ h
  · intro h
    have h' := Relation.TransGen.lift φ.vmap.symm (r := Condensation.Refs H)
      (p := Condensation.Refs G) (fun a b hab => by
        refine (φ.refs_iff _ _).2 ?_
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hab) _ _ h
    change Relation.TransGen (Condensation.Refs G) (φ.vmap.symm (φ.vmap R)) (φ.vmap.symm (φ.vmap S))
      at h'
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'

/-- **An isomorphism matches the components** of the dependency graph. -/
theorem Iso.mem_component_iff {V : Type} [Fintype V] {W : Type} [Fintype W]
    {G : PricedGrammars.Skeleton V} {H : PricedGrammars.Skeleton W}
    [DecidableEq V] [DecidableEq W] (φ : PricedGrammars.GrammarIso.Iso G H) (R S : V) : S ∈
    PricedGrammars.Condensation.component G R ↔ (φ.vmap : V → W) S ∈
    PricedGrammars.Condensation.component H ((φ.vmap : V → W) R) := by
  rw [Condensation.mem_component_iff, Condensation.mem_component_iff, φ.reach_iff, φ.reach_iff,
    φ.vmap.injective.eq_iff]

end GrammarIso

open PricedGrammars.GrammarCoarsening in
/-- **An isomorphism of skeletons carries the referenced rules**: `x` references `y` exactly when
the image of `x` references the image of `y`. -/
theorem Skeleton.SkeletonIso.exists_mult_ne_zero_iff {W : Type*} {W' : Type*} [Fintype W]
    [Fintype W'] {G : PricedGrammars.Skeleton W}
    {G' : PricedGrammars.Skeleton W'} {s : W} {s' : W'} (e : G.SkeletonIso G' s s')
    (x y : W) : (∃ r, G.mult x r y ≠ (0 : ℕ)) ↔ ∃ p, G'.mult ((e.ruleEquiv : W → W') x) p
    ((e.ruleEquiv : W → W') y) ≠ (0 : ℕ) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨e.productionEquiv x r, by rw [e.mult_eq]; exact hr⟩
  · rintro ⟨p, hp⟩
    refine ⟨(e.productionEquiv x).symm p, ?_⟩
    rw [← e.mult_eq, Equiv.apply_symm_apply]
    exact hp

/-- **Sums over the reachable parts agree**: a sum over the rules of `G'` vanishing off the rules
reachable from `R₀'` equals a sum over the rules of `G` vanishing off the rules reachable from
`R₀`, when the terms agree at corresponding reachable rules. -/
theorem Skeleton.ReachAgreement.sum_eq_of_reach {V : Type*} [Fintype V] {V' : Type*}
    [Fintype V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} {R₀ : V} {R₀' : V'}
    (a : G.ReachAgreement G' R₀ R₀') {F : V → ℝ} {F' : V' → ℝ}
    (hF : ∀ (S : V), ¬G.Reach R₀ S → F S = (0 : ℝ))
    (hF' : ∀ (S' : V'), ¬G'.Reach R₀' S' → F' S' = (0 : ℝ))
    (h : ∀ (S : { S // G.Reach R₀ S }), F' (↑((a.ruleEquiv : { S // G.Reach R₀ S } → { S' //
        G'.Reach R₀' S' }) S) : V') = F (↑S : V)) :
    ∑ S', F' S' = ∑ S, F S := by
  classical
  have e1 : ∑ S : {S' : V' // ¬ G'.Reach R₀' S'}, F' S.1 = 0 :=
    Finset.sum_eq_zero fun S _ => hF' S.1 S.2
  have e2 : ∑ S : {S : V // ¬ G.Reach R₀ S}, F S.1 = 0 :=
    Finset.sum_eq_zero fun S _ => hF S.1 S.2
  rw [← Fintype.sum_subtype_add_sum_subtype (fun S' => G'.Reach R₀' S') F',
    ← Fintype.sum_subtype_add_sum_subtype (fun S => G.Reach R₀ S) F, e1, e2, add_zero, add_zero]
  exact (Fintype.sum_equiv a.ruleEquiv _ _ fun S => (h S).symm).symm

/-- **A productive rule has a productive image** along an isomorphism. -/
theorem Skeleton.SkeletonIso.isProductive_map {V : Type*} [Fintype V] {V' : Type*}
    [Fintype V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} {s : V} {s' : V'} (e : G.SkeletonIso G' s s')
    {R : V} (h : G.IsProductive R) : G'.IsProductive ((e.ruleEquiv : V → V') R) := by
  induction h with
  | @step R p _ ih =>
    refine IsProductive.step (e.productionEquiv R p) fun S' hS' => ?_
    have hS : G.mult R p (e.ruleEquiv.symm S') ≠ 0 := by
      rw [← e.mult_eq, Equiv.apply_symm_apply]
      exact hS'
    have := ih _ hS
    rwa [Equiv.apply_symm_apply] at this

/-- **Productivity is carried** to the image skeleton. Here `G` is productive. -/
theorem Skeleton.SkeletonIso.productive {V : Type*} [Fintype V] {V' : Type*} [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    {s : V} {s' : V'} (e : G.SkeletonIso G' s s') (h : G.Productive) : G'.Productive := fun R' => by
  have := e.isProductive_map (h (e.ruleEquiv.symm R'))
  rwa [Equiv.apply_symm_apply] at this

/-- **Products over the reachable parts agree**: a product over the rules of `G'` equal to one
off the rules reachable from `R₀'` equals a product over the rules of `G` equal to one off the
rules reachable from `R₀`, when the factors agree at corresponding reachable rules. -/
theorem Skeleton.ReachAgreement.prod_eq_of_reach {V : Type*} [Fintype V] {V' : Type*}
    [Fintype V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} {R₀ : V} {R₀' : V'}
    (a : G.ReachAgreement G' R₀ R₀') {F : V → ℝ} {F' : V' → ℝ}
    (hF : ∀ (S : V), ¬G.Reach R₀ S → F S = (1 : ℝ))
    (hF' : ∀ (S' : V'), ¬G'.Reach R₀' S' → F' S' = (1 : ℝ))
    (h : ∀ (S : { S // G.Reach R₀ S }), F' (↑((a.ruleEquiv : { S // G.Reach R₀ S } → { S' //
        G'.Reach R₀' S' }) S) : V') = F (↑S : V)) :
    ∏ S', F' S' = ∏ S, F S := by
  classical
  have e1 : ∏ S : {S' : V' // ¬ G'.Reach R₀' S'}, F' S.1 = 1 :=
    Finset.prod_eq_one fun S _ => hF' S.1 S.2
  have e2 : ∏ S : {S : V // ¬ G.Reach R₀ S}, F S.1 = 1 :=
    Finset.prod_eq_one fun S _ => hF S.1 S.2
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun S' => G'.Reach R₀' S') F',
    ← Fintype.prod_subtype_mul_prod_subtype (fun S => G.Reach R₀ S) F, e1, e2, mul_one, mul_one]
  exact (Fintype.prod_equiv a.ruleEquiv _ _ fun S => (h S).symm).symm

/-- The **composite of two isomorphisms of skeletons with starts**. -/
def Skeleton.SkeletonIso.trans {U : Type*} {V : Type*} {W : Type*} [Fintype U] [Fintype V]
    [Fintype W] {F : PricedGrammars.Skeleton U}
    {G : PricedGrammars.Skeleton V} {H : PricedGrammars.Skeleton W}
    {r : U} {s : V} {t : W} (e : F.SkeletonIso G r s) (f : G.SkeletonIso H s t) : F.SkeletonIso H r
    t where
  ruleEquiv := e.ruleEquiv.trans f.ruleEquiv
  ruleEquiv_start := by
    change f.ruleEquiv (e.ruleEquiv r) = t
    rw [e.ruleEquiv_start, f.ruleEquiv_start]
  productionEquiv R := (e.productionEquiv R).trans (f.productionEquiv (e.ruleEquiv R))
  mult_eq R p S := (f.mult_eq _ _ _).trans (e.mult_eq R p S)
  cost_eq R p := (f.cost_eq _ _).trans (e.cost_eq R p)

/-- An isomorphism of skeletons reflects productive rules. -/
theorem Skeleton.SkeletonIso.isProductive_of_map {V : Type*} {W : Type*} [Fintype V]
    [Fintype W] {G : PricedGrammars.Skeleton V}
    {H : PricedGrammars.Skeleton W} {s : V} {t : W} (e : G.SkeletonIso H s t) {R : V}
    (h : H.IsProductive ((e.ruleEquiv : V → W) R)) : G.IsProductive R := by
  suffices key : ∀ R', H.IsProductive R' → ∀ R, e.ruleEquiv R = R' → G.IsProductive R from
    key _ h R rfl
  intro R' h'
  induction h' with
  | @step R' p' _ ih =>
    intro R hR
    subst hR
    refine .step ((e.productionEquiv R).symm p') fun S hm => ih (e.ruleEquiv S) ?_ S rfl
    rwa [← e.mult_eq, Equiv.apply_symm_apply] at hm

end PricedGrammars
