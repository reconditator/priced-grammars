/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw

/-!
# Isomorphisms of countable skeletons

Two countable skeletons are *isomorphic* when their rules correspond, the productions of every rule
correspond to those of its image, and at every pair of corresponding productions the references to
every rule correspond to the references to its image. A derivation of the first is then read in the
second production by production and reference by reference; this is a bijection of derivations from
every rule onto the derivations from its image, and it carries the mass of a row function, the
accumulated charge of a charge and the size whenever the row function and the charge are carried
production by production.

## Main definitions

* `CountableSkeleton.SkeletonRuleIso` — an isomorphism of countable skeletons: a bijection of the
  rules, of the productions of every rule onto those of its image, and of the references.
* `CountableSkeleton.SkeletonRuleIso.ofMultEq` — the isomorphism given by bijections of rules and
  productions that carry the reference multisets (the references matched in their order).
* `CountableSkeleton.SkeletonRuleIso.mapDerivation`,
  `CountableSkeleton.SkeletonRuleIso.derivationEquiv` — a derivation read through an isomorphism,
  and the bijection of derivations at every rule.
* `CountableSkeleton.SkeletonRuleIso.ofSameRules` — the isomorphism of two skeletons on the same
  rules given by bijections of the productions of every rule and of the references, with the
  identity bijection of the rules.
* `CountableSkeleton.SkeletonRuleIso.refl`, `CountableSkeleton.SkeletonRuleIso.trans` — the
  identity isomorphism and the composite of two isomorphisms.
* `CountableSkeleton.SkeletonRuleIso.symm` — the reverse isomorphism, built from the inverse
  bijections of rules, productions and references.

## Main results

* `CountableSkeleton.SkeletonRuleIso.mult_eq` — corresponding productions have corresponding
  reference multisets.
* `CountableSkeleton.SkeletonRuleIso.mapDerivation_bijective` — reading through an isomorphism is a
  bijection of derivations at every rule.
* `CountableSkeleton.SkeletonRuleIso.derivMass_mapDerivation`,
  `CountableSkeleton.SkeletonRuleIso.accumulatedCharge_mapDerivation`,
  `CountableSkeleton.SkeletonRuleIso.nodeCount_mapDerivation` — the mass of a row function, the
  accumulated charge of a charge (each carried production by production) and the size are kept.
* `CountableSkeleton.SkeletonRuleIso.mapDerivation_ofSameRules_node` — on the same rules a node is
  read as the corresponding production with the children read at the corresponding references, with
  no transport along the rules.
* `CountableSkeleton.SkeletonRuleIso.symm_read` — a function of productions carried by an
  isomorphism is carried back by the reverse isomorphism; no hypothesis.

## Modeling decisions

* **Rules, productions and references are data**, as in the finite
  `PricedGrammars.Skeleton.SkeletonIso` (whose multiplicities become bijections of references): a
  derivation of a countable skeleton indexes the children of a node at a rule `S` by `Fin (c_p(S))`,
  and two productions with the same reference multiset may match their children differently.
* The children of a read node at a rule `S′` are those at `S = ρ⁻¹(S′)`, transported along the
  rule bijection by `Equiv.piCongrLeft`; no cast of a rule enters a statement.
* **The reverse isomorphism reads across an equality of rules.** The productions of `R'` are
  matched with those of the preimage rule through the productions of its image `ρ(ρ⁻¹ R')`, cast
  along `ρ(ρ⁻¹ R') = R'` (`CountableSkeleton.apply_cast_symm_production`); the bijections of
  references are the inverse ones, matched in their order across the same equality. The cast never
  enters a statement: `CountableSkeleton.SkeletonRuleIso.symm_read` is the way to read the reverse
  isomorphism.

## Scope

No start rule is carried (a countable skeleton has none), and no row function, charge or law is
part of the structure: the transfer lemmas take them with the hypothesis that they correspond
production by production. The reverse isomorphism `CountableSkeleton.SkeletonRuleIso.symm` is not
shown to compose to the identity with the isomorphism; only its rule bijection and its reading of
functions of productions are stated. The transfer of the expected charge, the solved charge, the
chart and exactness are not stated here.

## Tags

countable skeleton, isomorphism, reverse isomorphism, relabelling, derivation, transfer
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

variable {V V' : Type*}

/-- An **isomorphism of countable skeletons**: a bijection `ρ` of the rules, a bijection of the
productions of every rule `R` onto those of `ρ R`, and for every production a bijection of its
references to every rule `S` onto those of the corresponding production to `ρ S`. -/
structure SkeletonRuleIso (G : CountableSkeleton V) (G' : CountableSkeleton V') where
  /-- The bijection of the rules. -/
  ruleEquiv : V ≃ V'
  /-- The bijection of the productions of a rule onto those of its image. -/
  productionEquiv : ∀ R, G.Production R ≃ G'.Production (ruleEquiv R)
  /-- The bijection of the references to a rule onto those to its image. -/
  refEquiv : ∀ R (p : G.Production R) S,
    Fin (G.mult R p S) ≃ Fin (G'.mult (ruleEquiv R) (productionEquiv R p) (ruleEquiv S))

/-- Reading a function of productions across an equality of rules, through the inverse cast. -/
theorem apply_cast_symm_production (G : CountableSkeleton V) {X : Sort*}
    (f : ∀ R, G.Production R → X) {x y : V} (h : x = y) (q : G.Production y) :
    f x ((Equiv.cast (congrArg G.Production h)).symm q) = f y q := by
  subst h
  rfl

namespace SkeletonRuleIso

variable {G : CountableSkeleton V} {G' : CountableSkeleton V'}

/-- **The isomorphism of bijections that carry the reference multisets**: the references of
corresponding productions are matched in their order. -/
def ofMultEq (ρ : V ≃ V') (π : ∀ R, G.Production R ≃ G'.Production (ρ R))
    (h : ∀ R p S, G'.mult (ρ R) (π R p) (ρ S) = G.mult R p S) : SkeletonRuleIso G G' where
  ruleEquiv := ρ
  productionEquiv := π
  refEquiv R p S := finCongr (h R p S).symm

/-- **The isomorphism on the same rules**: bijections of the productions of every rule and, for
every production, of its references to every rule onto those of the corresponding production,
with the identity bijection of the rules. -/
def ofSameRules {G G' : CountableSkeleton V} (π : ∀ R, G.Production R ≃ G'.Production R)
    (σ : ∀ R (p : G.Production R) S, Fin (G.mult R p S) ≃ Fin (G'.mult R (π R p) S)) :
    SkeletonRuleIso G G' where
  ruleEquiv := Equiv.refl V
  productionEquiv := π
  refEquiv := σ

/-- **The identity isomorphism** of a countable skeleton. -/
def refl (G : CountableSkeleton V) : SkeletonRuleIso G G :=
  ofSameRules (fun _ => Equiv.refl _) fun _ _ _ => Equiv.refl _

variable (e : SkeletonRuleIso G G')

/-- **Corresponding productions have corresponding reference multisets.** -/
theorem mult_eq (R : V) (p : G.Production R) (S : V) :
    G'.mult (e.ruleEquiv R) (e.productionEquiv R p) (e.ruleEquiv S) = G.mult R p S := by
  simpa using (Fintype.card_congr (e.refEquiv R p S)).symm

/-- The reference multiset of the corresponding production is the reference multiset read along the
rule bijection. -/
theorem mult_eq_mapDomain (R : V) (p : G.Production R) :
    G'.mult (e.ruleEquiv R) (e.productionEquiv R p) = (G.mult R p).mapDomain e.ruleEquiv := by
  ext S'
  obtain ⟨S, rfl⟩ := e.ruleEquiv.surjective S'
  rw [e.mult_eq, Finsupp.mapDomain_apply e.ruleEquiv.injective]

/-- The support of the corresponding reference multiset is the image of the support. -/
theorem support_mult (R : V) (p : G.Production R) :
    (G'.mult (e.ruleEquiv R) (e.productionEquiv R p)).support =
      (G.mult R p).support.map e.ruleEquiv.toEmbedding := by
  ext S'
  obtain ⟨S, rfl⟩ := e.ruleEquiv.surjective S'
  simp [Finsupp.mem_support_iff, e.mult_eq]

/-- The family of children of a read node, indexed by the rules of the second skeleton. -/
abbrev ChildFamily (R : V) (p : G.Production R) : V' → Type _ := fun S' =>
  Fin (G'.mult (e.ruleEquiv R) (e.productionEquiv R p) S') → G'.Derivation S'

/-- **A derivation read through an isomorphism**: every production is replaced by the
corresponding one, every child at a rule `S` by the read child at the corresponding reference to
`ρ S`. -/
def mapDerivation : ∀ {R : V}, G.Derivation R → G'.Derivation (e.ruleEquiv R)
  | R, .node p ch => .node (e.productionEquiv R p)
      (Equiv.piCongrLeft (e.ChildFamily R p) e.ruleEquiv fun S j =>
        mapDerivation (ch S ((e.refEquiv R p S).symm j)))

theorem mapDerivation_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    e.mapDerivation (.node p ch) =
      .node (e.productionEquiv R p)
        (Equiv.piCongrLeft (e.ChildFamily R p) e.ruleEquiv fun S j =>
          e.mapDerivation (ch S ((e.refEquiv R p S).symm j))) := by
  rw [mapDerivation]

/-- The children of a read node at the image of a rule are the read children. -/
theorem piCongrLeft_apply_ruleEquiv {R : V} (p : G.Production R)
    (f : ∀ S, Fin (G'.mult (e.ruleEquiv R) (e.productionEquiv R p) (e.ruleEquiv S)) →
      G'.Derivation (e.ruleEquiv S)) (S : V) :
    Equiv.piCongrLeft (e.ChildFamily R p) e.ruleEquiv f (e.ruleEquiv S) = f S :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

/-- **On the same rules a node is read without transport**: the corresponding production, with
the read child at the corresponding reference. -/
theorem mapDerivation_ofSameRules_node {G G' : CountableSkeleton V}
    (π : ∀ R, G.Production R ≃ G'.Production R)
    (σ : ∀ R (p : G.Production R) S, Fin (G.mult R p S) ≃ Fin (G'.mult R (π R p) S)) {R : V}
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (ofSameRules π σ).mapDerivation (.node p ch) =
      .node (π R p) fun S j => (ofSameRules π σ).mapDerivation (ch S ((σ R p S).symm j)) := by
  rw [mapDerivation_node]
  congr 1

theorem mapDerivation_injective (R : V) : Function.Injective (e.mapDerivation (R := R)) := by
  intro τ₁
  induction τ₁ with
  | node p ch ih =>
    intro τ₂ h
    cases τ₂ with
    | node p₂ ch₂ =>
      rw [mapDerivation_node, mapDerivation_node] at h
      injection h with h0 h1 h2
      obtain rfl := (e.productionEquiv _).injective h1
      have h2 := eq_of_heq h2
      congr 1
      funext S i
      have h3 := congrFun (congrFun h2 (e.ruleEquiv S)) (e.refEquiv _ p S i)
      rw [piCongrLeft_apply_ruleEquiv, piCongrLeft_apply_ruleEquiv] at h3
      simp only [Equiv.symm_apply_apply] at h3
      exact ih S i h3

theorem exists_mapDerivation_eq {R' : V'} (σ : G'.Derivation R') :
    ∀ R (h : e.ruleEquiv R = R'), ∃ τ : G.Derivation R, h ▸ e.mapDerivation τ = σ := by
  induction σ with
  | @node R' p' ch' ih =>
    intro R h
    subst h
    obtain ⟨p, rfl⟩ := (e.productionEquiv R).surjective p'
    have key : ∀ S (i : Fin (G.mult R p S)), ∃ τ : G.Derivation S,
        e.mapDerivation τ = ch' (e.ruleEquiv S) (e.refEquiv R p S i) :=
      fun S i => ih _ _ S rfl
    choose τ hτ using key
    refine ⟨.node p τ, ?_⟩
    change e.mapDerivation (.node p τ) = _
    rw [mapDerivation_node]
    congr 1
    funext S' j
    obtain ⟨S, rfl⟩ := e.ruleEquiv.surjective S'
    rw [piCongrLeft_apply_ruleEquiv, hτ, Equiv.apply_symm_apply]

theorem mapDerivation_surjective (R : V) : Function.Surjective (e.mapDerivation (R := R)) :=
  fun σ => e.exists_mapDerivation_eq σ R rfl

/-- **Reading through an isomorphism is a bijection of derivations** at every rule. -/
theorem mapDerivation_bijective (R : V) : Function.Bijective (e.mapDerivation (R := R)) :=
  ⟨e.mapDerivation_injective R, e.mapDerivation_surjective R⟩

/-- **The bijection of derivations** of an isomorphism, from every rule onto its image. -/
def derivationEquiv (R : V) : G.Derivation R ≃ G'.Derivation (e.ruleEquiv R) :=
  Equiv.ofBijective _ (e.mapDerivation_bijective R)

theorem derivationEquiv_apply {R : V} (τ : G.Derivation R) :
    e.derivationEquiv R τ = e.mapDerivation τ := rfl

theorem prod_node {M : Type*} [CommMonoid M] {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (f : ∀ {S'}, G'.Derivation S' → M) :
    ∏ S' ∈ (G'.mult (e.ruleEquiv R) (e.productionEquiv R p)).support, ∏ j,
        f (Equiv.piCongrLeft (e.ChildFamily R p) e.ruleEquiv
          (fun S j => e.mapDerivation (ch S ((e.refEquiv R p S).symm j))) S' j) =
      ∏ S ∈ (G.mult R p).support, ∏ i, f (e.mapDerivation (ch S i)) := by
  rw [e.support_mult, Finset.prod_map]
  refine Finset.prod_congr rfl fun S _ => ?_
  simp only [Equiv.coe_toEmbedding]
  rw [piCongrLeft_apply_ruleEquiv]
  exact (e.refEquiv R p S).symm.prod_comp fun i => f (e.mapDerivation (ch S i))

theorem sum_node {M : Type*} [AddCommMonoid M] {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (f : ∀ {S'}, G'.Derivation S' → M) :
    ∑ S' ∈ (G'.mult (e.ruleEquiv R) (e.productionEquiv R p)).support, ∑ j,
        f (Equiv.piCongrLeft (e.ChildFamily R p) e.ruleEquiv
          (fun S j => e.mapDerivation (ch S ((e.refEquiv R p S).symm j))) S' j) =
      ∑ S ∈ (G.mult R p).support, ∑ i, f (e.mapDerivation (ch S i)) := by
  rw [e.support_mult, Finset.sum_map]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Equiv.coe_toEmbedding]
  rw [piCongrLeft_apply_ruleEquiv]
  exact (e.refEquiv R p S).symm.sum_comp fun i => f (e.mapDerivation (ch S i))

/-- **The mass is kept** for row functions that correspond production by production. -/
theorem derivMass_mapDerivation {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p)
    {R : V} (τ : G.Derivation R) : G'.derivMass Q' (e.mapDerivation τ) = G.derivMass Q τ := by
  induction τ with
  | node p ch ih =>
    rw [mapDerivation_node, derivMass_node, derivMass_node, hQ,
      e.prod_node p ch (fun σ => G'.derivMass Q' σ)]
    exact congrArg _ (Finset.prod_congr rfl fun S _ => Finset.prod_congr rfl fun i _ => ih S i)

/-- **The accumulated charge is kept** for charges that correspond production by production. -/
theorem accumulatedCharge_mapDerivation {γ : ∀ R, G.Production R → ℝ≥0}
    {γ' : ∀ R, G'.Production R → ℝ≥0}
    (hγ : ∀ R p, γ' (e.ruleEquiv R) (e.productionEquiv R p) = γ R p)
    {R : V} (τ : G.Derivation R) :
    (e.mapDerivation τ).accumulatedCharge γ' = τ.accumulatedCharge γ := by
  induction τ with
  | node p ch ih =>
    rw [mapDerivation_node, Derivation.accumulatedCharge_node,
      Derivation.accumulatedCharge_node, hγ,
      e.sum_node p ch (fun σ => σ.accumulatedCharge γ')]
    exact congrArg _ (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i)

/-- **The size is kept.** -/
theorem nodeCount_mapDerivation {R : V} (τ : G.Derivation R) :
    (e.mapDerivation τ).nodeCount = τ.nodeCount := by
  induction τ with
  | node p ch ih =>
    rw [mapDerivation_node, Derivation.nodeCount_node, Derivation.nodeCount_node,
      e.sum_node p ch (fun σ => σ.nodeCount)]
    exact congrArg _ (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i)

variable {V'' : Type*} {G'' : CountableSkeleton V''}

/-- **The composite of two isomorphisms.** -/
def trans (e' : SkeletonRuleIso G' G'') : SkeletonRuleIso G G'' where
  ruleEquiv := e.ruleEquiv.trans e'.ruleEquiv
  productionEquiv R := (e.productionEquiv R).trans (e'.productionEquiv (e.ruleEquiv R))
  refEquiv R p S := (e.refEquiv R p S).trans
    (e'.refEquiv (e.ruleEquiv R) (e.productionEquiv R p) (e.ruleEquiv S))

theorem trans_ruleEquiv (e' : SkeletonRuleIso G' G'') (R : V) :
    (e.trans e').ruleEquiv R = e'.ruleEquiv (e.ruleEquiv R) := rfl

theorem trans_productionEquiv (e' : SkeletonRuleIso G' G'') (R : V) (p : G.Production R) :
    (e.trans e').productionEquiv R p = e'.productionEquiv (e.ruleEquiv R) (e.productionEquiv R p) :=
  rfl

/-- **The reverse isomorphism of an isomorphism of countable skeletons**: the inverse bijection
of the rules, at every rule `R'` the inverse of the bijection of the productions of its preimage,
and the inverse bijections of references. -/
def symm : SkeletonRuleIso G' G where
  ruleEquiv := e.ruleEquiv.symm
  productionEquiv R' := ((e.productionEquiv (e.ruleEquiv.symm R')).trans
    (Equiv.cast (congrArg G'.Production (e.ruleEquiv.apply_symm_apply R')))).symm
  refEquiv R' q S' := (finCongr (by
      rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply (e.productionEquiv _),
        e.ruleEquiv.apply_symm_apply S']
      exact (G'.apply_cast_symm_production (fun X r => G'.mult X r S')
        (e.ruleEquiv.apply_symm_apply R') q).symm)).trans
    (e.refEquiv _ _ _).symm

/-- The rule bijection of the reverse isomorphism is the inverse rule bijection. -/
@[simp]
theorem symm_ruleEquiv : e.symm.ruleEquiv = e.ruleEquiv.symm :=
  rfl

/-- **A function of productions carried by an isomorphism is carried back by the reverse
isomorphism.** -/
theorem symm_read {X : Sort*} (f : ∀ R, G.Production R → X) (f' : ∀ R', G'.Production R' → X)
    (h : ∀ R p, f' (e.ruleEquiv R) (e.productionEquiv R p) = f R p) (R' : V')
    (q : G'.Production R') :
    f (e.symm.ruleEquiv R') (e.symm.productionEquiv R' q) = f' R' q := by
  have h2 := h (e.ruleEquiv.symm R') ((e.productionEquiv (e.ruleEquiv.symm R')).symm
    ((Equiv.cast (congrArg G'.Production (e.ruleEquiv.apply_symm_apply R'))).symm q))
  rw [Equiv.apply_symm_apply (e.productionEquiv (e.ruleEquiv.symm R'))] at h2
  rw [← G'.apply_cast_symm_production f' (e.ruleEquiv.apply_symm_apply R') q, h2]
  rfl

end SkeletonRuleIso

end CountableSkeleton

end PricedGrammars

end
