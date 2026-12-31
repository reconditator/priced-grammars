/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.InliningTransitivity
public import PricedGrammars.Countable.SkeletonRuleIso

/-!
# Inlining along an isomorphism of countable skeletons

An isomorphism `G ≅ G'` of countable skeletons (`CountableSkeleton.SkeletonRuleIso`) carries a set
`V₀` of rules of `G` to the set `V₁` of their images. It then carries the killed region at `V₀` to
the killed region at `V₁`, every block at `V₀` to a block at `V₁` with the reference multiset read
along the rule bijection, the block law of every row function and the accumulated charge of every
charge (each carried production by production), and the grammar inlined onto `V₀` to the grammar
inlined onto `V₁`.

## Main definitions

* `CountableSkeleton.SkeletonRuleIso.killedRegionIso` — the isomorphism of the killed regions.
* `CountableSkeleton.SkeletonRuleIso.blockEquiv` — the bijection of the blocks at every rule.
* `CountableSkeleton.SkeletonRuleIso.inlineOntoIso` — the isomorphism of the inlined grammars.
* `CountableSkeleton.twiceInlineIso` — inlining twice is inlining once, as an isomorphism of the
  inlined grammars.

## Main results

All results take an isomorphism `e` and sets `V₀`, `V₁` with `ρ R ∈ V₁ ↔ R ∈ V₀`.
* `CountableSkeleton.SkeletonRuleIso.blockMult_blockEquiv` — the reference multiset of the image
  block is the reference multiset read along the rule bijection.
* `CountableSkeleton.SkeletonRuleIso.blockLaw_blockEquiv`,
  `CountableSkeleton.SkeletonRuleIso.inlineOntoCharge_blockEquiv`,
  `CountableSkeleton.SkeletonRuleIso.nodeCount_blockEquiv` — block law, accumulated charge and size
  are kept (row functions and charges corresponding production by production).

## Modeling decisions

* The image set `V₁` is a parameter with the membership condition `ρ R ∈ V₁ ↔ R ∈ V₀`, so that a
  caller's own description of the image set is used without a rewrite of the block types.

## Scope

The inlined grammars need a block at every rule of their core sets; both families of blocks are
taken as arguments.

## Tags

countable skeleton, isomorphism, killed region, block, inlining
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

namespace SkeletonRuleIso

variable {V V' : Type*} {G : CountableSkeleton V} {G' : CountableSkeleton V'}
  (e : SkeletonRuleIso G G') {V₀ : Set V} {V₁ : Set V'}

/-- **The isomorphism of the killed regions** at a set of rules and at its image. -/
def killedRegionIso (hV : ∀ R, e.ruleEquiv R ∈ V₁ ↔ R ∈ V₀) :
    SkeletonRuleIso (G.killedRegion V₀) (G'.killedRegion V₁) :=
  ofMultEq e.ruleEquiv e.productionEquiv fun R p S => by
    classical
    rw [Finsupp.filter_apply, Finsupp.filter_apply, e.mult_eq]
    simp only [hV]

/-- **The bijection of the blocks** at a set of rules and at its image, at every rule. -/
def blockEquiv (hV : ∀ R, e.ruleEquiv R ∈ V₁ ↔ R ∈ V₀)
    (R : V) : G.Block V₀ R ≃ G'.Block V₁ (e.ruleEquiv R) :=
  (e.killedRegionIso hV).derivationEquiv R

theorem blockEquiv_apply (hV : ∀ R, e.ruleEquiv R ∈ V₁ ↔ R ∈ V₀) {R : V} (b : G.Block V₀ R) :
    e.blockEquiv hV R b = (e.killedRegionIso hV).mapDerivation b := rfl

open Classical in
theorem filter_mult (hV : ∀ R, e.ruleEquiv R ∈ V₁ ↔ R ∈ V₀) (R : V) (p : G.Production R) :
    (G'.mult (e.ruleEquiv R) (e.productionEquiv R p)).filter (· ∈ V₁) =
      ((G.mult R p).filter (· ∈ V₀)).mapDomain e.ruleEquiv := by
  classical
  ext S'
  obtain ⟨S, rfl⟩ := e.ruleEquiv.surjective S'
  rw [Finsupp.mapDomain_apply e.ruleEquiv.injective, Finsupp.filter_apply, Finsupp.filter_apply,
    e.mult_eq]
  simp only [hV]

/-- **The reference multiset of the image block** is the reference multiset read along the rule
bijection. -/
theorem blockMult_blockEquiv (hV : ∀ R, e.ruleEquiv R ∈ V₁ ↔ R ∈ V₀) {R : V}
    (b : G.Block V₀ R) :
    G'.blockMult V₁ (e.blockEquiv hV R b) = (G.blockMult V₀ b).mapDomain e.ruleEquiv := by
  classical
  rw [blockEquiv_apply]
  induction b with
  | node p ch ih =>
    have h1 : G'.blockMult V₁ ((e.killedRegionIso hV).mapDerivation (.node p ch)) =
        (G'.mult (e.ruleEquiv _) (e.productionEquiv _ p)).filter (· ∈ V₁) +
          ∑ S ∈ ((G.killedRegion V₀).mult _ p).support, ∑ i,
            G'.blockMult V₁ ((e.killedRegionIso hV).mapDerivation (ch S i)) := by
      rw [mapDerivation_node]
      exact (blockMult_node _ _ _).trans
        (congrArg _ ((e.killedRegionIso hV).sum_node p ch fun σ => G'.blockMult V₁ σ))
    refine h1.trans ?_
    rw [blockMult_node, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum]
    congr 1
    · exact e.filter_mult hV _ p
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finsupp.mapDomain_finsetSum]
      exact Finset.sum_congr rfl fun i _ => ih S i

/-- **The block law is kept** for row functions corresponding production by production. -/
theorem blockLaw_blockEquiv (hV : ∀ R, e.ruleEquiv R ∈ V₁ ↔ R ∈ V₀) {Q : ∀ R, G.Production R → ℝ≥0∞}
    {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hQ : ∀ R p, Q' (e.ruleEquiv R) (e.productionEquiv R p) = Q R p) {R : V}
    (b : G.Block V₀ R) :
    G'.blockLaw Q' V₁ (e.ruleEquiv R) (e.blockEquiv hV R b) = G.blockLaw Q V₀ R b :=
  (e.killedRegionIso hV).derivMass_mapDerivation hQ b

/-- **The accumulated charge is kept** for charges corresponding production by production. -/
theorem accumulatedCharge_blockEquiv (hV : ∀ R, e.ruleEquiv R ∈ V₁ ↔ R ∈ V₀)
    {γ : ∀ R, G.Production R → ℝ≥0}
    {γ' : ∀ R, G'.Production R → ℝ≥0}
    (hγ : ∀ R p, γ' (e.ruleEquiv R) (e.productionEquiv R p) = γ R p) {R : V}
    (b : G.Block V₀ R) :
    Derivation.accumulatedCharge (G := G'.killedRegion V₁) γ' (e.blockEquiv hV R b) =
      Derivation.accumulatedCharge (G := G.killedRegion V₀) γ b :=
  (e.killedRegionIso hV).accumulatedCharge_mapDerivation hγ b

/-- **The size of a block is kept.** -/
theorem nodeCount_blockEquiv (hV : ∀ R, e.ruleEquiv R ∈ V₁ ↔ R ∈ V₀) {R : V} (b : G.Block V₀ R) :
    Derivation.nodeCount (G := G'.killedRegion V₁) (e.blockEquiv hV R b) =
      Derivation.nodeCount (G := G.killedRegion V₀) b :=
  (e.killedRegionIso hV).nodeCount_mapDerivation b

/-- The bijection of the core rule sets. -/
def coreEquiv (hV : ∀ R, e.ruleEquiv R ∈ V₁ ↔ R ∈ V₀)
    : V₀ ≃ V₁ := e.ruleEquiv.subtypeEquiv fun R => (hV R).symm

theorem coe_coreEquiv (hV : ∀ R, e.ruleEquiv R ∈ V₁ ↔ R ∈ V₀)
    (R : V₀) : (e.coreEquiv hV R : V') = e.ruleEquiv R := rfl

/-- **The isomorphism of the inlined grammars**: the grammar inlined onto `V₀` and the grammar
inlined onto the image set `V₁`, block for block. -/
def inlineOntoIso (hV : ∀ R, e.ruleEquiv R ∈ V₁ ↔ R ∈ V₀) (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hne' : ∀ R : V₁, Nonempty (G'.Block V₁ R)) :
    SkeletonRuleIso (G.inlineOnto V₀ hne) (G'.inlineOnto V₁ hne') :=
  ofMultEq (e.coreEquiv hV) (fun R => e.blockEquiv hV R) fun R b S => by
    change (G'.blockMult V₁ (e.blockEquiv hV R b)) (e.ruleEquiv S) = G.blockMult V₀ b S
    rw [blockMult_blockEquiv, Finsupp.mapDomain_apply e.ruleEquiv.injective]

/-- **The accumulated charge of an inlined production is kept** for charges corresponding production
by production. -/
theorem inlineOntoCharge_blockEquiv (hV : ∀ R, e.ruleEquiv R ∈ V₁ ↔ R ∈ V₀)
    {γ : ∀ R, G.Production R → ℝ≥0}
    {γ' : ∀ R, G'.Production R → ℝ≥0}
    (hγ : ∀ R p, γ' (e.ruleEquiv R) (e.productionEquiv R p) = γ R p) (R : V₀)
    (b : G.Block V₀ R) :
    G'.inlineOntoCharge γ' V₁ (e.coreEquiv hV R) (e.blockEquiv hV R b) =
      G.inlineOntoCharge γ V₀ R b := by
  simp only [inlineOntoCharge, coe_coreEquiv]
  rw [e.accumulatedCharge_blockEquiv hV hγ]

end SkeletonRuleIso

section Twice

variable {V : Type*} {G : CountableSkeleton V} {V₀ V₀' : Set V}

/-- The rules of the twice-inlined grammar and the core rule set of the once-inlined one, for
`V₀ ⊆ V₀′`. -/
def twiceRuleEquiv (h : V₀ ⊆ V₀') : {k : V₀' | ↑k ∈ V₀} ≃ V₀ where
  toFun k := ⟨k.1.1, k.2⟩
  invFun k := ⟨⟨k.1, h k.2⟩, k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Inlining twice is inlining once, as an isomorphism**: for `V₀ ⊆ V₀'`, the grammar inlined
onto `V₀'` and then onto `V₀'' = {k ∈ V₀' | k ∈ V₀}` is isomorphic to the grammar inlined onto
`V₀`, a block of blocks to its expansion. -/
def twiceInlineIso (h : V₀ ⊆ V₀') (hne' : ∀ R : V₀', Nonempty (G.Block V₀' R))
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) :
    SkeletonRuleIso ((G.inlineOnto V₀' hne').inlineOnto {k : V₀' | ↑k ∈ V₀}
      (G.nonempty_inlineOnto_block h hne' hne)) (G.inlineOnto V₀ hne) :=
  SkeletonRuleIso.ofMultEq (twiceRuleEquiv h) (fun k => G.inlineOntoBlockEquiv h hne' k.1)
    fun k σ S => (G.inlineOnto_inlineOnto_mult_apply h hne' hne k σ S).symm

end Twice

end CountableSkeleton

end PricedGrammars

end
