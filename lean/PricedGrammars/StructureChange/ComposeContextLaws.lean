/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Divergence.VisitWeightedLedger
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.StructureChangeAdmissibility
import PricedGrammars.StructureChange.UnionComposeAdmissibility
import PricedGrammars.StructureChange.UnionComposeFamilies

/-!
# The composition read on the contexts above the substituted rule

The composition `G₁[X := s₂]` replaces the rule `X` of `G₁` by the start `s₂` of `G₂`. It gives
no map between the derivations of `G₁` and of the composition, so the two grammars are compared on
the contexts above `X`: the layer skeleton of `G₁` over `{X}` (the rules of `G₁` other than `X`,
each reference to `X` a leaf), charged by the layer charge in which every reference to `X` carries
the held value `u` of `X`, and priced at the shares of `G₁` read on the layer. The pricing output
of that layer is the context law of `G₁` at `X` held at `u`.

Two context laws matter: the one of `G₁` at its own solved charge `Γ̄₁(X)` under the family's
charge on `G₁`, and the one of the composition, at the solved charge `Γ̄₂(s₂)` of `s₂` in `G₂`
under any charge of `G₁` that agrees with the family's charge on the composition off `X`.

## Main results

For a cost family satisfying the contract and both grammars admissible under it (`G₁` from
`s₁ ≠ X`, `G₂` from `s₂`), share vectors `m₁`, `m₂`, and a charge `γ₁` of `G₁` equal to the
family's charge on the composition at every production of a rule other than `X`:

* `Skeleton.composeGraph_contextLaw_compose_mem`,
  `Skeleton.composeGraph_contextLaw_base_mem` — both context laws are proper, strictly
  positive and subcritical on the layer skeleton (the second needs only `G₁` and `m₁`);
* `Skeleton.composeGraph_contextLaw_base_eq_chart` — the context law of `G₁` at `Γ̄₁(X)` is
  the chart of `G₁` at every rule other than `X`;
* `Skeleton.composeGraph_contextLaw_compose_eq_chart` — the context law at `Γ̄₂(s₂)` under
  `γ₁` is the chart of the composition (family charge, composed shares) at every kept rule of `G₁`;
* `Skeleton.summable_composeGraph_contextLaw` — the derivation sum of the divergence from
  `s₁`, the composition's context law first, is summable;
* `Skeleton.treeDivergence_composeGraph_contextLaw_eq_zero` — that divergence is zero when
  `γ₁` agrees with the family's charge on `G₁` off `X` and `Γ̄₂(s₂) = Γ̄₁(X)` (no admissibility
  needed).

## Modeling decisions

* **The context law** is the chart of `G₁.layerSkeleton {X}` at the charge
  `G₁.layerCharge {X} γ (fun _ => u)` and the shares `G₁.layerShares {X} m`; the value `u` held at
  `X` is a surcharge on the productions referencing `X`, so the solve is the charged solve.
* **Orphans are kept.** The layer skeleton keeps every rule of `G₁` other than `X`, including the
  rules reached only through `X`; every clause is stated at all of them. The family's charge on
  the composition is positive there too: locality and the skeleton ticket make it positive on the
  whole productive composition.
* **Solved charges** are the from-zero solves `chargedLfp`; the divergence is
  `VisitKL.treeDivergence` on the layer skeleton from `s₁`, and finiteness is read as the
  summability of its derivation sum.

## Scope

Except for the zero-divergence statement, the family must satisfy the whole contract (locality and
the skeleton ticket are both used), the grammars read must be admissible, and the shares read must
be share vectors. `Skeleton.treeDivergence_composeGraph_contextLaw_eq_zero` is one direction
only: it gives zero divergence under equal charges and equal prices and says nothing about the
converse. Only the divergence in the order stated (the composition's context law first) is shown
summable.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

universe u

/-- The layer charge of the composition's context law is positive (a family satisfying the contract,
both grammars admissible, share vectors, `γ₁` the family's charge on the composition off `X`). Here
the composition is `G₁[X := s₂]`, the start `s₂` of `G₂` in place of the rule `X` of `G₁`, and its
context law holds `X` at the solved charge of `s₂` in `G₂`, under the charge `γ₁` of `G₁`. -/
theorem composeGraph_contextLaw_isPositiveCharge {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (s₁ X : V₁)
    (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁))
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ ((𝓕.family V₂).charge G₂)) {m₁ : G₁.ProdFun}
    (hm₁ : G₁.IsShareVector m₁) {m₂ : G₂.ProdFun} (hm₂ : G₂.IsShareVector m₂)
    {γ₁ : G₁.ProdFun}
    (hγ₁ : ∀ (R : V₁) (h : R ≠ X) (p : G₁.Production R),
      γ₁ R p = (𝓕.family _).charge (composeGraph G₁ X G₂ s₂) (Sum.inl ⟨R, h⟩) p) :
    (G₁.layerSkeleton {X}).IsPositiveCharge
      (G₁.layerCharge {X} γ₁ fun _ => G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂) := by
  set C := composeGraph G₁ X G₂ s₂ with hC
  set γC := (𝓕.family _).charge C with hγC
  set mC := composeProdFun G₁ X G₂ s₂ m₁ m₂ with hmC
  set u₂ := G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂ with hu₂
  set WC := C.chargedLfp γC mC with hWC
  have hprod₁ := hadm₁.productive
  have hCprod : C.Productive := composeGraph_productive G₁ X G₂ s₂ hprod₁ hadm₂.productive
  have hγCpos : C.IsPositiveCharge γC :=
    h𝓕.isLocal.isPositiveCharge_of_hasSkeletonTickets h𝓕.ticket hCprod
  have hWCfix : C.IsNonnegFixedPoint γC mC WC :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγCpos
      (composeProdFun_isUnnormalizedShares G₁ X G₂ s₂ hm₁.1 hm₂.1) hCprod
  have hWCs₂ : WC (Sum.inr s₂) = u₂ :=
    composeGraph_family_chargedLfp_inr G₁ X G₂ s₂ 𝓕 h𝓕.isLocal hprod₁
      hadm₂.productive m₁ m₂ s₂
  intro S p
  rw [layerCharge_apply, hγ₁ S.1 (Finset.notMem_singleton.1 S.2) p]
  refine add_pos_of_pos_of_nonneg
    (hγCpos (Sum.inl ⟨S.1, Finset.notMem_singleton.1 S.2⟩) p) (Finset.sum_nonneg fun T _ => ?_)
  exact mul_nonneg (Nat.cast_nonneg _) (hWCs₂ ▸ hWCfix.1 (Sum.inr s₂))

/-- **The composition's context law is proper, strictly positive and subcritical** on the layer
skeleton of `G₁` over `{X}` (a family satisfying the contract, both grammars admissible, share
vectors, `γ₁` the family's charge on the composition off `X`). Here the composition is
`G₁[X := s₂]`, the start `s₂` of `G₂` in place of the rule `X` of `G₁`, and its context law holds
`X` at the solved charge of `s₂` in `G₂`, under the charge `γ₁` of `G₁`. -/
theorem composeGraph_contextLaw_compose_mem {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (s₁ X : V₁)
    (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁))
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ ((𝓕.family V₂).charge G₂)) {m₁ : G₁.ProdFun}
    (hm₁ : G₁.IsShareVector m₁) {m₂ : G₂.ProdFun} (hm₂ : G₂.IsShareVector m₂)
    {γ₁ : G₁.ProdFun}
    (hγ₁ : ∀ (R : V₁) (h : R ≠ X) (p : G₁.Production R),
      γ₁ R p = (𝓕.family _).charge (composeGraph G₁ X G₂ s₂) (Sum.inl ⟨R, h⟩) p) :
    (G₁.layerSkeleton {X}).IsProperLaw ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} γ₁ fun _ => G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂)
      (G₁.layerShares {X} m₁)) ∧
      (G₁.layerSkeleton {X}).IsPositiveLaw ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} γ₁ fun _ => G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂)
      (G₁.layerShares {X} m₁)) ∧
      (G₁.layerSkeleton {X}).IsSubcriticalLaw ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} γ₁ fun _ => G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂)
      (G₁.layerShares {X} m₁)) :=
  ChargedChartBijection.chart_mem
    (layerSkeleton_productive G₁ hadm₁.productive {X})
    (composeGraph_contextLaw_isPositiveCharge G₁ s₁ X G₂ s₂ 𝓕 h𝓕 hadm₁ hadm₂ hm₁ hm₂ hγ₁)
    (ChargedLayer.layerShares_isShareVector hm₁ {X})

/-- The layer charge of the context law of `G₁` at its own solved charge `Γ̄₁(X)` is positive (a
family satisfying the contract, `G₁` admissible under it, a share vector). -/
theorem layerCharge_contextLaw_isPositiveCharge {V₁ : Type u} [Fintype V₁] [DecidableEq V₁]
    (G₁ : Skeleton V₁) (s₁ X : V₁) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁)) {m₁ : G₁.ProdFun}
    (hm₁ : G₁.IsShareVector m₁) :
    (G₁.layerSkeleton {X}).IsPositiveCharge
      (G₁.layerCharge {X} ((𝓕.family V₁).charge G₁)
        fun _ => G₁.chargedLfp ((𝓕.family V₁).charge G₁) m₁ X) :=
  ChargedLayer.layerCharge_isPositiveCharge
    (h𝓕.isLocal.isPositiveCharge_of_hasSkeletonTickets h𝓕.ticket hadm₁.productive) {X}
    fun _ _ => (ChargedLfp.isNonnegFixedPoint_chargedLfp
      (h𝓕.isLocal.isPositiveCharge_of_hasSkeletonTickets h𝓕.ticket hadm₁.productive)
      hm₁.1 hadm₁.productive).1 X

/-- **The context law of `G₁` at its own solved charge `Γ̄₁(X)` is proper, strictly positive and
subcritical** on the layer skeleton of `G₁` over `{X}` (a family satisfying the contract, `G₁`
admissible under it, a share vector). -/
theorem composeGraph_contextLaw_base_mem {V₁ : Type u} [Fintype V₁] [DecidableEq V₁]
    (G₁ : Skeleton V₁) (s₁ X : V₁) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁)) {m₁ : G₁.ProdFun}
    (hm₁ : G₁.IsShareVector m₁) :
    (G₁.layerSkeleton {X}).IsProperLaw ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} ((𝓕.family V₁).charge G₁)
        fun _ => G₁.chargedLfp ((𝓕.family V₁).charge G₁) m₁ X)
      (G₁.layerShares {X} m₁)) ∧
      (G₁.layerSkeleton {X}).IsPositiveLaw ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} ((𝓕.family V₁).charge G₁)
        fun _ => G₁.chargedLfp ((𝓕.family V₁).charge G₁) m₁ X)
      (G₁.layerShares {X} m₁)) ∧
      (G₁.layerSkeleton {X}).IsSubcriticalLaw ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} ((𝓕.family V₁).charge G₁)
        fun _ => G₁.chargedLfp ((𝓕.family V₁).charge G₁) m₁ X)
      (G₁.layerShares {X} m₁)) :=
  ChargedChartBijection.chart_mem
    (layerSkeleton_productive G₁ hadm₁.productive {X})
    (layerCharge_contextLaw_isPositiveCharge G₁ s₁ X 𝓕 h𝓕 hadm₁ hm₁)
    (ChargedLayer.layerShares_isShareVector hm₁ {X})

/-- **The context law of `G₁` at its own solved charge `Γ̄₁(X)` is the chart of `G₁` off `X`** (a
family satisfying the contract, `G₁` admissible under it, a share vector). -/
theorem composeGraph_contextLaw_base_eq_chart {V₁ : Type u} [Fintype V₁] [DecidableEq V₁]
    (G₁ : Skeleton V₁) (s₁ X : V₁) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁)) {m₁ : G₁.ProdFun}
    (hm₁ : G₁.IsShareVector m₁) (R : V₁) (h : R ≠ X)
    (p : G₁.Production R) :
    ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} ((𝓕.family V₁).charge G₁)
        fun _ => G₁.chargedLfp ((𝓕.family V₁).charge G₁) m₁ X)
      (G₁.layerShares {X} m₁)) ⟨R, Finset.notMem_singleton.2 h⟩ p =
      G₁.chart ((𝓕.family V₁).charge G₁) m₁ R p := by
  set γF := (𝓕.family V₁).charge G₁ with hγF
  set Γ₁ := G₁.chargedLfp γF m₁ with hΓ₁
  have hγFpos : G₁.IsPositiveCharge γF :=
    h𝓕.isLocal.isPositiveCharge_of_hasSkeletonTickets h𝓕.ticket hadm₁.productive
  have hΓ₁fix : G₁.IsNonnegFixedPoint γF m₁ Γ₁ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγFpos hm₁.1
      hadm₁.productive
  have hcongrQ : G₁.layerCharge {X} γF (fun _ => Γ₁ X) = G₁.layerCharge {X} γF Γ₁ :=
    layerCharge_congr G₁ {X} γF fun S hS => by rw [Finset.mem_singleton.1 hS]
  have hsolveQ : (G₁.layerSkeleton {X}).chargedLfp (G₁.layerCharge {X} γF Γ₁)
      (G₁.layerShares {X} m₁) = layerRestrict {X} Γ₁ :=
    ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
      (hcongrQ ▸ layerCharge_contextLaw_isPositiveCharge G₁ s₁ X 𝓕 h𝓕 hadm₁ hm₁)
      (ChargedLayer.layerShares_isShareVector hm₁ {X}).1
      (ChargedLayer.isNonnegFixedPoint_layerRestrict hΓ₁fix {X})
  change (G₁.layerSkeleton {X}).chart (G₁.layerCharge {X} γF fun _ => Γ₁ X)
    (G₁.layerShares {X} m₁) ⟨R, Finset.notMem_singleton.2 h⟩ p = _
  rw [hcongrQ, (G₁.layerSkeleton {X}).chart_eq, hsolveQ, G₁.chart_eq]
  exact layer_pricingOutput_layerRestrict G₁ {X} γF m₁ Γ₁ ⟨R, Finset.notMem_singleton.2 h⟩ p

/-- **The composition's context law is the chart of the composition at every kept rule of `G₁`**
(family charge, composed shares; a family satisfying the contract, both grammars admissible, share
vectors, `γ₁` the family's charge on the composition off `X`). Here the composition is
`G₁[X := s₂]`, the start `s₂` of `G₂` in place of the rule `X` of `G₁`, and its context law holds
`X` at the solved charge of `s₂` in `G₂`, under the charge `γ₁` of `G₁`. -/
theorem composeGraph_contextLaw_compose_eq_chart {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (s₁ X : V₁)
    (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁))
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ ((𝓕.family V₂).charge G₂)) {m₁ : G₁.ProdFun}
    (hm₁ : G₁.IsShareVector m₁) {m₂ : G₂.ProdFun} (hm₂ : G₂.IsShareVector m₂)
    {γ₁ : G₁.ProdFun}
    (hγ₁ : ∀ (R : V₁) (h : R ≠ X) (p : G₁.Production R),
      γ₁ R p = (𝓕.family _).charge (composeGraph G₁ X G₂ s₂) (Sum.inl ⟨R, h⟩) p)
    (R : V₁) (h : R ≠ X)
    (p : G₁.Production R) :
    ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} γ₁ fun _ => G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂)
      (G₁.layerShares {X} m₁)) ⟨R, Finset.notMem_singleton.2 h⟩ p =
      (composeGraph G₁ X G₂ s₂).chart ((𝓕.family _).charge (composeGraph G₁ X G₂ s₂))
        (composeProdFun G₁ X G₂ s₂ m₁ m₂) (Sum.inl ⟨R, h⟩) p := by
  set C := composeGraph G₁ X G₂ s₂ with hC
  set γC := (𝓕.family _).charge C with hγC
  set mC := composeProdFun G₁ X G₂ s₂ m₁ m₂ with hmC
  set u₂ := G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂ with hu₂
  set WC := C.chargedLfp γC mC with hWC
  have hprod₁ := hadm₁.productive
  have hCprod : C.Productive := composeGraph_productive G₁ X G₂ s₂ hprod₁ hadm₂.productive
  have hγCpos : C.IsPositiveCharge γC :=
    h𝓕.isLocal.isPositiveCharge_of_hasSkeletonTickets h𝓕.ticket hCprod
  have hWCfix : C.IsNonnegFixedPoint γC mC WC :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγCpos
      (composeProdFun_isUnnormalizedShares G₁ X G₂ s₂ hm₁.1 hm₂.1) hCprod
  have hWCs₂ : WC (Sum.inr s₂) = u₂ :=
    composeGraph_family_chargedLfp_inr G₁ X G₂ s₂ 𝓕 h𝓕.isLocal hprod₁
      hadm₂.productive m₁ m₂ s₂
  have hWCinl : ∀ (R : V₁) (h : R ≠ X), WC (Sum.inl ⟨R, h⟩) =
      G₁.layerChargedLfp {X} γ₁ m₁ (fun _ => u₂) ⟨R, Finset.notMem_singleton.2 h⟩ :=
    composeGraph_family_chargedLfp_inl G₁ s₁ X G₂ s₂ 𝓕 h𝓕 hadm₁ hadm₂ hm₁ hm₂ γ₁ hγ₁
  have hcongrP : G₁.layerCharge {X} γ₁ (fun _ => u₂) =
      G₁.layerCharge {X} γ₁ (composePull X s₂ WC) := by
    refine layerCharge_congr G₁ {X} γ₁ fun S hS => ?_
    rw [Finset.mem_singleton.1 hS, composePull, dif_pos rfl, hWCs₂]
  have hsolveP : (G₁.layerSkeleton {X}).chargedLfp
      (G₁.layerCharge {X} γ₁ fun _ => u₂) (G₁.layerShares {X} m₁) =
        layerRestrict {X} (composePull X s₂ WC) := by
    funext S
    have hS : S.1 ≠ X := Finset.notMem_singleton.1 S.2
    rw [← layerChargedLfp_eq, layerRestrict_apply, composePull, dif_neg hS, hWCinl S.1 hS]
  change (G₁.layerSkeleton {X}).chart (G₁.layerCharge {X} γ₁ fun _ => u₂)
    (G₁.layerShares {X} m₁) ⟨R, Finset.notMem_singleton.2 h⟩ p = _
  rw [(G₁.layerSkeleton {X}).chart_eq, hsolveP, hcongrP]
  refine (layer_pricingOutput_layerRestrict G₁ {X} γ₁ m₁ (composePull X s₂ WC)
    ⟨R, Finset.notMem_singleton.2 h⟩ p).trans ?_
  rw [C.chart_eq, ← hWC, pricingOutput_apply]
  refine Eq.trans ?_ (pricingOutput_apply C γC mC WC (Sum.inl ⟨R, h⟩) p).symm
  rw [composeGraph_prodCharge_inl G₁ X G₂ s₂ γC γ₁ WC ⟨R, h⟩ p (hγ₁ R h p), composePull,
    dif_neg h]
  rfl

/-- **The divergence of the two context laws has a summable derivation sum** from the start `s₁ ≠ X`
of `G₁` (the composition's context law first, that of `G₁` at its own solved charge of `X` second; a
family satisfying the contract, both grammars admissible, share vectors, `γ₁` the family's charge on
the composition off `X`). Here the composition is `G₁[X := s₂]`, the start `s₂` of `G₂` in place of
the rule `X` of `G₁`, and its context law holds `X` at the solved charge of `s₂` in `G₂`, under the
charge `γ₁` of `G₁`. -/
theorem summable_composeGraph_contextLaw {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (s₁ X : V₁)
    (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁))
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ ((𝓕.family V₂).charge G₂)) {m₁ : G₁.ProdFun}
    (hm₁ : G₁.IsShareVector m₁) {m₂ : G₂.ProdFun} (hm₂ : G₂.IsShareVector m₂)
    {γ₁ : G₁.ProdFun}
    (hγ₁ : ∀ (R : V₁) (h : R ≠ X) (p : G₁.Production R),
      γ₁ R p = (𝓕.family _).charge (composeGraph G₁ X G₂ s₂) (Sum.inl ⟨R, h⟩) p) (hX : s₁ ≠ X) :
    Summable (fun τ : (G₁.layerSkeleton {X}).Derivation ⟨s₁, Finset.notMem_singleton.2 hX⟩ =>
      τ.prob ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} γ₁ fun _ => G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂)
      (G₁.layerShares {X} m₁)) *
        (Real.log (τ.prob ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} γ₁ fun _ => G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂)
      (G₁.layerShares {X} m₁))) - Real.log (τ.prob ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} ((𝓕.family V₁).charge G₁)
        fun _ => G₁.chargedLfp ((𝓕.family V₁).charge G₁) m₁ X)
      (G₁.layerShares {X} m₁))))) := by
  have hA := composeGraph_contextLaw_compose_mem G₁ s₁ X G₂ s₂ 𝓕 h𝓕 hadm₁ hadm₂ hm₁ hm₂ hγ₁
  have hB := composeGraph_contextLaw_base_mem G₁ s₁ X 𝓕 h𝓕 hadm₁ hm₁
  exact summable_prob_mul_log_ratio hA.1 hA.2.2 hB.2.1 _

/-- **The two context laws have divergence zero under equal charges and equal held values**: when
`γ₁` is the family's charge on `G₁` off `X`, and the solved charge `Γ̄₂(s₂)` of `s₂` in `G₂` equals
the solved charge `Γ̄₁(X)` of `X` in `G₁`, the divergence from the start `s₁ ≠ X` of the
composition's context law from that of `G₁` is zero. Here the composition is `G₁[X := s₂]`, the
start `s₂` of `G₂` in place of the rule `X` of `G₁`, and its context law holds `X` at the solved
charge of `s₂` in `G₂`, under the charge `γ₁` of `G₁`. -/
theorem treeDivergence_composeGraph_contextLaw_eq_zero {V₁ V₂ : Type u} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (s₁ X : V₁)
    (hX : s₁ ≠ X) (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{u})
    (m₁ : G₁.ProdFun) (m₂ : G₂.ProdFun) (γ₁ : G₁.ProdFun)
    (hγeq : ∀ (R : V₁), R ≠ X → ∀ p : G₁.Production R, γ₁ R p = (𝓕.family V₁).charge G₁ R p)
    (hu : G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂ =
      G₁.chargedLfp ((𝓕.family V₁).charge G₁) m₁ X) :
    VisitKL.treeDivergence (G₁.layerSkeleton {X}) ⟨s₁, Finset.notMem_singleton.2 hX⟩
        ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} γ₁ fun _ => G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂)
      (G₁.layerShares {X} m₁))
      ((G₁.layerSkeleton {X}).chart
      (G₁.layerCharge {X} ((𝓕.family V₁).charge G₁)
        fun _ => G₁.chargedLfp ((𝓕.family V₁).charge G₁) m₁ X)
      (G₁.layerShares {X} m₁)) = 0 := by
  have hPQ : (G₁.layerCharge {X} γ₁ fun _ => G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂)
      =
      (G₁.layerCharge {X} ((𝓕.family V₁).charge G₁)
        fun _ => G₁.chargedLfp ((𝓕.family V₁).charge G₁) m₁ X) := by
    funext S p
    rw [layerCharge_apply, layerCharge_apply, hγeq S.1 (Finset.notMem_singleton.1 S.2) p, hu]
  rw [hPQ]
  exact VisitKL.treeDivergence_self _ _ _

end Skeleton

end PricedGrammars
