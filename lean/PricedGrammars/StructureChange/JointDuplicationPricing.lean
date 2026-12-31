/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.RecordShares
import PricedGrammars.StructureChange.MaskOrphanRecord
import PricedGrammars.StructureChange.SkeletonIsoPricing

/-!
# A merge of several classes, undone from its record, returns the priced grammar

A bisimulation merge `μ` of `G` onto `H` may fuse any number of classes. Its inverse from the
record is the joint duplication `Merge.jointDuplicate`: every merged rule copied once per
member of its class, an occurrence inside a copy assigned by the copy it sits in. This file reads
the pricing back along the isomorphism `Merge.jointDupIso` from the joint duplication onto
`G`: at equal shares, and at the keep vector of the duplication from the merge's share record.

## Main results

* `Merge.jointDuplicate_undo_pricing` — for a bisimulation merge `μ` of a grammar `G`
  admissible at `s` under a naming invariant family, with the data hypothesis (every production
  keeps its surcharge under the merge): the joint duplication is isomorphic to `G` start to start
  through the member match, a copy carries the merged production's surcharge, and along the
  isomorphism the family's charges, the charts and the from-zero solves at equal shares,
  and the base readout's solved charges and rows agree.
* `Merge.jointDuplicate_keep_pricing` — the same merge at KEEP followed by the duplication
  from its share record at KEEP, at any shares `m`: the keep vector handed on by the duplication
  is `m` read along the isomorphism, and at it the charts and the from-zero solves are
  `G`'s at `m`; the members' rows need not agree.
* `Merge.isShareVector_jointDupKeepShares` — the keep vector of a share vector is a share vector;
  `Merge.chart_jointDupKeepShares` — when every copy's production is charged as the matching
  production of `G`, the pricing at the keep vector is the pricing of `G` read on the copies.
* `Merge.jointDupShareRules_keep_eq_law` — for a productive `G`, a positive charge, a share vector
  and that charge of the duplication, the keep vector and the law vector are equal.

## Modeling decisions

* **The match is the member match.** A copy goes to the member it stands for and a copy's
  production to the production of `G` matched with it by the merge's production bijection; both
  results state the match through `Merge.productionEquiv`.
* **Admissibility on `G`.** The family is asked to be naming invariant and `G` admissible under
  it; the joint duplication inherits what the transport reads through the isomorphism.
* **Pricing coordinates only.** The objects compared are charges, share vectors, solved charges
  and the pricing output (`Skeleton.chart`); the duplication's keep vector reads the shares
  record, never a probability row.

## Scope

The merge is a bisimulation (every production map a bijection) and the data hypothesis is assumed
where the surcharge of `H` is compared. The pricing at KEEP is stated at the keep vector of the
duplication from the share record; the merge's own keep vector `Merge.keepShares` appears
only as the merge's KEEP leg, about which nothing further is claimed. That KEEP and LAW of the
duplication agree is proved when the duplication is charged as `G` is, production by production; at
other charges nothing is claimed.

## Tags

bisimulation merge, joint duplication, record, keep vector, pricing transport
-/

@[expose] public section

namespace PricedGrammars

namespace Merge

open Skeleton

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **A merge of several classes is undone by the joint duplication, with its pricing at equal
shares.** Along the member match from the joint duplication onto `G`, the copies carry the merged
surcharges under the data hypothesis, and the family's charges, the charts and the from-zero solves
at equal shares, and the base readout, return. Here the merge is a bisimulation under which every
production of `G` keeps its surcharge (the data hypothesis), the cost family is naming invariant,
and `G` is admissible from the start `s` at the family's charge. -/
theorem jointDuplicate_undo_pricing (G : Skeleton V) (s : V) (H : Skeleton U)
    (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    ∃ e : (μ.jointDuplicate hbis).SkeletonIso G μ.jointDupStart s,
      (∀ x (r : (μ.jointDuplicate hbis).Production x),
        (⟨e.ruleEquiv x, e.productionEquiv x r⟩ : Σ R, G.Production R) =
          ⟨x.2.1, (μ.productionEquiv hbis x.2.1).symm r⟩) ∧
      (∀ x (r : (μ.jointDuplicate hbis).Production x),
        (μ.jointDuplicate hbis).cost x r = H.cost (μ.vmap x.2.1) r) ∧
      (∀ x (r : (μ.jointDuplicate hbis).Production x),
        (𝓕.family _).charge (μ.jointDuplicate hbis) x r =
          (𝓕.family V).charge G (e.ruleEquiv x) (e.productionEquiv x r) ∧
        (μ.jointDuplicate hbis).chart ((𝓕.family _).charge (μ.jointDuplicate hbis))
            (μ.jointDuplicate hbis).equalShares x r =
          G.chart ((𝓕.family V).charge G) G.equalShares (e.ruleEquiv x) (e.productionEquiv x r)) ∧
      (∀ x,
        (μ.jointDuplicate hbis).chargedLfp ((𝓕.family _).charge (μ.jointDuplicate hbis))
            (μ.jointDuplicate hbis).equalShares x =
          G.chargedLfp ((𝓕.family V).charge G) G.equalShares (e.ruleEquiv x)) ∧
      ((∀ x,
          (PricingReadout.familyReadout (𝓕.family _) (μ.jointDuplicate hbis)).solvedCharge x =
            (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge (e.ruleEquiv x)) ∧
        ∀ x (r : (μ.jointDuplicate hbis).Production x),
          PricingReadout.familyBaseRows (𝓕.family _) (μ.jointDuplicate hbis) x r =
            PricingReadout.familyBaseRows (𝓕.family V) G (e.ruleEquiv x) (e.productionEquiv x r)) :=
  ⟨μ.jointDupIso hbis, fun _ _ => rfl, μ.jointDuplicate_cost_of hbis hcost,
    (μ.jointDupIso hbis).familyPricing_of_target 𝓕 h𝓕 hadm.productive⟩

/-- **A merge of several classes at KEEP, undone from its share record at KEEP, returns the shares
and the pricing.** The merge hands on its keep vector; the duplication from the record hands on the
members' recorded rows, which are `m` along the member match; at them the charts and the from-zero
solves are `G`'s at `m`, for all shares `m`. Here the merge is a bisimulation under which every
production of `G` keeps its surcharge, the cost family is naming invariant, and `G` is admissible
from the start `s` at the family's charge. -/
theorem jointDuplicate_keep_pricing (G : Skeleton V) (s : V) (H : Skeleton U)
    (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p)
    (m : G.ProdFun) (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    ∃ (m₁ : H.ProdFun) (m₂ : (μ.jointDuplicate hbis).ProdFun),
      handOn (μ.shareRules ((𝓕.family U).charge H) ((𝓕.family V).charge G) m) .keep = some m₁ ∧
      handOn (μ.jointDupShareRules hbis ((𝓕.family _).charge (μ.jointDuplicate hbis))
          ((𝓕.family V).charge G) m) .keep = some m₂ ∧
      ∃ e : (μ.jointDuplicate hbis).SkeletonIso G μ.jointDupStart s,
        (∀ x (r : (μ.jointDuplicate hbis).Production x),
          (⟨e.ruleEquiv x, e.productionEquiv x r⟩ : Σ R, G.Production R) =
            ⟨x.2.1, (μ.productionEquiv hbis x.2.1).symm r⟩) ∧
        (∀ x (r : (μ.jointDuplicate hbis).Production x),
          (μ.jointDuplicate hbis).cost x r = H.cost (μ.vmap x.2.1) r) ∧
        (∀ x (r : (μ.jointDuplicate hbis).Production x),
          m₂ x r = m (e.ruleEquiv x) (e.productionEquiv x r) ∧
          (𝓕.family _).charge (μ.jointDuplicate hbis) x r =
            (𝓕.family V).charge G (e.ruleEquiv x) (e.productionEquiv x r) ∧
          (μ.jointDuplicate hbis).chart ((𝓕.family _).charge (μ.jointDuplicate hbis)) m₂ x r =
            G.chart ((𝓕.family V).charge G) m (e.ruleEquiv x) (e.productionEquiv x r)) ∧
        (∀ x,
          (μ.jointDuplicate hbis).chargedLfp ((𝓕.family _).charge
              (μ.jointDuplicate hbis)) m₂
              x =
            G.chargedLfp ((𝓕.family V).charge G) m (e.ruleEquiv x)) ∧
        ((∀ x,
            (PricingReadout.familyReadout (𝓕.family _) (μ.jointDuplicate hbis)).solvedCharge x =
              (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge (e.ruleEquiv x)) ∧
          ∀ x (r : (μ.jointDuplicate hbis).Production x),
            PricingReadout.familyBaseRows (𝓕.family _) (μ.jointDuplicate hbis) x r =
              PricingReadout.familyBaseRows (𝓕.family V) G (e.ruleEquiv x) (e.productionEquiv x r))
                  := by
  set e := μ.jointDupIso hbis
  obtain ⟨hch, -, hbase⟩ := e.familyPricing_of_target 𝓕 h𝓕 hadm.productive
  obtain ⟨hsw, hchart⟩ := e.chargedLfp_chart_eq (γ :=
      (𝓕.family _).charge (μ.jointDuplicate hbis))
    (m := μ.jointDupKeepShares hbis m) (γ' := (𝓕.family V).charge G) (m' := m)
    (fun x r => (hch x r).1.symm) (fun x r => (μ.jointDupKeepShares_eq_transport hbis m x r).symm)
  exact ⟨μ.keepShares m, μ.jointDupKeepShares hbis m, handOn_keep_some _ rfl,
    handOn_keep_some _ rfl, e, fun _ _ => rfl, μ.jointDuplicate_cost_of hbis hcost,
    fun x r => ⟨μ.jointDupKeepShares_eq_transport hbis m x r, (hch x r).1, (hchart x r).symm⟩,
    fun x => (hsw x).symm, hbase⟩

/-! ### The duplication charged as the grammar is -/

section DataCharge

variable {G : Skeleton V} {s : V} {H : Skeleton U}

/-- **The keep vector of the duplication from a merge's record is a share vector** when the recorded
shares are one. Here the merge is a bisimulation. -/
theorem isShareVector_jointDupKeepShares (μ : Merge G s H) (hbis : μ.IsBisimulation)
    {m : G.ProdFun} (hm : G.IsShareVector m) :
    (μ.jointDuplicate hbis).IsShareVector (μ.jointDupKeepShares hbis m) :=
  (μ.jointDupIso hbis).isShareVector_comp hm

/-- **Under a data charge the duplication priced at the keep vector is the old pricing carried to
the copies**: when every copy's production is charged as the matching production of `G`, the pricing
at the keep vector of `m` is the pricing of `G` at `m`, read on the copies. Here the merge is a
bisimulation. -/
theorem chart_jointDupKeepShares (μ : Merge G s H) (hbis : μ.IsBisimulation) (m : G.ProdFun)
    {γ : G.ProdFun} {γ' : (μ.jointDuplicate hbis).ProdFun}
    (hγ' : ∀ x r, γ' x r =
      γ ((μ.jointDupIso hbis).ruleEquiv x) ((μ.jointDupIso hbis).productionEquiv x r)) :
    (μ.jointDuplicate hbis).chart γ' (μ.jointDupKeepShares hbis m) =
      μ.jointDupKeepShares hbis (G.chart γ m) := by
  funext x r
  exact (((μ.jointDupIso hbis).chargedLfp_chart_eq (γ := γ')
    (m := μ.jointDupKeepShares hbis m) (γ' := γ) (m' := m) (fun x r => (hγ' x r).symm)
    fun _ _ => rfl).2 x r).symm

/-- **Under a data charge, KEEP and LAW of the duplication from a merge's record agree.** Let `G`
be productive, `γ` a positive charge and `m` a share vector. When every production of a copy is
charged as the matching production of `G`, the keep vector (each copy takes its member's recorded
row) and the law vector (the share vector pricing to the old pricing's rows carried to the copies)
of the duplication from the record of a bisimulation merge are equal. -/
theorem jointDupShareRules_keep_eq_law (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hp : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    {γ' : (μ.jointDuplicate hbis).ProdFun}
    (hγ' : ∀ x r, γ' x r =
      γ ((μ.jointDupIso hbis).ruleEquiv x) ((μ.jointDupIso hbis).productionEquiv x r)) :
    (μ.jointDupShareRules hbis γ' γ m).keep = (μ.jointDupShareRules hbis γ' γ m).law := by
  have hp' : (μ.jointDuplicate hbis).Productive :=
    MaskOrphanRecord.productive_of_skeletonIso (μ.jointDupIso hbis) hp
  have hpos : (μ.jointDuplicate hbis).IsPositiveCharge γ' := fun x r => by
    rw [hγ']; exact hγ _ _
  rw [jointDupShareRules_keep, jointDupShareRules_law, ← μ.chart_jointDupKeepShares hbis m hγ',
    lawShares_chart hp' hpos (μ.isShareVector_jointDupKeepShares hbis hm)]

end DataCharge

end Merge

end PricedGrammars
