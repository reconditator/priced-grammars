/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ForgetShares
public import PricedGrammars.StructureChange.ReplicatingWitnesses
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.GroupingInlineIso
import PricedGrammars.StructureChange.KeepRoundTripPricing
import PricedGrammars.StructureChange.LawVectorKeepsLaw
import PricedGrammars.StructureChange.MaskOrphanRecord

/-!
# Round trips of structure changes at the law vector, and annotation followed by forgetting

Three structure changes come with a change undoing them whose law vectors are read here: a
duplication and the merge of its copies, a factoring and the inlining of its fresh rule, a
grouping and the inlining of its fresh rule. When both steps hand the shares on by the law vector
(the share vector whose pricing is the carried law), both law vectors exist and the round trip
returns the shares: on the nose for the duplication (the merge's target is `G` itself), and
through the isomorphism of skeletons with starts of the inlining for the factoring and the
grouping, together with the family's charges, the from-zero solves, the charts and the
base readout. An annotation by values followed by forgetting the values returns the shares at the
keep vector and at the law vector; from the equal shares of the annotated skeleton, forgetting at
the keep vector does not hand `G` its equal shares (a witness grammar).

## Main results

* `Skeleton.duplication_merge_law_roundTrip` — a duplication of `A ≠ s` and the merge of its
  copies, both at the law vector, return `m`, at an admissible charge `γ` of `G` and any positive
  charge of the duplicated skeleton, which is assumed productive.
* `Skeleton.Factoring.factor_inline_law_pricing`,
  `Skeleton.Grouping.group_inline_law_pricing` — a factoring (a grouping) and the inlining of
  its fresh rule, both at the law vector, return the priced grammar, for a naming invariant family
  under which `G` is admissible at `s` and which charges the factored (grouped) skeleton
  positively.
* `ReplicatingAnnotation.annotate_forget_keep_roundTrip`,
  `ReplicatingAnnotation.annotate_forget_law_roundTrip` — an annotation and the forgetting of its
  values return `m`, at the keep vector at any charges, and at the law vector at an admissible
  charge of `G` and a positive charge of the annotated skeleton, which is assumed productive.
* `ReplicatingWitnesses.pair_forget_equalShares` — on the pair witness, the equal shares of the
  annotated skeleton forgotten at the keep vector are `(8/5, 2/5)` at the start, not the equal
  shares; at any charges.

That equal shares on an annotated skeleton, forgotten at the keep vector, are the shares of `G`
proportional to the replica count is `ReplicatingAnnotation.forgetShareRules_keep_equalShares` (in
`ForgetShares`); that a share vector read through an isomorphism of skeletons with starts is a share
vector is `Skeleton.SkeletonIso.isShareVector_comp` (in `MaskOrphanRecord`).

## Modeling decisions

* **The law vector at each step** is the `law` field of the change's offer
  (`Coarsening.shareRules`, `Merge.shareRules`, `Factoring.shareRules`,
  `Grouping.shareRules`, `InlineSite.shareRules`, `Coarsening.forgetShareRules`); "the law vector
  exists" is that the field is `some`. The keep vector is `handOn … .keep`.
* **The returned shares of an inlining** are the shares the same round trip returns at the keep
  vector (`Factoring.factor_inline_keep_pricing`, `Grouping.group_inline_keep_pricing`): the chart
  of the inlined skeleton at those shares is the carried rows of the inlining, so they are the law
  vector, the chart's read-off of those rows, by the uniqueness of the read-off. The match of the
  charges, the solved charges, the charts and the base readout is therefore the one proved there.
  The charges passed to each step are the family's own charge on each skeleton.
* **The returned grammar of a merge or of forgetting** is `G` itself (the target of the
  coarsening), so its charge and its pricing at the returned shares are its own by definition.

## Scope

The factoring and grouping results ask naming invariance of the family, admissibility of `G` at
`s` under the family's charge and positivity of the family's charge on the factored (grouped)
skeleton; the duplication and annotation results at the law vector ask an admissible charge of
`G` and, on the fine skeleton, productivity and a positive charge. The grouping result
reads an inline site at the grouping production whose target is the fresh rule. That the shares
forgotten from the equal shares of an annotation differ from the equal shares of `G` is shown only
on the witness.

## Tags

witness, structure change, law vector, keep vector, round trip, inlining, annotation, forgetting
-/

@[expose] public section

namespace PricedGrammars

open Skeleton ReplicatingWitnesses

/-- **A duplication and the merge of its copies, both at the law vector, return the shares**: the
law vector of the duplication exists, and the merge's law vector from it exists and is the original
share vector. Here `G` is admissible from `s` at the charge `γ`, `m` is a share vector, the
duplicated skeleton is productive, `γ'` is a positive charge of it and the duplicated rule `A` is
not the start `s`. -/
theorem Skeleton.duplication_merge_law_roundTrip {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) {s : V} (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (A : V) (hs : s ≠ A) (F : Type*) [Fintype F] [DecidableEq F]
    [Nonempty F] (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (γ' : (G.duplicate A F featOut featSelf).ProdFun)
    (hp' : (G.duplicate A F featOut featSelf).Productive)
    (hγ' : (G.duplicate A F featOut featSelf).IsPositiveCharge γ') :
    ∃ m₁ : (G.duplicate A F featOut featSelf).ProdFun,
      ((G.duplicationCoarsening A F featOut featSelf).shareRules γ' γ m).law = some m₁ ∧
      ((G.duplicationMerge A F featOut featSelf hs).shareRules γ γ' m₁).law = some m := by
  obtain ⟨⟨m₁, h1, -, hchart, -⟩, -⟩ :=
    G.law_keeps_duplicate_spreadRows γ m hadm hm A hs F featOut featSelf γ' hp' hγ'
  refine ⟨m₁, h1, ?_⟩
  rw [(G.duplicationCoarsening A F featOut featSelf).spreadRows_eq_pullProdFun
    (fun _ _ _ h => h)] at hchart
  have hc : (G.duplicationMerge A F featOut featSelf hs).ChargeConsistent
      ((G.duplicationCoarsening A F featOut featSelf).pullProdFun (G.chart γ m)) :=
    (G.duplicationMerge A F featOut featSelf hs).chargeConsistent_pullback (G.chart γ m)
  have hd : (G.duplicationMerge A F featOut featSelf hs).descendCharge
      ((G.duplicationCoarsening A F featOut featSelf).pullProdFun (G.chart γ m)) = G.chart γ m :=
    (G.duplicationMerge A F featOut featSelf hs).descendCharge_pullProdFun (G.chart γ m)
  rw [Merge.shareRules_law, hchart, if_pos hc, hd,
    lawShares_chart hadm.productive hadm.charge_pos hm]

/-- **An annotation and the forgetting of its values, both at the keep vector, return the shares**:
the annotation hands on the refined shares of `m` (`GrammarCoarsening.Coarsening.tiedShareLift`),
and forgetting the values hands `G` back the shares `m`. Neither keep vector reads a charge. Here
`m` is a share vector. -/
theorem ReplicatingAnnotation.annotate_forget_keep_roundTrip {V : Type} [Fintype V]
    [DecidableEq V] (G : Skeleton V) (m : G.ProdFun) (hm : G.IsShareVector m)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (γ : G.ProdFun) (γ' : (ReplicatingDuplication.replicateGraph G Φ).ProdFun) :
    ∃ m₁ : (ReplicatingDuplication.replicateGraph G Φ).ProdFun,
      handOn ((ReplicatingAnnotation.eraseCoarsening G Φ).shareRules γ' γ m) .keep = some m₁ ∧
      m₁ = (ReplicatingAnnotation.eraseCoarsening G Φ).tiedShareLift m ∧
      handOn ((ReplicatingAnnotation.eraseCoarsening G Φ).forgetShareRules γ γ' m₁) .keep =
        some m :=
  ⟨_, handOn_keep_some _ ((ReplicatingAnnotation.eraseCoarsening G Φ).shareRules_keep γ' γ m),
    rfl, handOn_keep_some _
      (((ReplicatingAnnotation.eraseCoarsening G Φ).forgetShareRules_keep γ γ' _).trans
        (congrArg some (ReplicatingAnnotation.forgetKeepShares_eraseCoarsening_tiedShareLift hm)))⟩

/-- **An annotation and the forgetting of its values, both at the law vector, return the shares**:
at an admissible charge `γ` of `G` and a positive charge `γ'` of the annotated skeleton (assumed
productive), the annotation's law vector exists, and forgetting's law vector
from it exists and is the original share vector. -/
theorem ReplicatingAnnotation.annotate_forget_law_roundTrip {V : Type} [Fintype V]
    [DecidableEq V] (G : Skeleton V) {s : V} (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (γ' : (ReplicatingDuplication.replicateGraph G Φ).ProdFun)
    (hp' : (ReplicatingDuplication.replicateGraph G Φ).Productive)
    (hγ' : (ReplicatingDuplication.replicateGraph G Φ).IsPositiveCharge γ') :
    ∃ m₁ : (ReplicatingDuplication.replicateGraph G Φ).ProdFun,
      ((ReplicatingAnnotation.eraseCoarsening G Φ).shareRules γ' γ m).law = some m₁ ∧
      ((ReplicatingAnnotation.eraseCoarsening G Φ).forgetShareRules γ γ' m₁).law =
        some m := by
  obtain ⟨⟨m₁, h1, -, hchart, -⟩, -⟩ :=
    G.law_keeps_annotation_spreadRows s γ m hadm hm Φ γ' hp' hγ'
  refine ⟨m₁, h1, ?_⟩
  rw [(ReplicatingAnnotation.eraseCoarsening G Φ).forgetShareRules_law_of_chart_eq_spreadRows
    (fun R => ⟨⟨R, Classical.arbitrary _⟩, rfl⟩)
    (ReplicatingPricing.eraseCoarsening_emap_surjective G Φ) γ hchart,
    lawShares_chart hadm.productive hadm.charge_pos hm]

/-- **Witness: equal shares on the annotation do not return equal shares.** On the pair skeleton
`s → ⟨R⟩⟨R⟩ | b`, `R → a | a'` with two values at `R`, forgetting the values from the equal shares
of the annotated skeleton at the keep vector hands `s` the shares `(8/5, 2/5)`, which are not the
equal shares of the pair skeleton; at any charges. -/
theorem ReplicatingWitnesses.pair_forget_equalShares (γ : replicaPairGraph.ProdFun)
    (γ' : (ReplicatingDuplication.replicateGraph replicaPairGraph replicaPairValues).ProdFun) :
    ∃ m : replicaPairGraph.ProdFun,
      handOn ((ReplicatingAnnotation.eraseCoarsening replicaPairGraph
          replicaPairValues).forgetShareRules γ γ'
          (ReplicatingDuplication.replicateGraph replicaPairGraph
            replicaPairValues).equalShares) .keep = some m ∧
      m 0 (0 : Fin 2) = 8 / 5 ∧ m 0 (1 : Fin 2) = 2 / 5 ∧ m ≠ replicaPairGraph.equalShares := by
  refine ⟨pairShares (8 / 5) (2 / 5),
    (ReplicatingAnnotation.forgetShareRules_keep_equalShares _ _ γ γ').trans
      (congrArg some pair_replicaShares), rfl, rfl, ?_⟩
  rw [pair_equalShares]
  intro h
  have h0 := congrFun (congrFun h 0) (0 : Fin 2)
  norm_num [pairShares] at h0

/-- **A factoring and the inlining of its fresh rule, both at the law vector, return the priced
grammar**: both law vectors exist; the inlined skeleton preconditioned at `some s` is isomorphic to
`G` with starts; at each kept production and at the lifted production the returned shares are `m` at
the corresponding production of `G`, and the family's charges and the charts agree; the solved
charges of corresponding rules agree, and the base readout agrees. Here `m` is a share vector of
`G`, the family is naming invariant, `G` is admissible from `s` at the family's charge, and the
family's charge on the factored skeleton is positive. -/
theorem Skeleton.Factoring.factor_inline_law_pricing
    {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (m : G.ProdFun) (hm : G.IsShareVector m) (f : G.Factoring) (𝓕 : UniformCostFamily.{0})
    (h𝓕 : 𝓕.IsNamingInvariant) (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    (hγ' : f.graph.IsPositiveCharge ((𝓕.family (Option V)).charge f.graph)) :
    ∃ (m₁ : f.graph.ProdFun) (m₂ : (f.inlineSite.graph.precondition (some s)).ProdFun),
      (f.shareRules ((𝓕.family (Option V)).charge f.graph) ((𝓕.family V).charge G) m).law =
        some m₁ ∧
      (f.inlineSite.shareRules (some s)
          ((𝓕.family _).charge (f.inlineSite.graph.precondition (some s)))
          ((𝓕.family (Option V)).charge f.graph) m₁).law = some m₂ ∧
      Nonempty ((f.inlineSite.graph.precondition (some s)).SkeletonIso G
        (f.inlineSite.graph.reachStart (some s)) s) ∧
      (∀ (R : V) (hx : some R ∈ f.inlineSite.graph.reachSet (some s)) (q : G.Production R)
          (hq : (⟨some R, f.oldProduction q⟩ : Σ R', f.graph.Production R') ≠
            ⟨f.inlineSite.rule, f.inlineSite.prod⟩),
        m₂ ⟨some R, hx⟩ (f.inlineSite.baseProduction (f.oldProduction q) hq) = m R q ∧
        (𝓕.family _).charge (f.inlineSite.graph.precondition (some s)) ⟨some R, hx⟩
            (f.inlineSite.baseProduction (f.oldProduction q) hq) = (𝓕.family V).charge G R q ∧
        (f.inlineSite.graph.precondition (some s)).chart
            ((𝓕.family _).charge (f.inlineSite.graph.precondition (some s))) m₂ ⟨some R, hx⟩
            (f.inlineSite.baseProduction (f.oldProduction q) hq) = G.chart ((𝓕.family V).charge G) m
                R q) ∧
      (∀ (hx : f.inlineSite.rule ∈ f.inlineSite.graph.reachSet (some s))
          (u : f.graph.Production f.inlineSite.target),
        m₂ ⟨f.inlineSite.rule, hx⟩ (f.inlineSite.liftedProduction u) = m f.rule f.prod ∧
        (𝓕.family _).charge (f.inlineSite.graph.precondition (some s)) ⟨f.inlineSite.rule, hx⟩
            (f.inlineSite.liftedProduction u) = (𝓕.family V).charge G f.rule f.prod ∧
        (f.inlineSite.graph.precondition (some s)).chart
            ((𝓕.family _).charge (f.inlineSite.graph.precondition (some s))) m₂
            ⟨f.inlineSite.rule, hx⟩ (f.inlineSite.liftedProduction u) =
          G.chart ((𝓕.family V).charge G) m f.rule f.prod) ∧
      (∀ (R : V) (hx : some R ∈ f.inlineSite.graph.reachSet (some s)),
        (f.inlineSite.graph.precondition (some s)).chargedLfp
            ((𝓕.family _).charge (f.inlineSite.graph.precondition (some s))) m₂ ⟨some R, hx⟩ =
          G.chargedLfp ((𝓕.family V).charge G) m R) ∧
      ((∀ (R : V) (hx : some R ∈ f.inlineSite.graph.reachSet (some s)),
          (PricingReadout.familyReadout (𝓕.family _)
              (f.inlineSite.graph.precondition (some s))).solvedCharge ⟨some R, hx⟩ =
            (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge R) ∧
        (∀ (R : V) (hx : some R ∈ f.inlineSite.graph.reachSet (some s)) (q : G.Production R)
            (hq : (⟨some R, f.oldProduction q⟩ : Σ R', f.graph.Production R') ≠
              ⟨f.inlineSite.rule, f.inlineSite.prod⟩),
          PricingReadout.familyBaseRows (𝓕.family _) (f.inlineSite.graph.precondition (some s))
              ⟨some R, hx⟩ (f.inlineSite.baseProduction (f.oldProduction q) hq) =
            PricingReadout.familyBaseRows (𝓕.family V) G R q) ∧
        ∀ (hx : f.inlineSite.rule ∈ f.inlineSite.graph.reachSet (some s))
          (u : f.graph.Production f.inlineSite.target),
          PricingReadout.familyBaseRows (𝓕.family _) (f.inlineSite.graph.precondition (some s))
              ⟨f.inlineSite.rule, hx⟩ (f.inlineSite.liftedProduction u) =
            PricingReadout.familyBaseRows (𝓕.family V) G f.rule f.prod)  := by
  obtain ⟨⟨m₁, h1, -, hchart₁, -⟩, -⟩ :=
    Factoring.law_keeps_liftProdFun G _ m hadm hm f _ hγ'
  obtain ⟨k₁, m₂, hk₁, hk₂, ⟨e, -⟩, hb, hl, hW, hbase⟩ :=
    Factoring.factor_inline_keep_pricing G s m hm f 𝓕 h𝓕 hadm
  have hadm' := e.isAdmissibleGrammar_of_familyCharge 𝓕 h𝓕 hadm
  have hm₂ : (f.inlineSite.graph.precondition (some s)).IsShareVector m₂ := by
    obtain rfl := Option.some.inj ((handOn_keep_some _ (f.shareRules_keep _ _ m)).symm.trans hk₁)
    obtain rfl := Option.some.inj
      ((handOn_keep_some _ (f.inlineSite.shareRules_keep _ _ _ _)).symm.trans hk₂)
    exact f.inlineSite.isShareVector_keepShares _ (f.isShareVector_carriedShares hm).1
  have hrows : f.inlineSite.preconditionedRows (some s)
      (f.graph.chart ((𝓕.family (Option V)).charge f.graph) m₁) =
      (f.inlineSite.graph.precondition (some s)).chart
        ((𝓕.family _).charge (f.inlineSite.graph.precondition (some s))) m₂ := by
    funext r p
    rw [hchart₁]
    obtain ⟨_ | T, hx⟩ := r
    · exact absurd hx (f.inlineSite_reach hadm.preconditioned).1
    · rcases f.inlineSite.production_cases p with ⟨q, hq, rfl⟩ | ⟨u, hu⟩
      · exact (f.inlineSite.carriedRows_baseProduction
          (f.liftProdFun (G.chart ((𝓕.family V).charge G) m) 1) q hq).trans (hb T hx q hq).2.2.symm
      · obtain ⟨hT, hp⟩ := Sigma.mk.inj_iff.1 hu
        obtain rfl := Option.some_injective _ hT
        obtain rfl := eq_of_heq hp
        exact ((f.inlineSite.carriedRows_liftedProduction
          (f.liftProdFun (G.chart ((𝓕.family V).charge G) m) 1) u).trans (mul_one _)).trans
          (hl hx u).2.2.symm
  have h2 := f.inlineSite.shareRules_law (some s)
    ((𝓕.family _).charge (f.inlineSite.graph.precondition (some s)))
    ((𝓕.family (Option V)).charge f.graph) m₁
  rw [hrows, lawShares_chart hadm'.productive hadm'.charge_pos hm₂] at h2
  exact ⟨m₁, m₂, h1, h2, ⟨e⟩, hb, hl, hW, hbase⟩

/-- **A grouping and the inlining of its fresh rule, both at the law vector, return the priced
grammar**: both law vectors exist; the inlined skeleton preconditioned at `some s` is isomorphic to
`G` with starts; at each kept production and at the lifted production of each copy the returned
shares are `m` at the corresponding production of `G` (the member the copy copies), and the family's
charges and the charts agree; the solved charges of corresponding rules agree, and the base readout
agrees. The inline site is any site at the grouping production whose target is the fresh rule. Here
`m` is a share vector of `G`, the family is naming invariant, `G` is admissible from `s` at the
family's charge, and the family's charge on the grouped skeleton is positive. -/
theorem Skeleton.Grouping.group_inline_law_pricing
    {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (m : G.ProdFun) (hm : G.IsShareVector m) (g : G.Grouping) (ι : g.graph.InlineSite)
    (hι : (⟨ι.rule, ι.prod⟩ : Σ R, g.graph.Production R) = ⟨some g.rule, g.groupProduction⟩)
    (ht : ι.target = none) (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    (hγ' : g.graph.IsPositiveCharge ((𝓕.family (Option V)).charge g.graph)) :
    ∃ (m₁ : g.graph.ProdFun) (m₂ : (ι.graph.precondition (some s)).ProdFun),
      (g.shareRules ((𝓕.family (Option V)).charge g.graph) ((𝓕.family V).charge G) m).law =
        some m₁ ∧
      (ι.shareRules (some s) ((𝓕.family _).charge (ι.graph.precondition (some s)))
          ((𝓕.family (Option V)).charge g.graph) m₁).law = some m₂ ∧
      Nonempty ((ι.graph.precondition (some s)).SkeletonIso G (ι.graph.reachStart (some s)) s) ∧
      (∀ (R : V) (hx : some R ∈ ι.graph.reachSet (some s)) (q : G.Production R)
          (h : ¬ g.IsGrouped R q)
          (hq : (⟨some R, g.keptProduction q h⟩ : Σ R', g.graph.Production R') ≠ ⟨ι.rule, ι.prod⟩),
        m₂ ⟨some R, hx⟩ (ι.baseProduction (g.keptProduction q h) hq) = m R q ∧
        (𝓕.family _).charge (ι.graph.precondition (some s)) ⟨some R, hx⟩
            (ι.baseProduction (g.keptProduction q h) hq) = (𝓕.family V).charge G R q ∧
        (ι.graph.precondition (some s)).chart
            ((𝓕.family _).charge (ι.graph.precondition (some s))) m₂ ⟨some R, hx⟩
            (ι.baseProduction (g.keptProduction q h) hq) = G.chart ((𝓕.family V).charge G) m R q) ∧
      (∀ (hx : ι.rule ∈ ι.graph.reachSet (some s)) (c : g.graph.Production ι.target),
        m₂ ⟨ι.rule, hx⟩ (ι.liftedProduction c) = m (ht ▸ c).1.1 (ht ▸ c).1.2 ∧
        (𝓕.family _).charge (ι.graph.precondition (some s)) ⟨ι.rule, hx⟩ (ι.liftedProduction c) =
          (𝓕.family V).charge G (ht ▸ c).1.1 (ht ▸ c).1.2 ∧
        (ι.graph.precondition (some s)).chart
            ((𝓕.family _).charge (ι.graph.precondition (some s))) m₂ ⟨ι.rule, hx⟩
            (ι.liftedProduction c) = G.chart ((𝓕.family V).charge G) m (ht ▸ c).1.1 (ht ▸ c).1.2) ∧
      (∀ (R : V) (hx : some R ∈ ι.graph.reachSet (some s)),
        (ι.graph.precondition (some s)).chargedLfp
            ((𝓕.family _).charge (ι.graph.precondition (some s))) m₂ ⟨some R, hx⟩ =
          G.chargedLfp ((𝓕.family V).charge G) m R) ∧
      ((∀ (R : V) (hx : some R ∈ ι.graph.reachSet (some s)),
          (PricingReadout.familyReadout (𝓕.family _) (ι.graph.precondition (some s))).solvedCharge
              ⟨some R, hx⟩ = (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge R) ∧
        (∀ (R : V) (hx : some R ∈ ι.graph.reachSet (some s)) (q : G.Production R)
            (h : ¬ g.IsGrouped R q)
            (hq : (⟨some R, g.keptProduction q h⟩ : Σ R', g.graph.Production R') ≠ ⟨ι.rule,
                ι.prod⟩),
          PricingReadout.familyBaseRows (𝓕.family _) (ι.graph.precondition (some s)) ⟨some R, hx⟩
              (ι.baseProduction (g.keptProduction q h) hq) = PricingReadout.familyBaseRows (𝓕.family
                  V)
                  G R q) ∧
        ∀ (hx : ι.rule ∈ ι.graph.reachSet (some s)) (c : g.graph.Production ι.target),
          PricingReadout.familyBaseRows (𝓕.family _) (ι.graph.precondition (some s)) ⟨ι.rule, hx⟩
              (ι.liftedProduction c) =
            PricingReadout.familyBaseRows (𝓕.family V) G (ht ▸ c).1.1 (ht ▸ c).1.2)  := by
  obtain rfl := g.eq_groupInlineSite ι hι
  obtain ⟨⟨m₁, h1, -, hchart₁, -⟩, -⟩ := Grouping.law_keeps_carriedLaw G _ m hadm hm g _ hγ'
  obtain ⟨k₁, m₂, hk₁, hk₂, ⟨e, -⟩, hb, hl, hW, hbase⟩ :=
    Grouping.group_inline_keep_pricing G s m hm g g.groupInlineSite hι ht 𝓕 h𝓕 hadm
  have hadm' := e.isAdmissibleGrammar_of_familyCharge 𝓕 h𝓕 hadm
  have hm₂ : (g.groupInlineSite.graph.precondition (some s)).IsShareVector m₂ := by
    obtain rfl := Option.some.inj ((handOn_keep_some _ (g.shareRules_keep _ _ m)).symm.trans hk₁)
    obtain rfl := Option.some.inj
      ((handOn_keep_some _ (g.groupInlineSite.shareRules_keep _ _ _ _)).symm.trans hk₂)
    exact g.groupInlineSite.isShareVector_keepShares _ (g.isShareVector_keepShares hm.1).1
  have hQ := (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm).2.1
  have hrows : g.groupInlineSite.preconditionedRows (some s)
      (g.graph.chart ((𝓕.family (Option V)).charge g.graph) m₁) =
      (g.groupInlineSite.graph.precondition (some s)).chart
        ((𝓕.family _).charge (g.groupInlineSite.graph.precondition (some s))) m₂ := by
    funext r p
    rw [hchart₁]
    obtain ⟨_ | T, hx⟩ := r
    · exact absurd rfl (g.reach_inline_ne_none ((g.groupInlineSite.graph.mem_reachSet).1 hx))
    · rcases g.groupInlineSite.production_cases p with ⟨q, hq, rfl⟩ | ⟨c, hc⟩
      · obtain (⟨q, h⟩ | ⟨⟨⟩, hu⟩) := q
        · exact ((g.groupInlineSite.carriedRows_baseProduction
            (g.carriedLaw (G.chart ((𝓕.family V).charge G) m)) _ hq).trans
            (g.carriedLaw_kept (G.chart ((𝓕.family V).charge G) m) q h)).trans
            (hb T hx q h hq).2.2.symm
        · exact absurd (by subst hu; rfl) hq
      · obtain ⟨hT, hp⟩ := Sigma.mk.inj_iff.1 hc
        obtain rfl := Option.some_injective _ hT
        obtain rfl := eq_of_heq hp
        refine (g.groupInlineSite.carriedRows_liftedProduction
          (g.carriedLaw (G.chart ((𝓕.family V).charge G) m)) c).trans
          (Eq.trans ?_ (hl hx c).2.2.symm)
        change g.carriedLaw _ (some g.rule) (g.groupProductionOf rfl) * g.carriedLaw _ none c = _
        rw [g.carriedLaw_groupProductionOf]
        exact (congrArg (g.groupedMass (G.chart ((𝓕.family V).charge G) m) * ·)
          (g.carriedLaw_copy (G.chart ((𝓕.family V).charge G) m) c)).trans
          (mul_div_cancel₀ _ (g.groupedMass_pos hQ).ne')
  have h2 := g.groupInlineSite.shareRules_law (some s)
    ((𝓕.family _).charge (g.groupInlineSite.graph.precondition (some s)))
    ((𝓕.family (Option V)).charge g.graph) m₁
  rw [hrows, lawShares_chart hadm'.productive hadm'.charge_pos hm₂] at h2
  exact ⟨m₁, m₂, h1, h2, ⟨e⟩, hb, hl, hW, hbase⟩

end PricedGrammars
