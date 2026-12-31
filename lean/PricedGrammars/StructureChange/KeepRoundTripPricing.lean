/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.SkeletonIsoInverse
public import PricedGrammars.StructureChange.KeptRestrictionRecord
public import PricedGrammars.StructureChange.StructureChangeInverses
import PricedGrammars.StructureChange.GroupingInlineIso
import PricedGrammars.StructureChange.HandOnSafety
import PricedGrammars.StructureChange.MaskOrphanRecord
import PricedGrammars.StructureChange.SkeletonIsoPricing

/-!
# Round trips of structure changes at the keep vector return the priced grammar

Five structure changes come with a change undoing them: a mask and its unmask from the mask's
record, the same when preconditioning after the mask prunes rules (the pruned rules reinstated), a
lift of blocks and the mask keeping the inherited productions, a grouping and the inlining of its
fresh rule, a factoring and the inlining of its fresh rule. When both steps hand the shares on by
the keep vector, the round trip returns the skeleton up to an isomorphism of skeletons with starts
(rules, productions, references, surcharges and start), the shares through that isomorphism, and,
for a naming invariant cost family charging every skeleton, the family's charge, the from-zero
solves and the pricing output (the chart) at the handed-on shares, and the base readout.
The standing assumptions are a share vector `m` of `G` and `G` admissible at its start `s` under
the family's charge.

## Main definitions

* `BlockLift.liftMaskSkeletonIso` — `G` and the mask of a lift to its inherited productions, as an
  isomorphism of skeletons with starts.

## Main results

* `ChangeRecord.unmask_maskSub_keep_pricing` — **a mask and its unmask at the keep vector return
  the priced grammar**, matched by `ChangeRecord.unmaskEquiv`.
* `MaskOrphanRecord.maskOrphan_keep_pricing` — the same for a mask followed by preconditioning,
  read as the restriction along the plain family at a start that derives within it, undone by
  reinstating the pruned rules and the deleted productions from the restriction's record, matched
  by `ChangeRecord.keptRestoredRule` and `ChangeRecord.reinstateKeptRestrictionEquiv`.
* `BlockLift.lift_mask_keep_pricing` — the same for a lift followed by the mask to the inherited
  productions, matched by `BlockLift.inheritedEquiv`, with the production counts, references and
  surcharges.
* `Skeleton.Grouping.group_inline_keep_pricing` — the same for a grouping followed by the
  inlining of its fresh rule at any inline site at the grouping production, the result
  preconditioned at `some s`; the isomorphism sends `some R` to `R`, a kept production to itself
  and the lifted production of a copy to the member it copies.
* `Skeleton.Factoring.factor_inline_keep_pricing` — the same for a factoring followed by
  the inlining of its fresh rule; the lifted production goes to the factored production.

## Modeling decisions

* **The keep vector at each step** is `handOn … .keep` of the change's offer; the keep vector reads
  no charge, and the charges passed to each step are the family's own charge on each skeleton.
* **The returned skeleton of an inlining** is the inlined skeleton preconditioned at the old start
  `some s`, with start `reachStart (some s)`: the fresh rule is referenced by nothing after the
  inlining and is pruned, and every old rule stays reachable because `G` is preconditioned at `s`
  (part of admissibility). The isomorphisms are the `Grouping.inlineSkeletonIso` and
  `Factoring.inlineSkeletonIso`, built from the production maps `Grouping.inlineProductionMap`
  and
  `Factoring.inlineSiteProductionMap`, so the match of named productions holds by construction.
* **Pricing at the handed-on shares.** The isomorphism carries the handed-on shares to `m`
  (`SkeletonIso.familyPricing_transport_shares`), so the solved charges and the charts are
  compared at the handed-on shares on the result and at `m` on `G`, not at equal shares. The base
  readout reads no shares and is compared for every family.

## Scope

Only the keep policy is treated. Every result asks naming invariance of the family and admissibility
of `G` at `s` under the family's charge; the shares are a share vector of `G`. The mask and its
unmask are stated for a kept set (a production kept at every rule); the mask with pruning for any
plain family whose restriction at `s` is formed (`s` derives within it). The duplication followed by
the merge of its copies is not restated here: it returns `G` itself and the shares on the nose
(`Skeleton.duplicationMerge_toCoarsening`, `Skeleton.duplication_merge_keep_roundTrip`). The
grouping result reads an inline site at the grouping production whose target is the fresh rule; such
a site is `Grouping.groupInlineSite`.

## Tags

structure change, keep vector, round trip, isomorphism, inlining, mask, lift, pricing transport
-/

@[expose] public section

namespace PricedGrammars

open Skeleton

/-- **A mask and its unmask, both at the keep vector, return the priced grammar**: the unmasked
skeleton is isomorphic to `G` with start `s`, and through `ChangeRecord.unmaskEquiv` the handed-on
shares are `m`, the family's charges and the charts agree, the solved charges agree, and the base
readout agrees. The mask is a kept set: it keeps a production at every rule. Here the shares `m` are
a share vector of `G`, the cost family is naming invariant, and `G` is admissible from its start `s`
at the family's charge. -/
theorem ChangeRecord.unmask_maskSub_keep_pricing
    {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (m : G.ProdFun) (hm : G.IsShareVector m) (A : G.KeptSet)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    ∃ (m₁ : (G.maskSub A).ProdFun)
      (m₂ : (ChangeRecord.unmask (G.maskSub A) (ChangeRecord.maskRecord G A)).ProdFun),
      handOn (G.maskShareRules A ((𝓕.family V).charge (G.maskSub A)) ((𝓕.family V).charge G) m)
          .keep = some m₁ ∧
      handOn (ChangeRecord.unmaskShareRules (G.maskSub A) (ChangeRecord.maskRecord G A)
          (ChangeRecord.maskShareRecord G A m) m₁) .keep = some m₂ ∧
      Nonempty ((ChangeRecord.unmask (G.maskSub A) (ChangeRecord.maskRecord G A)).SkeletonIso
        G s s) ∧
      (∀ (R : V) (e : (ChangeRecord.unmask (G.maskSub A) (ChangeRecord.maskRecord G A)).Production
          R),
        m₂ R e = m R (ChangeRecord.unmaskEquiv G A R e) ∧
        (𝓕.family V).charge (ChangeRecord.unmask (G.maskSub A) (ChangeRecord.maskRecord G A)) R e =
          (𝓕.family V).charge G R (ChangeRecord.unmaskEquiv G A R e) ∧
        (ChangeRecord.unmask (G.maskSub A) (ChangeRecord.maskRecord G A)).chart
            ((𝓕.family V).charge
              (ChangeRecord.unmask (G.maskSub A) (ChangeRecord.maskRecord G A))) m₂ R e =
          G.chart ((𝓕.family V).charge G) m R (ChangeRecord.unmaskEquiv G A R e)) ∧
      (∀ R : V,
        (ChangeRecord.unmask (G.maskSub A) (ChangeRecord.maskRecord G A)).chargedLfp
            ((𝓕.family V).charge
              (ChangeRecord.unmask (G.maskSub A) (ChangeRecord.maskRecord G A))) m₂ R =
          G.chargedLfp ((𝓕.family V).charge G) m R) ∧
      ((∀ R : V,
          (PricingReadout.familyReadout (𝓕.family V)
              (ChangeRecord.unmask (G.maskSub A) (ChangeRecord.maskRecord G A))).solvedCharge R =
            (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge R) ∧
        ∀ (R : V) (e : (ChangeRecord.unmask (G.maskSub A) (ChangeRecord.maskRecord G A)).Production
            R),
          PricingReadout.familyBaseRows (𝓕.family V)
              (ChangeRecord.unmask (G.maskSub A) (ChangeRecord.maskRecord G A)) R e =
            PricingReadout.familyBaseRows (𝓕.family V) G R (ChangeRecord.unmaskEquiv G A R e)) := by
  obtain ⟨m₁, m₂, h1, h2, h3⟩ := (G.mask_unmask_keep_roundTrip s ((𝓕.family V).charge G) hm
    A).1 A.2 ((𝓕.family V).charge (G.maskSub A))
  have hadm' := (ChangeRecord.unmaskMaskSkeletonIso G A s).isAdmissibleGrammar_of_familyCharge 𝓕
    h𝓕 hadm
  have hmm : ∀ (R : V) (p : (ChangeRecord.unmask (G.maskSub A) (ChangeRecord.maskRecord G
      A)).Production
      R), m R (ChangeRecord.unmaskEquiv G A R p) = m₂ R p := fun R p => (h3 R p).symm
  obtain ⟨hch, hW, hchart⟩ := SkeletonIso.familyPricing_transport_shares _ G s s
    (ChangeRecord.unmaskMaskSkeletonIso G A s) 𝓕 h𝓕 hadm' hmm
  obtain ⟨-, -, -, hbase⟩ := SkeletonIso.familyPricing_transport _ G s s
    (ChangeRecord.unmaskMaskSkeletonIso G A s) 𝓕 h𝓕 hadm'
  exact ⟨m₁, m₂, h1, h2, ⟨ChangeRecord.unmaskMaskSkeletonIso G A s⟩,
    fun R p => ⟨h3 R p, (hch R p).symm, (hchart R p).symm⟩, fun R => (hW R).symm,
    ⟨fun R => (hbase.1 R).symm, fun R p => (hbase.2 R p).symm⟩⟩

/-- **A mask with pruning and its undoing, both at the keep vector, return the priced grammar**: the
mask with pruning is the restriction along the plain family `K` at a start `s` that derives within
`K`, undone by reinstating the deleted rules and productions from its own record
(`ChangeRecord.keptRestrictionRecord`). The reinstated skeleton is isomorphic to `G` with starts the
kept start and `s`, and through `ChangeRecord.keptRestoredRule` and
`ChangeRecord.reinstateKeptRestrictionEquiv` the handed-on shares are `m`, the family's charges, the
charts and the solved charges agree, and the base readout agrees. Here the shares `m` are a share
vector of `G`, the cost family is naming invariant, and `G` is admissible from its start `s` at the
family's charge. -/
theorem MaskOrphanRecord.maskOrphan_keep_pricing
    {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (m : G.ProdFun) (hm : G.IsShareVector m) (K : ∀ R, Finset (G.Production R))
    (hs : G.IsMaskProductive K s) (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    ∃ (m₁ : (G.restrictToKept K s hs).ProdFun)
      (m₂ : (ChangeRecord.reinstate (G.restrictToKept K s hs)
        (ChangeRecord.keptRestrictionRecord G K s hs)).ProdFun),
      handOn (G.maskShareRulesAt s K hs ((𝓕.family _).charge (G.restrictToKept K s hs))
          ((𝓕.family V).charge G) m) .keep = some m₁ ∧
      handOn (ChangeRecord.reinstateShareRules (G.restrictToKept K s hs)
          (ChangeRecord.keptRestrictionRecord G K s hs)
          (ChangeRecord.keptRestrictionShareRecord G K s hs m) m₁) .keep = some m₂ ∧
      Nonempty ((ChangeRecord.reinstate (G.restrictToKept K s hs)
        (ChangeRecord.keptRestrictionRecord G K s hs)).SkeletonIso G
          (Sum.inl (G.keptStart K s hs)) s) ∧
      (∀ x (e : (ChangeRecord.reinstate (G.restrictToKept K s hs)
          (ChangeRecord.keptRestrictionRecord G K s hs)).Production x),
        m₂ x e = m (ChangeRecord.keptRestoredRule G K s hs x)
          (ChangeRecord.reinstateKeptRestrictionEquiv G K s hs x e) ∧
        (𝓕.family _).charge (ChangeRecord.reinstate (G.restrictToKept K s hs)
            (ChangeRecord.keptRestrictionRecord G K s hs)) x e =
          (𝓕.family V).charge G (ChangeRecord.keptRestoredRule G K s hs x)
            (ChangeRecord.reinstateKeptRestrictionEquiv G K s hs x e) ∧
        (ChangeRecord.reinstate (G.restrictToKept K s hs)
            (ChangeRecord.keptRestrictionRecord G K s hs)).chart
            ((𝓕.family _).charge (ChangeRecord.reinstate (G.restrictToKept K s hs)
              (ChangeRecord.keptRestrictionRecord G K s hs))) m₂ x e =
          G.chart ((𝓕.family V).charge G) m (ChangeRecord.keptRestoredRule G K s hs x)
            (ChangeRecord.reinstateKeptRestrictionEquiv G K s hs x e)) ∧
      (∀ x,
        (ChangeRecord.reinstate (G.restrictToKept K s hs)
            (ChangeRecord.keptRestrictionRecord G K s hs)).chargedLfp
            ((𝓕.family _).charge (ChangeRecord.reinstate (G.restrictToKept K s hs)
              (ChangeRecord.keptRestrictionRecord G K s hs))) m₂ x =
          G.chargedLfp ((𝓕.family V).charge G) m (ChangeRecord.keptRestoredRule G K s hs x)) ∧
      ((∀ x,
          (PricingReadout.familyReadout (𝓕.family _) (ChangeRecord.reinstate
              (G.restrictToKept K s hs) (ChangeRecord.keptRestrictionRecord G K s
                  hs))).solvedCharge x =
            (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge
              (ChangeRecord.keptRestoredRule G K s hs x)) ∧
        ∀ x (e : (ChangeRecord.reinstate (G.restrictToKept K s hs)
            (ChangeRecord.keptRestrictionRecord G K s hs)).Production x),
          PricingReadout.familyBaseRows (𝓕.family _) (ChangeRecord.reinstate
              (G.restrictToKept K s hs) (ChangeRecord.keptRestrictionRecord G K s hs)) x e =
            PricingReadout.familyBaseRows (𝓕.family V) G
              (ChangeRecord.keptRestoredRule G K s hs x)
              (ChangeRecord.reinstateKeptRestrictionEquiv G K s hs x e)) := by
  obtain ⟨m₁, m₂, h1, h2, h3⟩ := (G.mask_unmask_keep_roundTrip s ((𝓕.family V).charge G) hm
    K).2 hs ((𝓕.family _).charge (G.restrictToKept K s hs))
  have hadm' :=
    (ChangeRecord.reinstateKeptRestrictionSkeletonIso G K s hs).isAdmissibleGrammar_of_familyCharge
      𝓕 h𝓕 hadm
  obtain ⟨hch, hW, hchart⟩ := SkeletonIso.familyPricing_transport_shares _ G _ s
    (ChangeRecord.reinstateKeptRestrictionSkeletonIso G K s hs) 𝓕 h𝓕 hadm' (m := m₂) (m' := m)
    (fun x p => (h3 x p).symm)
  obtain ⟨-, -, -, hbase⟩ := SkeletonIso.familyPricing_transport _ G _ s
    (ChangeRecord.reinstateKeptRestrictionSkeletonIso G K s hs) 𝓕 h𝓕 hadm'
  exact ⟨m₁, m₂, h1, h2, ⟨ChangeRecord.reinstateKeptRestrictionSkeletonIso G K s hs⟩,
    fun x p => ⟨h3 x p, (hch x p).symm, (hchart x p).symm⟩, fun x => (hW x).symm,
    ⟨fun x => (hbase.1 x).symm, fun x p => (hbase.2 x p).symm⟩⟩

namespace BlockLift

variable {V : Type} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **A lift masked to its inherited productions is the grammar, with starts**: the isomorphism of
skeletons with starts from `G` given by `BlockLift.liftMaskInheritedIso` (inherited productions
keep their surcharges); the inherited productions are a kept set (`isKeptSet_inherited`). -/
noncomputable def liftMaskSkeletonIso (G : Skeleton V) (ℬ : BlockSet G) (s : V) :
    G.SkeletonIso ((liftGraph G ℬ).maskSub ⟨fun R =>
      Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft,
        isKeptSet_inherited G ℬ⟩) s s :=
  SkeletonIso.ofIso (liftMaskInheritedIso G ℬ) rfl fun _ p => liftGraph_cost_inl G ℬ p

end BlockLift

open scoped Classical in
/-- **A lift and the mask of its lifted productions, both at the keep vector, return the priced
grammar**: the mask is isomorphic to `G` with start `s`; through `BlockLift.inheritedEquiv` the
production counts, references and surcharges agree, the handed-on shares are `m`, the family's
charges, the solved charges and the charts agree, and the base readout agrees. Here the shares `m`
are a share vector of `G`, the cost family is naming invariant, and `G` is admissible from its start
`s` at the family's charge. -/
theorem BlockLift.lift_mask_keep_pricing
    {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (m : G.ProdFun) (hm : G.IsShareVector m) (ℬ : BlockLift.BlockSet G)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    ∃ (m₁ : (BlockLift.liftGraph G ℬ).ProdFun)
      (m₂ : ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
        Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
          BlockLift.isKeptSet_inherited G ℬ⟩).ProdFun),
      handOn (BlockLift.liftShareRules G ℬ m) .keep = some m₁ ∧
      handOn ((BlockLift.liftGraph G ℬ).maskShareRules
        ⟨fun R => Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
          BlockLift.isKeptSet_inherited G ℬ⟩
        ((𝓕.family V).charge ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
          Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
            BlockLift.isKeptSet_inherited G ℬ⟩))
        ((𝓕.family V).charge (BlockLift.liftGraph G ℬ)) m₁) .keep = some m₂ ∧
      Nonempty (((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
        Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
          BlockLift.isKeptSet_inherited G ℬ⟩).SkeletonIso G s s) ∧
      (∀ R : V, ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
          Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
            BlockLift.isKeptSet_inherited G ℬ⟩).n R = G.n R) ∧
      (∀ (R : V) (p : G.Production R) (S : V), ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
          Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
            BlockLift.isKeptSet_inherited G ℬ⟩).mult R
          (BlockLift.inheritedEquiv G ℬ R p) S = G.mult R p S) ∧
      (∀ (R : V) (p : G.Production R), ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
          Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
            BlockLift.isKeptSet_inherited G ℬ⟩).cost R
          (BlockLift.inheritedEquiv G ℬ R p) = G.cost R p) ∧
      (∀ (R : V) (p : G.Production R), m₂ R (BlockLift.inheritedEquiv G ℬ R p) = m R p) ∧
      (∀ (R : V) (p : G.Production R),
        (𝓕.family V).charge ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
            Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
              BlockLift.isKeptSet_inherited G ℬ⟩) R
            (BlockLift.inheritedEquiv G ℬ R p) = (𝓕.family V).charge G R p) ∧
      (∀ R : V,
        ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
            Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
              BlockLift.isKeptSet_inherited G ℬ⟩).chargedLfp
            ((𝓕.family V).charge ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
              Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
                BlockLift.isKeptSet_inherited G ℬ⟩)) m₂ R =
          G.chargedLfp ((𝓕.family V).charge G) m R) ∧
      (∀ (R : V) (p : G.Production R),
        ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
            Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
              BlockLift.isKeptSet_inherited G ℬ⟩).chart
            ((𝓕.family V).charge ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
              Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
                BlockLift.isKeptSet_inherited G ℬ⟩)) m₂ R
            (BlockLift.inheritedEquiv G ℬ R p) = G.chart ((𝓕.family V).charge G) m R p) ∧
      ((∀ R : V,
          (PricingReadout.familyReadout (𝓕.family V) ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
              Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
                BlockLift.isKeptSet_inherited G ℬ⟩)).solvedCharge R =
            (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge R) ∧
        ∀ (R : V) (p : G.Production R),
          PricingReadout.familyBaseRows (𝓕.family V) ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
              Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
                BlockLift.isKeptSet_inherited G ℬ⟩) R
              (BlockLift.inheritedEquiv G ℬ R p) =
            PricingReadout.familyBaseRows (𝓕.family V) G R p) := by
  obtain ⟨m₁, m₂, h1, h2, h3⟩ := BlockLift.lift_mask_keep_roundTrip G hm ℬ
    ((𝓕.family V).charge (BlockLift.liftGraph G ℬ))
    ((𝓕.family V).charge ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
      Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
        BlockLift.isKeptSet_inherited G ℬ⟩))
  obtain ⟨hch, hW, hchart⟩ := SkeletonIso.familyPricing_transport_shares G _ s s
    (BlockLift.liftMaskSkeletonIso G ℬ s) 𝓕 h𝓕 hadm h3
  obtain ⟨-, -, -, hbase⟩ := SkeletonIso.familyPricing_transport G _ s s
    (BlockLift.liftMaskSkeletonIso G ℬ s) 𝓕 h𝓕 hadm
  exact ⟨m₁, m₂, h1, h2, ⟨(BlockLift.liftMaskSkeletonIso G ℬ s).symm⟩,
    MaskOrphanRecord.n_skeletonIso (BlockLift.liftMaskSkeletonIso G ℬ s),
    (BlockLift.liftMaskSkeletonIso G ℬ s).mult_eq, (BlockLift.liftMaskSkeletonIso G ℬ s).cost_eq,
    h3, hch, hW, hchart, hbase⟩

/-- **A grouping and the inlining of its fresh rule, both at the keep vector, return the priced
grammar**: the inlined skeleton preconditioned at `some s` is isomorphic to `G` with starts by an
isomorphism sending `some R` to `R`, each kept production to itself and the lifted production of a
copy to the member it copies; at these productions the handed-on shares are `m`, the family's
charges and the charts agree, the solved charges of corresponding rules agree, and the base readout
agrees. Here the inlined reference is one held by the grouping production, to the fresh rule; the
shares `m` are a share vector of `G`, the cost family is naming invariant, and `G` is admissible
from its start `s` at the family's charge. -/
theorem Skeleton.Grouping.group_inline_keep_pricing
    {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (m : G.ProdFun) (hm : G.IsShareVector m) (g : G.Grouping) (ι : g.graph.InlineSite)
    (hι : (⟨ι.rule, ι.prod⟩ : Σ R, g.graph.Production R) = ⟨some g.rule, g.groupProduction⟩)
    (ht : ι.target = none) (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    ∃ (m₁ : g.graph.ProdFun) (m₂ : (ι.graph.precondition (some s)).ProdFun),
      handOn (g.shareRules ((𝓕.family (Option V)).charge g.graph) ((𝓕.family V).charge G) m)
          .keep = some m₁ ∧
      handOn (ι.shareRules (some s) ((𝓕.family _).charge (ι.graph.precondition (some s)))
          ((𝓕.family (Option V)).charge g.graph) m₁) .keep = some m₂ ∧
      (∃ e : (ι.graph.precondition (some s)).SkeletonIso G (ι.graph.reachStart (some s)) s,
        (∀ (R : V) (hx : some R ∈ ι.graph.reachSet (some s)), e.ruleEquiv ⟨some R, hx⟩ = R) ∧
        (∀ (R : V) (hx : some R ∈ ι.graph.reachSet (some s)) (q : G.Production R)
            (h : ¬ g.IsGrouped R q)
            (hq : (⟨some R, g.keptProduction q h⟩ : Σ R', g.graph.Production R') ≠ ⟨ι.rule,
                ι.prod⟩),
          (⟨e.ruleEquiv ⟨some R, hx⟩,
              e.productionEquiv ⟨some R, hx⟩ (ι.baseProduction (g.keptProduction q h) hq)⟩ : Σ R',
                  G.Production R') =
            ⟨R, q⟩) ∧
        ∀ (hx : ι.rule ∈ ι.graph.reachSet (some s)) (c : g.graph.Production ι.target),
          (⟨e.ruleEquiv ⟨ι.rule, hx⟩, e.productionEquiv ⟨ι.rule, hx⟩ (ι.liftedProduction c)⟩ :
              Σ R', G.Production R') = ⟨(ht ▸ c).1.1, (ht ▸ c).1.2⟩) ∧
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
            PricingReadout.familyBaseRows (𝓕.family V) G (ht ▸ c).1.1 (ht ▸ c).1.2) := by
  obtain rfl := g.eq_groupInlineSite ι hι
  obtain ⟨m₁, m₂, h1, h2, hb, hl⟩ := Skeleton.Grouping.group_inline_keep_roundTrip s
    ((𝓕.family V).charge G) hm g ((𝓕.family (Option V)).charge g.graph) g.groupInlineSite hι ht
    ((𝓕.family _).charge (g.groupInlineSite.graph.precondition (some s)))
  have hadm' := (g.inlineSkeletonIso hadm.preconditioned).isAdmissibleGrammar_of_familyCharge 𝓕
    h𝓕 hadm
  have hmm : ∀ r p, m ((g.inlineSkeletonIso hadm.preconditioned).ruleEquiv r)
      ((g.inlineSkeletonIso hadm.preconditioned).productionEquiv r p) = m₂ r p := by
    rintro ⟨_ | T, hx⟩ p
    · exact absurd rfl (g.reach_inline_ne_none ((g.groupInlineSite.graph.mem_reachSet).1 hx))
    · rcases g.groupInlineSite.production_cases p with ⟨q, hq, rfl⟩ | ⟨c, hc⟩
      · obtain (⟨q, h⟩ | ⟨⟨⟩, hu⟩) := q
        · exact (hb T hx q h hq).symm
        · exact absurd (by subst hu; rfl) hq
      · obtain ⟨hT, hp⟩ := Sigma.mk.inj_iff.1 hc
        obtain rfl := Option.some_injective _ hT
        obtain rfl := eq_of_heq hp
        exact (congrArg (fun x : Σ R, G.Production R => m x.1 x.2)
          (g.sigma_inlineProductionMap_liftedProduction c)).trans (hl hx c).symm
  obtain ⟨-, hW, -⟩ := SkeletonIso.familyPricing_transport_shares _ G _ s
    (g.inlineSkeletonIso hadm.preconditioned) 𝓕 h𝓕 hadm' hmm
  obtain ⟨-, -, -, hbase⟩ := SkeletonIso.familyPricing_transport _ G _ s
    (g.inlineSkeletonIso hadm.preconditioned) 𝓕 h𝓕 hadm'
  have hpair : ∀ {r p} {R' : V} {p' : G.Production R'}, (⟨_, _⟩ : Σ X, G.Production X) = ⟨R', p'⟩
      → _ :=
    fun {r p R' p'} h => SkeletonIso.familyPricing_at_pair _ G _ s
      (g.inlineSkeletonIso hadm.preconditioned) 𝓕 h𝓕 hadm' hmm (R := r) (p := p) (R' := R')
      (p' := p') h
  have hL := fun hx c => hpair (r := ⟨some g.rule, hx⟩) (p := g.groupInlineSite.liftedProduction c)
    (R' := c.1.1) (p' := c.1.2) (g.sigma_inlineProductionMap_liftedProduction c)
  refine ⟨m₁, m₂, h1, h2, ⟨g.inlineSkeletonIso hadm.preconditioned, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ c => g.sigma_inlineProductionMap_liftedProduction c⟩,
    fun R hx q h hq => ⟨hb R hx q h hq, (hpair rfl).1, (hpair rfl).2.1⟩,
    fun hx c => ⟨hl hx c, (hL hx c).1,
      (hL hx c).2.1⟩,
    fun R hx => (hW ⟨some R, hx⟩).symm, ⟨fun R hx => (hbase.1 ⟨some R, hx⟩).symm,
      fun R hx q h hq => (hpair rfl).2.2,
      fun hx c => (hL hx c).2.2⟩⟩

/-- **A factoring and the inlining of its fresh rule, both at the keep vector, return the priced
grammar**: the inlined skeleton preconditioned at `some s` is isomorphic to `G` with starts by an
isomorphism sending `some R` to `R`, each old production to itself and the lifted production to the
factored production; at these productions the handed-on shares are `m`, the family's charges and the
charts agree, the solved charges of corresponding rules agree, and the base readout agrees. Here the
shares `m` are a share vector of `G`, the cost family is naming invariant, and `G` is admissible
from its start `s` at the family's charge. -/
theorem Skeleton.Factoring.factor_inline_keep_pricing
    {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
    (m : G.ProdFun) (hm : G.IsShareVector m) (f : G.Factoring) (𝓕 : UniformCostFamily.{0})
    (h𝓕 : 𝓕.IsNamingInvariant) (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    ∃ (m₁ : f.graph.ProdFun) (m₂ : (f.inlineSite.graph.precondition (some s)).ProdFun),
      handOn (f.shareRules ((𝓕.family (Option V)).charge f.graph) ((𝓕.family V).charge G) m)
          .keep = some m₁ ∧
      handOn (f.inlineSite.shareRules (some s)
          ((𝓕.family _).charge (f.inlineSite.graph.precondition (some s)))
          ((𝓕.family (Option V)).charge f.graph) m₁) .keep = some m₂ ∧
      (∃ e : (f.inlineSite.graph.precondition (some s)).SkeletonIso G
          (f.inlineSite.graph.reachStart (some s)) s,
        (∀ (R : V) (hx : some R ∈ f.inlineSite.graph.reachSet (some s)),
          e.ruleEquiv ⟨some R, hx⟩ = R) ∧
        (∀ (R : V) (hx : some R ∈ f.inlineSite.graph.reachSet (some s)) (q : G.Production R)
            (hq : (⟨some R, f.oldProduction q⟩ : Σ R', f.graph.Production R') ≠
              ⟨f.inlineSite.rule, f.inlineSite.prod⟩),
          (⟨e.ruleEquiv ⟨some R, hx⟩,
              e.productionEquiv ⟨some R, hx⟩ (f.inlineSite.baseProduction (f.oldProduction q) hq)⟩ :
              Σ R', G.Production R') = ⟨R, q⟩) ∧
        ∀ (hx : f.inlineSite.rule ∈ f.inlineSite.graph.reachSet (some s))
          (u : f.graph.Production f.inlineSite.target),
          (⟨e.ruleEquiv ⟨f.inlineSite.rule, hx⟩,
              e.productionEquiv ⟨f.inlineSite.rule, hx⟩ (f.inlineSite.liftedProduction u)⟩ :
              Σ R', G.Production R') = ⟨f.rule, f.prod⟩) ∧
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
            PricingReadout.familyBaseRows (𝓕.family V) G f.rule f.prod) := by
  obtain ⟨m₁, m₂, h1, h2, hb, hl⟩ := Skeleton.Factoring.factor_inline_keep_roundTrip s
    ((𝓕.family V).charge G) hm f ((𝓕.family (Option V)).charge f.graph)
    ((𝓕.family _).charge (f.inlineSite.graph.precondition (some s)))
  have hadm' := (f.inlineSkeletonIso hadm.preconditioned).isAdmissibleGrammar_of_familyCharge 𝓕
    h𝓕 hadm
  have hmm : ∀ r p, m ((f.inlineSkeletonIso hadm.preconditioned).ruleEquiv r)
      ((f.inlineSkeletonIso hadm.preconditioned).productionEquiv r p) = m₂ r p := by
    rintro ⟨_ | T, hx⟩ p
    · exact absurd hx (f.inlineSite_reach hadm.preconditioned).1
    · rcases f.inlineSite.production_cases p with ⟨q, hq, rfl⟩ | ⟨u, hu⟩
      · exact (hb T hx q hq).symm
      · obtain ⟨hT, hp⟩ := Sigma.mk.inj_iff.1 hu
        obtain rfl := Option.some_injective _ hT
        obtain rfl := eq_of_heq hp
        exact (hl hx u).symm
  obtain ⟨-, hW, -⟩ := SkeletonIso.familyPricing_transport_shares _ G _ s
    (f.inlineSkeletonIso hadm.preconditioned) 𝓕 h𝓕 hadm' hmm
  obtain ⟨-, -, -, hbase⟩ := SkeletonIso.familyPricing_transport _ G _ s
    (f.inlineSkeletonIso hadm.preconditioned) 𝓕 h𝓕 hadm'
  have hpair : ∀ {r p} {R' : V} {p' : G.Production R'}, (⟨_, _⟩ : Σ X, G.Production X) = ⟨R', p'⟩
      → _ :=
    fun {r p R' p'} h => SkeletonIso.familyPricing_at_pair _ G _ s
      (f.inlineSkeletonIso hadm.preconditioned) 𝓕 h𝓕 hadm' hmm (R := r) (p := p) (R' := R')
      (p' := p') h
  refine ⟨m₁, m₂, h1, h2, ⟨f.inlineSkeletonIso hadm.preconditioned, fun _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ => rfl⟩,
    fun R hx q hq => ⟨hb R hx q hq, (hpair rfl).1, (hpair rfl).2.1⟩,
    fun hx u => ⟨hl hx u, (hpair rfl).1, (hpair rfl).2.1⟩,
    fun R hx => (hW ⟨some R, hx⟩).symm, ⟨fun R hx => (hbase.1 ⟨some R, hx⟩).symm,
      fun R hx q hq => (hpair rfl).2.2, fun hx u => (hpair rfl).2.2⟩⟩

end PricedGrammars
