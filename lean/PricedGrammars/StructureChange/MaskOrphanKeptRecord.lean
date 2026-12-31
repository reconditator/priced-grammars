/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.KeptPresentation
public import PricedGrammars.StructureChange.KeptRestrictionRecord
public import PricedGrammars.StructureChange.MaskOrphanRecord
import PricedGrammars.StructureChange.SkeletonIsoPricing

/-!
# Undoing a mask whose pruning deletes rules, at every family within which the start derives

A family `A` of productions (a finite set `A R` at every rule, possibly empty) masks a skeleton
`G`; the pruning then keeps the rules the start `s` still reaches. Read as one step, mask then
prune is the restriction along `A` at `s` (`Skeleton.restrictToKept`), formed exactly when the
start derives within `A` (`Skeleton.IsMaskProductive`). Its record is
`ChangeRecord.keptRestrictionRecord`, and putting it back returns `G` with its start
(`ChangeRecord.reinstateKeptRestrictionSkeletonIso`). This file reads the pricing of that round
trip, and, when the mask is moreover not refused (`Skeleton.IsMaskRefused`: some rule reached
from `s` along `A` does not derive within `A`), reads the round trip as the orphan record of the
mask: the rules put back are exactly the rules the mask orphans.

## Main results

* `MaskOrphanKeptRecord.maskOrphan_n` — **production counts survive the round trip**, at every
  family within which the start derives.
* `MaskOrphanKeptRecord.maskOrphan_charge` — at a naming-invariant family's charge and a
  productive `G`, the charge of the reinstated skeleton is the charge of `G` through the
  matches (`MaskOrphanKeptRecord.maskOrphan_charge_of_admissible`: the same for an admissible
  `G`), at every family within which the start derives.
* `MaskOrphanKeptRecord.maskOrphan_pricing` — **the round trip returns the skeleton, its pricing
  and its base**: at every family within which the start derives, for a naming-invariant family
  and `G` admissible at `s` under its charge, the counts, multiplicities and surcharges agree, the
  charges correspond, the from-zero solves and the charts correspond at equal shares, and the
  base readout corresponds; when the mask is not refused, the rules pruned are exactly the
  orphans. `MaskOrphanKeptRecord.maskOrphan_pricing_maskStep` is the same at the mask as one step
  (`Skeleton.maskStep`, an unrefused mask), the orphan clause unconditional there.
* `MaskOrphanKeptRecord.exists_reinstate_skeletonIso_maskSub` — **the two round trips agree**:
  at a kept set whose mask is not refused, the restriction's reinstatement and the reinstatement
  of the masked grammar's own record (`MaskOrphanRecord`) are isomorphic start to start, both
  read as the rules of `G` in the same way, the surviving rules matched by
  `Skeleton.maskStepIso`.

## Modeling decisions

* **One record.** Mask then prune is the restriction along the family `A` at `s`; its record and
  round trip are `ChangeRecord.keptRestrictionRecord`, `ChangeRecord.keptRestoredRule`,
  `ChangeRecord.reinstateKeptRestrictionEquiv` and
  `ChangeRecord.reinstateKeptRestrictionSkeletonIso`, used here by name. The only hypothesis on
  the family is the restriction's own formation: the start derives within `A`. No masked
  skeleton with an emptied rule is formed, and no kept-set hypothesis is asked.
* **The orphan clause asks that the mask be not refused.** At a refused family the restriction
  also deletes the rules reached along `A` that cannot finish within `A`; those are reached along
  the mask and are not orphans. Unrefused, the restriction prunes by reach only
  (`Skeleton.usedReaches_keptProductiveMask_iff_of_not_isMaskRefused`), which is what makes the
  rules it deletes the orphans.
* **The masked grammar's own record stays beside.** At a kept set the masked skeleton
  `G.maskSub A` is itself a grammar, and its record and round trip are `MaskOrphanRecord`, under
  the same short names; `exists_reinstate_skeletonIso_maskSub` relates the two.

## Scope

Every declaration assumes that the start derives within `A` (`G.IsMaskProductive A s`), the
restriction's formation, or that the mask is not refused, which gives it
(`Skeleton.isMaskProductive_of_not_isMaskRefused`); the orphan clause of `maskOrphan_pricing` takes,
beside it, that the mask is not refused, and `exists_reinstate_skeletonIso_maskSub` a kept set whose
mask is not refused. At a start that does not derive within `A` no restriction is formed and nothing
is stated here. The pricing is compared at equal shares only, for a naming-invariant family and an
admissible `G`. The agreement of the two round trips is stated on the rules (the matches with `G`
and with `Skeleton.maskStepIso`); the matches of the productions are not compared here.

## Tags

mask, pruning, orphan, record, inverse, round trip
-/

@[expose] public section

namespace PricedGrammars

namespace MaskOrphanKeptRecord

open Skeleton ChangeRecord

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Production counts survive the round trip of a mask followed by pruning**, at every family
within which the start derives. -/
theorem maskOrphan_n (G : Skeleton V) (A : ∀ R, Finset (G.Production R)) (s : V)
    (hs : G.IsMaskProductive A s)
    (x : {R : V // R ∈ G.keptReachSet A s hs} ⊕ {R : V // R ∉ G.keptReachSet A s hs}) :
    (reinstate (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs)).n x =
      G.n (keptRestoredRule G A s hs x) :=
  Fintype.card_congr (reinstateKeptRestrictionEquiv G A s hs x)

/-- **The charge survives the round trip of a mask followed by pruning** at a naming-invariant
family: on a productive `G`, the family charges each production of the reinstated skeleton as it
charges the production of `G` it is matched with, at every family within which the start derives. -/
theorem maskOrphan_charge (G : Skeleton V) (A : ∀ R, Finset (G.Production R)) (s : V)
    (hs : G.IsMaskProductive A s)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hprod : G.Productive)
    (x : {R : V // R ∈ G.keptReachSet A s hs} ⊕ {R : V // R ∉ G.keptReachSet A s hs})
    (p : (reinstate (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs)).Production x) :
    (𝓕.family _).charge (reinstate (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs))
        x p =
      (𝓕.family V).charge G (keptRestoredRule G A s hs x)
        (reinstateKeptRestrictionEquiv G A s hs x p) :=
  (h𝓕 _ V _ G _ s
    (MaskOrphanRecord.productive_of_skeletonIso (reinstateKeptRestrictionSkeletonIso G A s hs)
      hprod) hprod
    (reinstateKeptRestrictionSkeletonIso G A s hs) x p).symm

/-- **The charge survives the round trip of a mask followed by pruning** at a naming-invariant
family and an admissible `G`, at every family within which the start derives. -/
theorem maskOrphan_charge_of_admissible (G : Skeleton V) (A : ∀ R, Finset (G.Production R))
    (s : V) (hs : G.IsMaskProductive A s)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    (x : {R : V // R ∈ G.keptReachSet A s hs} ⊕ {R : V // R ∉ G.keptReachSet A s hs})
    (p : (reinstate (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs)).Production x) :
    (𝓕.family _).charge (reinstate (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs))
        x p =
      (𝓕.family V).charge G (keptRestoredRule G A s hs x)
        (reinstateKeptRestrictionEquiv G A s hs x p) :=
  maskOrphan_charge G A s hs 𝓕 h𝓕 hadm.productive x p

/-- **The round trip of a mask followed by pruning returns the skeleton, its pricing and its base**,
at every family `A` of productions within which the start derives. For a naming invariant cost
family and a `G` admissible under its charge, reinstating, from the restriction's record, the pruned
rules and the deleted productions keeps production counts, multiplicities and surcharges through the
matches `ChangeRecord.keptRestoredRule` and `ChangeRecord.reinstateKeptRestrictionEquiv`, and is an
isomorphism of skeletons with starts onto `G`; the charges correspond, at equal shares the from-zero
solves and the charts correspond, and the base readout corresponds. The last clause alone asks that
the mask be not refused: then the rules the pruning deleted are exactly the orphans (at a refused
family the restriction also deletes rules reached along `A` that cannot finish within `A`, which are
not orphans). -/
theorem maskOrphan_pricing (G : Skeleton V) (s : V) (A : ∀ R, Finset (G.Production R))
    (hs : G.IsMaskProductive A s)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    (∀ x, (reinstate (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs)).n x =
      G.n (keptRestoredRule G A s hs x)) ∧
    (∀ x (p : (reinstate (G.restrictToKept A s hs)
        (keptRestrictionRecord G A s hs)).Production x) y,
      (reinstate (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs)).mult x p y =
        G.mult (keptRestoredRule G A s hs x) (reinstateKeptRestrictionEquiv G A s hs x p)
          (keptRestoredRule G A s hs y)) ∧
    (∀ x (p : (reinstate (G.restrictToKept A s hs)
        (keptRestrictionRecord G A s hs)).Production x),
      (reinstate (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs)).cost x p =
        G.cost (keptRestoredRule G A s hs x) (reinstateKeptRestrictionEquiv G A s hs x p)) ∧
    Nonempty ((reinstate (G.restrictToKept A s hs)
        (keptRestrictionRecord G A s hs)).SkeletonIso G (Sum.inl (G.keptStart A s hs)) s) ∧
    (∀ x (p : (reinstate (G.restrictToKept A s hs)
        (keptRestrictionRecord G A s hs)).Production x),
      (𝓕.family _).charge (reinstate (G.restrictToKept A s hs)
          (keptRestrictionRecord G A s hs)) x p =
        (𝓕.family V).charge G (keptRestoredRule G A s hs x)
          (reinstateKeptRestrictionEquiv G A s hs x p)) ∧
    (∀ x,
      (reinstate (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs)).chargedLfp
          ((𝓕.family _).charge (reinstate (G.restrictToKept A s hs)
            (keptRestrictionRecord G A s hs)))
          (reinstate (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs)).equalShares x =
        G.chargedLfp ((𝓕.family V).charge G) G.equalShares (keptRestoredRule G A s hs x)) ∧
    (∀ x (p : (reinstate (G.restrictToKept A s hs)
        (keptRestrictionRecord G A s hs)).Production x),
      (reinstate (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs)).chart
          ((𝓕.family _).charge (reinstate (G.restrictToKept A s hs)
            (keptRestrictionRecord G A s hs)))
          (reinstate (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs)).equalShares
          x p =
        G.chart ((𝓕.family V).charge G) G.equalShares (keptRestoredRule G A s hs x)
          (reinstateKeptRestrictionEquiv G A s hs x p)) ∧
    ((∀ x,
        (PricingReadout.familyReadout (𝓕.family _) (reinstate
            (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs))).solvedCharge x =
          (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge
            (keptRestoredRule G A s hs x)) ∧
      ∀ x (p : (reinstate (G.restrictToKept A s hs)
          (keptRestrictionRecord G A s hs)).Production x),
        PricingReadout.familyBaseRows (𝓕.family _) (reinstate
            (G.restrictToKept A s hs) (keptRestrictionRecord G A s hs)) x p =
          PricingReadout.familyBaseRows (𝓕.family V) G (keptRestoredRule G A s hs x)
            (reinstateKeptRestrictionEquiv G A s hs x p)) ∧
    (¬ G.IsMaskRefused A s →
      ∀ R : V, R ∉ G.keptReachSet A s hs ↔ G.IsMaskOrphan A s R) := by
  have hadm' := (reinstateKeptRestrictionSkeletonIso G A s hs).isAdmissibleGrammar_of_familyCharge
    𝓕 h𝓕 hadm
  obtain ⟨-, hW, hchart, hbase⟩ := SkeletonIso.familyPricing_transport _ G _ s
    (reinstateKeptRestrictionSkeletonIso G A s hs) 𝓕 h𝓕 hadm'
  refine ⟨maskOrphan_n G A s hs, fun x p y => reinstate_keptRestriction_mult G A s hs x y p,
    reinstate_keptRestriction_cost G A s hs, ⟨reinstateKeptRestrictionSkeletonIso G A s hs⟩,
    maskOrphan_charge_of_admissible G A s hs 𝓕 h𝓕 hadm,
    fun x => (hW x).symm, fun x p => (hchart x p).symm,
    ⟨fun x => (hbase.1 x).symm, fun x p => (hbase.2 x p).symm⟩, fun h R => ?_⟩
  rw [G.mem_keptReachSet A, G.usedReaches_keptProductiveMask_iff_of_not_isMaskRefused A h,
    isMaskOrphan_iff]
  exact ⟨fun hR => ⟨hadm.preconditioned R, hR⟩, And.right⟩

/-- **The round trip of the mask as one step returns the skeleton, its pricing and its base, and
puts back exactly the orphans**: `maskOrphan_pricing` read at the mask as one step
(`Skeleton.maskStep`, an unrefused mask) and its record `ChangeRecord.maskStepRecord`. Here the cost
family is naming invariant and `G` is admissible at the start under its charge; the solves and the
charts are compared at equal shares. -/
theorem maskOrphan_pricing_maskStep (G : Skeleton V) (s : V) (A : ∀ R, Finset (G.Production R))
    (h : ¬ G.IsMaskRefused A s)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    (∀ x, (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).n x =
      G.n (keptRestoredRule G A s _ x)) ∧
    (∀ x (p : (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).Production x) y,
      (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).mult x p y =
        G.mult (keptRestoredRule G A s _ x) (reinstateKeptRestrictionEquiv G A s _ x p)
          (keptRestoredRule G A s _ y)) ∧
    (∀ x (p : (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).Production x),
      (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).cost x p =
        G.cost (keptRestoredRule G A s _ x) (reinstateKeptRestrictionEquiv G A s _ x p)) ∧
    Nonempty ((reinstate (G.maskStep A s h) (maskStepRecord G A s h)).SkeletonIso G
      (Sum.inl (G.keptStart A s _)) s) ∧
    (∀ x (p : (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).Production x),
      (𝓕.family _).charge (reinstate (G.maskStep A s h) (maskStepRecord G A s h)) x p =
        (𝓕.family V).charge G (keptRestoredRule G A s _ x)
          (reinstateKeptRestrictionEquiv G A s _ x p)) ∧
    (∀ x,
      (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).chargedLfp
          ((𝓕.family _).charge (reinstate (G.maskStep A s h) (maskStepRecord G A s h)))
          (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).equalShares x =
        G.chargedLfp ((𝓕.family V).charge G) G.equalShares (keptRestoredRule G A s _ x)) ∧
    (∀ x (p : (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).Production x),
      (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).chart
          ((𝓕.family _).charge (reinstate (G.maskStep A s h) (maskStepRecord G A s h)))
          (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).equalShares x p =
        G.chart ((𝓕.family V).charge G) G.equalShares (keptRestoredRule G A s _ x)
          (reinstateKeptRestrictionEquiv G A s _ x p)) ∧
    ((∀ x,
        (PricingReadout.familyReadout (𝓕.family _)
            (reinstate (G.maskStep A s h) (maskStepRecord G A s h))).solvedCharge x =
          (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge
            (keptRestoredRule G A s _ x)) ∧
      ∀ x (p : (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).Production x),
        PricingReadout.familyBaseRows (𝓕.family _)
            (reinstate (G.maskStep A s h) (maskStepRecord G A s h)) x p =
          PricingReadout.familyBaseRows (𝓕.family V) G (keptRestoredRule G A s _ x)
            (reinstateKeptRestrictionEquiv G A s _ x p)) ∧
    (∀ R : V, R ∉ G.keptReachSet A s (G.isMaskProductive_of_not_isMaskRefused A h) ↔
      G.IsMaskOrphan A s R) :=
  let H := maskOrphan_pricing G s A (G.isMaskProductive_of_not_isMaskRefused A h) 𝓕 h𝓕 hadm
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2.1,
    H.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2 h⟩

/-- **The two round trips agree** where both exist: at a kept set `A` whose mask is not refused,
the restriction along `A` reinstated from its own record and the masked, preconditioned grammar
reinstated from the masked grammar's own record (`MaskOrphanRecord.maskOrphanRecord`) are
isomorphic as skeletons with starts, by an isomorphism under which both read their rules as the
same rules of `G` (`ChangeRecord.keptRestoredRule`, `MaskOrphanRecord.orphanRule`) and which on
the surviving rules is the rule match of `Skeleton.maskStepIso`. -/
theorem exists_reinstate_skeletonIso_maskSub (G : Skeleton V) (A : G.KeptSet) (s : V)
    (h : ¬ G.IsMaskRefused A s) :
    ∃ e : (reinstate (G.maskStep A s h) (maskStepRecord G A s h)).SkeletonIso
        (reinstate ((G.maskSub A).precondition s) (MaskOrphanRecord.maskOrphanRecord G A s))
        (Sum.inl (G.keptStart A s (G.isMaskProductive_of_not_isMaskRefused A h)))
        (MaskOrphanRecord.orphanStart G A s),
      (∀ x, MaskOrphanRecord.orphanRule G A s (e.ruleEquiv x) = keptRestoredRule G A s _ x) ∧
      ∀ R, e.ruleEquiv (Sum.inl R) = Sum.inl ((G.maskStepIso A s h).ruleEquiv R) :=
  ⟨(reinstateKeptRestrictionSkeletonIso G A s _).trans
      (MaskOrphanRecord.maskOrphanSkeletonIso G A s).symm,
    fun _ => (MaskOrphanRecord.orphanRule G A s).apply_symm_apply _,
    fun R => Equiv.sumCompl_symm_apply_of_pos ((G.maskStepIso A s h).ruleEquiv R).2⟩

end MaskOrphanKeptRecord

end PricedGrammars
