/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.SkeletonIsoInverse
public import PricedGrammars.StructureChange.DepthLimit
public import PricedGrammars.StructureChange.GrammarProductRecord
public import PricedGrammars.StructureChange.KeepRoundTripPricing
public import PricedGrammars.StructureChange.KeptRestrictionRecord
public import PricedGrammars.StructureChange.MaskOrphanRecord
public import PricedGrammars.StructureChange.ReferenceInliningTheory
public import PricedGrammars.StructureChange.ReplicatingAnnotation
import PricedGrammars.StructureChange.SkeletonIsoPricing

/-!
# Recorded inverses with their production data

A structure change that deletes skeleton writes a record, and its inverse puts the deleted part
back from the record. Several such inverses are available as isomorphisms of grammars (rules and
productions matched, references kept). This file upgrades them to isomorphisms of skeletons with
starts (`Skeleton.SkeletonIso`): the start goes to the start and every production keeps its
surcharge, and it states, through the match of its record, that each inverse returns the
skeleton it started from with every production's data. Where the returned skeleton is matched
with a productive one, a naming-invariant cost family's charge, the from-zero solves
and the chart at equal shares, and the base readout come back with it.

## Main definitions

* `ChangeRecord.reinstateRestrictionSkeletonIso` — reinstating the restriction to the productive
  part returns the skeleton, the kept start going to the start.
* `ChangeRecord.cutAtComposeSkeletonIso` — cutting a composition `G₁[X := s₂]` at the substituted
  rule returns `G₁`, the start `s₁` among the rules other than `X` going to `s₁`.
* `Skeleton.Synchronization.factorRuleEquiv`, `factorProductionEquiv`, `factorSkeletonIso` —
  reinstating the first factor of a product and re-rooting at its start returns `G₁`, the reinstated
  rule `Sum.inr R` going to `R` and each recorded production to itself, where `s₁` reaches every
  rule of `G₁` and the product is not refused.
* `Skeleton.InlineSite.stepA`, `Skeleton.InlineSite.stepAIso` — the inline's output, the mask of
  the lift by the inline's kept set as one step (formed when that mask is not refused), and its
  isomorphism with the inlined skeleton preconditioned at the start; `InlineSite.keptGenA` — the
  start then derives within the kept set.
* `Skeleton.InlineSite.undoGraph`, `Skeleton.InlineSite.undoSkeletonIso` — an inlining
  undone (the restriction of the lift along the kept set reinstated by its own record, then the
  lifted productions masked) and its isomorphism onto `G`, at a start that derives within the
  kept set.

## Main results

* `ChangeRecord.reinstate_restriction_data` — every skeleton and start that derives (the
  restriction is formed only there): the reinstated restriction
  is isomorphic to `G` start to start through `ChangeRecord.restoredRule` /
  `ChangeRecord.reinstateRestrictionEquiv` (of `ChangeRecord`), with production counts,
  multiplicities and surcharges agreeing.
* `ChangeRecord.reinstate_restriction_pricing` — the same isomorphism, for a productive
  `G`, carries a naming-invariant family's charge and, at equal shares, the pricing and the base.
* `ChangeRecord.compose_undo_pricing` — a composition undone in two recorded steps: the reinstated
  restriction at the composition's start back to the composition (for a composition whose start
  derives), then the cut back to `G₁`, each start to start; the charge, pricing at equal shares and
  base of `G₁` return, for `G₁` admissible under a naming-invariant family, a substituted rule other
  than the start of `G₁` and any `G₂`.
* `Skeleton.Synchronization.factor_undo_pricing` — a product undone by re-rooting the
  reinstated first factor returns `G₁` with its data, charge, pricing at equal shares and base,
  for `G₁` admissible under a naming-invariant family and any `G₂` and synchronisation whose
  product is not refused.
* `Skeleton.InlineSite.inline_undo_pricing` — an inlining undone returns `G` start to start,
  matched through `ChangeRecord.keptRestoredRule` / `ChangeRecord.reinstateKeptRestrictionEquiv`
  (of `KeptRestrictionRecord`) with the inherited copy, with the charge, pricing at equal shares
  and base, for `G` admissible under a naming-invariant family (where the inline's mask is not
  refused, so the undo is formed).
* `Skeleton.TreeAutomaton.constrain_undo_data`, `Skeleton.depth_undo_data`,
  `Skeleton.depth_full_undo_data` — a constraint, a depth limit and a full depth limit undone step
  by step (for the constraint: its restriction along the transitions reinstated by
  `ChangeRecord.keptRestrictionRecord`, then the fresh start deleted; for the depth limits: the
  restriction of the depth replication along the depth or full kept set reinstated by
  `ChangeRecord.keptRestrictionRecord`), each step start to start with its data, then the states or
  depths forgotten by `ReplicatingAnnotation.eraseCoarsening`, which keeps every replica's surcharge
  and sends the copies of the start to `s`. No hypothesis on `G` beyond the one under which the
  restriction is formed: the constraint is not refused, the depth bound `K ≠ 0` is not refused.
* `ChangeRecord.reinstate_restriction_pricing_shares`, `ChangeRecord.compose_undo_pricing_shares`,
  `Skeleton.Synchronization.factor_undo_pricing_shares`,
  `Skeleton.InlineSite.inline_undo_pricing_shares` — under the same hypotheses as their
  equal-share versions (for the composition, its cut leg onto `G₁`), at shares carried across the
  isomorphism from any shares of the returned grammar, the from-zero solves and the chart return.

## Modeling decisions

* **Upgrading, not rebuilding.** The restriction's and the composition's isomorphisms of
  skeletons with starts are the existing isomorphisms of grammars with their surcharge lemmas
  (`SkeletonIso.ofIso`), so their rule and production maps are the record's match on the nose; the
  inlining's composes `ChangeRecord.reinstateKeptRestrictionSkeletonIso` (masked) with the inverse
  of `BlockLift.liftMaskSkeletonIso`; the product's is written out because the one of
  `Synchronization.factorRecord_theory` goes through a reach agreement whose rule map does not
  reduce to the match (the product rules' unreachability is
  `Synchronization.inl_not_mem_reachSet_reinstate`, in `GrammarProductRecord`).
* **Pricing read off the target.** Every pricing clause is obtained from the isomorphism of
  skeletons with starts by `Skeleton.SkeletonIso.familyPricing_of_target` (in `MaskOrphanRecord`),
  which asks productivity of the skeleton returned TO, where the round trips have them; composites
  and restrictions of these isomorphisms are `Skeleton.SkeletonIso.trans` (in `GrammarIso`) and
  `Skeleton.SkeletonIso.maskSub` (in `MaskOrphanRecord`).
* **Chains, not composites.** The restriction's reinstated skeleton and the skeleton it came from
  have different types of rules, so a two-step inverse is stated as its chain of steps; the
  pricing is read on the skeleton the chain returns.
* **Forgetting is a coarsening.** Forgetting states or depths is many-to-one, so it is stated by
  the coarsening's maps (surcharge and start), not as an isomorphism.

## Scope

* Pricing is stated for naming-invariant families only. The base readout is returned at equal
  shares only; at an arbitrary share vector carried across the isomorphism only the from-zero
  solves and the chart are stated to return (the four share-vector statements).
* The restriction's pricing needs `G` productive; the inlining, composition and
  product round trips need the original grammar admissible under the family. The constraint and
  depth statements carry the data of each step and no pricing clause.
* The restriction to the productive part exists only where its start derives, so every statement
  that reinstates one takes that proof: the restriction's own statements and the composition's
  first step as a hypothesis, its pricing from productivity,
  the depth limits as the bound's non-refusal, the product round trip as the product's
  non-refusal. The constraint's restriction is along the transitions (`restrictToKept`) and
  exists only where the constraint is not refused; its statement takes that proof. The inlining's
  undo reinstates the restriction of the lift along the inline's kept set, formed only where the
  start derives within it: the undo graph and its isomorphism take that proof, the pricing
  statements obtain it from admissibility
  (`InlineSite.not_isMaskRefused_lift_of_isAdmissibleGrammar`).
* The composition's first step reinstates the record of the restriction to the productive part at
  the composition's start (`restrictToProductive`); no record of a bare preconditioning is used.
* The product's rule map sends the (unreachable) product rules to `s₁`; it is a bijection because
  `s₁` reaches every rule of `G₁`.

## Tags

record, reinstatement, inverse, isomorphism of skeletons, round trip, naming invariance
-/

@[expose] public section

namespace PricedGrammars

namespace ChangeRecord

open Skeleton

section Restriction

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Reinstating the restriction to the productive part at `s` returns `G` with its start**: the
isomorphism of skeletons with starts through `restoredRule` and `reinstateRestrictionEquiv`, the
kept start going to `s`. Here the start `s` derives. -/
noncomputable def reinstateRestrictionSkeletonIso (G : Skeleton V) (s : V) (hs : G.IsProductive s) :
    (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).SkeletonIso G
      (Sum.inl (G.restrictStart s hs)) s :=
  SkeletonIso.ofIso (reinstateRestrictionIso G s hs) rfl fun x p =>
    (reinstate_restriction_cost G s hs x p).symm

/-- **The restriction to the productive part, undone by its record, returns the skeleton with
its data**: for every skeleton and every start that derives, an isomorphism of skeletons with
starts tied to `restoredRule` / `reinstateRestrictionEquiv`, along which production counts,
multiplicities and surcharges agree. -/
theorem reinstate_restriction_data (G : Skeleton V) (s : V) (hs : G.IsProductive s) :
    (∃ e : (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).SkeletonIso G
        (Sum.inl (G.restrictStart s hs)) s,
      ∀ x (p : (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).Production x),
        (⟨e.ruleEquiv x, e.productionEquiv x p⟩ : Σ R, G.Production R) =
          ⟨restoredRule G s hs x, reinstateRestrictionEquiv G s hs x p⟩) ∧
    (∀ x, (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).n x =
      G.n (restoredRule G s hs x)) ∧
    (∀ x y (p : (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).Production x),
      (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).mult x p y =
        G.mult (restoredRule G s hs x) (reinstateRestrictionEquiv G s hs x p) (restoredRule G s hs
            y)) ∧
    ∀ x (p : (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).Production x),
      (reinstate (G.restrictToProductive s hs) (restrictionRecord G s hs)).cost x p =
        G.cost (restoredRule G s hs x) (reinstateRestrictionEquiv G s hs x p) :=
  ⟨⟨reinstateRestrictionSkeletonIso G s hs, fun _ _ => rfl⟩, reinstate_restriction_n G s hs,
    reinstate_restriction_mult G s hs, reinstate_restriction_cost G s hs⟩

/-- **The restriction undone returns the pricing**: for a productive `G`, along the isomorphism of
`reinstate_restriction_data` a naming-invariant family's charge returns, and at equal shares the
from-zero solves and the chart, and the base readout. -/
theorem reinstate_restriction_pricing (G : Skeleton V) (s : V)
    (hp : G.Productive) (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant) :
    ∃ e : (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G s
        (hp s))).SkeletonIso G
        (Sum.inl (G.restrictStart s (hp s))) s,
      (∀ x (p : (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G
          s (hp s))).Production x),
        (⟨e.ruleEquiv x, e.productionEquiv x p⟩ : Σ R, G.Production R) =
          ⟨restoredRule G s (hp s) x, reinstateRestrictionEquiv G s
              (hp s) x p⟩) ∧
      (∀ x (p : (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G
          s (hp s))).Production x),
        (𝓕.family _).charge (reinstate (G.restrictToProductive s (hp s))
            (restrictionRecord G s (hp s))) x p =
          (𝓕.family V).charge G (e.ruleEquiv x) (e.productionEquiv x p) ∧
        (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G s
            (hp s))).chart
            ((𝓕.family _).charge (reinstate (G.restrictToProductive s (hp s))
                (restrictionRecord G s (hp s))))
            (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G s
                (hp s))).equalShares x p =
          G.chart ((𝓕.family V).charge G) G.equalShares (e.ruleEquiv x) (e.productionEquiv x p)) ∧
      (∀ x,
        (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G s
            (hp s))).chargedLfp
            ((𝓕.family _).charge (reinstate (G.restrictToProductive s (hp s))
                (restrictionRecord G s (hp s))))
            (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G s
                (hp s))).equalShares x =
          G.chargedLfp ((𝓕.family V).charge G) G.equalShares (e.ruleEquiv x)) ∧
      ((∀ x,
          (PricingReadout.familyReadout (𝓕.family _)
              (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G s
                  (hp s)))).solvedCharge x =
            (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge (e.ruleEquiv x)) ∧
        ∀ x (p : (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G
            s (hp s))).Production x),
          PricingReadout.familyBaseRows (𝓕.family _)
              (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G s
                  (hp s))) x p =
            PricingReadout.familyBaseRows (𝓕.family V) G (e.ruleEquiv x) (e.productionEquiv x p)) :=
  ⟨reinstateRestrictionSkeletonIso G s (hp s), fun _ _ => rfl,
    (reinstateRestrictionSkeletonIso G s (hp s)).familyPricing_of_target 𝓕 h𝓕 hp⟩

end Restriction

section Compose

variable {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- **Cutting a composition at the substituted rule returns `G₁` with its start**: the
isomorphism of skeletons with starts through `restoredComposeRule` and `cutAtComposeEquiv`, the
start `s₁` among the rules other than `X` going to `s₁`. -/
def cutAtComposeSkeletonIso (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)
    (s₁ : V₁) (hX : s₁ ≠ X) :
    (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).SkeletonIso G₁
      (Sum.inl ⟨s₁, hX⟩) s₁ :=
  SkeletonIso.ofIso (cutAtComposeIso G₁ X G₂ s₂) rfl fun x p =>
    (cutAt_composeGraph_cost G₁ X G₂ s₂ x p).symm

/-- **A composition undone in its two recorded steps returns `G₁` with its pricing**: reinstating
the restriction at the composition's start returns the composition, and cutting at the substituted
rule `X`, which is not the start `s₁`, returns `G₁`, each start to start tied to the match of its
record; for `G₁` admissible under a naming-invariant family, the family's charge of `G₁`, its solved
charges and chart at equal shares and its base readout return; the first step asks that the
composition's start derive. -/
theorem compose_undo_pricing (G₁ : Skeleton V₁) (s₁ X : V₁) (hX : s₁ ≠ X)
    (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁))
    (hs : (composeGraph G₁ X G₂ s₂).IsProductive (composeStart X s₁ hX)) :
    (∃ e₁ : (reinstate ((composeGraph G₁ X G₂ s₂).restrictToProductive
        (composeStart X s₁ hX) hs) (restrictionRecord (composeGraph G₁ X G₂ s₂)
          (composeStart X s₁ hX) hs)).SkeletonIso (composeGraph G₁ X G₂ s₂)
        (Sum.inl ((composeGraph G₁ X G₂ s₂).restrictStart (composeStart X s₁ hX) hs))
        (composeStart X s₁ hX),
      ∀ x (p : (reinstate ((composeGraph G₁ X G₂ s₂).restrictToProductive
          (composeStart X s₁ hX) hs) (restrictionRecord (composeGraph G₁ X G₂ s₂)
            (composeStart X s₁ hX) hs)).Production x),
        (⟨e₁.ruleEquiv x, e₁.productionEquiv x p⟩ : Σ y, (composeGraph G₁ X G₂ s₂).Production y) =
          ⟨restoredRule (composeGraph G₁ X G₂ s₂) (composeStart X s₁ hX) hs x,
            reinstateRestrictionEquiv (composeGraph G₁ X G₂ s₂) (composeStart X s₁ hX) hs x p⟩) ∧
    ∃ e : (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).SkeletonIso G₁
        (Sum.inl ⟨s₁, hX⟩) s₁,
      (∀ x (p : (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).Production x),
        (⟨e.ruleEquiv x, e.productionEquiv x p⟩ : Σ R, G₁.Production R) =
          ⟨restoredComposeRule X x, cutAtComposeEquiv G₁ X G₂ s₂ x p⟩) ∧
      (∀ x (p : (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).Production x),
        (𝓕.family _).charge (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂))
            x p =
          (𝓕.family V₁).charge G₁ (e.ruleEquiv x) (e.productionEquiv x p) ∧
        (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).chart
            ((𝓕.family _).charge
              (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)))
            (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).equalShares x p =
          G₁.chart ((𝓕.family V₁).charge G₁) G₁.equalShares (e.ruleEquiv x) (e.productionEquiv x p))
              ∧
      (∀ x,
        (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).chargedLfp
            ((𝓕.family _).charge
              (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)))
            (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).equalShares x =
          G₁.chargedLfp ((𝓕.family V₁).charge G₁) G₁.equalShares (e.ruleEquiv x)) ∧
      ((∀ x,
          (PricingReadout.familyReadout (𝓕.family _)
              (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂))).solvedCharge x =
            (PricingReadout.familyReadout (𝓕.family V₁) G₁).solvedCharge (e.ruleEquiv x)) ∧
        ∀ x (p : (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).Production x),
          PricingReadout.familyBaseRows (𝓕.family _)
              (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)) x p =
            PricingReadout.familyBaseRows (𝓕.family V₁) G₁ (e.ruleEquiv x) (e.productionEquiv x p))
                :=
  ⟨⟨reinstateRestrictionSkeletonIso _ _ hs, fun _ _ => rfl⟩,
    cutAtComposeSkeletonIso G₁ X G₂ s₂ s₁ hX, fun _ _ => rfl,
    (cutAtComposeSkeletonIso G₁ X G₂ s₂ s₁ hX).familyPricing_of_target 𝓕 h𝓕
      hadm₁.productive⟩

end Compose

end ChangeRecord

namespace Skeleton

namespace Synchronization

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  {G₁ : Skeleton V₁} {G₂ : Skeleton V₂} (sy : Synchronization G₁ G₂) (s₁ : V₁)
  (s₂ : V₂) (hr : ¬ sy.IsProductRefused s₁ s₂)

/-- **The rules of the re-rooted reinstated first factor, read as the rules of `G₁`**: the
reinstated rule `Sum.inr R` is `R` (a rule of the product is never reached; it is sent to `s₁`).
Here the product is not refused. -/
def factorRule : {x // x ∈ (ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
    (sy.factorRecord s₁ s₂ hr)).reachSet (Sum.inr s₁)} → V₁
  | ⟨Sum.inl _, _⟩ => s₁
  | ⟨Sum.inr R, _⟩ => R

/-- **The re-rooted reinstated first factor has the rules of `G₁`** when `s₁` reaches every rule of
`G₁`: `Sum.inr R` is `R`. Here the product is not refused. -/
noncomputable def factorRuleEquiv (hpre : G₁.IsPreconditioned s₁) :
    {x // x ∈ (ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
      (sy.factorRecord s₁ s₂ hr)).reachSet (Sum.inr s₁)} ≃ V₁ where
  toFun := sy.factorRule s₁ s₂ hr
  invFun R := ⟨Sum.inr R, (mem_reachSet _).2 (sy.reach_reinstate_inr s₁ s₂ hr (hpre R))⟩
  left_inv := by
    rintro ⟨T | R, h⟩
    · exact absurd h (sy.inl_not_mem_reachSet_reinstate s₁ s₂ hr T)
    · rfl
  right_inv _ := rfl

/-- **The productions of the re-rooted reinstated first factor are those of `G₁`**: at the
reinstated rule `Sum.inr R` they are the recorded productions of `R`, matched by the identity. Here
`s₁` reaches every rule of `G₁` and the product is not refused. -/
def factorProductionEquiv (hpre : G₁.IsPreconditioned s₁) :
    ∀ x, ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂
        hr)).precondition
      (Sum.inr s₁)).Production x ≃ G₁.Production (sy.factorRuleEquiv s₁ s₂ hr hpre x)
  | ⟨Sum.inl T, h⟩ => absurd h (sy.inl_not_mem_reachSet_reinstate s₁ s₂ hr T)
  | ⟨Sum.inr _, _⟩ => Equiv.refl _

/-- **Reinstating the first factor and re-rooting at its start returns `G₁` with its start**, when
`s₁` reaches every rule of `G₁`: an isomorphism of skeletons with starts sending the reinstated rule
`Sum.inr R` to `R` and each recorded production to itself. Here the product is not refused. -/
noncomputable def factorSkeletonIso (hpre : G₁.IsPreconditioned s₁) :
    ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).precondition
      (Sum.inr s₁)).SkeletonIso G₁
      ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).reachStart
        (Sum.inr s₁)) s₁ where
  ruleEquiv := sy.factorRuleEquiv s₁ s₂ hr hpre
  ruleEquiv_start := rfl
  productionEquiv := sy.factorProductionEquiv s₁ s₂ hr hpre
  mult_eq := by
    rintro ⟨T | R, h⟩ p ⟨T' | S, h'⟩
    · exact absurd h (sy.inl_not_mem_reachSet_reinstate s₁ s₂ hr T)
    · exact absurd h (sy.inl_not_mem_reachSet_reinstate s₁ s₂ hr T)
    · exact absurd h' (sy.inl_not_mem_reachSet_reinstate s₁ s₂ hr T')
    · rfl
  cost_eq := by
    rintro ⟨T | R, h⟩ p
    · exact absurd h (sy.inl_not_mem_reachSet_reinstate s₁ s₂ hr T)
    · rfl

/-- **A product undone by re-rooting the reinstated first factor returns `G₁` with its pricing**:
for `G₁` admissible under a naming-invariant family and a product that is not refused, an
isomorphism of skeletons with starts sending `Sum.inr R` to `R` and each recorded production to
itself, along which the family's charge, the solved charges and chart at equal shares and the base
readout of `G₁` return. -/
theorem factor_undo_pricing (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁)) :
    ∃ e : ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂
        hr)).precondition
        (Sum.inr s₁)).SkeletonIso G₁
        ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).reachStart
          (Sum.inr s₁)) s₁,
      (∀ (R : V₁) (hx : Sum.inr R ∈ (ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
          (sy.factorRecord s₁ s₂ hr)).reachSet (Sum.inr s₁)) (p : G₁.Production R),
        (⟨e.ruleEquiv ⟨Sum.inr R, hx⟩, e.productionEquiv ⟨Sum.inr R, hx⟩ p⟩ : Σ R', G₁.Production
            R') =
          ⟨R, p⟩) ∧
      (∀ x (p : ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
          (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).Production x),
        (𝓕.family _).charge ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
            (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)) x p =
          (𝓕.family V₁).charge G₁ (e.ruleEquiv x) (e.productionEquiv x p) ∧
        ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).precondition
            (Sum.inr s₁)).chart
            ((𝓕.family _).charge ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
              (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)))
            ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
              (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).equalShares x p =
          G₁.chart ((𝓕.family V₁).charge G₁) G₁.equalShares (e.ruleEquiv x) (e.productionEquiv x p))
              ∧
      (∀ x,
        ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).precondition
            (Sum.inr s₁)).chargedLfp
            ((𝓕.family _).charge ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
              (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)))
            ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
              (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).equalShares x =
          G₁.chargedLfp ((𝓕.family V₁).charge G₁) G₁.equalShares (e.ruleEquiv x)) ∧
      ((∀ x,
          (PricingReadout.familyReadout (𝓕.family _) ((ChangeRecord.reinstateRules
              (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr
                  s₁))).solvedCharge x =
            (PricingReadout.familyReadout (𝓕.family V₁) G₁).solvedCharge (e.ruleEquiv x)) ∧
        ∀ x (p : ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
            (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).Production x),
          PricingReadout.familyBaseRows (𝓕.family _) ((ChangeRecord.reinstateRules
              (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)) x p =
            PricingReadout.familyBaseRows (𝓕.family V₁) G₁ (e.ruleEquiv x) (e.productionEquiv x p))
                :=
  ⟨sy.factorSkeletonIso s₁ s₂ hr hadm₁.preconditioned, fun _ _ _ => rfl,
    (sy.factorSkeletonIso s₁ s₂ hr hadm₁.preconditioned).familyPricing_of_target 𝓕 h𝓕
      hadm₁.productive⟩

end Synchronization

namespace InlineSite

open _root_.PricedGrammars.BlockLift

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The inline's output, the mask as one step**: the lift of the site's blocks restricted along
the inline's kept set at `s` (`Skeleton.maskStep`), formed when that mask is not refused. -/
noncomputable abbrev stepA {G : Skeleton V} (ι : G.InlineSite) (s : V)
    (h : ¬ (liftGraph G ι.blocks).IsMaskRefused ι.keptSet s) :=
  (liftGraph G ι.blocks).maskStep ι.keptSet s h

/-- **The mask step is the inlined skeleton preconditioned at `s`**, start to start
(`Skeleton.maskStepIso`). Here the inline's mask on the lift is not refused. -/
noncomputable def stepAIso {G : Skeleton V} (ι : G.InlineSite) (s : V)
    (h : ¬ (liftGraph G ι.blocks).IsMaskRefused ι.keptSet s) :
    (ι.stepA s h).SkeletonIso (ι.graph.precondition s)
      ((liftGraph G ι.blocks).keptStart ι.keptSet s
        ((liftGraph G ι.blocks).isMaskProductive_of_not_isMaskRefused ι.keptSet h))
      (ι.graph.reachStart s) :=
  (liftGraph G ι.blocks).maskStepIso ι.keptSet s h

/-- Where the inline's mask is not refused, the start derives within the inline's kept set on the
lift. -/
theorem keptGenA {G : Skeleton V} (ι : G.InlineSite) {s : V}
    (h : ¬ (liftGraph G ι.blocks).IsMaskRefused ι.keptSet s) :
    (liftGraph G ι.blocks).IsMaskProductive ι.keptSet s :=
  (liftGraph G ι.blocks).isMaskProductive_of_not_isMaskRefused ι.keptSet h

/-- **The inlining undone**: at a start that derives within the inline's kept set on the lift,
the restriction along the kept set reinstated by its own record
(`ChangeRecord.keptRestrictionRecord`: the deleted rules and productions, the inlined production
among them), then masked to the productions whose match on the lift is inherited
(`InlineSite.undoFamilyA`), which are a kept set (`isKeptSet_undoMask`). -/
noncomputable abbrev undoGraph (G : Skeleton V) (s : V) (ι : G.InlineSite)
    (hs : (liftGraph G ι.blocks).IsMaskProductive ι.keptSet s) :=
  (ChangeRecord.reinstate ((liftGraph G ι.blocks).restrictToKept ι.keptSet s hs)
    (ChangeRecord.keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s hs)).maskSub
      ⟨ι.undoFamilyA s hs, isKeptSet_undoMask G s ι hs⟩

open scoped Classical in
/-- **The inlining undone returns `G` with its start**: the reinstatement isomorphism of the
restriction along the kept set (`ChangeRecord.reinstateKeptRestrictionSkeletonIso`, a returned rule
going to `ChangeRecord.keptRestoredRule`) restricted to the inherited productions, then the lift
masked to its inherited productions read back as `G` (`BlockLift.liftMaskSkeletonIso`); the kept
start goes to `s`. Here the start `s` derives within the inline's kept set on the lift. -/
noncomputable def undoSkeletonIso (G : Skeleton V) (s : V) (ι : G.InlineSite)
    (hs : (liftGraph G ι.blocks).IsMaskProductive ι.keptSet s) :
    (undoGraph G s ι hs).SkeletonIso G
      (Sum.inl ((liftGraph G ι.blocks).keptStart ι.keptSet s hs)) s :=
  ((ChangeRecord.reinstateKeptRestrictionSkeletonIso (liftGraph G ι.blocks) ι.keptSet s
      hs).maskSub _ _ fun x e => by
        simp only [undoFamilyA, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl).trans
    (liftMaskSkeletonIso G ι.blocks s).symm

/-- **An inlining undone returns `G` with its pricing**: for `G` admissible under a naming-invariant
family (where the inline's mask is not refused, `not_isMaskRefused_lift_of_isAdmissibleGrammar`), an
isomorphism of skeletons with starts whose rule map is `ChangeRecord.keptRestoredRule` and whose
production map reads a returned production's match in the lifted skeleton
(`ChangeRecord.reinstateKeptRestrictionEquiv`) as the inherited copy of its image; along it the
family's charge, the solved charges and chart at equal shares and the base readout return. -/
theorem inline_undo_pricing (G : Skeleton V) (s : V) (ι : G.InlineSite)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    ∃ e : (undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar
          hadm))).SkeletonIso G
        (Sum.inl ((liftGraph G ι.blocks).keptStart ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))) s,
      (∀ x (p : (undoGraph G s ι
          (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))).Production x),
        (⟨ChangeRecord.keptRestoredRule (liftGraph G ι.blocks) ι.keptSet s
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)) x,
            ChangeRecord.reinstateKeptRestrictionEquiv (liftGraph G ι.blocks) ι.keptSet s
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)) x p.1⟩ :
            Σ R, (liftGraph G ι.blocks).Production R) =
          ⟨e.ruleEquiv x,
            (Sum.inl (e.productionEquiv x p) : (liftGraph G ι.blocks).Production (e.ruleEquiv x))⟩)
                ∧
      (∀ x (p : (undoGraph G s ι
          (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))).Production x),
        (𝓕.family _).charge (undoGraph G s ι
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))) x p =
          (𝓕.family V).charge G (e.ruleEquiv x) (e.productionEquiv x p) ∧
        (undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar
            hadm))).chart ((𝓕.family _).charge (undoGraph G s ι
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))))
            (undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar
              hadm))).equalShares x p =
          G.chart ((𝓕.family V).charge G) G.equalShares (e.ruleEquiv x) (e.productionEquiv x p)) ∧
      (∀ x,
        (undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar
            hadm))).chargedLfp ((𝓕.family _).charge (undoGraph G s ι
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))))
            (undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar
              hadm))).equalShares x =
          G.chargedLfp ((𝓕.family V).charge G) G.equalShares (e.ruleEquiv x)) ∧
      ((∀ x,
          (PricingReadout.familyReadout (𝓕.family _) (undoGraph G s ι
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))).solvedCharge
              x =
            (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge (e.ruleEquiv x)) ∧
        ∀ x (p : (undoGraph G s ι
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))).Production x),
          PricingReadout.familyBaseRows (𝓕.family _) (undoGraph G s ι
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))) x p =
            PricingReadout.familyBaseRows (𝓕.family V) G (e.ruleEquiv x) (e.productionEquiv x p)) :=
  ⟨undoSkeletonIso G s ι _, fun _ _ => Sigma.ext rfl (heq_of_eq (Sum.inl_getLeft _ _).symm),
    (undoSkeletonIso G s ι _).familyPricing_of_target 𝓕 h𝓕 hadm.productive⟩

end InlineSite

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A constraint undone step by step returns `G` with its data**: the constraint's restriction
along the transitions, reinstated by its record (`ChangeRecord.keptRestrictionRecord`), returns the
product skeleton with a fresh start, start to start; deleting the fresh start returns the
replication of `G` by the states on the nose; and forgetting the states keeps every replica's
surcharge and sends every copy of the start to `s`. The constraint is not refused, so that the
restriction is formed. -/
theorem constrain_undo_data (G : Skeleton V) (s : V) {Q : Type} [Fintype Q]
    [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q) (hs : ¬ 𝒜.IsConstrainRefused s) :
    (∃ e : (ChangeRecord.reinstate (𝒜.constrainedGrammar s hs)
        (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
          (𝒜.isMaskProductive_of_not_isConstrainRefused hs))).SkeletonIso
        (productStart G Q s) (Sum.inl (𝒜.constrainedStart s hs)) none,
      ∀ x (p : (ChangeRecord.reinstate (𝒜.constrainedGrammar s hs)
          (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
            (𝒜.isMaskProductive_of_not_isConstrainRefused hs))).Production x),
        (⟨e.ruleEquiv x, e.productionEquiv x p⟩ : Σ y, (productStart G Q s).Production y) =
          ⟨ChangeRecord.keptRestoredRule (productStart G Q s) (𝒜.constraintKept s) none
              (𝒜.isMaskProductive_of_not_isConstrainRefused hs) x,
            ChangeRecord.reinstateKeptRestrictionEquiv (productStart G Q s) (𝒜.constraintKept s)
              none (𝒜.isMaskProductive_of_not_isConstrainRefused hs) x p⟩) ∧
    ChangeRecord.deleteStart (productStart G Q s) =
      ReplicatingDuplication.replicateGraph G (fun _ => Q) ∧
    (∀ x (p : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x),
      (ReplicatingDuplication.replicateGraph G fun _ => Q).cost x p =
        G.cost ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).vmap x)
          ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).emap x p)) ∧
    ∀ q : Q, (ReplicatingAnnotation.eraseCoarsening G fun _ => Q).vmap ⟨s, q⟩ = s :=
  ⟨⟨ChangeRecord.reinstateKeptRestrictionSkeletonIso _ _ none _, fun _ _ => rfl⟩,
    ChangeRecord.deleteStart_addStart _ _, fun _ _ => rfl, fun _ => rfl⟩

end TreeAutomaton

section Depth

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A depth limit undone step by step returns `G` with its data**: the grow skeleton, reinstated
by its record (`ChangeRecord.keptRestrictionRecord` of the depth replication along the depth kept
set), returns the depth replication start to start; and forgetting the depths keeps every copy's
surcharge and sends the start at depth `0` to `s`. The bound `K ≠ 0` is asked not to be refused, so
that the grow skeleton is formed. -/
theorem depth_undo_data (G : Skeleton V) (s : V) (K : ℕ) [NeZero K]
    (hr : ¬ G.IsGrowRefused s K) :
    (∃ e : (ChangeRecord.reinstate (G.growGrammar s K hr)
        (ChangeRecord.keptRestrictionRecord (G.depthReplicate K) (G.depthMask K) (depthStart s K)
          (isMaskProductive_of_not_isGrowRefused hr))).SkeletonIso
        (G.depthReplicate K) (Sum.inl (G.growStart s K hr)) (depthStart s K),
      ∀ x (p : (ChangeRecord.reinstate (G.growGrammar s K hr)
          (ChangeRecord.keptRestrictionRecord (G.depthReplicate K) (G.depthMask K) (depthStart s K)
          (isMaskProductive_of_not_isGrowRefused hr))).Production x),
        (⟨e.ruleEquiv x, e.productionEquiv x p⟩ : Σ y, (G.depthReplicate K).Production y) =
          ⟨ChangeRecord.keptRestoredRule (G.depthReplicate K) (G.depthMask K) (depthStart s K)
              (isMaskProductive_of_not_isGrowRefused hr) x,
            ChangeRecord.reinstateKeptRestrictionEquiv (G.depthReplicate K) (G.depthMask K)
              (depthStart s K) (isMaskProductive_of_not_isGrowRefused hr) x p⟩) ∧
    (∀ x (p : (G.depthReplicate K).Production x),
      (G.depthReplicate K).cost x p =
        G.cost ((ReplicatingAnnotation.eraseCoarsening G fun _ => Fin K).vmap x)
          ((ReplicatingAnnotation.eraseCoarsening G fun _ => Fin K).emap x p)) ∧
    (ReplicatingAnnotation.eraseCoarsening G fun _ => Fin K).vmap (depthStart s K) = s :=
  ⟨⟨ChangeRecord.reinstateKeptRestrictionSkeletonIso _ _ _ _, fun _ _ => rfl⟩,
    fun _ _ => rfl, rfl⟩

/-- **A full depth limit undone step by step returns `G` with its data**, as `depth_undo_data` with
the full kept set in place of the depth kept set, at a bound `K ≠ 0` that is not refused. -/
theorem depth_full_undo_data (G : Skeleton V) (s : V) (K : ℕ) [NeZero K]
    (hr : ¬ G.IsFullRefused s K) :
    (∃ e : (ChangeRecord.reinstate (G.fullGrammar s K hr)
        (ChangeRecord.keptRestrictionRecord (G.depthReplicate K) (G.fullMask K) (depthStart s K)
          (isMaskProductive_of_not_isFullRefused hr))).SkeletonIso
        (G.depthReplicate K) (Sum.inl (G.fullStart s K hr)) (depthStart s K),
      ∀ x (p : (ChangeRecord.reinstate (G.fullGrammar s K hr)
          (ChangeRecord.keptRestrictionRecord (G.depthReplicate K) (G.fullMask K) (depthStart s K)
          (isMaskProductive_of_not_isFullRefused hr))).Production x),
        (⟨e.ruleEquiv x, e.productionEquiv x p⟩ : Σ y, (G.depthReplicate K).Production y) =
          ⟨ChangeRecord.keptRestoredRule (G.depthReplicate K) (G.fullMask K) (depthStart s K)
              (isMaskProductive_of_not_isFullRefused hr) x,
            ChangeRecord.reinstateKeptRestrictionEquiv (G.depthReplicate K) (G.fullMask K)
              (depthStart s K) (isMaskProductive_of_not_isFullRefused hr) x p⟩) ∧
    (∀ x (p : (G.depthReplicate K).Production x),
      (G.depthReplicate K).cost x p =
        G.cost ((ReplicatingAnnotation.eraseCoarsening G fun _ => Fin K).vmap x)
          ((ReplicatingAnnotation.eraseCoarsening G fun _ => Fin K).emap x p)) ∧
    (ReplicatingAnnotation.eraseCoarsening G fun _ => Fin K).vmap (depthStart s K) = s :=
  ⟨⟨ChangeRecord.reinstateKeptRestrictionSkeletonIso _ _ _ _, fun _ _ => rfl⟩,
    fun _ _ => rfl, rfl⟩

end Depth

end Skeleton

section

open PricedGrammars.ChangeRecord PricedGrammars.Skeleton

/-- **The restriction undone returns the pricing at every share vector**: for a
productive `G`, along the isomorphism of `reinstate_restriction_pricing`, at shares `m'` of the
returned skeleton read across it from shares `m` of `G`, a naming-invariant family's from-zero
solves and chart return. -/
theorem ChangeRecord.reinstate_restriction_pricing_shares {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (hp : G.Productive)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant) :
    ∃ e : (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G s
        (hp s))).SkeletonIso G
        (Sum.inl (G.restrictStart s (hp s))) s,
      (∀ x (p : (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G
          s (hp s))).Production x),
        (⟨e.ruleEquiv x, e.productionEquiv x p⟩ : Σ R, G.Production R) =
          ⟨restoredRule G s (hp s) x, reinstateRestrictionEquiv G s
              (hp s) x p⟩) ∧
      ∀ (m : G.ProdFun)
        (m' : (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G s
            (hp s))).ProdFun),
        (∀ x (p : (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord
            G s (hp s))).Production x),
          m' x p = m (e.ruleEquiv x) (e.productionEquiv x p)) →
        (∀ x, (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G s
            (hp s))).chargedLfp
            ((𝓕.family _).charge (reinstate (G.restrictToProductive s (hp s))
                (restrictionRecord G s (hp s))))
            m' x =
          G.chargedLfp ((𝓕.family V).charge G) m (e.ruleEquiv x)) ∧
        ∀ x (p : (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G
            s (hp s))).Production x),
          (reinstate (G.restrictToProductive s (hp s)) (restrictionRecord G s
              (hp s))).chart
              ((𝓕.family _).charge (reinstate (G.restrictToProductive s (hp s))
                  (restrictionRecord G s (hp s))))
              m' x p =
            G.chart ((𝓕.family V).charge G) m (e.ruleEquiv x) (e.productionEquiv x p) := by
  obtain ⟨e, htie, hch, -⟩ := reinstate_restriction_pricing G s hp 𝓕 h𝓕
  refine ⟨e, htie, fun m m' hm => ?_⟩
  obtain ⟨h₁, h₂⟩ := e.chargedLfp_chart_eq (fun x p => (hch x p).1.symm)
    (fun x p => (hm x p).symm)
  exact ⟨fun x => (h₁ x).symm, fun x p => (h₂ x p).symm⟩

/-- **A composition cut back returns the pricing of `G₁` at every share vector**: for `G₁`
admissible under a naming-invariant family, along the isomorphism of the cut at the substituted rule
`X`, which is not the start `s₁`, onto `G₁` (the second leg of `compose_undo_pricing`), at shares
`m'` read across it from shares `m` of `G₁`, the family's solved charges and chart return. -/
theorem ChangeRecord.compose_undo_pricing_shares {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂]
    [DecidableEq V₂] (G₁ : Skeleton V₁) (s₁ X : V₁) (hX : s₁ ≠ X) (G₂ : Skeleton V₂)
    (s₂ : V₂) (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁)) :
    ∃ e : (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).SkeletonIso G₁
        (Sum.inl ⟨s₁, hX⟩) s₁,
      (∀ x (p : (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).Production x),
        (⟨e.ruleEquiv x, e.productionEquiv x p⟩ : Σ R, G₁.Production R) =
          ⟨restoredComposeRule X x, cutAtComposeEquiv G₁ X G₂ s₂ x p⟩) ∧
      ∀ (m : G₁.ProdFun)
        (m' : (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).ProdFun),
        (∀ x (p : (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).Production x),
          m' x p = m (e.ruleEquiv x) (e.productionEquiv x p)) →
        (∀ x, (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).chargedLfp
            ((𝓕.family _).charge
              (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂))) m' x =
          G₁.chargedLfp ((𝓕.family V₁).charge G₁) m (e.ruleEquiv x)) ∧
        ∀ x (p : (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).Production x),
          (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).chart
              ((𝓕.family _).charge
                (cutAt (composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂))) m' x p =
            G₁.chart ((𝓕.family V₁).charge G₁) m (e.ruleEquiv x) (e.productionEquiv x p) := by
  obtain ⟨hch, -⟩ := (cutAtComposeSkeletonIso G₁ X G₂ s₂ s₁ hX).familyPricing_of_target 𝓕 h𝓕
    hadm₁.productive
  refine ⟨cutAtComposeSkeletonIso G₁ X G₂ s₂ s₁ hX, fun _ _ => rfl, fun m m' hm => ?_⟩
  set e := cutAtComposeSkeletonIso G₁ X G₂ s₂ s₁ hX
  obtain ⟨h₁, h₂⟩ := e.chargedLfp_chart_eq (fun x p => (hch x p).1.symm)
    (fun x p => (hm x p).symm)
  exact ⟨fun x => (h₁ x).symm, fun x p => (h₂ x p).symm⟩

section

open PricedGrammars.Skeleton.Synchronization

/-- **A product undone returns the pricing of `G₁` at every share vector**: for `G₁` admissible
under a naming-invariant family, along the isomorphism of `factor_undo_pricing` (the reinstated rule
`Sum.inr R` going to `R`, each recorded production to itself), at shares `m'` read across it from
shares `m` of `G₁`, the family's solved charges and chart return. Here the product is not refused.
-/
theorem Skeleton.Synchronization.factor_undo_pricing_shares {V₁ V₂ : Type} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] (G₁ : Skeleton V₁) (G₂ : Skeleton V₂) (s₁ : V₁) (s₂ : V₂)
    (sy : Synchronization G₁ G₂) (hr : ¬ sy.IsProductRefused s₁ s₂)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁)) :
    ∃ e : ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂
        hr)).precondition
        (Sum.inr s₁)).SkeletonIso G₁
        ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).reachStart
          (Sum.inr s₁)) s₁,
      (∀ (R : V₁) (hx : Sum.inr R ∈ (ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
          (sy.factorRecord s₁ s₂ hr)).reachSet (Sum.inr s₁)) (p : G₁.Production R),
        (⟨e.ruleEquiv ⟨Sum.inr R, hx⟩, e.productionEquiv ⟨Sum.inr R, hx⟩ p⟩ : Σ R', G₁.Production
            R') =
          ⟨R, p⟩) ∧
      ∀ (m : G₁.ProdFun) (m' : ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
          (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).ProdFun),
        (∀ x (p : ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
            (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).Production x),
          m' x p = m (e.ruleEquiv x) (e.productionEquiv x p)) →
        (∀ x, ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
            (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).chargedLfp
            ((𝓕.family _).charge ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
              (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁))) m' x =
          G₁.chargedLfp ((𝓕.family V₁).charge G₁) m (e.ruleEquiv x)) ∧
        ∀ x (p : ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
            (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).Production x),
          ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂
              hr)).precondition
              (Sum.inr s₁)).chart
              ((𝓕.family _).charge ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
                (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁))) m' x p =
            G₁.chart ((𝓕.family V₁).charge G₁) m (e.ruleEquiv x) (e.productionEquiv x p) := by
  obtain ⟨e, htie, hch, -⟩ := sy.factor_undo_pricing s₁ s₂ hr 𝓕 h𝓕 hadm₁
  refine ⟨e, htie, fun m m' hm => ?_⟩
  obtain ⟨h₁, h₂⟩ := e.chargedLfp_chart_eq (fun x p => (hch x p).1.symm)
    (fun x p => (hm x p).symm)
  exact ⟨fun x => (h₁ x).symm, fun x p => (h₂ x p).symm⟩

section

open PricedGrammars.Skeleton.InlineSite PricedGrammars.BlockLift

/-- **An inlining undone returns the pricing at every share vector**: for `G` admissible under a
naming-invariant family, along the isomorphism of `inline_undo_pricing` (tied to
`ChangeRecord.keptRestoredRule` / `ChangeRecord.reinstateKeptRestrictionEquiv` with the inherited
copy), at shares `m'` read across it from shares `m` of `G`, the family's solved charges and chart
return. -/
theorem Skeleton.InlineSite.inline_undo_pricing_shares {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V)
    (s : V) (ι : G.InlineSite) (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    ∃ e : (undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar
          hadm))).SkeletonIso G
        (Sum.inl ((liftGraph G ι.blocks).keptStart ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))) s,
      (∀ x (p : (undoGraph G s ι
          (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))).Production x),
        (⟨ChangeRecord.keptRestoredRule (liftGraph G ι.blocks) ι.keptSet s
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)) x,
            ChangeRecord.reinstateKeptRestrictionEquiv (liftGraph G ι.blocks) ι.keptSet s
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)) x p.1⟩ :
            Σ R, (liftGraph G ι.blocks).Production R) =
          ⟨e.ruleEquiv x,
            (Sum.inl (e.productionEquiv x p) : (liftGraph G ι.blocks).Production (e.ruleEquiv x))⟩)
                ∧
      ∀ (m : G.ProdFun) (m' : (undoGraph G s ι
          (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))).ProdFun),
        (∀ x (p : (undoGraph G s ι
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))).Production x),
          m' x p = m (e.ruleEquiv x) (e.productionEquiv x p)) →
        (∀ x, (undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar
            hadm))).chargedLfp ((𝓕.family _).charge (undoGraph G s ι
              (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))) m'
            x = G.chargedLfp ((𝓕.family V).charge G) m (e.ruleEquiv x)) ∧
        ∀ x (p : (undoGraph G s ι
            (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm))).Production x),
          (undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar
              hadm))).chart ((𝓕.family _).charge (undoGraph G s ι
                (ι.keptGenA (ι.not_isMaskRefused_lift_of_isAdmissibleGrammar hadm)))) m' x p =
            G.chart ((𝓕.family V).charge G) m (e.ruleEquiv x) (e.productionEquiv x p) := by
  obtain ⟨e, htie, hch, -⟩ := inline_undo_pricing G s ι 𝓕 h𝓕 hadm
  refine ⟨e, htie, fun m m' hm => ?_⟩
  obtain ⟨h₁, h₂⟩ := e.chargedLfp_chart_eq (fun x p => (hch x p).1.symm)
    (fun x p => (hm x p).symm)
  exact ⟨fun x => (h₁ x).symm, fun x p => (h₂ x p).symm⟩

end

end

end

end PricedGrammars
