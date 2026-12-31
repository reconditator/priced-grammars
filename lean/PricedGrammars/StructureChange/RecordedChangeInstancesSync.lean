/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible -- shake: keep (name)
public import PricedGrammars.StructureChange.FullDepthLimitLaw
public import PricedGrammars.StructureChange.GrammarProductDerivations -- shake: keep (name)
public import PricedGrammars.StructureChange.RecordedChange
public import PricedGrammars.StructureChange.RecordedChangeInstances
public import PricedGrammars.StructureChange.RecordedInverseData
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.RecordedKeepUndo

/-!
# Products, constraints and depth limits as recorded changes

A recorded change (`Skeleton.RecordedChange`) presents a structure change `G ⇝ G'` with its rule
map, its record and the inverse reading it, an isomorphism of `G` with what the inverse returns, its
offer of a keep and a law vector with the standing hypotheses under which they are share vectors,
the inverse's offer reading a share record, its gate (the change of a preconditioned,
productive skeleton is productive), and its altered rules. This module presents the
synchronising changes in that form, each built from the objects of the change: a product along a
synchronisation (from the first factor), the constraint by a tree automaton (preconditioned), and
the grow and full depth limits. For each it proves that a recorded change exists whose fields are
those objects; for the constraint and the two depth limits, which return `G` itself, it adds the
data of the inverse's steps and the round trip at KEEP.

## Main definitions

* `Skeleton.productRecorded` — a product along a synchronisation, from the first factor.
* `Skeleton.TreeAutomaton.constrainRecorded` — the constraint, preconditioned.
* `Skeleton.depthRecorded`, `Skeleton.fullRecorded` — the grow and full depth limits.

## Main results

* `Skeleton.productRecorded_reading` — for `G₁` preconditioned at `s₁`, `G₂` admissible
  at a share vector and a product that is not refused: a recorded change from `G₁`, altering
  every rule, with offer `Synchronization.shareRules`,
  return `Synchronization.factorSkeletonIso` reversed and inverse's offer
  `Synchronization.reRootShareRules`.
* `Skeleton.TreeAutomaton.constrainRecorded_reading`, `Skeleton.depthRecorded_reading`,
  `Skeleton.fullRecorded_reading` — for every `G`, start and nonempty state set (every depth
  `K ≠ 0`) at which the change is not refused: one recorded change onto the preconditioned
  constrained grammar (the grow, the full depth limit), altering every rule, returning `G` with
  every rule and production matched to itself. The constraint offers its keep vector
  `TreeAutomaton.keepShares` and the chart's read-off of the conditional rows
  `TreeAutomaton.conditionalRows` on the constrained grammar, and its inverse's KEEP vector is the
  chain of the steps' keep vectors; the depth limits offer `Skeleton.depthShareRules` (of
  `ChangeShares`) and `Skeleton.fullShareRules` (of `FullDepthLimitLaw`), record the rows of `G`
  themselves and hand them back at KEEP.
* `Skeleton.TreeAutomaton.constrainRecorded_synchronized`,
  `Skeleton.depthRecorded_synchronized`, `Skeleton.fullRecorded_synchronized` — the
  data of the inverse's steps, and one recorded change as above whose KEEP, KEEP round trip returns
  every share vector `m` at all charges.
* `Skeleton.TreeAutomaton.constrainRecorded_roundTrip_keep` — the constraint's KEEP round
  trip, for every share vector `m` and all charges.

## Modeling decisions

* **Formed only when not refused.** The product, the constraint and the two depth limits restrict
  to the productive part, which is formed only once the start derives; so each change here takes
  the proof that it is not refused (`Synchronization.IsProductRefused`,
  `TreeAutomaton.IsConstrainRefused`, `Skeleton.IsGrowRefused`, `Skeleton.IsFullRefused`, each
  beside its operation), and its gate reads that proof.
* **The fields are the objects of each change.** Offers, share records, inverses' offers and
  returns are the declarations named above; nothing in this module
  installs a law: every offered vector is a keep vector or the chart's read-off of rows, and is a
  share vector under the standing hypotheses.
* **Standing hypotheses.** The keep vectors of the constraint and the grow depth limit are share
  vectors at every share vector `m`, and their standing hypothesis is `True`. The others are the
  admissibility of the input at the old charge and positivity of the new charge on `G'`, as the
  safety lemmas read them; that the change is not refused is the change's own binder, not a
  standing hypothesis.
* **The second factor** of a product enters as a parameter with its charge, its shares and its
  admissibility; the product's return needs `G₁` preconditioned at its start.
* **The inverse is given at the change's own record.** For the product the type of the returned
  rules depends on the record, and for the constraint and the depth limits the inverse is a chain of
  steps defined only at the change's own output; so `inverse` is the constant at what the change's
  own record yields, and the steps of the chain with their data are stated in the `_synchronized`
  theorems.
* **Identity returns.** The constraint and the depth limits return `G` itself; their `undo` is the
  identity isomorphism `Skeleton.SkeletonIso.refl`.
* **The constraint's inverse offer** has as keep vector the chain of the reinstatement of the
  restriction along the transitions of the product skeleton with the fresh start and the
  forgetting of the states, each at KEEP, carried along the isomorphism between the steps; the
  forgetting step is read at the charge on the replication pulled back from the charge on `G`,
  which KEEP does not read. The depth limits' inverse offer hands back the recorded rows at KEEP.

## Scope

* No change here supplies a derivation map (`derivMap` is `none`), and every new rule starts the
  re-solve at `0`; nothing is claimed about the derivations of these changes.
* The `inverse` field is a constant: it says what the inverse computes at the change's own record
  only, not at other records.
* The inverse's offer has no law vector for the constraint and the two depth limits.
* No locality data (`RecordedChange.Locality`) is given, so no KEEP = LAW statement off the altered
  rules is made here.
* Round trips are proved for the constraint and the two depth limits, at KEEP, KEEP only; the
  product reading claims no round trip.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

section Product

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]

/-- **A product along a synchronisation, read from the first factor, as a recorded change**, at a
synchronisation whose product is not refused. Here the first factor `G₁` is preconditioned at `s₁`,
the second factor `G₂` is admissible from `s₂` at the charge `γ₂`, and `m₂` is a share vector of
`G₂`. -/
noncomputable def productRecorded (G₁ : Skeleton V₁) (G₂ : Skeleton V₂) (s₁ : V₁)
    (s₂ : V₂) (hpre : G₁.IsPreconditioned s₁) (sy : Synchronization G₁ G₂)
    (hr : ¬ sy.IsProductRefused s₁ s₂) (γ₂ m₂ : G₂.ProdFun)
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂) (hm₂ : G₂.IsShareVector m₂) :
    RecordedChange G₁ s₁ (sy.product s₁ s₂ hr) (sy.productStart s₁ s₂ hr)
      ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).precondition
        (Sum.inr s₁))
      ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).reachStart
        (Sum.inr s₁))
      (ChangeRecord.RuleRecord (sy.product s₁ s₂ hr) V₁)
      ((R : V₁) → (sy.factorRecord s₁ s₂ hr).Production R → ℝ) where
  toGrammarChange := sy.productChange s₁ s₂ hr
  newRuleStart := 0
  derivMap := none
  record := sy.factorRecord s₁ s₂ hr
  inverse := fun _ =>
    ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).precondition
      (Sum.inr s₁),
    (ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).reachStart
      (Sum.inr s₁))
  inverse_spec := rfl
  undo := (sy.factorSkeletonIso s₁ s₂ hr hpre).symm
  shareRecord := fun _ m => sy.factorShareRecord s₁ s₂ hr m
  offer := fun γ' γ m => sy.shareRules s₁ s₂ hr γ' γ m γ₂ m₂
  undoOffer := fun sr _ _ m' => sy.reRootShareRules s₁ s₂ hr m' sr
  gate := fun _ _ => ((sy.product_admissible s₁ s₂).2 hr).1.2
  KeepStanding := fun γ _ γ' => G₁.IsAdmissibleGrammar s₁ γ ∧
    (sy.product s₁ s₂ hr).IsPositiveCharge γ'
  keep_safe := fun _ _ _ h hm =>
    (sy.shareRules_isSafe hr h.1 hadm₂ hm hm₂ h.2).1
  LawStanding := fun γ _ γ' => G₁.IsAdmissibleGrammar s₁ γ ∧
    (sy.product s₁ s₂ hr).IsPositiveCharge γ'
  law_safe := fun _ _ _ h hm =>
    (sy.shareRules_isSafe hr h.1 hadm₂ hm hm₂ h.2).2
  altered := Finset.univ

/-- **A product along a synchronisation is a recorded change from its first factor**: the rule map
is the product's, the record is the first factor's rule record, the inverse at that record is the
reinstated product preconditioned at the first factor's start, the return is
`Synchronization.factorSkeletonIso` reversed, the offer is `Synchronization.shareRules` at the
second factor's charge and shares, the share record and the inverse's offer are the factor's and the
re-rooting's; its standing hypotheses hold where `G₁` is admissible from `s₁` at the old charge and
the new charge is positive, and it alters every rule. Here `G₁` is preconditioned at `s₁`, the
product is not refused at `(s₁, s₂)`, `G₂` is admissible from `s₂` at the charge `γ₂`, and `m₂` is a
share vector. -/
theorem productRecorded_reading (G₁ : Skeleton V₁) (G₂ : Skeleton V₂) (s₁ : V₁)
    (s₂ : V₂) (hpre : G₁.IsPreconditioned s₁) (sy : Synchronization G₁ G₂)
    (hr : ¬ sy.IsProductRefused s₁ s₂) (γ₂ m₂ : G₂.ProdFun)
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂) (hm₂ : G₂.IsShareVector m₂) :
    ∃ C : RecordedChange G₁ s₁ (sy.product s₁ s₂ hr) (sy.productStart s₁ s₂ hr)
        ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).precondition
          (Sum.inr s₁))
        ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).reachStart
          (Sum.inr s₁))
        (ChangeRecord.RuleRecord (sy.product s₁ s₂ hr) V₁)
        ((R : V₁) → (sy.factorRecord s₁ s₂ hr).Production R → ℝ),
      C.origin = (sy.productChange s₁ s₂ hr).origin ∧
      C.record = sy.factorRecord s₁ s₂ hr ∧
      C.inverse C.record =
        ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).precondition
          (Sum.inr s₁),
        (ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).reachStart
          (Sum.inr s₁)) ∧
      C.undo = (sy.factorSkeletonIso s₁ s₂ hr hpre).symm ∧
      (∀ γ' γ m, C.offer γ' γ m = sy.shareRules s₁ s₂ hr γ' γ m γ₂ m₂) ∧
      (∀ γ m, C.shareRecord γ m = sy.factorShareRecord s₁ s₂ hr m) ∧
      (∀ sr γ'' γ' m', C.undoOffer sr γ'' γ' m' = sy.reRootShareRules s₁ s₂ hr m' sr) ∧
      (∀ γ m γ', G₁.IsAdmissibleGrammar s₁ γ → (sy.product s₁ s₂ hr).IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = Finset.univ :=
  ⟨productRecorded G₁ G₂ s₁ s₂ hpre sy hr γ₂ m₂ hadm₂ hm₂, rfl, rfl, rfl, rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ hadm hγ' => ⟨⟨hadm, hγ'⟩, hadm, hγ'⟩, rfl⟩

end Product

section Depth

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The grow depth limit, as one recorded change returning `G` itself**, at a bound `K ≠ 0` that
is not refused. -/
noncomputable def depthRecorded (G : Skeleton V) (s : V) (K : ℕ) [NeZero K]
    (hr : ¬ G.IsGrowRefused s K) :
    RecordedChange G s (G.growGrammar s K hr) (G.growStart s K hr) G s
      (ChangeRecord.RestrictionRecord (G.growGrammar s K hr) {R // R ∉ G.growReachSet s K hr})
      G.ProdFun where
  origin := fun x => some x.1.1
  newRuleStart := 0
  derivMap := none
  record := ChangeRecord.keptRestrictionRecord (G.depthReplicate K) (G.depthMask K) (depthStart s K)
    (isMaskProductive_of_not_isGrowRefused hr)
  inverse := fun _ => (G, s)
  inverse_spec := rfl
  undo := SkeletonIso.refl G s
  shareRecord := fun _ m => m
  offer := fun γ' γ m => G.depthShareRules s K hr γ' γ m
  undoOffer := fun sr _ _ _ => ⟨some sr, none⟩
  gate := fun _ _ =>
    (growGrammar_isAdmissibleGrammar s (G.isActiveCharge_stepCharge s) hr).productive
  KeepStanding := fun _ _ _ => True
  keep_safe := by
    rintro γ m γ' - hm k ⟨⟩
    exact isShareVector_depthKeepShares hm.1
  LawStanding := fun γ _ γ' => G.IsAdmissibleGrammar s γ ∧
    (G.growGrammar s K hr).IsPositiveCharge γ'
  law_safe := fun _ _ _ h hm => (depthShareRules_isSafe s K h.1 hm hr h.2).2
  altered := Finset.univ

/-- **The grow depth limit is one recorded change returning `G` itself**: a copy carries its rule,
the record is the one the restriction of the depth replication along the depth mask writes, the
inverse at that record yields `G` with every rule and production matched to itself, the offer is
`depthShareRules`, the share record is the rows themselves and the inverse hands them back at KEEP
with no law vector; its standing hypotheses hold where `G` is admissible at the old charge and the
new charge is positive, and it alters every rule. Here the bound `K ≠ 0` is not refused. -/
theorem depthRecorded_reading (G : Skeleton V) (s : V) (K : ℕ) [NeZero K]
    (hr : ¬ G.IsGrowRefused s K) :
    ∃ C : RecordedChange G s (G.growGrammar s K hr) (G.growStart s K hr) G s
        (ChangeRecord.RestrictionRecord (G.growGrammar s K hr) {R // R ∉ G.growReachSet s K hr})
        G.ProdFun,
      C.origin = (fun x => some x.1.1) ∧
      C.record = ChangeRecord.keptRestrictionRecord (G.depthReplicate K) (G.depthMask K)
          (depthStart s K) (isMaskProductive_of_not_isGrowRefused hr) ∧
      C.inverse C.record = (G, s) ∧
      (∀ (R : V) (p : G.Production R),
        (⟨C.undo.ruleEquiv R, C.undo.productionEquiv R p⟩ : Σ R', G.Production R') = ⟨R, p⟩) ∧
      (∀ γ' γ m, C.offer γ' γ m = G.depthShareRules s K hr γ' γ m) ∧
      (∀ γ m, C.shareRecord γ m = m) ∧
      (∀ sr γ'' γ' m', C.undoOffer sr γ'' γ' m' = ⟨some sr, none⟩) ∧
      (∀ γ m γ', G.IsAdmissibleGrammar s γ → (G.growGrammar s K hr).IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = Finset.univ :=
  ⟨depthRecorded G s K hr, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ hadm hγ' => ⟨trivial, hadm, hγ'⟩, rfl⟩

/-- **The grow depth limit, its inverse's steps and its KEEP round trip**: the restriction along the
depth mask, reinstated from its record, returns the depth replication, forgetting the depths keeps
every surcharge and sends the start to `s`; and one recorded change returning `G` itself, with offer
`depthShareRules`, returns every `m` at KEEP, KEEP, at all charges. Here the bound `K ≠ 0` is not
refused. -/
theorem depthRecorded_synchronized (G : Skeleton V) (s : V) (K : ℕ) [NeZero K]
    (hr : ¬ G.IsGrowRefused s K) :
    ((∃ e : (ChangeRecord.reinstate (G.growGrammar s K hr)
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
    (ReplicatingAnnotation.eraseCoarsening G fun _ => Fin K).vmap (depthStart s K) = s) ∧
    ∃ C : RecordedChange G s (G.growGrammar s K hr) (G.growStart s K hr) G s
        (ChangeRecord.RestrictionRecord (G.growGrammar s K hr) {R // R ∉ G.growReachSet s K hr})
        G.ProdFun,
      (∀ (R : V) (p : G.Production R),
        (⟨C.undo.ruleEquiv R, C.undo.productionEquiv R p⟩ : Σ R', G.Production R') = ⟨R, p⟩) ∧
      (∀ γ' γ m, C.offer γ' γ m = G.depthShareRules s K hr γ' γ m) ∧
      (∀ γ m, C.shareRecord γ m = m) ∧
      (∀ sr γ'' γ' m', C.undoOffer sr γ'' γ' m' = ⟨some sr, none⟩) ∧
      ∀ (γ m : G.ProdFun) (γ' : (G.growGrammar s K hr).ProdFun) (γ'' : G.ProdFun),
          C.RoundTrip .keep .keep γ m γ' γ'' :=
  ⟨depth_undo_data G s K hr, depthRecorded G s K hr, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => ⟨_, _, rfl, rfl, rfl⟩⟩

/-- **The full depth limit, as one recorded change returning `G` itself**, at a bound `K ≠ 0` that
is not refused. -/
noncomputable def fullRecorded (G : Skeleton V) (s : V) (K : ℕ) [NeZero K]
    (hr : ¬ G.IsFullRefused s K) :
    RecordedChange G s (G.fullGrammar s K hr) (G.fullStart s K hr) G s
      (ChangeRecord.RestrictionRecord (G.fullGrammar s K hr) {R // R ∉ G.fullReachSet s K hr})
      G.ProdFun where
  origin := fun x => some x.1.1
  newRuleStart := 0
  derivMap := none
  record := ChangeRecord.keptRestrictionRecord (G.depthReplicate K) (G.fullMask K) (depthStart s K)
    (isMaskProductive_of_not_isFullRefused hr)
  inverse := fun _ => (G, s)
  inverse_spec := rfl
  undo := SkeletonIso.refl G s
  shareRecord := fun _ m => m
  offer := fun γ' γ m => G.fullShareRules s K hr γ' γ m
  undoOffer := fun sr _ _ _ => ⟨some sr, none⟩
  gate := fun _ _ =>
    (fullGrammar_isAdmissibleGrammar s (G.isActiveCharge_stepCharge s) hr).productive
  KeepStanding := fun γ _ γ' => G.IsAdmissibleGrammar s γ ∧
    (G.fullGrammar s K hr).IsPositiveCharge γ'
  keep_safe := fun _ _ _ h hm => (fullShareRules_isSafe s K h.1 hm hr h.2).1
  LawStanding := fun γ _ γ' => G.IsAdmissibleGrammar s γ ∧
    (G.fullGrammar s K hr).IsPositiveCharge γ'
  law_safe := fun _ _ _ h hm => (fullShareRules_isSafe s K h.1 hm hr h.2).2
  altered := Finset.univ

/-- **The full depth limit is one recorded change returning `G` itself**, as `depthRecorded_reading`
with the full mask and `fullShareRules`. Here the bound `K ≠ 0` is not refused. -/
theorem fullRecorded_reading (G : Skeleton V) (s : V) (K : ℕ) [NeZero K]
    (hr : ¬ G.IsFullRefused s K) :
    ∃ C : RecordedChange G s (G.fullGrammar s K hr) (G.fullStart s K hr) G s
        (ChangeRecord.RestrictionRecord (G.fullGrammar s K hr) {R // R ∉ G.fullReachSet s K hr})
        G.ProdFun,
      C.origin = (fun x => some x.1.1) ∧
      C.record = ChangeRecord.keptRestrictionRecord (G.depthReplicate K) (G.fullMask K)
          (depthStart s K) (isMaskProductive_of_not_isFullRefused hr) ∧
      C.inverse C.record = (G, s) ∧
      (∀ (R : V) (p : G.Production R),
        (⟨C.undo.ruleEquiv R, C.undo.productionEquiv R p⟩ : Σ R', G.Production R') = ⟨R, p⟩) ∧
      (∀ γ' γ m, C.offer γ' γ m = G.fullShareRules s K hr γ' γ m) ∧
      (∀ γ m, C.shareRecord γ m = m) ∧
      (∀ sr γ'' γ' m', C.undoOffer sr γ'' γ' m' = ⟨some sr, none⟩) ∧
      (∀ γ m γ', G.IsAdmissibleGrammar s γ → (G.fullGrammar s K hr).IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = Finset.univ :=
  ⟨fullRecorded G s K hr, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl,
    fun _ _ _ hadm hγ' => ⟨⟨hadm, hγ'⟩, hadm, hγ'⟩, rfl⟩

/-- **The full depth limit, its inverse's steps and its KEEP round trip**, as
`depthRecorded_synchronized` with the full mask and `fullShareRules`. Here the bound `K ≠ 0` is not
refused. -/
theorem fullRecorded_synchronized (G : Skeleton V) (s : V) (K : ℕ) [NeZero K]
    (hr : ¬ G.IsFullRefused s K) :
    ((∃ e : (ChangeRecord.reinstate (G.fullGrammar s K hr)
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
    (ReplicatingAnnotation.eraseCoarsening G fun _ => Fin K).vmap (depthStart s K) = s) ∧
    ∃ C : RecordedChange G s (G.fullGrammar s K hr) (G.fullStart s K hr) G s
        (ChangeRecord.RestrictionRecord (G.fullGrammar s K hr) {R // R ∉ G.fullReachSet s K hr})
        G.ProdFun,
      (∀ (R : V) (p : G.Production R),
        (⟨C.undo.ruleEquiv R, C.undo.productionEquiv R p⟩ : Σ R', G.Production R') = ⟨R, p⟩) ∧
      (∀ γ' γ m, C.offer γ' γ m = G.fullShareRules s K hr γ' γ m) ∧
      (∀ γ m, C.shareRecord γ m = m) ∧
      (∀ sr γ'' γ' m', C.undoOffer sr γ'' γ' m' = ⟨some sr, none⟩) ∧
      ∀ (γ m : G.ProdFun) (γ' : (G.fullGrammar s K hr).ProdFun) (γ'' : G.ProdFun),
          C.RoundTrip .keep .keep γ m γ' γ'' :=
  ⟨depth_full_undo_data G s K hr, fullRecorded G s K hr, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => ⟨_, _, rfl, rfl, rfl⟩⟩

end Depth

section Constrain

variable {V : Type} [Fintype V] [DecidableEq V]

namespace TreeAutomaton

/-- **The constraint by a tree automaton, preconditioned, as one recorded change returning `G`
itself**, when the constraint is not refused. -/
noncomputable def constrainRecorded (G : Skeleton V) (s : V) {Q : Type} [Fintype Q]
    [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    (hr : ¬ 𝒜.IsConstrainRefused s) :
    RecordedChange G s (𝒜.constrainedGrammar s hr) (𝒜.constrainedStart s hr) G s
      (ChangeRecord.RestrictionRecord (𝒜.constrainedGrammar s hr)
          {R // R ∉ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
              (𝒜.isMaskProductive_of_not_isConstrainRefused hr)})
      (ChangeRecord.RestrictionShareRecord
          (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
              (𝒜.isMaskProductive_of_not_isConstrainRefused hr))) where
  origin := fun x => x.1.map Sigma.fst
  newRuleStart := 0
  derivMap := none
  record := ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hr)
  inverse := fun _ => (G, s)
  inverse_spec := rfl
  undo := SkeletonIso.refl G s
  shareRecord := fun _ m =>
    ChangeRecord.keptRestrictionShareRecord (productStart G Q s) (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hr)
      ((ReplicatingDuplication.replicateGraph G fun _ => Q).addStartProdFun
        (stateTarget s)
        ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).tiedShareLift m)
        fun _ => 1)
  offer := fun γ' γ m =>
    ⟨some (𝒜.keepShares s hr m),
      some ((𝒜.constrainedGrammar s hr).lawShares γ' (𝒜.conditionalRows s hr (G.chart γ m)))⟩
  undoOffer := fun sr γ'' _ m' =>
    ⟨(handOn (ChangeRecord.reinstateShareRules (𝒜.constrainedGrammar s hr)
      (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
          (𝒜.isMaskProductive_of_not_isConstrainRefused hr)) sr m') .keep).bind
      fun m₂ => handOn ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).forgetShareRules
        γ'' ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).pullProdFun γ'')
        fun x e => (ChangeRecord.reinstateKeptRestrictionIso (productStart G Q s)
          (𝒜.constraintKept s) none
          (𝒜.isMaskProductive_of_not_isConstrainRefused hr)).symm.coarsening.pullProdFun
            m₂ (some x) e) .keep, none⟩
  gate := fun _ _ => ((𝒜.constrained_admissible s).2 hr).1.2
  KeepStanding := fun _ _ _ => True
  keep_safe := by
    rintro γ m γ' - hm k ⟨⟩
    exact 𝒜.isShareVector_keepShares s hr hm.1
  LawStanding := fun γ _ γ' => G.IsAdmissibleGrammar s γ ∧
    (𝒜.constrainedGrammar s hr).IsPositiveCharge γ'
  law_safe := by
    rintro γ m γ' ⟨hadm, hγ'⟩ hm l ⟨⟩
    obtain ⟨-, -, -, -, -, -, -, h⟩ := 𝒜.conditional_law_theory s γ m hadm hm hr
    exact (h γ' hγ').1
  altered := Finset.univ

/-- **The constraint at KEEP, undone at KEEP, returns the shares.** Here the constraint of `𝒜` is
not refused at `s` and `m` is a share vector. -/
theorem constrainRecorded_roundTrip_keep (G : Skeleton V) (s : V) {Q : Type} [Fintype Q]
    [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    (hr : ¬ 𝒜.IsConstrainRefused s) (γ m : G.ProdFun)
    (hm : G.IsShareVector m) (γ' : (𝒜.constrainedGrammar s hr).ProdFun)
    (γ'' : G.ProdFun) :
    (constrainRecorded G s 𝒜 hr).RoundTrip .keep .keep γ m γ' γ'' := by
  obtain ⟨m₀, m₂, h₀, h₂, h₅⟩ := constrain_undo_keep G s γ m hm 𝒜 hr (fun _ _ => 1)
    ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).pullProdFun γ'')
  have hm₀ : m₀ = 𝒜.keepShares s hr m := (Option.some.inj h₀).symm
  subst hm₀
  refine ⟨_, m, rfl, ?_, rfl⟩
  have H : handOn ((constrainRecorded G s 𝒜 hr).undoOffer
      ((constrainRecorded G s 𝒜 hr).shareRecord γ m) γ'' γ' (𝒜.keepShares s hr m)) .keep =
      (handOn (ChangeRecord.reinstateShareRules (𝒜.constrainedGrammar s hr)
          (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
            (𝒜.isMaskProductive_of_not_isConstrainRefused hr))
          (ChangeRecord.keptRestrictionShareRecord (productStart G Q s) (𝒜.constraintKept s) none
            (𝒜.isMaskProductive_of_not_isConstrainRefused hr)
            ((ReplicatingDuplication.replicateGraph G fun _ => Q).addStartProdFun
              (stateTarget s)
              ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).tiedShareLift m)
              fun _ => 1))
          (𝒜.keepShares s hr m)) .keep).bind
        fun m₂ => handOn ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).forgetShareRules γ
          ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).pullProdFun γ'')
          fun x e => (ChangeRecord.reinstateKeptRestrictionIso (productStart G Q s)
            (𝒜.constraintKept s) none
            (𝒜.isMaskProductive_of_not_isConstrainRefused hr)).symm.coarsening.pullProdFun
              m₂ (some x) e) .keep := rfl
  refine H.trans ?_
  rw [h₂, Option.bind_some, h₅]

/-- **The constraint by a tree automaton, preconditioned, is one recorded change returning `G`
itself**: a copy carries its rule and the fresh start is new; the record is the record of the
restriction along the transitions of the product skeleton with the fresh start
(`ChangeRecord.keptRestrictionRecord`); the inverse at that record yields `G`, every rule and
production matched to itself; the offer is the constraint's keep vector and the chart's read-off of
the conditional rows on the constrained grammar; the share record is that restriction's share record
(`ChangeRecord.keptRestrictionShareRecord`) and the inverse's KEEP vector is the chain of the
reinstatement's and the forgetting's keep vectors; its standing hypotheses hold where `G` is
admissible at the old charge and the new charge is positive, and it alters every rule. Here the
constraint is not refused. -/
theorem constrainRecorded_reading (G : Skeleton V)
    (s : V) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    (hr : ¬ 𝒜.IsConstrainRefused s) :
    ∃ C : RecordedChange G s (𝒜.constrainedGrammar s hr) (𝒜.constrainedStart s hr) G s
        (ChangeRecord.RestrictionRecord (𝒜.constrainedGrammar s hr)
            {R // R ∉ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
                (𝒜.isMaskProductive_of_not_isConstrainRefused hr)})
        (ChangeRecord.RestrictionShareRecord
            (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
                (𝒜.isMaskProductive_of_not_isConstrainRefused hr))),
      C.origin = (fun x => x.1.map Sigma.fst) ∧
      C.record = ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s)
          none (𝒜.isMaskProductive_of_not_isConstrainRefused hr) ∧
      C.inverse C.record = (G, s) ∧
      (∀ (R : V) (p : G.Production R),
        (⟨C.undo.ruleEquiv R, C.undo.productionEquiv R p⟩ : Σ R', G.Production R') = ⟨R, p⟩) ∧
      (∀ γ' γ m, C.offer γ' γ m =
        ⟨some (𝒜.keepShares s hr m),
          some ((𝒜.constrainedGrammar s hr).lawShares γ'
            (𝒜.conditionalRows s hr (G.chart γ m)))⟩) ∧
      (∀ γ m, C.shareRecord γ m =
        ChangeRecord.keptRestrictionShareRecord (productStart G Q s) (𝒜.constraintKept s) none
          (𝒜.isMaskProductive_of_not_isConstrainRefused hr)
          ((ReplicatingDuplication.replicateGraph G fun _ => Q).addStartProdFun
            (stateTarget s)
            ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).tiedShareLift m)
            fun _ => 1)) ∧
      (∀ sr γ'' γ' m' (γrep : (ReplicatingDuplication.replicateGraph G fun _ => Q).ProdFun),
        handOn (C.undoOffer sr γ'' γ' m') .keep =
          (handOn (ChangeRecord.reinstateShareRules (𝒜.constrainedGrammar s hr)
            (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
                (𝒜.isMaskProductive_of_not_isConstrainRefused hr)) sr m') .keep).bind
            fun m₂ => handOn ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).forgetShareRules
              γ'' γrep fun x e => (ChangeRecord.reinstateKeptRestrictionIso (productStart G Q s)
                (𝒜.constraintKept s) none
                (𝒜.isMaskProductive_of_not_isConstrainRefused hr)).symm.coarsening.pullProdFun
                  m₂ (some x) e) .keep) ∧
      (∀ γ m γ', G.IsAdmissibleGrammar s γ → (𝒜.constrainedGrammar s hr).IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = Finset.univ :=
  ⟨constrainRecorded G s 𝒜 hr, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ hadm hγ' => ⟨trivial, hadm, hγ'⟩, rfl⟩

/-- **The constraint, its inverse's steps and its KEEP round trip**: the step data of
`constrain_undo_data`, and one recorded change returning `G` itself, with the constraint's keep
vector, the restriction's share record and the chain of the steps' keep vectors, which returns every
share vector `m` at KEEP, KEEP, at all charges. Here the constraint is not refused. -/
theorem constrainRecorded_synchronized (G : Skeleton V) (s : V)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    (hr : ¬ 𝒜.IsConstrainRefused s) :
    ((∃ e : (ChangeRecord.reinstate (𝒜.constrainedGrammar s hr)
        (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
          (𝒜.isMaskProductive_of_not_isConstrainRefused hr))).SkeletonIso
        (productStart G Q s) (Sum.inl (𝒜.constrainedStart s hr)) none,
      ∀ x (p : (ChangeRecord.reinstate (𝒜.constrainedGrammar s hr)
          (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
            (𝒜.isMaskProductive_of_not_isConstrainRefused hr))).Production x),
        (⟨e.ruleEquiv x, e.productionEquiv x p⟩ : Σ y, (productStart G Q s).Production y) =
          ⟨ChangeRecord.keptRestoredRule (productStart G Q s) (𝒜.constraintKept s) none
              (𝒜.isMaskProductive_of_not_isConstrainRefused hr) x,
            ChangeRecord.reinstateKeptRestrictionEquiv (productStart G Q s) (𝒜.constraintKept s)
              none (𝒜.isMaskProductive_of_not_isConstrainRefused hr) x p⟩) ∧
    ChangeRecord.deleteStart (productStart G Q s) =
      ReplicatingDuplication.replicateGraph G (fun _ => Q) ∧
    (∀ x (p : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x),
      (ReplicatingDuplication.replicateGraph G fun _ => Q).cost x p =
        G.cost ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).vmap x)
          ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).emap x p)) ∧
    ∀ q : Q, (ReplicatingAnnotation.eraseCoarsening G fun _ => Q).vmap ⟨s, q⟩ = s) ∧
    ∃ C : RecordedChange G s (𝒜.constrainedGrammar s hr) (𝒜.constrainedStart s hr) G s
        (ChangeRecord.RestrictionRecord (𝒜.constrainedGrammar s hr)
            {R // R ∉ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
                (𝒜.isMaskProductive_of_not_isConstrainRefused hr)})
        (ChangeRecord.RestrictionShareRecord
            (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
                (𝒜.isMaskProductive_of_not_isConstrainRefused hr))),
      (∀ (R : V) (p : G.Production R),
        (⟨C.undo.ruleEquiv R, C.undo.productionEquiv R p⟩ : Σ R', G.Production R') = ⟨R, p⟩) ∧
      (∀ γ' γ m, (C.offer γ' γ m).keep = some (𝒜.keepShares s hr m)) ∧
      (∀ γ m, C.shareRecord γ m =
        ChangeRecord.keptRestrictionShareRecord (productStart G Q s) (𝒜.constraintKept s) none
          (𝒜.isMaskProductive_of_not_isConstrainRefused hr)
          ((ReplicatingDuplication.replicateGraph G fun _ => Q).addStartProdFun
            (stateTarget s)
            ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).tiedShareLift m)
            fun _ => 1)) ∧
      (∀ sr γ'' γ' m' (γrep : (ReplicatingDuplication.replicateGraph G fun _ => Q).ProdFun),
        handOn (C.undoOffer sr γ'' γ' m') .keep =
          (handOn (ChangeRecord.reinstateShareRules (𝒜.constrainedGrammar s hr)
            (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
                (𝒜.isMaskProductive_of_not_isConstrainRefused hr)) sr m') .keep).bind
            fun m₂ => handOn ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).forgetShareRules
              γ'' γrep fun x e => (ChangeRecord.reinstateKeptRestrictionIso (productStart G Q s)
                (𝒜.constraintKept s) none
                (𝒜.isMaskProductive_of_not_isConstrainRefused hr)).symm.coarsening.pullProdFun
                  m₂ (some x) e) .keep) ∧
      ∀ (γ m : G.ProdFun), G.IsShareVector m →
        ∀ (γ' : (𝒜.constrainedGrammar s hr).ProdFun) (γ'' : G.ProdFun),
          C.RoundTrip .keep .keep γ m γ' γ'' :=
  ⟨constrain_undo_data G s 𝒜 hr,
    constrainRecorded G s 𝒜 hr, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun γ m hm γ' γ'' => constrainRecorded_roundTrip_keep G s 𝒜 hr γ m hm γ' γ''⟩

end TreeAutomaton

end Constrain

end Skeleton

end PricedGrammars
