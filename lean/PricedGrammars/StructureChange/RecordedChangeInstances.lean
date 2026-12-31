/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.AddedProductions -- shake: keep (name)
public import PricedGrammars.StructureChange.BisimulationMergeTransport -- shake: keep (name)
public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.ForgetShares
public import PricedGrammars.StructureChange.GroupingInlineIso
public import PricedGrammars.StructureChange.HandOnSafety -- shake: keep (name)
public import PricedGrammars.StructureChange.KeepRoundTripPricing
public import PricedGrammars.StructureChange.MergeDuplicationInverse
public import PricedGrammars.StructureChange.ProductiveRestrictionAdmissible -- shake: keep (name)
public import PricedGrammars.StructureChange.RecordShares
public import PricedGrammars.StructureChange.RecordedChange
public import PricedGrammars.StructureChange.RecordedInverseData
public import PricedGrammars.StructureChange.ReplicatingDerivationCount
public import PricedGrammars.StructureChange.SkeletonIsoPricing
public import PricedGrammars.StructureChange.SynchronizedProduct

/-!
# The structure changes as recorded changes: the named changes, masks, restrictions, unions and
  compositions

A recorded change (`Skeleton.RecordedChange`) presents a structure change `G ⇝ G'` with its
rule map, its record and the inverse reading it, an isomorphism of `G` with what the inverse
returns, its offer of a keep and a law vector with the standing hypotheses under which they are
share vectors, the inverse's offer reading a share record, its gate (the new skeleton is
productive whenever the old one is preconditioned and productive), and its altered
rules. A recorded change exists when its operation is formed. This module presents in that form,
each built from the existing objects of the change:

* the named changes — duplication, annotation, bisimulation merge, lift, factoring, grouping,
  inlining, and the unmask of a mask with and without pruned rules;
* the changes that delete or add skeleton — the mask as one step, the restriction to the
  productive part, a union (from one summand) and a composition (from the first input);
* the composition `G₁[X := G₂]` restricted to its productive part at the composed start, as one
  change of `G₁` returning `G₁` itself.

What is proved is the gate of each change, the safety of the offered vectors under the standing
hypotheses, and the isomorphisms of the unmasks' returns; the offers are the share rules
defined in `ChangeShares`.

## Main definitions

* `Skeleton.SkeletonIso.refl` — the identity isomorphism of a skeleton with start.
* `ChangeRecord.remaskSkeletonIso` — for every skeleton `H` and every record of deleted
  productions, `H` is the unmask of `H` masked back to
  its kept (`Sum.inl`) productions.
* `MaskOrphanRecord.remaskOrphanSkeletonIso` — for a plain family `K` at which the mask is not
  refused, the mask as one step (`Skeleton.maskStep`) is the restriction of its reinstatement, by
  its own record, along the restored (`Sum.inl`) productions at the reinstated start, each rule `x`
  going to `Sum.inl x` (`ChangeRecord.remaskKeptRestrictionSkeletonIso` at the mask's formation).
* `ChangeRecord.keptReachFamily` — the family of `G` that the restored productions of a
  reinstated restriction along `K` read: the kept productive productions at a rule of the
  restriction, every production elsewhere; `ChangeRecord.keptReachFamilySkeletonIso` — the
  restriction along `K` at `s` is the restriction along it.
* `ChangeRecord.restrictToFamily` — the restriction of `G` to a set of rules with chosen
  productions at each; `ChangeRecord.restrictToFamilySkeletonIso` — two of them with the same rules
  and the same productions are one skeleton up to renaming.
* `ChangeRecord.remaskKeptRestrictionSkeletonIso` — the restriction along a kept family `K` at a
  start deriving within `K` (for an unrefused mask: the mask as one step, `Skeleton.maskStep`) is
  the restriction of its reinstatement, by its own record, along the restored (`Sum.inl`)
  productions at the reinstated start.
* `Skeleton.duplicationRecorded`, `Skeleton.annotationRecorded`,
  `Merge.mergeRecorded`, `BlockLift.liftRecorded`,
  `Skeleton.Factoring.factorRecorded`, `Skeleton.Grouping.groupRecorded`,
  `Skeleton.InlineSite.inlineRecorded`, `ChangeRecord.unmaskRecorded`,
  `MaskOrphanRecord.unmaskOrphansRecorded` — the named changes as recorded changes.
* `Skeleton.maskRecorded` — the mask as one step (`Skeleton.maskStep`, the restriction along the
  kept family `K` at `s`), formed when the mask is not refused (`¬ IsMaskRefused K s`).
* `Skeleton.restrictionRecorded` — the restriction to the productive part at a productive start.
* `Skeleton.unionRecorded` — a union, from the summand `i`.
* `Skeleton.composeRecorded` — a composition substituting `G₂` at `X ≠ s₁`, from `G₁`.
* `Skeleton.composeRestrictedRecorded` — the composition restricted to its productive part
  at the composed start (given that this start is productive), as a recorded change of `G₁`
  returning `G₁`.

## Main results

### The named changes

* `ChangeRecord.unmask_productive` — unmasking a productive skeleton by any
  record keeps it productive.
* `Skeleton.duplicate_productive` — a duplication keeps a productive skeleton productive.
* `ChangeRecord.isKeptSet_unmask_isLeft` — the productions of `H` in an unmask of `H` are a kept
  set.
* `MaskOrphanRecord.mem_remask_iff`, `MaskOrphanRecord.mem_reachSet_remask_iff` — for the mask as
  one step by a plain family at which it is not refused, a production of its reinstatement is a
  restored one exactly when its production of `G` lies in `keptReachFamily`, and a rule of the
  reinstatement is reached in the remask exactly when its rule of `G` is a rule of the mask.
* `MaskOrphanRecord.remaskOrphanSkeletonIso_ruleEquiv`,
  `ChangeRecord.remaskKeptRestrictionSkeletonIso_ruleEquiv` — the remask isomorphisms send a
  surviving rule `x` to `Sum.inl x`.
* `ChangeRecord.isMaskProductive_keptReachFamily`,
  `ChangeRecord.mem_keptProductiveMask_keptReachFamily`,
  `ChangeRecord.mem_keptReachSet_keptReachFamily` — the restriction along `keptReachFamily` has
  the rules and the kept productive productions of the restriction along `K`;
  `ChangeRecord.mem_keptReachFamily_reinstate` — the reinstatement isomorphism carries the
  restored productions onto `keptReachFamily`; `ChangeRecord.isMaskProductive_reinstate_isLeft` —
  the reinstated start derives within the restored productions.
* The recorded changes themselves: in each, the gate holds for every preconditioned,
  productive `G` (for the unmask with pruned rules: for the mask of a productive `G₀`),
  and the offered keep and law vectors are share vectors at every share vector `m` under the
  standing hypotheses listed below.
* `Skeleton.duplicationRecorded_reading`, `Skeleton.annotationRecorded_reading`,
  `Merge.mergeRecorded_reading`, `BlockLift.liftRecorded_reading`,
  `Skeleton.Factoring.factorRecorded_reading`,
  `Skeleton.Grouping.groupRecorded_reading`,
  `Skeleton.InlineSite.inlineRecorded_reading`, `ChangeRecord.unmaskRecorded_reading`,
  `MaskOrphanRecord.unmaskOrphansRecorded_reading` — each named change is a recorded change whose
  rule map, record or inverse, return, offers, standing hypotheses (implied by an admissible `G`, a
  share vector and a positive charge on the new skeleton) and altered rules are the objects of the
  change.

### Masks, restrictions, unions and compositions

* `Skeleton.maskRecorded_reading`, `Skeleton.restrictionRecorded_reading` — for every
  `G`, start and kept family at which the mask is not refused (for the restriction: every
  productive start): a recorded change whose record is the mask's
  (`ChangeRecord.maskStepRecord`; the restriction record), whose share record is the
  restriction's (`ChangeRecord.keptRestrictionShareRecord`; `ChangeRecord.restrictionShareRecord`),
  whose inverse is the reinstatement at every record with the return
  `ChangeRecord.reinstateKeptRestrictionSkeletonIso`
  (`ChangeRecord.reinstateRestrictionSkeletonIso`) reversed, whose offer is
  `Skeleton.maskShareRulesAt` (`Skeleton.restrictionShareRules`) and whose inverse's offer is
  `ChangeRecord.reinstateShareRules`; its standing hypotheses hold for an admissible `G`, a share
  vector and a positive charge on the result.
* `Skeleton.unionRecorded_reading` — for admissible summands priced at share vectors, and
  start shares and mixture weights positive and normalised: a recorded change from the summand
  `i`, altering no rule, with offer `Skeleton.unionShareRules` at the summand's
  own charge and shares, returned by `ChangeRecord.unionSummandSkeletonIso`, whose inverse hands on
  at KEEP the union's shares at the rules of the summand.
* `Skeleton.composeRecorded_reading` — for `s₁ ≠ X` and `G₂` admissible at a share vector:
  a recorded change from `G₁`, altering `X`, with offer
  `Skeleton.composeShareRules`, inverse the cut at every record, return
  `ChangeRecord.cutAtComposeSkeletonIso` reversed and inverse's offer `ChangeRecord.cutShareRules`.

### The restricted composition

* `Skeleton.composeRestrictedRecorded_reading` — for every `G₁`, every rule `X ≠ s₁` and
  every `G₂` admissible at some charge and priced at a share vector `m₂`, whenever the composed
  start is productive in the composition, a recorded change exists
  with these fields: every surviving rule of `G₁` carries itself and the rules of `G₂` are new;
  the identity return onto `G₁`; its standing hypotheses hold; its altered
  rules are `X` with the rules of `G₁` whose rows the restriction masks or prunes. Its record is
  the pair of the restriction record and the composition record, its offer at KEEP is the
  restriction's keep vector at the composition's keep vector, its share record is the pair of the
  two steps' share records, and the inverse's offer at KEEP is the chain of the reinstatement, the
  cut at the substituted rule, and the isomorphism of the cut composition with `G₁`.

## Modeling decisions

* **The fields are the objects of each change.** Offers, share records, inverses' offers and
  returns are the declarations named above; nothing in this module installs a law:
  every offered vector is a keep vector or the chart's read-off of rows, and is a share vector under
  the standing hypotheses.
* **Standing hypotheses.** For the duplication, annotation, merge, factoring, grouping and
  inlining they are an admissible `G` at the old charge together with a positive charge on the
  new skeleton (for the inlining, on the mask step, read on the preconditioned inlined skeleton
  along `InlineSite.stepAIso`), which is what the safety theorems of those changes read; the
  lift and both unmasks need none (`True`), their safety reading only the share vector (and, for
  the unmasks, the share vector `m₀` of the unmasked grammar at which the share record is
  written, a parameter). Where an offered vector is a share vector at every share vector `m`, its
  standing hypothesis is `True`: the keep vectors of the mask and the restriction, both vectors of
  the composition, and the keep vector of the restricted composition. The others are the
  admissibility of the input at the old charge and positivity of the new charge on `G'` (the
  restriction's productive start and the mask's unrefusal `h` are parameters of the change,
  not standing hypotheses).
* **A recorded change exists when its operation is formed.** Each record is built under the proof
  that forms its operation, and its gate is proved from a preconditioned, productive `G`
  with that proof. For the named changes the gate reads `G` alone; for the unmask with pruned
  rules it reads the parameters `G₀` productive, since the reinstated skeleton is
  `G₀` up to renaming. The mask is ONE step, the restriction along its kept family `K` at the
  start (`Skeleton.maskStep`), formed under the mask's own refusal criterion not holding
  (`h : ¬ IsMaskRefused K s`: no rule the start reaches through productions of `K` fails to derive
  within `K`); no hypothesis on its result is taken, and its gate holds outright, since a
  restriction along a kept family is productive
  (`restrictToKept_isPreconditioned_productive`). The unmask with pruned rules is the
  reinstatement of that step by its own record, formed under the same `h`. The restriction
  is formed at a productive start (its proof `hs` is a parameter), and its gate reads `hs`. The
  union and the composition read the admissibility of their parameters; the restricted
  composition takes the proof that the composed start is productive (for a productive
  `G₁` and an admissible `G₂` the composition is productive, so its start is
  productive, which the gate reads). The inlining is formed where every rule its start reaches
  in `G` finishes (`h : ¬ G.IsMaskRefused (fun _ => Finset.univ) s`), which makes its mask on the
  lift unrefused (`InlineSite.not_isMaskRefused_lift`); every productive and every admissible `G`
  satisfies it at every start, and its gate holds outright, as the mask's does.
* **Changes of several inputs.** A union's summands and a composition's `G₂` enter as parameters
  with their charges, shares and admissibility; the gates of the union and of the composition read
  them.
* **Records and inverses.** The duplication, annotation, merge, lift, factoring, grouping and
  both unmasks write the record `Unit`: their inverse is one operation on the new skeleton reading
  nothing further (the merge's joint duplication is built from the merge itself), so `inverse` is
  constant. The inlining's output is the mask of its inlined production on the lift of its blocks
  as one step (`InlineSite.stepA`), and it writes that step's own record
  (`ChangeRecord.keptRestrictionRecord`); its inverse is presented by its value
  `InlineSite.undoGraph` at that record, and is the same constant at every other record. Its offer
  is the inlining's keep and law vectors, stated on the inlined skeleton preconditioned at the
  start, read back on the mask step along `InlineSite.stepAIso` (`SkeletonIso.pullShareRules`).
  For the mask, the restriction and the composition the inverse is the reinstatement or cut at
  every record (for the mask, by the record `ChangeRecord.maskStepRecord`); the inverse of the
  unmask with pruned rules is the restriction of the reinstated skeleton along its restored
  productions; for the union it reads no record (its record is `()`). The restricted
  composition's inverse is given at the change's own record, where it computes `(G₁, s₁)`: its
  steps (reinstate the restriction, then cut at `X`) are defined only on the change's own output,
  so the returned skeleton is `G₁` on the nose and the return is the identity isomorphism.
* **Inverse offers.** The inlining's KEEP vector is the reinstatement's keep vector read from the
  share record, followed by the mask's keep vector at the inherited productions; neither reads a
  charge. The union's is built in place: KEEP the union's shares at the rules of the summand. The
  restricted composition's is the chain of `ChangeRecord.reinstateShareRules`, then
  `ChangeRecord.cutShareRules`, then the pull along `ChangeRecord.cutAtComposeIso`. None of these
  inverse offers carries a law vector.
* **The restricted composition's offer** has a keep vector and no law vector; the keep vector is
  the productive mask's keep vector of `composeProdFun m m₂` read at the surviving rules
  (`restrictionKeepShares`), a share vector whenever `m` is.
* **Rule maps.** `origin` is the change's own rule map; the start values at new rules are `0` and
  no derivation map is recorded (`derivMap := none`).
* **The remask isomorphisms.** A masked grammar (`maskSub`) is formed only at a kept set, so the
  remasks carry their kept-set proofs: `remaskSkeletonIso` holds for every record. The remask
  of the unmask with pruned rules is a restriction, not a `maskSub`, so it needs no kept set:
  `remaskKeptRestrictionSkeletonIso` composes `keptReachFamilySkeletonIso` with the restriction
  (`SkeletonIso.restrictToKept`) of the inverse of `reinstateKeptRestrictionSkeletonIso`, which
  carries the restored productions onto `keptReachFamily`. That two families with the same rules and
  the same kept productive productions restrict alike is proved for sets as variables
  (`restrictToFamilySkeletonIso`) and read at the two families, so that no step compares the
  families by unfolding their definitions. The mask is one step on a plain family
  (`Skeleton.maskStep`, formed when the mask is not refused), never a mask by a kept set followed
  by pruning, so the four remask statements of `MaskOrphanRecord` (`mem_remask_iff`,
  `mem_reachSet_remask_iff`, `remaskOrphanSkeletonIso` and its rule map) take a plain family `K`
  with the mask's own formation `¬ IsMaskRefused K s` and are the restriction's statements at that
  formation; a rule of the reinstatement is reached in the remask exactly when its rule of `G` is a
  rule of the mask (`SkeletonIso.mem_keptReachSet_map`), so the pruned rules are pruned again.

## Scope

* The statements that each named change is a recorded change fix the rule map, the record or
  inverse, the return, the
  offers, the standing hypotheses and the altered rules; they do not fix
  the start values at new rules or the derivation map, which the instances leave at `0` and
  `none`. The factoring and grouping readings assume `G` preconditioned at `s`; the unmask with
  pruned rules assumes `G₀` productive and the mask not refused; the mask's
  reading assumes only that the mask is not refused (any kept family, the plain family of
  `maskStep`, one that empties a rule included). The inlining's reading assumes that every rule
  its start reaches in `G` finishes; where that fails the inline's mask can be refused and nothing
  is formed (`PricedGrammars.Witness.InlineMaskRefusalWitness`).
* The unmask without pruned rules and its remask isomorphism are stated at a kept set (a family
  keeping a production at every rule), since they form a masked grammar (`maskSub`).
  The remask statements of the mask as one step and the unmask with orphans take a plain family
  at which the mask is not refused; where it is refused nothing is formed.
* The product, the constraint and the depth limits are presented in
  `PricedGrammars.StructureChange.RecordedChangeInstancesSync`.
* Nothing about pricing is proved here: the guarantees of a recorded change (offer safety,
  return of the pricing, round trips, the warm start) are the generic theorems of
  `PricedGrammars.StructureChange.RecordedChange`, applied to these instances.
* No change here supplies a derivation map (`derivMap` is `none`), and every new rule starts the
  re-solve at `0`; nothing is claimed about the derivations of these changes.
* No locality data (`RecordedChange.Locality`) is given for the mask, restriction, union and
  composition, so no KEEP = LAW statement off the altered rules is made for them, and no round
  trip is claimed for these four changes.
* The inlining's inverse is presented only through its value at the change's own record. The
  inverse offers of the inlining, the union and the restricted composition are given at KEEP only
  (no law vector); that the restricted composition's KEEP chain returns the shares of `G₁` is
  `ChangeRecord.compose_undo_keep_pricing`, not restated here.
* The union reading needs every summand admissible and priced at a share vector, and the start
  shares and mixture weights positive and normalised; the composition readings need `s₁ ≠ X` and
  `G₂` admissible at a share vector. In the restricted composition `G₂` enters as a parameter,
  admissible at a charge `γ₂` and priced at a share vector `m₂`; the change's offer reads `m₂` and
  not a share vector chosen by the caller.

## Tags

recorded change, structure change, mask, restriction, union, composition, unmask, inlining
-/

@[expose] public section
section NamedChanges

namespace PricedGrammars

universe u

namespace Skeleton

/-- **The identity isomorphism of a skeleton with start**: every rule and every production goes to
itself. -/
def SkeletonIso.refl {V : Type*} [Fintype V] (G : Skeleton V) (s : V) :
    G.SkeletonIso G s s where
  ruleEquiv := Equiv.refl V
  ruleEquiv_start := rfl
  productionEquiv _ := Equiv.refl _
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

end Skeleton

namespace ChangeRecord

open Skeleton

variable {U : Type} [Fintype U]

open scoped Classical in
/-- **The productions of `H` in an unmask of `H` are a kept set**: every rule of the unmask keeps
a production of `H`, the kept production `Sum.inl p`. -/
theorem isKeptSet_unmask_isLeft (H : Skeleton U) (r : DeletedProductions U)
    :
    (unmask H r).IsKeptSet fun R =>
      Finset.univ.filter fun p : (unmask H r).Production R => p.isLeft := by
  intro R
  obtain ⟨p⟩ := Fintype.card_pos_iff.1 (H.n_pos R)
  exact ⟨Sum.inl p, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

open scoped Classical in
/-- **The kept productions of an unmasked skeleton are the skeleton's productions**: for a record
of deleted productions, a production `p` of `H` is the kept production
`Sum.inl p`. -/
noncomputable def remaskEquiv (H : Skeleton U) (r : DeletedProductions U)
    (R : U) :
    H.Production R ≃ ((unmask H r).maskSub ⟨fun R =>
      Finset.univ.filter fun p : (unmask H r).Production R => p.isLeft,
        isKeptSet_unmask_isLeft H r⟩).Production R where
  toFun p := ⟨Sum.inl p, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  invFun e := Sum.getLeft e.1 (Finset.mem_filter.1 e.2).2
  left_inv _ := rfl
  right_inv e := by
    obtain ⟨e, he⟩ := e
    cases e with
    | inl p => rfl
    | inr d => exact absurd (Finset.mem_filter.1 he).2 Bool.false_ne_true

open scoped Classical in
/-- **The remask of an unmask returns the skeleton**: for every skeleton `H`, every record `r` of
deleted productions and every start `s`, the unmask of `H` by `r` masked to its kept (`Sum.inl`)
productions is `H` up to renaming, start to start: a rule goes to itself and a production `p` to
the kept production `Sum.inl p`, with its multiplicities and surcharge. -/
noncomputable def remaskSkeletonIso (H : Skeleton U) (r : DeletedProductions U)
    (s : U) :
    H.SkeletonIso ((unmask H r).maskSub ⟨fun R =>
      Finset.univ.filter fun p : (unmask H r).Production R => p.isLeft,
        isKeptSet_unmask_isLeft H r⟩) s s where
  ruleEquiv := Equiv.refl U
  ruleEquiv_start := rfl
  productionEquiv := remaskEquiv H r
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

/-- **Unmasking keeps a productive skeleton productive**: every rule keeps
its productions, so it keeps a production, and a derivation of `H` is one of the unmasked
skeleton. -/
theorem unmask_productive {H : Skeleton U} (r : DeletedProductions U)
    (hp : H.Productive) :
    (unmask H r).Productive := by
  refine fun R => ?_
  induction hp R with
  | step p _ ih => exact .step (Sum.inl p) ih

end ChangeRecord

namespace Skeleton

/-! ### Duplication and annotation: the inverse returns `G` itself -/

section Duplicate

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **A duplication keeps a productive skeleton productive**, at every duplicated rule and every
finite set of copies: a rule of the duplicated skeleton is productive exactly when its image under
forgetting the copies is. -/
theorem duplicate_productive (G : Skeleton V) (A : V) (F : Type u)
    [Fintype F] [DecidableEq F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hp : G.Productive) :
    (G.duplicate A F featOut featSelf).Productive := fun R =>
  ((G.duplicationCoarsening A F featOut featSelf).isProductive_iff_isProductive_vmap
    (fun _ => Function.surjective_id) R).2 (hp _)

/-- **A duplication as a recorded change.** The duplication of `A ≠ s` by the assignment
`featOut`, `featSelf` into the finite nonempty `F`: its rule map forgets the copies; its inverse,
the merge of the copies, reads no record and returns `G` itself (the identity isomorphism); its
offer is the duplication's (`Coarsening.shareRules` along `duplicationCoarsening`) and the
inverse's offer the merge's (`Merge.shareRules` along `duplicationMerge`);
its standing hypotheses are an admissible `G` at the old charge and a positive charge on
the duplicate; its altered rule is `A`. -/
noncomputable def duplicationRecorded (G : Skeleton V) (s A : V) (hs : s ≠ A) (F : Type u)
    [Fintype F] [DecidableEq F] [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) :
    RecordedChange G s (G.duplicate A F featOut featSelf) (dupStart A F hs) G s Unit Unit where
  origin := fun R' => some ((G.duplicationCoarsening A F featOut featSelf).vmap R')
  newRuleStart := 0
  derivMap := none
  record := ()
  inverse := fun _ => (G, s)
  inverse_spec := rfl
  undo := SkeletonIso.refl G s
  shareRecord := fun _ _ => ()
  offer := fun γ' γ m => (G.duplicationCoarsening A F featOut featSelf).shareRules γ' γ m
  undoOffer := fun _ γ'' γ' m' =>
    (G.duplicationMerge A F featOut featSelf hs).shareRules γ'' γ' m'
  gate := fun _ hp => G.duplicate_productive A F featOut featSelf hp
  KeepStanding := fun γ _ γ' =>
    G.IsAdmissibleGrammar s γ ∧ (G.duplicate A F featOut featSelf).IsPositiveCharge γ'
  keep_safe := fun _ _ _ h hm => (G.duplicationShareRules_isSafe h.1.charge_pos hm A F featOut
    featSelf
    (G.duplicate_productive A F featOut featSelf h.1.productive) h.2).1
  LawStanding := fun γ _ γ' =>
    G.IsAdmissibleGrammar s γ ∧ (G.duplicate A F featOut featSelf).IsPositiveCharge γ'
  law_safe := fun _ _ _ h hm => (G.duplicationShareRules_isSafe h.1.charge_pos hm A F featOut
    featSelf
    (G.duplicate_productive A F featOut featSelf h.1.productive) h.2).2
  altered := {A}

end Duplicate

section Annotate

variable {V : Type} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **An annotation as a recorded change.** The annotation of `G` by the finite nonempty value
sets `Φ`, the start copied at the value `x₀`: its rule map forgets the values; its inverse,
forgetting the values (`ReplicatingAnnotation.eraseCoarsening`), reads no record and returns `G`
itself (the identity isomorphism); its offer is the annotation's (`Coarsening.shareRules` along
the erasure) and the inverse's offer the forget row (`Coarsening.forgetShareRules`);
its standing hypotheses are an admissible `G` at the old charge and a positive charge on
the annotated skeleton; its altered rules are the rules carrying more than one value and the rules
with a production referencing one. -/
noncomputable def annotationRecorded (G : Skeleton V) (s : V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (x₀ : Φ s) :
    RecordedChange G s (ReplicatingDuplication.replicateGraph G Φ) ⟨s, x₀⟩ G s Unit Unit where
  origin := fun x => some x.1
  newRuleStart := 0
  derivMap := none
  record := ()
  inverse := fun _ => (G, s)
  inverse_spec := rfl
  undo := SkeletonIso.refl G s
  shareRecord := fun _ _ => ()
  offer := fun γ' γ m => (ReplicatingAnnotation.eraseCoarsening G Φ).shareRules γ' γ m
  undoOffer := fun _ γ'' γ' m' =>
    (ReplicatingAnnotation.eraseCoarsening G Φ).forgetShareRules γ'' γ' m'
  gate := fun _ hp => ReplicatingDerivationCount.productive_replicate G Φ hp
  KeepStanding := fun γ _ γ' =>
    G.IsAdmissibleGrammar s γ ∧ (ReplicatingDuplication.replicateGraph G Φ).IsPositiveCharge γ'
  keep_safe := fun _ _ _ h hm => (G.annotationShareRules_isSafe h.1 hm Φ
    (ReplicatingDerivationCount.productive_replicate G Φ h.1.productive) h.2).1
  LawStanding := fun γ _ γ' =>
    G.IsAdmissibleGrammar s γ ∧ (ReplicatingDuplication.replicateGraph G Φ).IsPositiveCharge γ'
  law_safe := fun _ _ _ h hm => (G.annotationShareRules_isSafe h.1 hm Φ
    (ReplicatingDerivationCount.productive_replicate G Φ h.1.productive) h.2).2
  altered := Finset.univ.filter (fun R => 1 < Fintype.card (Φ R)) ∪
    Finset.univ.filter fun R =>
      ∃ (p : G.Production R) (S : V), 0 < G.mult R p S ∧ 1 < Fintype.card (Φ S)

end Annotate

end Skeleton

namespace Merge

open Skeleton

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

open scoped Classical in
/-- **A bisimulation merge as a recorded change.** The merge `μ` of the fine grammar `G` onto `H`:
its rule map sends a merged rule to a member of its class (`preRule`); its inverse, the joint
duplication built from `μ`, reads no further record and returns `G` start to start along the
inverse of `jointDupIso`; its offer is the merge's; its share record is the pair (old charge, old
shares), which the joint duplication's offer `jointDupShareRules` reads; its
standing hypotheses are an admissible `G` at the old charge and a positive charge on `H`; its
altered rules are the rules sharing their class with another rule. -/
noncomputable def mergeRecorded {G : Skeleton V} {s : V} {H : Skeleton U}
    (μ : Merge G s H) (hbis : μ.IsBisimulation) :
    RecordedChange G s H (μ.vmap s) (μ.jointDuplicate hbis) μ.jointDupStart Unit
      (G.ProdFun × G.ProdFun) where
  origin := fun T => some (μ.preRule T)
  newRuleStart := 0
  derivMap := none
  record := ()
  inverse := fun _ => (μ.jointDuplicate hbis, μ.jointDupStart)
  inverse_spec := rfl
  undo := (μ.jointDupIso hbis).symm
  shareRecord := fun γ m => (γ, m)
  offer := fun γ' γ m => μ.shareRules γ' γ m
  undoOffer := fun sr γ'' _ _ => μ.jointDupShareRules hbis γ'' sr.1 sr.2
  gate := fun _ hp => (μ.productive_iff hbis).1 hp
  KeepStanding := fun γ _ γ' => G.IsAdmissibleGrammar s γ ∧ H.IsPositiveCharge γ'
  keep_safe := fun _ _ _ h hm =>
    (μ.shareRules_isSafe hbis h.1 hm h.2).1
  LawStanding := fun γ _ γ' => G.IsAdmissibleGrammar s γ ∧ H.IsPositiveCharge γ'
  law_safe := fun _ _ _ h hm =>
    (μ.shareRules_isSafe hbis h.1 hm h.2).2
  altered := Finset.univ.filter fun R => ∃ R', R' ≠ R ∧ μ.vmap R' = μ.vmap R

end Merge

namespace BlockLift

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **A lift as a recorded change.** The lift of `G` by the block set `ℬ`: every rule carries
itself; its inverse, masking the lifted productions (keeping the inherited `Sum.inl` ones), reads
no record and returns `G` start to start along `liftMaskSkeletonIso`; its offer is the lift's
(`liftShareRules`) and the inverse's offer the mask's (`maskShareRules` at the inherited
productions); it needs no standing hypothesis; its altered rules are the
rules at which a block is rooted. -/
noncomputable def liftRecorded (G : Skeleton V) (s : V) (ℬ : BlockSet G) :
    RecordedChange G s (liftGraph G ℬ) s ((liftGraph G ℬ).maskSub
      ⟨fun R => Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft,
        isKeptSet_inherited G ℬ⟩) s Unit Unit where
  origin := some
  newRuleStart := 0
  derivMap := none
  record := ()
  inverse := fun _ => ((liftGraph G ℬ).maskSub ⟨fun R =>
    Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft,
      isKeptSet_inherited G ℬ⟩, s)
  inverse_spec := rfl
  undo := liftMaskSkeletonIso G ℬ s
  shareRecord := fun _ _ => ()
  offer := fun _ _ m => liftShareRules G ℬ m
  undoOffer := fun _ γ'' γ' m' => (liftGraph G ℬ).maskShareRules
    ⟨fun R => Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft,
      isKeptSet_inherited G ℬ⟩ γ'' γ' m'
  gate := fun hpre hp => (liftGraph_isPreconditioned_productive G ℬ hpre hp).2
  KeepStanding := fun _ _ _ => True
  keep_safe := fun _ _ _ _ hm => (liftShareRules_isSafe ℬ hm).1
  LawStanding := fun _ _ _ => True
  law_safe := fun _ _ _ _ hm => (liftShareRules_isSafe ℬ hm).2
  altered := Finset.univ.filter fun R => (blocksAt G ℬ R).Nonempty

end BlockLift

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A factoring as a recorded change.** The factoring `f` of a production of `G` through a fresh
rule, on `Option V` at `some s`: every old rule carries itself and the fresh rule `none` is new;
its inverse, inlining the fresh rule and preconditioning at `some s`, reads no record and returns
`G` start to start along the inverse of `Factoring.inlineSkeletonIso` (which reads `G`
preconditioned at `s`); its offer is the factoring's and the inverse's offer the inlining's;
its standing hypotheses are an admissible `G` at the old charge and a positive
charge on the factored skeleton; its altered rule is the factored production's rule. -/
noncomputable def Factoring.factorRecorded {G : Skeleton V} {s : V}
    (hpre : G.IsPreconditioned s) (f : G.Factoring) :
    RecordedChange G s f.graph (some s) (f.inlineSite.graph.precondition (some s))
      (f.inlineSite.graph.reachStart (some s)) Unit Unit where
  origin := id
  newRuleStart := 0
  derivMap := none
  record := ()
  inverse := fun _ =>
    (f.inlineSite.graph.precondition (some s), f.inlineSite.graph.reachStart (some s))
  inverse_spec := rfl
  undo := (f.inlineSkeletonIso hpre).symm
  shareRecord := fun _ _ => ()
  offer := fun γ' γ m => f.shareRules γ' γ m
  undoOffer := fun _ γ'' γ' m' => f.inlineSite.shareRules (some s) γ'' γ' m'
  gate := fun _ hp => f.graph_productive hp
  KeepStanding := fun γ _ γ' => G.IsAdmissibleGrammar s γ ∧ f.graph.IsPositiveCharge γ'
  keep_safe := fun _ _ _ h hm => (f.shareRules_isSafe h.1 hm h.2).1
  LawStanding := fun γ _ γ' => G.IsAdmissibleGrammar s γ ∧ f.graph.IsPositiveCharge γ'
  law_safe := fun _ _ _ h hm => (f.shareRules_isSafe h.1 hm h.2).2
  altered := {f.rule}

/-- **A grouping as a recorded change.** The grouping `g` of productions of `G` under a fresh
rule, on `Option V` at `some s`: every old rule carries itself and the fresh rule is new; its
inverse, inlining the fresh rule and preconditioning at `some s`, reads no record and returns `G`
start to start along the inverse of `Grouping.inlineSkeletonIso` (which reads `G` preconditioned
at `s`); its offer is the grouping's and the inverse's offer the inlining's;
its standing hypotheses are an admissible `G` at the old charge and a positive charge on the
grouped skeleton; its altered rule is the grouped rule. -/
noncomputable def Grouping.groupRecorded {G : Skeleton V} {s : V}
    (hpre : G.IsPreconditioned s) (g : G.Grouping) :
    RecordedChange G s g.graph (some s) (g.groupInlineSite.graph.precondition (some s))
      (g.groupInlineSite.graph.reachStart (some s)) Unit Unit where
  origin := id
  newRuleStart := 0
  derivMap := none
  record := ()
  inverse := fun _ => (g.groupInlineSite.graph.precondition (some s),
    g.groupInlineSite.graph.reachStart (some s))
  inverse_spec := rfl
  undo := (g.inlineSkeletonIso hpre).symm
  shareRecord := fun _ _ => ()
  offer := fun γ' γ m => g.shareRules γ' γ m
  undoOffer := fun _ γ'' γ' m' => g.groupInlineSite.shareRules (some s) γ'' γ' m'
  gate := fun _ hp => g.graph_productive hp
  KeepStanding := fun γ _ γ' => G.IsAdmissibleGrammar s γ ∧ g.graph.IsPositiveCharge γ'
  keep_safe := fun _ _ _ h hm => (g.shareRules_isSafe h.1 hm h.2).1
  LawStanding := fun γ _ γ' => G.IsAdmissibleGrammar s γ ∧ g.graph.IsPositiveCharge γ'
  law_safe := fun _ _ _ h hm => (g.shareRules_isSafe h.1 hm h.2).2
  altered := {g.rule}

open _root_.PricedGrammars.BlockLift in
/-- **An inlining as a recorded change, the mask as one step.** The inlining `ι` of a reference
at a start from which every rule it reaches in `G` finishes (`h`: `G`'s mask by all its
productions is not refused at `s`, so the inline's mask on the lift is not refused,
`InlineSite.not_isMaskRefused_lift`): its output is the mask of the lift of the site's blocks by
the inline's kept set as one step (`InlineSite.stepA`); every surviving rule carries itself; its
record is the mask step's own record (`ChangeRecord.keptRestrictionRecord`); its inverse returns,
at that record, the undone inlining `InlineSite.undoGraph` (the reinstatement masked to the
inherited productions), which is `G` start to start along the inverse of
`InlineSite.undoSkeletonIso`; its offer is the inlining's, read back on the mask step along
`InlineSite.stepAIso` (`SkeletonIso.pullShareRules`); its share record is the mask step's,
written at the lifted skeleton's row of the inlining's keep rule; the inverse's KEEP vector is the
reinstatement's keep vector from that share record followed by the mask's keep vector at the
inherited productions, and the inverse offers no law vector; its standing hypotheses are an
admissible `G` at the old charge and a positive charge on the output; its altered rules are the
rule holding the reference and the rules the mask step prunes. On a productive or an admissible
`G` the hypothesis `h` holds at every start. -/
noncomputable def InlineSite.inlineRecorded (G : Skeleton V) (s : V) (ι : G.InlineSite)
    (h : ¬ G.IsMaskRefused (fun _ => Finset.univ) s) :
    RecordedChange G s (ι.stepA s (ι.not_isMaskRefused_lift h))
      ((liftGraph G ι.blocks).keptStart ι.keptSet s (ι.keptGenA (ι.not_isMaskRefused_lift h)))
      (InlineSite.undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift h)))
      (Sum.inl ((liftGraph G ι.blocks).keptStart ι.keptSet s
        (ι.keptGenA (ι.not_isMaskRefused_lift h))))
      (ChangeRecord.RestrictionRecord
        ((liftGraph G ι.blocks).restrictToKept ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift h)))
        {R // R ∉ (liftGraph G ι.blocks).keptReachSet ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift h))})
      (ChangeRecord.RestrictionShareRecord
        (ChangeRecord.keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift h)))) where
  origin := fun x => some x.1
  newRuleStart := 0
  derivMap := none
  record := ChangeRecord.keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s
    (ι.keptGenA (ι.not_isMaskRefused_lift h))
  inverse := fun _ => (InlineSite.undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift h)),
    Sum.inl ((liftGraph G ι.blocks).keptStart ι.keptSet s
      (ι.keptGenA (ι.not_isMaskRefused_lift h))))
  inverse_spec := rfl
  undo := (InlineSite.undoSkeletonIso G s ι (ι.keptGenA (ι.not_isMaskRefused_lift h))).symm
  shareRecord := fun _ m => ChangeRecord.keptRestrictionShareRecord (liftGraph G ι.blocks)
    ι.keptSet s (ι.keptGenA (ι.not_isMaskRefused_lift h))
      fun R e => Sum.elim (m R) (fun β => β.1.nodeProd m / G.n ι.target) e
  offer := fun γ' γ m => (ι.stepAIso s (ι.not_isMaskRefused_lift h)).pullShareRules
    (ι.shareRules s ((ι.stepAIso s (ι.not_isMaskRefused_lift h)).symm.pullProdFun γ') γ m)
  undoOffer := fun sr _ _ m' =>
    ⟨some ((ChangeRecord.reinstate
        ((liftGraph G ι.blocks).restrictToKept ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift h)))
        (ChangeRecord.keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift h)))).maskKeepShares
          ⟨ι.undoFamilyA s (ι.keptGenA (ι.not_isMaskRefused_lift h)),
            InlineSite.isKeptSet_undoMask G s ι (ι.keptGenA (ι.not_isMaskRefused_lift h))⟩
          (ChangeRecord.reinstateKeepShares
            ((liftGraph G ι.blocks).restrictToKept ι.keptSet s
              (ι.keptGenA (ι.not_isMaskRefused_lift h)))
            (ChangeRecord.keptRestrictionRecord (liftGraph G ι.blocks) ι.keptSet s
              (ι.keptGenA (ι.not_isMaskRefused_lift h))) sr m')),
      none⟩
  gate := fun _ _ =>
    (restrictToKept_isPreconditioned_productive _ _
      (ι.keptGenA (ι.not_isMaskRefused_lift h))).2
  KeepStanding := fun γ _ γ' =>
    G.IsAdmissibleGrammar s γ ∧ (ι.stepA s (ι.not_isMaskRefused_lift h)).IsPositiveCharge γ'
  keep_safe := fun _ _ _ hk hm => ((ι.stepAIso s (ι.not_isMaskRefused_lift h)).pullShareRules_isSafe
    (ι.shareRules_isSafe hk.1 hm fun _ _ => hk.2 _ _)).1
  LawStanding := fun γ _ γ' =>
    G.IsAdmissibleGrammar s γ ∧ (ι.stepA s (ι.not_isMaskRefused_lift h)).IsPositiveCharge γ'
  law_safe := fun _ _ _ hk hm => ((ι.stepAIso s (ι.not_isMaskRefused_lift h)).pullShareRules_isSafe
    (ι.shareRules_isSafe hk.1 hm fun _ _ => hk.2 _ _)).2
  altered := {ι.rule} ∪ Finset.univ.filter fun R =>
    R ∉ (liftGraph G ι.blocks).keptReachSet ι.keptSet s (ι.keptGenA (ι.not_isMaskRefused_lift h))

end Skeleton

namespace ChangeRecord

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
open scoped Classical in
/-- **An unmask as a recorded change.** The unmask of the mask of `G₀` by the kept set `A`, from
the masked grammar `G₀.maskSub A` by the mask's record, its offer reading the mask's share record
written at the share vector `m₀` of `G₀`: every rule carries itself; its inverse, the remask of the
restored productions, reads no record and returns the masked grammar along `remaskSkeletonIso`;
its offer is the unmask's (`unmaskShareRules`) and the inverse's offer the remask's
(`maskShareRules` at the kept productions); it needs no standing hypothesis;
its altered rules are the rules regaining a production. -/
noncomputable def unmaskRecorded (G₀ : Skeleton V) (s : V) (A : G₀.KeptSet)
    (m₀ : G₀.ProdFun) (hm₀ : G₀.IsShareVector m₀) :
    RecordedChange (G₀.maskSub A) s (unmask (G₀.maskSub A) (maskRecord G₀ A)) s
      ((unmask (G₀.maskSub A) (maskRecord G₀ A)).maskSub ⟨fun R =>
        Finset.univ.filter fun p : (unmask (G₀.maskSub A) (maskRecord G₀ A)).Production R
            => p.isLeft,
        isKeptSet_unmask_isLeft _ _⟩)
      s Unit Unit where
  origin := some
  newRuleStart := 0
  derivMap := none
  record := ()
  inverse := fun _ => ((unmask (G₀.maskSub A) (maskRecord G₀ A)).maskSub ⟨fun R =>
    Finset.univ.filter fun p : (unmask (G₀.maskSub A) (maskRecord G₀ A)).Production R => p.isLeft,
      isKeptSet_unmask_isLeft _ _⟩, s)
  inverse_spec := rfl
  undo := remaskSkeletonIso (G₀.maskSub A) (maskRecord G₀ A)
    s
  shareRecord := fun _ _ => ()
  offer := fun _ _ m => unmaskShareRules (G₀.maskSub A) (maskRecord G₀ A)
    (maskShareRecord G₀ A m₀) m
  undoOffer := fun _ γ'' γ' m' => (unmask (G₀.maskSub A) (maskRecord G₀ A)).maskShareRules
    ⟨fun R => Finset.univ.filter fun p : (unmask (G₀.maskSub A) (maskRecord G₀ A)).Production R =>
      p.isLeft, isKeptSet_unmask_isLeft _ _⟩
    γ'' γ' m'
  gate := fun _ hp => unmask_productive (maskRecord G₀ A) hp
  KeepStanding := fun _ _ _ => True
  keep_safe := fun _ _ _ _ hm => (unmaskShareRules_maskRecord_isSafe G₀ A hm₀ hm).1
  LawStanding := fun _ _ _ => True
  law_safe := fun _ _ _ _ hm => (unmaskShareRules_maskRecord_isSafe G₀ A hm₀ hm).2
  altered := Finset.univ.filter fun R => A R ≠ Finset.univ

/-! ### The remask of a reinstated restriction along a kept family -/

open scoped Classical in
/-- **The family the restored productions of a reinstated restriction read in `G`**: at a rule of
the restriction along `K` at `s`, its kept productive productions; at every other rule, all its
productions. Here the start `s` derives within the kept family `K`. -/
noncomputable def keptReachFamily (G : Skeleton V) (K : ∀ R, Finset (G.Production R)) (s : V)
    (hs : G.IsMaskProductive K s) (R : V) : Finset (G.Production R) :=
  if R ∈ G.keptReachSet K s hs then G.keptProductiveMask K R else Finset.univ

/-- A rule of the restriction along `K` at `s` derives within `keptReachFamily`. Here the start `s`
derives within the kept family `K`. -/
theorem isMaskProductive_keptReachFamily (G : Skeleton V) (K : ∀ R, Finset (G.Production R))
    (s : V) (hs : G.IsMaskProductive K s) {R : V} (hR : R ∈ G.keptReachSet K s hs) :
    G.IsMaskProductive (keptReachFamily G K s hs) R := by
  have key : ∀ R, G.IsMaskProductive K R → R ∈ G.keptReachSet K s hs →
      G.IsMaskProductive (keptReachFamily G K s hs) R := by
    intro R hK
    induction hK with
    | @step R p hp h ih =>
      intro hR
      have hpm : p ∈ G.keptProductiveMask K R := (G.mem_keptProductiveMask K).2 ⟨hp, h⟩
      refine .step p ?_ fun S hS => ih S hS ?_
      · rw [keptReachFamily, if_pos hR]
        exact hpm
      · exact (G.mem_keptReachSet K hs).2 (((G.mem_keptReachSet K hs).1 hR).step p hpm hS)
  exact key R (G.isMaskProductive_of_mem_keptReachSet K hs hR) hR

/-- At a rule of the restriction along `K` at `s`, the kept productive productions of
`keptReachFamily` are those of `K`. Here the start `s` derives within the kept family `K`. -/
theorem mem_keptProductiveMask_keptReachFamily (G : Skeleton V)
    (K : ∀ R, Finset (G.Production R)) (s : V) (hs : G.IsMaskProductive K s) {R : V}
    (hR : R ∈ G.keptReachSet K s hs) (p : G.Production R) :
    p ∈ G.keptProductiveMask (keptReachFamily G K s hs) R ↔ p ∈ G.keptProductiveMask K R := by
  have hK : keptReachFamily G K s hs R = G.keptProductiveMask K R := by
    rw [keptReachFamily, if_pos hR]
  rw [G.mem_keptProductiveMask (keptReachFamily G K s hs), hK]
  refine ⟨And.left, fun hp => ⟨hp, fun S hS => isMaskProductive_keptReachFamily G K s hs ?_⟩⟩
  exact (G.mem_keptReachSet K hs).2 (((G.mem_keptReachSet K hs).1 hR).step p hp hS)

/-- The restriction along `keptReachFamily` at `s` has the rules of the restriction along `K`. Here
the start `s` derives within the kept family `K`. -/
theorem mem_keptReachSet_keptReachFamily (G : Skeleton V) (K : ∀ R, Finset (G.Production R))
    (s : V) (hs : G.IsMaskProductive K s) (R : V) :
    R ∈ G.keptReachSet (keptReachFamily G K s hs) s
        (isMaskProductive_keptReachFamily G K s hs (G.keptStart K s hs).2) ↔
      R ∈ G.keptReachSet K s hs := by
  rw [G.mem_keptReachSet, G.mem_keptReachSet]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | step _ q hq hm ih =>
      exact ih.step q ((mem_keptProductiveMask_keptReachFamily G K s hs
        ((G.mem_keptReachSet K hs).2 ih) q).1 hq) hm
  · intro h
    induction h with
    | refl => exact .refl
    | step h' q hq hm ih =>
      exact ih.step q ((mem_keptProductiveMask_keptReachFamily G K s hs
        ((G.mem_keptReachSet K hs).2 h') q).2 hq) hm

open scoped Classical in
/-- **The reinstatement of a restriction along `K` carries its restored (`Sum.inl`) productions onto
`keptReachFamily`**: through `reinstateKeptRestrictionSkeletonIso`, a production of the reinstated
skeleton is a restored one exactly when its production of `G` lies in `keptReachFamily`. Here the
start `s` derives within the kept family `K`. -/
theorem mem_keptReachFamily_reinstate (G : Skeleton V) (K : ∀ R, Finset (G.Production R))
    (s : V) (hs : G.IsMaskProductive K s)
    (x : {R : V // R ∈ G.keptReachSet K s hs} ⊕ {R : V // R ∉ G.keptReachSet K s hs})
    (p : (reinstate (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)).Production x) :
    (reinstateKeptRestrictionSkeletonIso G K s hs).productionEquiv x p ∈
        keptReachFamily G K s hs ((reinstateKeptRestrictionSkeletonIso G K s hs).ruleEquiv x) ↔
      p ∈ Finset.univ.filter fun p : (reinstate (G.restrictToKept K s hs)
        (keptRestrictionRecord G K s hs)).Production x => p.isLeft := by
  rcases x with R | R <;> rcases p with p | d
  · refine ⟨fun _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, fun _ => ?_⟩
    change p.1 ∈ keptReachFamily G K s hs R.1
    rw [keptReachFamily, if_pos R.2]
    exact p.2
  · refine ⟨fun hd => absurd ?_ d.2, fun hd => absurd (Finset.mem_filter.1 hd).2 Bool.false_ne_true⟩
    change d.1 ∈ keptReachFamily G K s hs R.1 at hd
    rwa [keptReachFamily, if_pos R.2] at hd
  · refine ⟨fun _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, fun _ => ?_⟩
    change p ∈ keptReachFamily G K s hs R.1
    rw [keptReachFamily, if_neg R.2]
    exact Finset.mem_univ _
  · exact PEmpty.elim d

open scoped Classical in
/-- **The start of a reinstated restriction along `K` derives within the restored productions**, as
`s` derives within `keptReachFamily` in `G`. Here the start `s` derives within the kept family `K`.
-/
theorem isMaskProductive_reinstate_isLeft (G : Skeleton V) (K : ∀ R, Finset (G.Production R))
    (s : V) (hs : G.IsMaskProductive K s) :
    (reinstate (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)).IsMaskProductive
      (fun x => Finset.univ.filter fun p : (reinstate (G.restrictToKept K s hs)
        (keptRestrictionRecord G K s hs)).Production x => p.isLeft)
      (Sum.inl (G.keptStart K s hs)) :=
  (reinstateKeptRestrictionSkeletonIso G K s hs).isMaskProductive_of_map
    (mem_keptReachFamily_reinstate G K s hs)
    (isMaskProductive_keptReachFamily G K s hs (G.keptStart K s hs).2)

/-- **The restriction of `G` to the rules `A` with the productions `M`**: the rules of a set `A`,
each with its productions in `M` (at least one at each rule of `A`), their multiplicities at the
rules of `A` and their costs; a reference to a rule outside `A` is dropped. The restriction along a
kept family (`Skeleton.restrictToKept`) is the one at its rules and its kept productive productions.
-/
noncomputable def restrictToFamily (G : Skeleton V) (A : Finset V)
    (M : ∀ R, Finset (G.Production R)) (hM : ∀ R ∈ A, (M R).Nonempty) :
    Skeleton {R : V // R ∈ A} where
  Production R := {p : G.Production R.1 // p ∈ M R.1}
  eFin R := FinsetCoe.fintype (M R.1)
  nonempty R := (hM R.1 R.2).to_subtype
  mult R p S := G.mult R.1 p.1 S.1
  cost R p := G.cost R.1 p.1
  cost_nonneg R p := G.cost_nonneg R.1 p.1

/-- **Two restrictions with the same rules and, at each of them, the same productions are one
skeleton up to renaming**: every rule and every production goes to itself, start to start. -/
noncomputable def restrictToFamilySkeletonIso (G : Skeleton V) {A A' : Finset V}
    {M M' : ∀ R, Finset (G.Production R)} (hM : ∀ R ∈ A, (M R).Nonempty)
    (hM' : ∀ R ∈ A', (M' R).Nonempty) (hA : ∀ R, R ∈ A' ↔ R ∈ A)
    (hp : ∀ R ∈ A, ∀ p, p ∈ M' R ↔ p ∈ M R) {s : V} (hs : s ∈ A) (hs' : s ∈ A') :
    (restrictToFamily G A M hM).SkeletonIso (restrictToFamily G A' M' hM') ⟨s, hs⟩ ⟨s, hs'⟩ where
  ruleEquiv :=
    { toFun := fun R => ⟨R.1, (hA R.1).2 R.2⟩
      invFun := fun R => ⟨R.1, (hA R.1).1 R.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ruleEquiv_start := rfl
  productionEquiv R :=
    { toFun := fun p => ⟨p.1, (hp R.1 R.2 p.1).2 p.2⟩
      invFun := fun p => ⟨p.1, (hp R.1 R.2 p.1).1 p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

/-- **The restriction along `K` at `s` is the restriction along `keptReachFamily` at `s`**, rule to
rule and production to production: the two have the same rules and, at each, the same kept
productive productions. Here the start `s` derives within the kept family `K`. -/
noncomputable def keptReachFamilySkeletonIso (G : Skeleton V) (K : ∀ R, Finset (G.Production R))
    (s : V) (hs : G.IsMaskProductive K s) :
    (G.restrictToKept K s hs).SkeletonIso
      (G.restrictToKept (keptReachFamily G K s hs) s
        (isMaskProductive_keptReachFamily G K s hs (G.keptStart K s hs).2))
      (G.keptStart K s hs)
      (G.keptStart (keptReachFamily G K s hs) s
        (isMaskProductive_keptReachFamily G K s hs (G.keptStart K s hs).2)) :=
  restrictToFamilySkeletonIso G
    (fun R hR => Finset.nonempty_coe_sort.1 (G.restrictToKept_prod_nonempty K s hs ⟨R, hR⟩))
    (fun R hR => Finset.nonempty_coe_sort.1
      (G.restrictToKept_prod_nonempty (keptReachFamily G K s hs) s
        (isMaskProductive_keptReachFamily G K s hs (G.keptStart K s hs).2) ⟨R, hR⟩))
    (mem_keptReachSet_keptReachFamily G K s hs)
    (fun _ hR p => mem_keptProductiveMask_keptReachFamily G K s hs hR p) _ _

open scoped Classical in
/-- **The remask of a reinstated restriction returns the restriction**: for every `G`, kept family
`K` and start `s` deriving within `K`, the restriction along `K` at `s` is, up to renaming and
start to start, the restriction of its reinstatement (by its own record) along the restored
(`Sum.inl`) productions at the reinstated start. Through `reinstateKeptRestrictionSkeletonIso` the
restored productions are `keptReachFamily` (the kept productive productions at a surviving rule,
everything at a deleted one), whose restriction at `s` is the restriction along `K`. For the mask
as one step (`Skeleton.maskStep`) it is the isomorphism of the mask with the remask of its
reinstatement. -/
noncomputable def remaskKeptRestrictionSkeletonIso (G : Skeleton V)
    (K : ∀ R, Finset (G.Production R)) (s : V) (hs : G.IsMaskProductive K s) :
    (G.restrictToKept K s hs).SkeletonIso
      ((reinstate (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)).restrictToKept
        (fun x => Finset.univ.filter fun p : (reinstate (G.restrictToKept K s hs)
          (keptRestrictionRecord G K s hs)).Production x => p.isLeft)
        (Sum.inl (G.keptStart K s hs)) (isMaskProductive_reinstate_isLeft G K s hs))
      (G.keptStart K s hs)
      ((reinstate (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)).keptStart
        (fun x => Finset.univ.filter fun p : (reinstate (G.restrictToKept K s hs)
          (keptRestrictionRecord G K s hs)).Production x => p.isLeft)
        (Sum.inl (G.keptStart K s hs)) (isMaskProductive_reinstate_isLeft G K s hs)) :=
  (keptReachFamilySkeletonIso G K s hs).trans
    ((reinstateKeptRestrictionSkeletonIso G K s hs).restrictToKept
      (mem_keptReachFamily_reinstate G K s hs) (isMaskProductive_reinstate_isLeft G K s hs)).symm

open scoped Classical in
/-- The remask isomorphism of a reinstated restriction (`remaskKeptRestrictionSkeletonIso`) sends a
rule `x` of the restriction to the rule `Sum.inl x`. Here the start `s` derives within the kept
family `K`. -/
theorem remaskKeptRestrictionSkeletonIso_ruleEquiv (G : Skeleton V)
    (K : ∀ R, Finset (G.Production R)) (s : V) (hs : G.IsMaskProductive K s)
    (x : {R : V // R ∈ G.keptReachSet K s hs}) :
    ((remaskKeptRestrictionSkeletonIso G K s hs).ruleEquiv x).1 = Sum.inl x := by
  have key : ∀ {W : Type} [Fintype W] {H : Skeleton W} {t : W} {K' : ∀ R, Finset (H.Production R)}
      (e : H.SkeletonIso G t s) {M : ∀ R, Finset (G.Production R)}
      (hK : ∀ R p, e.productionEquiv R p ∈ M (e.ruleEquiv R) ↔ p ∈ K' R)
      (ht : H.IsMaskProductive K' t) (y), ((e.restrictToKept hK ht).symm.ruleEquiv y).1 =
        e.ruleEquiv.symm y.1 := by intros; rfl
  exact (key (reinstateKeptRestrictionSkeletonIso G K s hs) (mem_keptReachFamily_reinstate G K s hs)
    (isMaskProductive_reinstate_isLeft G K s hs) _).trans
      ((reinstateKeptRestrictionSkeletonIso G K s hs).ruleEquiv.symm_apply_eq.2 rfl)

end ChangeRecord

namespace MaskOrphanRecord

open Skeleton ChangeRecord

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### The remask of the mask as one step -/

open scoped Classical in
/-- **A production of the reinstated mask is a restored (`Sum.inl`) one exactly when its
production of `G` lies in `keptReachFamily`**: for the mask as one step of `G` by the plain family
`K` at `s` (`Skeleton.maskStep`, formed when the mask is not refused) and its record
(`ChangeRecord.maskStepRecord`), through `reinstateKeptRestrictionSkeletonIso` — at a surviving
rule the kept productive productions of `K`, at a pruned rule every production. It is
`ChangeRecord.mem_keptReachFamily_reinstate` at the mask's formation. -/
theorem mem_remask_iff (G : Skeleton V) (K : ∀ R, Finset (G.Production R)) (s : V)
    (h : ¬ G.IsMaskRefused K s)
    (x : {R : V // R ∈ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h)} ⊕
      {R : V // R ∉ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h)})
    (e : (reinstate (G.maskStep K s h) (maskStepRecord G K s h)).Production x) :
    e ∈ (Finset.univ.filter fun p : (reinstate (G.maskStep K s h)
        (maskStepRecord G K s h)).Production x => p.isLeft) ↔
      (reinstateKeptRestrictionSkeletonIso G K s
          (G.isMaskProductive_of_not_isMaskRefused K h)).productionEquiv x e ∈
        keptReachFamily G K s (G.isMaskProductive_of_not_isMaskRefused K h)
          ((reinstateKeptRestrictionSkeletonIso G K s
            (G.isMaskProductive_of_not_isMaskRefused K h)).ruleEquiv x) :=
  (mem_keptReachFamily_reinstate G K s (G.isMaskProductive_of_not_isMaskRefused K h) x e).symm

open scoped Classical in
/-- **A rule of the reinstated mask is reached in its remask exactly when its rule of `G` is a
rule of the mask**: for the mask as one step of `G` by the plain family `K` at `s` (formed when
the mask is not refused), a rule of its reinstatement lies in the restriction along the restored
(`Sum.inl`) productions at the reinstated start exactly when its rule of `G`
(through `reinstateKeptRestrictionSkeletonIso`) lies in the restriction along `K` at `s`, so the
pruned rules are pruned again. -/
theorem mem_reachSet_remask_iff (G : Skeleton V) (K : ∀ R, Finset (G.Production R)) (s : V)
    (h : ¬ G.IsMaskRefused K s)
    (y : {R : V // R ∈ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h)} ⊕
      {R : V // R ∉ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h)}) :
    y ∈ (reinstate (G.maskStep K s h) (maskStepRecord G K s h)).keptReachSet
        (fun x => Finset.univ.filter fun p : (reinstate (G.maskStep K s h)
          (maskStepRecord G K s h)).Production x => p.isLeft)
        (Sum.inl (G.keptStart K s (G.isMaskProductive_of_not_isMaskRefused K h)))
        (isMaskProductive_reinstate_isLeft G K s
          (G.isMaskProductive_of_not_isMaskRefused K h)) ↔
      (reinstateKeptRestrictionSkeletonIso G K s
          (G.isMaskProductive_of_not_isMaskRefused K h)).ruleEquiv y ∈
        G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h) :=
  ((reinstateKeptRestrictionSkeletonIso G K s
      (G.isMaskProductive_of_not_isMaskRefused K h)).mem_keptReachSet_map
    (mem_keptReachFamily_reinstate G K s (G.isMaskProductive_of_not_isMaskRefused K h))
    (isMaskProductive_reinstate_isLeft G K s (G.isMaskProductive_of_not_isMaskRefused K h))
    y).symm.trans
    (mem_keptReachSet_keptReachFamily G K s (G.isMaskProductive_of_not_isMaskRefused K h) _)

open scoped Classical in
/-- **The remask of the reinstated mask returns the mask**: for the mask as one step of `G` by the
plain family `K` at `s` (`Skeleton.maskStep`, formed when the mask is not refused), reinstating
the rules and productions it dropped by its own record (`ChangeRecord.maskStepRecord`) and
restricting back along the restored (`Sum.inl`) productions at the reinstated start returns the
mask's output up to renaming, start to start, each rule `x` going to `Sum.inl x`. It is
`ChangeRecord.remaskKeptRestrictionSkeletonIso` at the mask's formation. -/
noncomputable def remaskOrphanSkeletonIso (G : Skeleton V) (K : ∀ R, Finset (G.Production R))
    (s : V) (h : ¬ G.IsMaskRefused K s) :
    (G.maskStep K s h).SkeletonIso
      ((reinstate (G.maskStep K s h) (maskStepRecord G K s h)).restrictToKept
        (fun x => Finset.univ.filter fun p : (reinstate (G.maskStep K s h)
          (maskStepRecord G K s h)).Production x => p.isLeft)
        (Sum.inl (G.keptStart K s (G.isMaskProductive_of_not_isMaskRefused K h)))
        (isMaskProductive_reinstate_isLeft G K s
          (G.isMaskProductive_of_not_isMaskRefused K h)))
      (G.keptStart K s (G.isMaskProductive_of_not_isMaskRefused K h))
      ((reinstate (G.maskStep K s h) (maskStepRecord G K s h)).keptStart
        (fun x => Finset.univ.filter fun p : (reinstate (G.maskStep K s h)
          (maskStepRecord G K s h)).Production x => p.isLeft)
        (Sum.inl (G.keptStart K s (G.isMaskProductive_of_not_isMaskRefused K h)))
        (isMaskProductive_reinstate_isLeft G K s
          (G.isMaskProductive_of_not_isMaskRefused K h))) :=
  remaskKeptRestrictionSkeletonIso G K s (G.isMaskProductive_of_not_isMaskRefused K h)

open scoped Classical in
/-- The remask isomorphism of the mask as one step (`Skeleton.maskStep`, formed when the mask is not
refused) sends a rule `x` of the mask to `Sum.inl x`
(`ChangeRecord.remaskKeptRestrictionSkeletonIso_ruleEquiv` at the mask's formation). -/
theorem remaskOrphanSkeletonIso_ruleEquiv (G : Skeleton V) (K : ∀ R, Finset (G.Production R))
    (s : V) (h : ¬ G.IsMaskRefused K s)
    (x : {R : V // R ∈ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h)}) :
    ((remaskOrphanSkeletonIso G K s h).ruleEquiv x).1 = Sum.inl x :=
  remaskKeptRestrictionSkeletonIso_ruleEquiv G K s (G.isMaskProductive_of_not_isMaskRefused K h) x

/-! ### The unmask with orphans -/

open scoped Classical in
/-- **An unmask with orphans as a recorded change.** The reinstatement, by the mask's record
(`ChangeRecord.maskStepRecord`), of the mask as one step of a productive `G₀` by the
kept family `K` at `s` (`Skeleton.maskStep`, formed when the mask is not refused), from the mask's
output, its offer reading the mask's share record (`keptRestrictionShareRecord`) written at the
share vector `m₀` of `G₀`: a surviving rule carries itself and a reinstated rule is new; its
inverse, the remask of the restored (`Sum.inl`) productions as the restriction along them at the
start, reads no record and returns the mask's output along
`ChangeRecord.remaskKeptRestrictionSkeletonIso`; its offer is the reinstatement's
(`reinstateShareRules`) and the inverse's offer the remask's (`maskShareRulesAt` at the restored
productions); it needs no standing hypothesis; its altered rules are the survivors regaining a
production (those where a production of `G₀` is not kept productive). -/
noncomputable def unmaskOrphansRecorded (G₀ : Skeleton V) (s : V)
    (K : ∀ R, Finset (G₀.Production R)) (h : ¬ G₀.IsMaskRefused K s)
    (hp₀ : G₀.Productive) (m₀ : G₀.ProdFun) (hm₀ : G₀.IsShareVector m₀) :
    RecordedChange (G₀.maskStep K s h)
      (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h))
      (reinstate (G₀.maskStep K s h) (maskStepRecord G₀ K s h))
      (Sum.inl (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h)))
      ((reinstate (G₀.maskStep K s h) (maskStepRecord G₀ K s h)).restrictToKept
        (fun x => Finset.univ.filter fun p : (reinstate (G₀.maskStep K s h)
          (maskStepRecord G₀ K s h)).Production x => p.isLeft)
        (Sum.inl (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h)))
        (isMaskProductive_reinstate_isLeft G₀ K s
          (G₀.isMaskProductive_of_not_isMaskRefused K h)))
      ((reinstate (G₀.maskStep K s h) (maskStepRecord G₀ K s h)).keptStart
        (fun x => Finset.univ.filter fun p : (reinstate (G₀.maskStep K s h)
          (maskStepRecord G₀ K s h)).Production x => p.isLeft)
        (Sum.inl (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h)))
        (isMaskProductive_reinstate_isLeft G₀ K s
          (G₀.isMaskProductive_of_not_isMaskRefused K h)))
      Unit Unit where
  origin := Sum.elim some fun _ => none
  newRuleStart := 0
  derivMap := none
  record := ()
  inverse := fun _ =>
    ((reinstate (G₀.maskStep K s h) (maskStepRecord G₀ K s h)).restrictToKept
        (fun x => Finset.univ.filter fun p : (reinstate (G₀.maskStep K s h)
          (maskStepRecord G₀ K s h)).Production x => p.isLeft)
        (Sum.inl (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h)))
        (isMaskProductive_reinstate_isLeft G₀ K s
          (G₀.isMaskProductive_of_not_isMaskRefused K h)),
      (reinstate (G₀.maskStep K s h) (maskStepRecord G₀ K s h)).keptStart
        (fun x => Finset.univ.filter fun p : (reinstate (G₀.maskStep K s h)
          (maskStepRecord G₀ K s h)).Production x => p.isLeft)
        (Sum.inl (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h)))
        (isMaskProductive_reinstate_isLeft G₀ K s
          (G₀.isMaskProductive_of_not_isMaskRefused K h)))
  inverse_spec := rfl
  undo := remaskKeptRestrictionSkeletonIso G₀ K s (G₀.isMaskProductive_of_not_isMaskRefused K h)
  shareRecord := fun _ _ => ()
  offer := fun _ _ m => reinstateShareRules (G₀.maskStep K s h) (maskStepRecord G₀ K s h)
    (keptRestrictionShareRecord G₀ K s (G₀.isMaskProductive_of_not_isMaskRefused K h) m₀) m
  undoOffer := fun _ γ'' γ' m' =>
    (reinstate (G₀.maskStep K s h) (maskStepRecord G₀ K s h)).maskShareRulesAt
      (Sum.inl (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h)))
      (fun x => Finset.univ.filter fun p : (reinstate (G₀.maskStep K s h)
        (maskStepRecord G₀ K s h)).Production x => p.isLeft)
      (isMaskProductive_reinstate_isLeft G₀ K s (G₀.isMaskProductive_of_not_isMaskRefused K h))
      γ'' γ' m'
  gate := fun _ _ =>
    productive_of_skeletonIso (reinstateKeptRestrictionSkeletonIso G₀ K s
      (G₀.isMaskProductive_of_not_isMaskRefused K h)) hp₀
  KeepStanding := fun _ _ _ => True
  keep_safe := fun _ _ _ _ hm => (reinstateShareRules_maskOrphanRecord_isSafe G₀ K s
    (G₀.isMaskProductive_of_not_isMaskRefused K h) hm₀ hm).1
  LawStanding := fun _ _ _ => True
  law_safe := fun _ _ _ _ hm => (reinstateShareRules_maskOrphanRecord_isSafe G₀ K s
    (G₀.isMaskProductive_of_not_isMaskRefused K h) hm₀ hm).2
  altered := Finset.univ.filter fun x => G₀.keptProductiveMask K x.1 ≠ Finset.univ

end MaskOrphanRecord

end PricedGrammars

end NamedChanges

section MaskUnionCompose

namespace PricedGrammars

namespace Skeleton

section Mask

variable {V : Type} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **The mask as one step, as a recorded change**: the restriction along the kept family `K` at `s`
(`Skeleton.maskStep`), where the mask is not refused. Its record is the mask's
(`ChangeRecord.maskStepRecord`), its inverse the reinstatement at every record, its return the
reinstatement isomorphism reversed, its share record the restriction's, its offer
`maskShareRulesAt`; its gate holds outright (the restriction is productive). -/
noncomputable def maskRecorded (G : Skeleton V) (s : V) (K : ∀ R, Finset (G.Production R))
    (h : ¬ G.IsMaskRefused K s) :
    RecordedChange G s (G.maskStep K s h)
      (G.keptStart K s (G.isMaskProductive_of_not_isMaskRefused K h))
      (ChangeRecord.reinstate (G.maskStep K s h) (ChangeRecord.maskStepRecord G K s h))
      (Sum.inl (G.keptStart K s (G.isMaskProductive_of_not_isMaskRefused K h)))
      (ChangeRecord.RestrictionRecord (G.maskStep K s h)
        {R // R ∉ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h)})
      (ChangeRecord.RestrictionShareRecord (ChangeRecord.maskStepRecord G K s h)) where
  origin := fun x => some x.1
  newRuleStart := 0
  derivMap := none
  record := ChangeRecord.maskStepRecord G K s h
  inverse := fun r => (ChangeRecord.reinstate (G.maskStep K s h) r,
    Sum.inl (G.keptStart K s (G.isMaskProductive_of_not_isMaskRefused K h)))
  inverse_spec := rfl
  undo := (ChangeRecord.reinstateKeptRestrictionSkeletonIso G K s
    (G.isMaskProductive_of_not_isMaskRefused K h)).symm
  shareRecord := fun _ m => ChangeRecord.keptRestrictionShareRecord G K s
    (G.isMaskProductive_of_not_isMaskRefused K h) m
  offer := fun γ' γ m =>
    G.maskShareRulesAt s K (G.isMaskProductive_of_not_isMaskRefused K h) γ' γ m
  undoOffer := fun sr _ _ m' => ChangeRecord.reinstateShareRules (G.maskStep K s h)
    (ChangeRecord.maskStepRecord G K s h) sr m'
  gate := fun _ _ =>
    (restrictToKept_isPreconditioned_productive G K
      (G.isMaskProductive_of_not_isMaskRefused K h)).2
  KeepStanding := fun _ _ _ => True
  keep_safe := by
    rintro γ m γ' - hm k ⟨⟩
    exact isShareVector_maskKeepSharesAt s K (G.isMaskProductive_of_not_isMaskRefused K h) hm.1
  LawStanding := fun γ _ γ' => G.IsAdmissibleGrammar s γ ∧
    (G.maskStep K s h).IsPositiveCharge γ'
  law_safe := fun _ _ _ hγ hm => (maskShareRulesAt_isSafe hγ.1.productive
    hγ.1.charge_pos hm s K (G.isMaskProductive_of_not_isMaskRefused K h) hγ.2).2
  altered := Finset.univ.filter (fun R => K R ≠ Finset.univ) ∪
    Finset.univ.filter fun R =>
      R ∉ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h)

open scoped Classical in
/-- **The mask as one step is a recorded change** whose fields are the mask's objects: every
surviving rule carries itself, the record is the mask's (`ChangeRecord.maskStepRecord`), the inverse
is the reinstatement at every record, the return is the reinstatement isomorphism reversed, the
offer, share record and inverse's offer are the mask's and the reinstatement's, its standing
hypotheses hold where `G` is admissible at the old charge and the new charge is positive, and its
altered rules are those losing a production and those the restriction prunes — for every kept family
`K` at which the mask is not refused. -/
theorem maskRecorded_reading (G : Skeleton V)
    (s : V) (K : ∀ R, Finset (G.Production R)) (h : ¬ G.IsMaskRefused K s) :
    ∃ C : RecordedChange G s (G.maskStep K s h)
        (G.keptStart K s (G.isMaskProductive_of_not_isMaskRefused K h))
        (ChangeRecord.reinstate (G.maskStep K s h) (ChangeRecord.maskStepRecord G K s h))
        (Sum.inl (G.keptStart K s (G.isMaskProductive_of_not_isMaskRefused K h)))
        (ChangeRecord.RestrictionRecord (G.maskStep K s h)
          {R // R ∉ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h)})
        (ChangeRecord.RestrictionShareRecord (ChangeRecord.maskStepRecord G K s h)),
      C.origin = (fun x => some x.1) ∧
      C.record = ChangeRecord.maskStepRecord G K s h ∧
      (∀ r, C.inverse r = (ChangeRecord.reinstate (G.maskStep K s h) r,
        Sum.inl (G.keptStart K s (G.isMaskProductive_of_not_isMaskRefused K h)))) ∧
      C.undo = (ChangeRecord.reinstateKeptRestrictionSkeletonIso G K s
        (G.isMaskProductive_of_not_isMaskRefused K h)).symm ∧
      (∀ γ' γ m, C.offer γ' γ m =
        G.maskShareRulesAt s K (G.isMaskProductive_of_not_isMaskRefused K h) γ' γ m) ∧
      (∀ γ m, C.shareRecord γ m = ChangeRecord.keptRestrictionShareRecord G K s
        (G.isMaskProductive_of_not_isMaskRefused K h) m) ∧
      (∀ sr γ'' γ' m', C.undoOffer sr γ'' γ' m' =
        ChangeRecord.reinstateShareRules (G.maskStep K s h)
          (ChangeRecord.maskStepRecord G K s h) sr m') ∧
      (∀ γ m γ', G.IsAdmissibleGrammar s γ → (G.maskStep K s h).IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = Finset.univ.filter (fun R => K R ≠ Finset.univ) ∪
        Finset.univ.filter fun R =>
          R ∉ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h) :=
  ⟨maskRecorded G s K h, rfl, rfl, fun _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ hadm hγ' => ⟨trivial, hadm, hγ'⟩, rfl⟩

open scoped Classical in
/-- **The restriction to the productive part at a productive start, as a recorded change.** -/
noncomputable def restrictionRecorded (G : Skeleton V) (s : V) (hs : G.IsProductive s) :
    RecordedChange G s (G.restrictToProductive s hs) (G.restrictStart s hs)
      (ChangeRecord.reinstate (G.restrictToProductive s hs) (ChangeRecord.restrictionRecord G s hs))
      (Sum.inl (G.restrictStart s hs))
      (ChangeRecord.RestrictionRecord (G.restrictToProductive s hs)
        {R // R ∉ G.productiveReachSet s hs})
      (ChangeRecord.RestrictionShareRecord (ChangeRecord.restrictionRecord G s hs)) where
  origin := fun x => some x.1
  newRuleStart := 0
  derivMap := none
  record := ChangeRecord.restrictionRecord G s hs
  inverse := fun r => (ChangeRecord.reinstate (G.restrictToProductive s hs) r,
    Sum.inl (G.restrictStart s hs))
  inverse_spec := rfl
  undo := (ChangeRecord.reinstateRestrictionSkeletonIso G s hs).symm
  shareRecord := fun _ m => ChangeRecord.restrictionShareRecord G s hs m
  offer := fun γ' γ m => G.restrictionShareRules s hs γ' γ m
  undoOffer := fun sr _ _ m' => ChangeRecord.reinstateShareRules (G.restrictToProductive s hs)
    (ChangeRecord.restrictionRecord G s hs) sr m'
  gate := fun _ _ =>
    (G.restrictToProductive_isPreconditioned_productive hs).2
  KeepStanding := fun _ _ _ => True
  keep_safe := by
    rintro γ m γ' - hm k ⟨⟩
    exact G.isShareVector_restrictionKeepShares s hs hm.1
  LawStanding := fun γ _ γ' => G.IsAdmissibleGrammar s γ ∧
    (G.restrictToProductive s hs).IsPositiveCharge γ'
  law_safe := fun _ _ _ h hm => (restrictionShareRules_isSafe h.1.productive
    h.1.charge_pos hm s hs h.2).2
  altered := Finset.univ.filter (fun R => G.productiveMask R ≠ Finset.univ) ∪
    Finset.univ.filter fun R => R ∉ G.productiveReachSet s hs

open scoped Classical in
/-- **The restriction to the productive part at a productive start is a recorded change** whose
fields are the restriction's objects: every surviving rule carries itself, the record is the
restriction record, the inverse is the reinstatement at every record, the return is
`ChangeRecord.reinstateRestrictionSkeletonIso` reversed, the offer is `restrictionShareRules`, the
share record is `ChangeRecord.restrictionShareRecord`, the inverse's offer is the reinstatement's,
its standing hypotheses hold where `G` is admissible at the old charge and the new charge is
positive, and its altered rules are those losing a production and those it prunes. -/
theorem restrictionRecorded_reading (G : Skeleton V) (s : V) (hs : G.IsProductive s) :
    ∃ C : RecordedChange G s (G.restrictToProductive s hs) (G.restrictStart s hs)
        (ChangeRecord.reinstate (G.restrictToProductive s hs)
          (ChangeRecord.restrictionRecord G s hs))
        (Sum.inl (G.restrictStart s hs))
        (ChangeRecord.RestrictionRecord (G.restrictToProductive s hs)
          {R // R ∉ G.productiveReachSet s hs})
        (ChangeRecord.RestrictionShareRecord (ChangeRecord.restrictionRecord G s hs)),
      C.origin = (fun x => some x.1) ∧
      C.record = ChangeRecord.restrictionRecord G s hs ∧
      (∀ r, C.inverse r = (ChangeRecord.reinstate (G.restrictToProductive s hs) r,
        Sum.inl (G.restrictStart s hs))) ∧
      C.undo = (ChangeRecord.reinstateRestrictionSkeletonIso G s hs).symm ∧
      (∀ γ' γ m, C.offer γ' γ m = G.restrictionShareRules s hs γ' γ m) ∧
      (∀ γ m, C.shareRecord γ m = ChangeRecord.restrictionShareRecord G s hs m) ∧
      (∀ sr γ'' γ' m', C.undoOffer sr γ'' γ' m' =
        ChangeRecord.reinstateShareRules (G.restrictToProductive s hs)
          (ChangeRecord.restrictionRecord G s hs) sr m') ∧
      (∀ γ m γ', G.IsAdmissibleGrammar s γ → (G.restrictToProductive s hs).IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = Finset.univ.filter (fun R => G.productiveMask R ≠ Finset.univ) ∪
        Finset.univ.filter fun R => R ∉ G.productiveReachSet s hs :=
  ⟨restrictionRecorded G s hs, rfl, rfl, fun _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ hadm hγ' => ⟨trivial, hadm, hγ'⟩, rfl⟩

end Mask

section Union

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : ι → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- **A union, read from the summand `i`, as a recorded change.** Here every summand is admissible
from its own start at its own charge and priced at a share vector, the start shares `m₀` and the
mixture weights `ν` are strictly positive, the start shares sum to the number of summands and the
mixture weights to one. -/
noncomputable def unionRecorded (Gs : ∀ i, Skeleton (V i)) (ss : ∀ i, V i)
    (γs ms : ∀ i, (Gs i).ProdFun) (hadm : ∀ i, (Gs i).IsAdmissibleGrammar (ss i) (γs i))
    (hm : ∀ i, (Gs i).IsShareVector (ms i)) (m₀ ν : ι → ℝ) (hm₀ : ∀ i, 0 < m₀ i)
    (hm₀s : ∑ i, m₀ i = Fintype.card ι) (hν : ∀ i, 0 < ν i) (hνs : ∑ i, ν i = 1) (i : ι) :
    RecordedChange (Gs i) (ss i) (unionGraph Gs ss) none
      (ChangeRecord.unionSummand (unionGraph Gs ss) i) (ss i) Unit Unit where
  origin := fun x => x.bind fun y => if h : y.1 = i then some (h ▸ y.2) else none
  newRuleStart := 0
  derivMap := none
  record := ()
  inverse := fun _ => (ChangeRecord.unionSummand (unionGraph Gs ss) i, ss i)
  inverse_spec := rfl
  undo := ChangeRecord.unionSummandSkeletonIso Gs ss i
  shareRecord := fun _ _ => ()
  offer := fun γ' γ m => unionShareRules Gs ss γ' (Function.update γs i γ)
    (Function.update ms i m) m₀ ν
  undoOffer := fun _ _ _ m' => ⟨some fun R p => m' (some ⟨i, R⟩) p, none⟩
  gate := fun _ _ => unionGraph_productive Gs ss fun j => (hadm j).productive
  KeepStanding := fun γ _ γ' => (Gs i).IsAdmissibleGrammar (ss i) γ ∧
    (unionGraph Gs ss).IsPositiveCharge γ'
  keep_safe := fun _ _ _ h hmi => (unionShareRules_isSafe Gs ss
    ((Function.forall_update_iff γs (p := fun j g => (Gs j).IsAdmissibleGrammar (ss j) g)).2
      ⟨h.1, fun j _ => hadm j⟩)
    ((Function.forall_update_iff ms (p := fun j g => (Gs j).IsShareVector g)).2
      ⟨hmi, fun j _ => hm j⟩) hm₀ hm₀s hν hνs h.2).1
  LawStanding := fun γ _ γ' => (Gs i).IsAdmissibleGrammar (ss i) γ ∧
    (unionGraph Gs ss).IsPositiveCharge γ'
  law_safe := fun _ _ _ h hmi => (unionShareRules_isSafe Gs ss
    ((Function.forall_update_iff γs (p := fun j g => (Gs j).IsAdmissibleGrammar (ss j) g)).2
      ⟨h.1, fun j _ => hadm j⟩)
    ((Function.forall_update_iff ms (p := fun j g => (Gs j).IsShareVector g)).2
      ⟨hmi, fun j _ => hm j⟩) hm₀ hm₀s hν hνs h.2).2
  altered := ∅

/-- **A union is a recorded change from each summand**: a rule of the summand `i` carries itself and
every other rule is new; the inverse selects the summand and returns it start to start; the offer is
`unionShareRules` with the summand at the old charge and shares; the inverse hands on at KEEP the
union's shares at the summand's rules; its standing hypotheses hold where the summand is admissible
at the old charge and the new charge is positive, and it alters no rule. Here every summand is
admissible from its own start at its own charge and priced at a share vector, the start shares `m₀`
and the mixture weights `ν` are strictly positive, the start shares sum to the number of summands
and the mixture weights to one. -/
theorem unionRecorded_reading (Gs : ∀ i, Skeleton (V i))
    (ss : ∀ i, V i) (γs ms : ∀ i, (Gs i).ProdFun)
    (hadm : ∀ i, (Gs i).IsAdmissibleGrammar (ss i) (γs i)) (hm : ∀ i, (Gs i).IsShareVector (ms i))
    (m₀ ν : ι → ℝ) (hm₀ : ∀ i, 0 < m₀ i) (hm₀s : ∑ i, m₀ i = Fintype.card ι)
    (hν : ∀ i, 0 < ν i) (hνs : ∑ i, ν i = 1) (i : ι) :
    ∃ C : RecordedChange (Gs i) (ss i) (unionGraph Gs ss) none
        (ChangeRecord.unionSummand (unionGraph Gs ss) i) (ss i) Unit Unit,
      C.origin = (fun x => x.bind fun y => if h : y.1 = i then some (h ▸ y.2) else none) ∧
      (∀ r, C.inverse r = (ChangeRecord.unionSummand (unionGraph Gs ss) i, ss i)) ∧
      C.undo = ChangeRecord.unionSummandSkeletonIso Gs ss i ∧
      (∀ γ' γ m, C.offer γ' γ m = unionShareRules Gs ss γ' (Function.update γs i γ)
        (Function.update ms i m) m₀ ν) ∧
      (∀ r γ'' γ' m', handOn (C.undoOffer r γ'' γ' m') .keep =
        some fun R p => m' (some ⟨i, R⟩) p) ∧
      (∀ γ m γ', (Gs i).IsAdmissibleGrammar (ss i) γ → (unionGraph Gs ss).IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = ∅ :=
  ⟨unionRecorded Gs ss γs ms hadm hm m₀ ν hm₀ hm₀s hν hνs i, rfl, fun _ => rfl, rfl,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ hadm' hγ' => ⟨⟨hadm', hγ'⟩, hadm', hγ'⟩, rfl⟩

end Union

section Compose

variable {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- **A composition, read from the first input, as a recorded change.** Here the second input `G₂`
is admissible from `s₂` at the charge `γ₂`, `m₂` is a share vector of `G₂`, and the rule `X` of the
first input `G₁`, at which `G₂` is composed, is not the start `s₁`. -/
noncomputable def composeRecorded (G₁ : Skeleton V₁) (s₁ X : V₁) (hX : s₁ ≠ X)
    (G₂ : Skeleton V₂) (s₂ : V₂) (γ₂ m₂ : G₂.ProdFun)
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂) (hm₂ : G₂.IsShareVector m₂) :
    RecordedChange G₁ s₁ (composeGraph G₁ X G₂ s₂) (composeStart X s₁ hX)
      (ChangeRecord.cutAt (composeGraph G₁ X G₂ s₂) (ChangeRecord.compositionRecord G₁ X G₂ s₂))
      (Sum.inl ⟨s₁, hX⟩)
      (ChangeRecord.CompositionRecord (composeGraph G₁ X G₂ s₂) {R // ¬ R ≠ X})
      ((R : {R // ¬ R ≠ X}) → (ChangeRecord.compositionRecord G₁ X G₂ s₂).Production R → ℝ) where
  origin := Sum.elim (fun R => some R.1) (fun _ => none)
  newRuleStart := 0
  derivMap := none
  record := ChangeRecord.compositionRecord G₁ X G₂ s₂
  inverse := fun r => (ChangeRecord.cutAt (composeGraph G₁ X G₂ s₂) r, Sum.inl ⟨s₁, hX⟩)
  inverse_spec := rfl
  undo := (ChangeRecord.cutAtComposeSkeletonIso G₁ X G₂ s₂ s₁ hX).symm
  shareRecord := fun _ m => ChangeRecord.compositionShareRecord G₁ X G₂ s₂ m
  offer := fun _ _ m => composeShareRules G₁ X G₂ s₂ m m₂
  undoOffer := fun sr _ _ m' => ChangeRecord.cutShareRules G₁ X G₂ s₂ m' sr
  gate := fun _ hp => composeGraph_productive G₁ X G₂ s₂ hp hadm₂.productive
  KeepStanding := fun _ _ _ => True
  keep_safe := fun _ _ _ _ hm => (composeShareRules_isSafe G₁ X G₂ s₂ hm hm₂).1
  LawStanding := fun _ _ _ => True
  law_safe := fun _ _ _ _ hm => (composeShareRules_isSafe G₁ X G₂ s₂ hm hm₂).2
  altered := {X}

/-- **A composition is a recorded change from its first input**: a rule of `G₁` other than `X`
carries itself and the rules of `G₂` are new; the record is the composition record, the inverse is
the cut at every record, the return is `ChangeRecord.cutAtComposeSkeletonIso` reversed, the offer is
`composeShareRules` at `G₂`'s shares, the share record and the inverse's offer are the composition's
and the cut's; its standing hypotheses hold, and it alters `X`. Here `G₂` is admissible from `s₂` at
the charge `γ₂`, `m₂` is a share vector and `X` is not the start `s₁`. -/
theorem composeRecorded_reading (G₁ : Skeleton V₁) (s₁ X : V₁) (hX : s₁ ≠ X)
    (G₂ : Skeleton V₂)
    (s₂ : V₂) (γ₂ m₂ : G₂.ProdFun) (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂)
    (hm₂ : G₂.IsShareVector m₂) :
    ∃ C : RecordedChange G₁ s₁ (composeGraph G₁ X G₂ s₂) (composeStart X s₁ hX)
        (ChangeRecord.cutAt (composeGraph G₁ X G₂ s₂) (ChangeRecord.compositionRecord G₁ X G₂ s₂))
        (Sum.inl ⟨s₁, hX⟩)
        (ChangeRecord.CompositionRecord (composeGraph G₁ X G₂ s₂) {R // ¬ R ≠ X})
        ((R : {R // ¬ R ≠ X}) → (ChangeRecord.compositionRecord G₁ X G₂ s₂).Production R → ℝ),
      C.origin = Sum.elim (fun R => some R.1) (fun _ => none) ∧
      C.record = ChangeRecord.compositionRecord G₁ X G₂ s₂ ∧
      (∀ r, C.inverse r = (ChangeRecord.cutAt (composeGraph G₁ X G₂ s₂) r, Sum.inl ⟨s₁, hX⟩)) ∧
      C.undo = (ChangeRecord.cutAtComposeSkeletonIso G₁ X G₂ s₂ s₁ hX).symm ∧
      (∀ γ' γ m, C.offer γ' γ m = composeShareRules G₁ X G₂ s₂ m m₂) ∧
      (∀ γ m, C.shareRecord γ m = ChangeRecord.compositionShareRecord G₁ X G₂ s₂ m) ∧
      (∀ sr γ'' γ' m', C.undoOffer sr γ'' γ' m' = ChangeRecord.cutShareRules G₁ X G₂ s₂ m' sr) ∧
      (∀ γ m γ', C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = {X} :=
  ⟨composeRecorded G₁ s₁ X hX G₂ s₂ γ₂ m₂ hadm₂ hm₂, rfl, rfl, fun _ => rfl, rfl,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ => ⟨trivial, trivial⟩, rfl⟩

end Compose

end Skeleton

end PricedGrammars

end MaskUnionCompose

section RestrictedComposition

namespace PricedGrammars

namespace Skeleton

section ComposeRestricted

variable {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

open scoped Classical in
/-- **The composition restricted to its productive part, as one recorded change returning `G₁`
itself.** Here the second input `G₂` is admissible from `s₂` at the charge `γ₂`, `m₂` is a share
vector of `G₂`, the rule `X` of the first input `G₁`, at which `G₂` is composed, is not the start
`s₁`, and the start of the composed grammar is productive. -/
noncomputable def composeRestrictedRecorded (G₁ : Skeleton V₁) (s₁ X : V₁) (hX : s₁ ≠ X)
    (G₂ : Skeleton V₂) (s₂ : V₂) (γ₂ m₂ : G₂.ProdFun)
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂) (hm₂ : G₂.IsShareVector m₂)
    (hs : (composeGraph G₁ X G₂ s₂).IsProductive (composeStart X s₁ hX)) :
    RecordedChange G₁ s₁
      ((composeGraph G₁ X G₂ s₂).restrictToProductive (composeStart X s₁ hX) hs)
      ((composeGraph G₁ X G₂ s₂).restrictStart (composeStart X s₁ hX) hs) G₁ s₁
      (ChangeRecord.RestrictionRecord
          ((composeGraph G₁ X G₂ s₂).restrictToProductive (composeStart X s₁ hX) hs)
          {R // R ∉ (composeGraph G₁ X G₂ s₂).productiveReachSet
            (composeStart X s₁ hX) hs} ×
        ChangeRecord.CompositionRecord (composeGraph G₁ X G₂ s₂) {R // ¬ R ≠ X})
      (ChangeRecord.RestrictionShareRecord
          (ChangeRecord.restrictionRecord (composeGraph G₁ X G₂ s₂) (composeStart X s₁ hX) hs) ×
        ((R : {R // ¬ R ≠ X}) → (ChangeRecord.compositionRecord G₁ X G₂ s₂).Production R → ℝ)) where
  origin := fun x => Sum.elim (fun R => some R.1) (fun _ => none) x.1
  newRuleStart := 0
  derivMap := none
  record := (ChangeRecord.restrictionRecord (composeGraph G₁ X G₂ s₂) (composeStart X s₁ hX) hs,
    ChangeRecord.compositionRecord G₁ X G₂ s₂)
  inverse := fun _ => (G₁, s₁)
  inverse_spec := rfl
  undo := SkeletonIso.refl G₁ s₁
  shareRecord := fun _ m =>
    (ChangeRecord.restrictionShareRecord (composeGraph G₁ X G₂ s₂) (composeStart X s₁ hX) hs
        (composeProdFun G₁ X G₂ s₂ m m₂),
      ChangeRecord.compositionShareRecord G₁ X G₂ s₂ m)
  offer := fun _ _ m =>
    ⟨some ((composeGraph G₁ X G₂ s₂).restrictionKeepShares (composeStart X s₁ hX) hs
      (composeProdFun G₁ X G₂ s₂ m m₂)), none⟩
  undoOffer := fun sr _ _ m' =>
    ⟨(handOn (ChangeRecord.reinstateShareRules
      ((composeGraph G₁ X G₂ s₂).restrictToProductive (composeStart X s₁ hX) hs)
      (ChangeRecord.restrictionRecord (composeGraph G₁ X G₂ s₂) (composeStart X s₁ hX) hs)
      sr.1 m') .keep).bind
      fun m₂' => (handOn (ChangeRecord.cutShareRules G₁ X G₂ s₂
        ((ChangeRecord.reinstateRestrictionIso (composeGraph G₁ X G₂ s₂)
          (composeStart X s₁ hX) hs).symm.coarsening.pullProdFun m₂') sr.2) .keep).map
      fun m₃ => (ChangeRecord.cutAtComposeIso G₁ X G₂ s₂).symm.coarsening.pullProdFun m₃, none⟩
  gate := fun _ hp =>
    ((composeGraph G₁ X G₂ s₂).restrictToProductive_isPreconditioned_productive
      (s := composeStart X s₁ hX)
        (composeGraph_productive G₁ X G₂ s₂ hp hadm₂.productive _)).2
  KeepStanding := fun _ _ _ => True
  keep_safe := by
    rintro γ m γ' - hm k ⟨⟩
    exact (composeGraph G₁ X G₂ s₂).isShareVector_restrictionKeepShares _ hs
      (isShareVector_composeProdFun G₁ X G₂ s₂ hm hm₂).1
  LawStanding := fun _ _ _ => True
  law_safe := by
    rintro γ m γ' - hm l ⟨⟩
  altered := {X} ∪ Finset.univ.filter fun R => ∀ h : R ≠ X,
    (composeGraph G₁ X G₂ s₂).productiveMask (Sum.inl ⟨R, h⟩) ≠ Finset.univ ∨
      Sum.inl ⟨R, h⟩ ∉ (composeGraph G₁ X G₂ s₂).productiveReachSet
        (composeStart X s₁ hX) hs

open scoped Classical in
/-- **The composition restricted to its productive part is one recorded change of `G₁`** with the
fields of `composeRestrictedRecorded`: a surviving rule of `G₁` other than `X` carries itself and
the rules of `G₂` are new; the record is the pair of the restriction record and the composition
record; the inverse at that record returns `G₁` and the return matches every rule and production to
itself; the offer is the restriction's keep vector at the composition's keep vector, with no law
vector; the share record is the pair of the steps' share records; the inverse's offer at KEEP is the
chain of the reinstatement, the cut and the isomorphism with `G₁`; its standing hypotheses hold; its
altered rules are `X` and the rules of `G₁` whose rows the restriction masks or prunes. Here `G₂` is
admissible from `s₂` at the charge `γ₂`, `m₂` is a share vector, `X` is not the start `s₁`, and the
start of the composed grammar is productive. -/
theorem composeRestrictedRecorded_reading (G₁ : Skeleton V₁) (s₁ X : V₁) (hX : s₁ ≠ X)
    (G₂ : Skeleton V₂) (s₂ : V₂) (γ₂ m₂ : G₂.ProdFun)
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂) (hm₂ : G₂.IsShareVector m₂)
    (hs : (composeGraph G₁ X G₂ s₂).IsProductive (composeStart X s₁ hX)) :
    ∃ C : RecordedChange G₁ s₁
        ((composeGraph G₁ X G₂ s₂).restrictToProductive (composeStart X s₁ hX) hs)
        ((composeGraph G₁ X G₂ s₂).restrictStart (composeStart X s₁ hX) hs) G₁ s₁
        (ChangeRecord.RestrictionRecord
            ((composeGraph G₁ X G₂ s₂).restrictToProductive (composeStart X s₁ hX) hs)
            {R // R ∉ (composeGraph G₁ X G₂ s₂).productiveReachSet
              (composeStart X s₁ hX) hs} ×
          ChangeRecord.CompositionRecord (composeGraph G₁ X G₂ s₂) {R // ¬ R ≠ X})
        (ChangeRecord.RestrictionShareRecord
            (ChangeRecord.restrictionRecord (composeGraph G₁ X G₂ s₂) (composeStart X s₁ hX) hs) ×
          ((R : {R // ¬ R ≠ X}) → (ChangeRecord.compositionRecord G₁ X G₂ s₂).Production R → ℝ)),
      C.origin = (fun x => Sum.elim (fun R => some R.1) (fun _ => none) x.1) ∧
      C.record = (ChangeRecord.restrictionRecord (composeGraph G₁ X G₂ s₂)
          (composeStart X s₁ hX) hs,
        ChangeRecord.compositionRecord G₁ X G₂ s₂) ∧
      C.inverse C.record = (G₁, s₁) ∧
      (∀ (R : V₁) (p : G₁.Production R),
        (⟨C.undo.ruleEquiv R, C.undo.productionEquiv R p⟩ : Σ R', G₁.Production R') = ⟨R, p⟩) ∧
      (∀ γ' γ m, C.offer γ' γ m =
        ⟨some ((composeGraph G₁ X G₂ s₂).restrictionKeepShares (composeStart X s₁ hX) hs
          (composeProdFun G₁ X G₂ s₂ m m₂)), none⟩) ∧
      (∀ γ m, C.shareRecord γ m =
        (ChangeRecord.restrictionShareRecord (composeGraph G₁ X G₂ s₂) (composeStart X s₁ hX) hs
            (composeProdFun G₁ X G₂ s₂ m m₂),
          ChangeRecord.compositionShareRecord G₁ X G₂ s₂ m)) ∧
      (∀ sr γ'' γ' m', handOn (C.undoOffer sr γ'' γ' m') .keep =
        (handOn (ChangeRecord.reinstateShareRules
          ((composeGraph G₁ X G₂ s₂).restrictToProductive (composeStart X s₁ hX) hs)
          (ChangeRecord.restrictionRecord (composeGraph G₁ X G₂ s₂) (composeStart X s₁ hX) hs)
          sr.1 m') .keep).bind
          fun m₂' => (handOn (ChangeRecord.cutShareRules G₁ X G₂ s₂
            ((ChangeRecord.reinstateRestrictionIso (composeGraph G₁ X G₂ s₂)
              (composeStart X s₁ hX) hs).symm.coarsening.pullProdFun m₂') sr.2) .keep).map
          fun m₃ => (ChangeRecord.cutAtComposeIso G₁ X G₂ s₂).symm.coarsening.pullProdFun m₃) ∧
      (∀ γ m γ', C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = {X} ∪ Finset.univ.filter fun R => ∀ h : R ≠ X,
        (composeGraph G₁ X G₂ s₂).productiveMask (Sum.inl ⟨R, h⟩) ≠ Finset.univ ∨
          Sum.inl ⟨R, h⟩ ∉ (composeGraph G₁ X G₂ s₂).productiveReachSet
            (composeStart X s₁ hX) hs :=
  ⟨composeRestrictedRecorded G₁ s₁ X hX G₂ s₂ γ₂ m₂ hadm₂ hm₂ hs, rfl, rfl, rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ => ⟨trivial, trivial⟩, rfl⟩
end ComposeRestricted

end Skeleton

end PricedGrammars

end RestrictedComposition

section RecordedFields

namespace PricedGrammars

universe u

/-! ### Each named change is a recorded change with its fields -/

open Skeleton GrammarCoarsening

/-- **A duplication of a rule `A` other than the start is a recorded change** with the fields of
`duplicationRecorded`: the copies forgotten, the identity return onto `G`, the duplication's and the
merge's offers, standing hypotheses implied by an admissible `G` and a positive charge, altered rule
`A`. -/
theorem Skeleton.duplicationRecorded_reading {V : Type u} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s A : V) (hs : s ≠ A) (F : Type u) [Fintype F] [DecidableEq F]
    [Nonempty F] (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) :
    ∃ C : RecordedChange G s (G.duplicate A F featOut featSelf) (dupStart A F hs) G s Unit Unit,
      C.origin = (fun R' => some ((G.duplicationCoarsening A F featOut featSelf).vmap R')) ∧
      (∀ r, C.inverse r = (G, s)) ∧
      (∀ (R : V) (p : G.Production R),
        (⟨C.undo.ruleEquiv R, C.undo.productionEquiv R p⟩ : Σ R', G.Production R') = ⟨R, p⟩) ∧
      (∀ γ' γ m,
        C.offer γ' γ m = (G.duplicationCoarsening A F featOut featSelf).shareRules γ' γ m) ∧
      (∀ r γ'' γ' m', C.undoOffer r γ'' γ' m' =
        (G.duplicationMerge A F featOut featSelf hs).shareRules γ'' γ' m') ∧
      (∀ γ m γ', G.IsAdmissibleGrammar s γ →
        (G.duplicate A F featOut featSelf).IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = {A} :=
  ⟨duplicationRecorded G s A hs F featOut featSelf, rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ hadm hγ' => ⟨⟨hadm, hγ'⟩, hadm, hγ'⟩, rfl⟩

open scoped Classical in
/-- **An annotation is a recorded change** with the fields of `annotationRecorded`. -/
theorem Skeleton.annotationRecorded_reading
    {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (x₀ : Φ s) :
    ∃ C : RecordedChange G s (ReplicatingDuplication.replicateGraph G Φ) ⟨s, x₀⟩ G s Unit Unit,
      C.origin = (fun x => some x.1) ∧
      (∀ r, C.inverse r = (G, s)) ∧
      (∀ (R : V) (p : G.Production R),
        (⟨C.undo.ruleEquiv R, C.undo.productionEquiv R p⟩ : Σ R', G.Production R') = ⟨R, p⟩) ∧
      (∀ γ' γ m, C.offer γ' γ m = (ReplicatingAnnotation.eraseCoarsening G Φ).shareRules γ' γ m) ∧
      (∀ r γ'' γ' m', C.undoOffer r γ'' γ' m' =
        (ReplicatingAnnotation.eraseCoarsening G Φ).forgetShareRules γ'' γ' m') ∧
      (∀ γ m γ', G.IsAdmissibleGrammar s γ →
        (ReplicatingDuplication.replicateGraph G Φ).IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = Finset.univ.filter (fun R => 1 < Fintype.card (Φ R)) ∪
        Finset.univ.filter fun R =>
          ∃ (p : G.Production R) (S : V), 0 < G.mult R p S ∧ 1 < Fintype.card (Φ S) :=
  ⟨annotationRecorded G s Φ x₀, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl,
    fun _ _ _ hadm hγ' => ⟨⟨hadm, hγ'⟩, hadm, hγ'⟩, rfl⟩

open scoped Classical in
/-- **A bisimulation merge is a recorded change** with the fields of
`Merge.mergeRecorded`, returned by the joint duplication. -/
theorem Merge.mergeRecorded_reading {V U : Type} [Fintype V] [DecidableEq V] [Fintype U]
    [DecidableEq U] (G : Skeleton V) (s : V) (H : Skeleton U) (μ : Merge G s H)
    (hbis : μ.IsBisimulation) :
    ∃ C : RecordedChange G s H (μ.vmap s) (μ.jointDuplicate hbis) μ.jointDupStart Unit
        (G.ProdFun × G.ProdFun),
      C.origin = (fun T => some (μ.preRule T)) ∧
      (∀ r, C.inverse r = (μ.jointDuplicate hbis, μ.jointDupStart)) ∧
      C.undo = (μ.jointDupIso hbis).symm ∧
      (∀ γ' γ m, C.offer γ' γ m = μ.shareRules γ' γ m) ∧
      (∀ γ m, C.shareRecord γ m = (γ, m)) ∧
      (∀ sr γ'' γ' m', C.undoOffer sr γ'' γ' m' = μ.jointDupShareRules hbis γ'' sr.1 sr.2) ∧
      (∀ γ m γ', G.IsAdmissibleGrammar s γ → H.IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = Finset.univ.filter fun R => ∃ R', R' ≠ R ∧ μ.vmap R' = μ.vmap R :=
  ⟨Merge.mergeRecorded μ hbis, rfl, fun _ => rfl, rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ hadm hγ' => ⟨⟨hadm, hγ'⟩, hadm, hγ'⟩, rfl⟩

open scoped Classical in
/-- **A lift is a recorded change** with the fields of `BlockLift.liftRecorded`. -/
theorem BlockLift.liftRecorded_reading {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (ℬ : BlockLift.BlockSet G) :
    ∃ C : RecordedChange G s (BlockLift.liftGraph G ℬ) s ((BlockLift.liftGraph G ℬ).maskSub
        ⟨fun R => Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
          BlockLift.isKeptSet_inherited G ℬ⟩) s
        Unit Unit,
      C.origin = some ∧
      (∀ r, C.inverse r = ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
        Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
          BlockLift.isKeptSet_inherited G ℬ⟩, s)) ∧
      C.undo = BlockLift.liftMaskSkeletonIso G ℬ s ∧
      (∀ γ' γ m, C.offer γ' γ m = BlockLift.liftShareRules G ℬ m) ∧
      (∀ r γ'' γ' m', C.undoOffer r γ'' γ' m' = (BlockLift.liftGraph G ℬ).maskShareRules
        ⟨fun R => Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
          BlockLift.isKeptSet_inherited G ℬ⟩
        γ'' γ' m') ∧
      (∀ γ m γ', C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = Finset.univ.filter fun R => (BlockLift.blocksAt G ℬ R).Nonempty :=
  ⟨BlockLift.liftRecorded G s ℬ, rfl, fun _ => rfl, rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl,
    fun _ _ _ => ⟨trivial, trivial⟩, rfl⟩

/-- **A factoring is a recorded change** with the fields of `Factoring.factorRecorded`, for
`G` preconditioned at `s`. -/
theorem Skeleton.Factoring.factorRecorded_reading
    {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (hpre : G.IsPreconditioned s) (f : G.Factoring) :
    ∃ C : RecordedChange G s f.graph (some s) (f.inlineSite.graph.precondition (some s))
        (f.inlineSite.graph.reachStart (some s)) Unit Unit,
      C.origin = id ∧
      (∀ r, C.inverse r =
        (f.inlineSite.graph.precondition (some s), f.inlineSite.graph.reachStart (some s))) ∧
      C.undo = (f.inlineSkeletonIso hpre).symm ∧
      (∀ γ' γ m, C.offer γ' γ m = f.shareRules γ' γ m) ∧
      (∀ r γ'' γ' m', C.undoOffer r γ'' γ' m' = f.inlineSite.shareRules (some s) γ'' γ' m') ∧
      (∀ γ m γ', G.IsAdmissibleGrammar s γ → f.graph.IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = {f.rule} :=
  ⟨Factoring.factorRecorded hpre f, rfl, fun _ => rfl, rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl,
    fun _ _ _ hadm hγ' => ⟨⟨hadm, hγ'⟩, hadm, hγ'⟩, rfl⟩

/-- **A grouping is a recorded change** with the fields of `Grouping.groupRecorded`, for `G`
preconditioned at `s`. -/
theorem Skeleton.Grouping.groupRecorded_reading
    {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (hpre : G.IsPreconditioned s) (g : G.Grouping) :
    ∃ C : RecordedChange G s g.graph (some s) (g.groupInlineSite.graph.precondition (some s))
        (g.groupInlineSite.graph.reachStart (some s)) Unit Unit,
      C.origin = id ∧
      (∀ r, C.inverse r = (g.groupInlineSite.graph.precondition (some s),
        g.groupInlineSite.graph.reachStart (some s))) ∧
      C.undo = (g.inlineSkeletonIso hpre).symm ∧
      (∀ γ' γ m, C.offer γ' γ m = g.shareRules γ' γ m) ∧
      (∀ r γ'' γ' m', C.undoOffer r γ'' γ' m' =
        g.groupInlineSite.shareRules (some s) γ'' γ' m') ∧
      (∀ γ m γ', G.IsAdmissibleGrammar s γ → g.graph.IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = {g.rule} :=
  ⟨Grouping.groupRecorded hpre g, rfl, fun _ => rfl, rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl,
    fun _ _ _ hadm hγ' => ⟨⟨hadm, hγ'⟩, hadm, hγ'⟩, rfl⟩

/-- **An inlining is a recorded change** with the fields of `InlineSite.inlineRecorded`, at a start
from which every rule it reaches in `G` finishes; the inverse is fixed at the change's own record
and the inverse's offer at KEEP, at any charge on the reinstated skeleton. -/
theorem Skeleton.InlineSite.inlineRecorded_reading
    {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (ι : G.InlineSite) (h : ¬ G.IsMaskRefused (fun _ => Finset.univ) s) :
    ∃ C : RecordedChange G s (ι.stepA s (ι.not_isMaskRefused_lift h))
        ((BlockLift.liftGraph G ι.blocks).keptStart ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift h)))
        (InlineSite.undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift h)))
        (Sum.inl ((BlockLift.liftGraph G ι.blocks).keptStart ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift h))))
        (ChangeRecord.RestrictionRecord
          ((BlockLift.liftGraph G ι.blocks).restrictToKept ι.keptSet s
            (ι.keptGenA (ι.not_isMaskRefused_lift h)))
          {R // R ∉ (BlockLift.liftGraph G ι.blocks).keptReachSet ι.keptSet s
            (ι.keptGenA (ι.not_isMaskRefused_lift h))})
        (ChangeRecord.RestrictionShareRecord
          (ChangeRecord.keptRestrictionRecord (BlockLift.liftGraph G ι.blocks) ι.keptSet s
            (ι.keptGenA (ι.not_isMaskRefused_lift h)))),
      C.origin = (fun x => some x.1) ∧
      C.record = ChangeRecord.keptRestrictionRecord (BlockLift.liftGraph G ι.blocks) ι.keptSet s
        (ι.keptGenA (ι.not_isMaskRefused_lift h)) ∧
      C.inverse C.record =
        (InlineSite.undoGraph G s ι (ι.keptGenA (ι.not_isMaskRefused_lift h)),
          Sum.inl ((BlockLift.liftGraph G ι.blocks).keptStart ι.keptSet s
            (ι.keptGenA (ι.not_isMaskRefused_lift h)))) ∧
      C.undo = (InlineSite.undoSkeletonIso G s ι (ι.keptGenA (ι.not_isMaskRefused_lift h))).symm ∧
      (∀ γ' γ m, C.offer γ' γ m = (ι.stepAIso s (ι.not_isMaskRefused_lift h)).pullShareRules
        (ι.shareRules s ((ι.stepAIso s (ι.not_isMaskRefused_lift h)).symm.pullProdFun γ') γ m)) ∧
      (∀ γ m, C.shareRecord γ m =
        ChangeRecord.keptRestrictionShareRecord (BlockLift.liftGraph G ι.blocks) ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift h))
          fun R e => Sum.elim (m R) (fun β => β.1.nodeProd m / G.n ι.target) e) ∧
      (∀ sr γ'' γ' m' (γmid : (ChangeRecord.reinstate
          ((BlockLift.liftGraph G ι.blocks).restrictToKept ι.keptSet s
            (ι.keptGenA (ι.not_isMaskRefused_lift h)))
          (ChangeRecord.keptRestrictionRecord (BlockLift.liftGraph G ι.blocks) ι.keptSet s
            (ι.keptGenA (ι.not_isMaskRefused_lift h)))).ProdFun),
        handOn (C.undoOffer sr γ'' γ' m') .keep =
          (handOn (ChangeRecord.reinstateShareRules
            ((BlockLift.liftGraph G ι.blocks).restrictToKept ι.keptSet s
              (ι.keptGenA (ι.not_isMaskRefused_lift h)))
            (ChangeRecord.keptRestrictionRecord (BlockLift.liftGraph G ι.blocks) ι.keptSet s
              (ι.keptGenA (ι.not_isMaskRefused_lift h)))
            sr m') .keep).bind fun k =>
            handOn ((ChangeRecord.reinstate
              ((BlockLift.liftGraph G ι.blocks).restrictToKept ι.keptSet s
                (ι.keptGenA (ι.not_isMaskRefused_lift h)))
              (ChangeRecord.keptRestrictionRecord (BlockLift.liftGraph G ι.blocks) ι.keptSet s
                (ι.keptGenA (ι.not_isMaskRefused_lift h)))).maskShareRules
                ⟨ι.undoFamilyA s (ι.keptGenA (ι.not_isMaskRefused_lift h)),
                  Skeleton.InlineSite.isKeptSet_undoMask G s ι
                    (ι.keptGenA (ι.not_isMaskRefused_lift h))⟩ γ'' γmid k) .keep) ∧
      (∀ γ m γ', G.IsAdmissibleGrammar s γ →
        (ι.stepA s (ι.not_isMaskRefused_lift h)).IsPositiveCharge γ' →
        C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = {ι.rule} ∪ Finset.univ.filter fun R =>
        R ∉ (BlockLift.liftGraph G ι.blocks).keptReachSet ι.keptSet s
          (ι.keptGenA (ι.not_isMaskRefused_lift h)) :=
  ⟨InlineSite.inlineRecorded G s ι h, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ _ => rfl,
    fun _ _ _ hadm hγ' => ⟨⟨hadm, hγ'⟩, hadm, hγ'⟩, rfl⟩

open scoped Classical in
/-- **The unmask of a mask is a recorded change** of the masked grammar with the fields of
`ChangeRecord.unmaskRecorded`, returned along `ChangeRecord.remaskSkeletonIso`. Here the mask's
share record is written at a share vector `m₀` of `G₀`. -/
theorem ChangeRecord.unmaskRecorded_reading
    {V : Type} [Fintype V] [DecidableEq V] (G₀ : Skeleton V)
    (s : V) (A : G₀.KeptSet) (m₀ : G₀.ProdFun) (hm₀ : G₀.IsShareVector m₀) :
    ∃ C : RecordedChange (G₀.maskSub A) s
        (ChangeRecord.unmask (G₀.maskSub A) (ChangeRecord.maskRecord G₀ A)) s
        ((ChangeRecord.unmask (G₀.maskSub A) (ChangeRecord.maskRecord G₀ A)).maskSub ⟨fun R =>
          Finset.univ.filter fun p : (ChangeRecord.unmask (G₀.maskSub A)
            (ChangeRecord.maskRecord G₀ A)).Production R => p.isLeft,
          ChangeRecord.isKeptSet_unmask_isLeft _ _⟩) s Unit Unit,
      C.origin = some ∧
      (∀ r, C.inverse r =
        ((ChangeRecord.unmask (G₀.maskSub A) (ChangeRecord.maskRecord G₀ A)).maskSub ⟨fun R =>
          Finset.univ.filter fun p : (ChangeRecord.unmask (G₀.maskSub A)
            (ChangeRecord.maskRecord G₀ A)).Production R => p.isLeft,
          ChangeRecord.isKeptSet_unmask_isLeft _ _⟩, s)) ∧
      (∀ (R : V) (p : (G₀.maskSub A).Production R),
        (⟨C.undo.ruleEquiv R, (C.undo.productionEquiv R p).1⟩ :
            Σ R', (ChangeRecord.unmask (G₀.maskSub A) (ChangeRecord.maskRecord G₀ A)).Production R')
                =
          ⟨R, Sum.inl p⟩) ∧
      (∀ γ' γ m, C.offer γ' γ m = ChangeRecord.unmaskShareRules (G₀.maskSub A)
        (ChangeRecord.maskRecord G₀ A) (ChangeRecord.maskShareRecord G₀ A m₀) m) ∧
      (∀ r γ'' γ' m', C.undoOffer r γ'' γ' m' =
        (ChangeRecord.unmask (G₀.maskSub A) (ChangeRecord.maskRecord G₀ A)).maskShareRules
          ⟨fun R => Finset.univ.filter fun p : (ChangeRecord.unmask (G₀.maskSub A)
            (ChangeRecord.maskRecord G₀ A)).Production R => p.isLeft,
            ChangeRecord.isKeptSet_unmask_isLeft _ _⟩ γ'' γ' m') ∧
      (∀ γ m γ', C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = Finset.univ.filter fun R => A R ≠ Finset.univ :=
  ⟨ChangeRecord.unmaskRecorded G₀ s A m₀ hm₀, rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ => ⟨trivial, trivial⟩, rfl⟩

open scoped Classical in
/-- **The unmask of a mask with pruned rules is a recorded change** of the mask's output (the mask
as one step, `Skeleton.maskStep`, of a productive `G₀` by a kept family `K` at which it is not
refused) with the fields of `MaskOrphanRecord.unmaskOrphansRecorded`: the reinstatement by the
mask's record, returned by the remask of the restored productions along
`ChangeRecord.remaskKeptRestrictionSkeletonIso`, every rule `x` of the mask's output going to
`Sum.inl x`. Here the mask's share record is written at a share vector `m₀` of `G₀`. -/
theorem MaskOrphanRecord.unmaskOrphansRecorded_reading {V : Type} [Fintype V] [DecidableEq V]
    (G₀ : Skeleton V) (s : V) (K : ∀ R, Finset (G₀.Production R)) (h : ¬ G₀.IsMaskRefused K s)
    (hp₀ : G₀.Productive) (m₀ : G₀.ProdFun) (hm₀ : G₀.IsShareVector m₀) :
    ∃ C : RecordedChange (G₀.maskStep K s h)
        (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h))
        (ChangeRecord.reinstate (G₀.maskStep K s h) (ChangeRecord.maskStepRecord G₀ K s h))
        (Sum.inl (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h)))
        ((ChangeRecord.reinstate (G₀.maskStep K s h)
          (ChangeRecord.maskStepRecord G₀ K s h)).restrictToKept
          (fun x => Finset.univ.filter fun p : (ChangeRecord.reinstate (G₀.maskStep K s h)
            (ChangeRecord.maskStepRecord G₀ K s h)).Production x => p.isLeft)
          (Sum.inl (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h)))
          (ChangeRecord.isMaskProductive_reinstate_isLeft G₀ K s
            (G₀.isMaskProductive_of_not_isMaskRefused K h)))
        ((ChangeRecord.reinstate (G₀.maskStep K s h)
          (ChangeRecord.maskStepRecord G₀ K s h)).keptStart
          (fun x => Finset.univ.filter fun p : (ChangeRecord.reinstate (G₀.maskStep K s h)
            (ChangeRecord.maskStepRecord G₀ K s h)).Production x => p.isLeft)
          (Sum.inl (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h)))
          (ChangeRecord.isMaskProductive_reinstate_isLeft G₀ K s
            (G₀.isMaskProductive_of_not_isMaskRefused K h)))
        Unit Unit,
      C.origin = Sum.elim some (fun _ => none) ∧
      (∀ r, C.inverse r =
        ((ChangeRecord.reinstate (G₀.maskStep K s h)
          (ChangeRecord.maskStepRecord G₀ K s h)).restrictToKept
          (fun x => Finset.univ.filter fun p : (ChangeRecord.reinstate (G₀.maskStep K s h)
            (ChangeRecord.maskStepRecord G₀ K s h)).Production x => p.isLeft)
          (Sum.inl (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h)))
          (ChangeRecord.isMaskProductive_reinstate_isLeft G₀ K s
            (G₀.isMaskProductive_of_not_isMaskRefused K h)),
        (ChangeRecord.reinstate (G₀.maskStep K s h)
          (ChangeRecord.maskStepRecord G₀ K s h)).keptStart
          (fun x => Finset.univ.filter fun p : (ChangeRecord.reinstate (G₀.maskStep K s h)
            (ChangeRecord.maskStepRecord G₀ K s h)).Production x => p.isLeft)
          (Sum.inl (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h)))
          (ChangeRecord.isMaskProductive_reinstate_isLeft G₀ K s
            (G₀.isMaskProductive_of_not_isMaskRefused K h)))) ∧
      (∀ x, (C.undo.ruleEquiv x).1 = Sum.inl x) ∧
      (∀ γ' γ m, C.offer γ' γ m = ChangeRecord.reinstateShareRules (G₀.maskStep K s h)
        (ChangeRecord.maskStepRecord G₀ K s h)
        (ChangeRecord.keptRestrictionShareRecord G₀ K s
          (G₀.isMaskProductive_of_not_isMaskRefused K h) m₀) m) ∧
      (∀ r γ'' γ' m', C.undoOffer r γ'' γ' m' =
        (ChangeRecord.reinstate (G₀.maskStep K s h)
          (ChangeRecord.maskStepRecord G₀ K s h)).maskShareRulesAt
          (Sum.inl (G₀.keptStart K s (G₀.isMaskProductive_of_not_isMaskRefused K h)))
          (fun x => Finset.univ.filter fun p : (ChangeRecord.reinstate (G₀.maskStep K s h)
            (ChangeRecord.maskStepRecord G₀ K s h)).Production x => p.isLeft)
          (ChangeRecord.isMaskProductive_reinstate_isLeft G₀ K s
            (G₀.isMaskProductive_of_not_isMaskRefused K h)) γ'' γ' m') ∧
      (∀ γ m γ', C.KeepStanding γ m γ' ∧ C.LawStanding γ m γ') ∧
      C.altered = Finset.univ.filter fun x => G₀.keptProductiveMask K x.1 ≠ Finset.univ :=
  ⟨MaskOrphanRecord.unmaskOrphansRecorded G₀ s K h hp₀ m₀ hm₀, rfl, fun _ => rfl,
    ChangeRecord.remaskKeptRestrictionSkeletonIso_ruleEquiv G₀ K s
      (G₀.isMaskProductive_of_not_isMaskRefused K h), fun _ _ _ => rfl,
    fun _ _ _ _ => rfl,
    fun _ _ _ => ⟨trivial, trivial⟩, rfl⟩

end PricedGrammars

end RecordedFields
