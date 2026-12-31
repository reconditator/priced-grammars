/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ConditionedKeptLaw
public import PricedGrammars.Pricing.MaskShares
public import PricedGrammars.StructureChange.ChangeRecord
public import PricedGrammars.StructureChange.ChargeConsistent
public import PricedGrammars.StructureChange.GrammarProduct
public import PricedGrammars.StructureChange.ProductionGrouping
public import PricedGrammars.StructureChange.ReferenceInlining
public import PricedGrammars.StructureChange.ReplicatingLaw
public import PricedGrammars.StructureChange.SharePolicy
public import PricedGrammars.StructureChange.StructureChangeInverses
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannTuning
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.DepthLimitConvergence

/-!
# The shares each structure change hands on

A structure change of a grammar produces a new skeleton, and the new skeleton is priced at a share
vector chosen by a policy (`Skeleton.SharePolicy`): keep the old shares by the change's own
rule, keep the old law, equal shares, or a given vector. This file supplies, for every change, what
it offers (`Skeleton.ShareRules`): its keep vector, or none, and its law vector, or none.

* A **keep vector** carries the old shares: every row the change does not alter keeps its shares,
  an altered row is set by the change's rule and multiplied by one factor so that it sums to its
  production count (`Skeleton.rescaleRows`).
* A **law vector** is the share vector at which the new skeleton, at its charge, is priced to the
  law of the old grammar carried along the change's map of derivations: the chart's read-off
  (`Skeleton.lawShares`) of the carried rows (the chart, the correspondence between share vectors
  and safe laws, prices a share vector to a law and reads a law off as a share vector). The rows
  only name the target.

| Change | keep vector | law vector |
|---|---|---|
| duplicate, split, annotate | refined shares | the spread rows |
| merge | members' shares where a component agrees, else equal | descended rows, if consistent |
| lift | old shares, lifted productions at one | none |
| factor | old shares, fresh production at one | the rows carried with probability one |
| grouping | carried construction on the shares | the carried law |
| inlining | `m_p · m_x / n_X` at the inlined productions | the carried rows |
| product | none | the product of experts |
| mask, restriction | survivors, rescaled | the law conditioned on the kept set |
| unmask | the mask's share record | none |
| union | each summand's, start row supplied | the summands' laws under mixture weights |
| composition | both grammars' | none |
| constraint | matched replica shares, rescaled | the law conditioned on acceptance |
| depth limit | each copy its rule's, rescaled | the law conditioned on the height bound |

## Main definitions

* `GrammarCoarsening.Coarsening.spreadRows`, `GrammarCoarsening.Coarsening.shareRules` — rows
  spread over the fibres of a coarsening, and what a duplication, split or annotation offers.
* `Merge.AgreesAt`, `Merge.keepShares`, `Merge.shareRules` — agreement of a
  fused component, the keep vector of a merge, and what a merge offers.
* `Skeleton.maskKeepShares`, `maskKeepSharesAt`, `maskShareRules`, `maskShareRulesAt`,
  `restrictionKeepShares`, `restrictionConditionedRows`, `restrictionShareRules` — a mask by a
  kept set on the masked skeleton; the mask at a start as one step, on the restriction along the
  kept family (formed only where the start derives within it); and the restriction to the
  productive part (formed only where the start derives).
* `ChangeRecord.ShareRecord`, `ChangeRecord.maskShareRecord`, `ChangeRecord.unmaskKeepShares`,
  `ChangeRecord.unmaskShareRules` — the shares a mask records beside its record, and the keep
  vector of an unmask reading them; `ChangeRecord.RestrictionShareRecord`,
  `ChangeRecord.reinstatedShares`, `ChangeRecord.reinstateKeepShares`,
  `ChangeRecord.reinstateShareRules` — the same when
  preconditioning pruned rules; `ChangeRecord.restrictionShareRecord` — the share record the
  restriction to the productive part writes at a start that derives.
* `BlockLift.liftKeepShares`, `BlockLift.liftShareRules` — lifts.
* `Skeleton.Factoring.shareRules`, `Skeleton.Grouping.keepShares`,
  `Grouping.shareRules`, `Skeleton.InlineSite.keepPreShares`, `InlineSite.keepShares`,
  `InlineSite.shareRules`, `Skeleton.Synchronization.shareRules` — factoring, grouping,
  inlining and products.
* `Skeleton.unionShareRules`, `Skeleton.composeShareRules`,
  `Skeleton.TreeAutomaton.keepShares`, `TreeAutomaton.shareRules`,
  `Skeleton.depthKeepShares`, `Skeleton.depthShareRules` — unions, compositions,
  constraints and depth limits.

## Main results

* Every keep vector but `ChangeRecord.reinstateKeepShares` is a share vector (for share-vector or
  positive old shares; along a coarsening the production maps are onto, a union's start shares are
  positive and sum to the number of summands, and an unmask's recorded shares and totals are
  positive): `Coarsening.isShareVector_shareRules_keep`, `Merge.isShareVector_keepShares`,
  `isShareVector_maskKeepShares`, `isShareVector_maskKeepSharesAt`,
  `ChangeRecord.isShareVector_unmaskKeepShares`, `BlockLift.isShareVector_liftKeepShares`,
  `Factoring.isShareVector_carriedShares`, `Grouping.isShareVector_keepShares`,
  `InlineSite.isShareVector_keepShares`, `isShareVector_unionProdFun`,
  `isShareVector_composeProdFun`, `TreeAutomaton.isShareVector_keepShares`,
  `isShareVector_depthKeepShares`; and `isShareVector_restrictProdFun`,
  `isShareVector_restrictionKeepShares`.
* `isShareVector_baseShares` — every fixed base recomputed on a productive skeleton
  preconditioned at its start is a share vector;
  `Skeleton.baseShares_safe` — on an admissible skeleton it prices safely: the from-zero
  solve at it is a fixed point and the pricing output is proper, strictly positive and
  subcritical.
* Offers that are safe (both offered vectors, where present, are share vectors):
  `Coarsening.shareRules_isSafe` (along a coarsening with onto production maps, for a positive old
  charge and old shares a share vector, on a productive fine skeleton at a positive charge),
  `Skeleton.duplicationShareRules_isSafe` (for an admissible old grammar and old shares a share
  vector, on a productive duplicated skeleton at a positive charge),
  `BlockLift.liftShareRules_isSafe` and `Skeleton.composeShareRules_isSafe` (for old shares a share
  vector: the keep vector, and no law vector offered).
* `Coarsening.spreadRows_chart` — along a coarsening with onto production maps, the spread rows of a
  pricing are the pricing of the tied share lift (each fine production takes its image's share,
  spread evenly over the fibre and rescaled to the fine production count) at the pulled-back charge;
  `Coarsening.isPositiveCharge_pullProdFun` — the pullback of a positive charge is positive.
* Round trips at the keep vector: `Merge.keepShares_pullProdFun` (shares pulled back to copies and
  the merge of the copies), `BlockLift.maskKeepShares_liftKeepShares` (a lift and the mask of its
  lifted productions), and `ChangeRecord.unmaskKeepShares_maskKeepShares` (a mask and its unmask,
  without pruned rules).
* What the vectors mean: `Coarsening.spreadRows_eq_pullProdFun`,
  `ReplicatingAnnotation.isReplicaLaw_spreadRows`, `BlockLift.liftKeepShares_inl`,
  `BlockLift.liftKeepShares_inr`, `Grouping.keepShares_none`, `Grouping.keepShares_some`,
  `InlineSite.keepPreShares_liftedProduction`,
  `Merge.chargeConsistent_iff_forall_agreesAt`,
  `Merge.descendCharge_eq_of_agreesAt` (at an agreeing component the descended value is any
  member's), `Merge.keepShares_apply_of_singleton` (at a single-member component of a
  bisimulation merge the keep vector is the member's shares),
  `Merge.keepShares_apply_of_agreesAt` (at a component of a bisimulation merge whose members
  agree on a share vector the keep vector is the members' shares),
  `maskKeepSharesAt_of_univ` (for a mask not refused at the start, at a rule keeping every
  production the mask's keep vector is the old share vector) and `maskKeepShares_of_univ` (an
  analogue at a kept set: the same on the mask of a kept set, not pruned, whether or not the
  start derives within it).

## Modeling decisions

* **Pricing coordinates only.** Every keep vector is built from shares; every law vector is a
  read-off of the chart. Carried, spread, conditioned or product rows appear only as the target the
  chart reads off; the installed object is always the share vector.
* **One factor per row.** A keep vector is the rescaling of a raw assignment
  (`Skeleton.rescaleRows`); where the raw assignment of a share vector already sums to the
  production count the rescaling is the identity, which the round-trip lemmas use.
* **A merge decides component by component.** The keep vector of a merge takes the members' shares
  at a component whose members agree and equal shares at a component whose members differ. The law
  vector is offered exactly when the old pricing's rows are consistent along the merge (the carried
  law is a row law of the merged grammar); at a bisimulation merge of an admissible grammar, under a
  charge pulled back from the merged grammar and at a share vector on which every component agrees,
  this is the keep vector, as is proved in another module (`Merge.shareRules_keep_eq_law`).
* **Masks.** The masked skeleton is formed only by a kept set (`KeptSet`: a production kept at
  every rule). The mask at a start is one step, the restriction along the kept
  family (`restrictToKept`): its offer is formed when the start derives within the family, and no
  skeleton with an emptied rule is formed on the way.
* **The share record.** A mask at the keep vector records, beside the deleted bodies and data of
  `ChangeRecord.maskRecord`, the shares of the deleted productions and the survivors' total at
  every rule (`ShareRecord`); when preconditioning prunes rules, also the pruned rules' rows
  (`RestrictionShareRecord`). An unmask at the keep vector reads that record.
* **The constraint's refined shares.** A replica `⟨p, c⟩` takes `m_p / q(p)`, `q(p)` the number of
  state tuples on the occurrences of `p` (the annotation's count, before the transition mask); the
  fresh start's row is equal.
* **Parameters supplied by the caller.** The charge `γ'` of the new skeleton (the family's), the
  start shares and mixture weights of a union, and the old pricing's charge and shares `γ, m` are
  arguments.

## Scope

Definitions, the share-vector property of every keep vector but `ChangeRecord.reinstateKeepShares`,
the fixed bases' safety, the safety of the offers along a coarsening with onto production maps and
of a lift and a composition, and the round trips of a duplication with a merge, a lift with a mask,
and a mask with an unmask. Not proved here: that the law vector of any other change is a share
vector, or that the new skeleton priced at a law vector draws the carried law derivation by
derivation (that needs the carried rows proper, positive and subcritical, and the transport of
probabilities along each map of derivations); that no share vector keeps the carried law of a lift,
an unmask or a composition, or of a merge whose members' rows differ; the round trips of a grouping
or a factoring with the inlining of its fresh rule; and the agreement of the keep and law vectors
below the altered rules.

## Tags

share vector, keep vector, law vector, chart, read-off, structure change, mask, unmask, round trip
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section Restrict

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Reading a share vector on the rules reachable from a start keeps it a share vector.** -/
theorem isShareVector_restrictProdFun (s : V) {m : G.ProdFun} (hm : G.IsShareVector m) :
    (G.precondition s).IsShareVector (G.restrictProdFun s m) :=
  ⟨fun R p => hm.1 R.1 p, fun R => hm.2 R.1⟩

end Restrict

end Skeleton

/-! ### Changes along a coarsening onto the old grammar: duplication, split, annotation -/

namespace GrammarCoarsening.Coarsening

open Skeleton

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}

/-- **Rows spread over the fibres** of a coarsening `c : G' → G`: a fine production `p'` of `R'`
with image `p` takes `Q(p | R) / k`, `k` the number of productions of `R'` with image `p`. Along
a duplication or a split every fiber is a single production and this is the pullback of `Q`;
along the value-erasing coarsening of an annotation it is `Q(p | R) / q(p)`, the rows whose
push-forward is `Q`. Applied to the law of a pricing it names a target law only; what a grammar
installs is the chart's read-off of it. No junk value: `p'` witnesses that the fiber is nonempty. -/
noncomputable def spreadRows (c : Coarsening G' G) (Q : G.ProdFun) : G'.ProdFun :=
  fun R' p' => Q (c.vmap R') (c.emap R' p') /
    (Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} : ℝ)

/-- Unfolding the spread rows. -/
theorem spreadRows_apply (c : Coarsening G' G) (Q : G.ProdFun) (R' : V') (p' : G'.Production R') :
    c.spreadRows Q R' p' = Q (c.vmap R') (c.emap R' p') /
      (Nat.card {q : G'.Production R' // c.emap R' q = c.emap R' p'} : ℝ) := rfl

/-- **Along injective production maps the spread rows are the pullback.** -/
theorem spreadRows_eq_pullProdFun (c : Coarsening G' G)
    (hinj : ∀ R' : V', Function.Injective (c.emap R')) (Q : G.ProdFun) :
    c.spreadRows Q = c.pullProdFun Q := by
  funext R' p'
  rw [spreadRows_apply, c.natCard_emap_fiber_eq_one (hinj R') p', Nat.cast_one, div_one]
  rfl

variable [DecidableEq V']

/-- **What a change along a coarsening offers**, for a fine grammar `G'` obtained from `G` by
copying rules (a duplication, a split) or by replicating productions (an annotation): the keep
vector is the refined shares of the old shares `m`, `GrammarCoarsening.Coarsening.tiedShareLift`
(each copy takes its original's shares, spread evenly over the replicas and rescaled to the new
production count); the law vector is the share vector at a charge `γ'` of `G'` whose pricing is the
spread rows of the old pricing `chart γ m`. Only the law vector reads the rows, as a target the
chart reads off. -/
noncomputable def shareRules (c : Coarsening G' G) (γ' : G'.ProdFun) (γ m : G.ProdFun) :
    ShareRules G' where
  keep := some (c.tiedShareLift m)
  law := some (G'.lawShares γ' (c.spreadRows (G.chart γ m)))

/-- The keep vector along a coarsening is the tied share lift (on a refinement, the refined
shares). -/
@[simp]
theorem shareRules_keep (c : Coarsening G' G) (γ' : G'.ProdFun) (γ m : G.ProdFun) :
    (c.shareRules γ' γ m).keep = some (c.tiedShareLift m) := rfl

/-- The law vector along a coarsening is the chart's read-off of the spread rows. -/
@[simp]
theorem shareRules_law (c : Coarsening G' G) (γ' : G'.ProdFun) (γ m : G.ProdFun) :
    (c.shareRules γ' γ m).law = some (G'.lawShares γ' (c.spreadRows (G.chart γ m))) := rfl

/-- **The keep vector along a coarsening is a share vector** when the production maps are onto
and the old shares are a share vector. -/
theorem isShareVector_shareRules_keep (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) {γ' : G'.ProdFun} {γ m : G.ProdFun}
    (hm : G.IsShareVector m) : ∀ k ∈ (c.shareRules γ' γ m).keep, G'.IsShareVector k := by
  rintro k ⟨⟩
  exact c.isShareVector_tiedShareLift hsurj hm

end GrammarCoarsening.Coarsening

namespace ReplicatingAnnotation

open Skeleton ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

/-- **The spread rows of an annotation are the replica rows**: every replica `⟨p, c⟩` of every
copy of `R` takes `Q(p | R) / q(p)`, `q(p)` the number of value tuples on `p`. -/
theorem isReplicaLaw_spreadRows (Q : G.ProdFun) :
    ReplicatingLaw.IsReplicaLaw G Φ Q ((eraseCoarsening G Φ).spreadRows Q) := by
  intro R j p c
  change Q R p / (Nat.card {q : (replicateGraph G Φ).Production ⟨R, j⟩ // q.1 = p} : ℝ) = _
  rw [← card_productionFiber G Φ j p]

end ReplicatingAnnotation

/-! ### Merges -/

namespace Merge

open Skeleton GrammarCoarsening

variable {V W : Type*} [Fintype V] [Fintype W] {G : Skeleton V} {s : V} {H : Skeleton W}

/-- The members of the fused component `A` **agree** on a production function `f` of the fine
grammar when any two fine productions, one of them at a rule of the component, with the same image
production carry the same value. -/
def AgreesAt (μ : Merge G s H) (f : G.ProdFun) (A : W) : Prop :=
  ∀ (R S : V) (p : G.Production R) (q : G.Production S), μ.vmap R = A →
    μ.imgProd ⟨R, p⟩ = μ.imgProd ⟨S, q⟩ → f R p = f S q

/-- **Consistency along a merge is agreement at every fused component.** -/
theorem chargeConsistent_iff_forall_agreesAt (μ : Merge G s H) (f : G.ProdFun) :
    μ.ChargeConsistent f ↔ ∀ A, μ.AgreesAt f A :=
  ⟨fun h _ R S p q _ he => h R S p q he, fun h R S p q he => h _ R S p q rfl he⟩

open Classical in
/-- **The keep vector of a merge** from the fine shares `m`: at a fused component whose members
agree, the members' common shares (the descended values); at a component whose members differ,
equal shares; each row then rescaled to its production count. JUNK VALUE: none beyond the
rescaling's (every coarse production has a preimage). -/
noncomputable def keepShares (μ : Merge G s H) (m : G.ProdFun) : H.ProdFun :=
  H.rescaleRows fun A q => if μ.AgreesAt m A then μ.descendCharge m A q else 1

/-- The descended values of positive shares are positive. -/
theorem descendCharge_pos (μ : Merge G s H) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m)
    (A : W) (q : H.Production A) : 0 < μ.descendCharge m A q := by
  classical
  obtain ⟨R, p, h⟩ := μ.emap_onto A q
  have hex : ∃ e' : Prods G, μ.imgProd e' = ⟨A, q⟩ := ⟨⟨R, p⟩, h⟩
  rw [Coarsening.descendCharge, dif_pos hex]
  exact hm _ _

/-- **The keep vector of a merge is a share vector** for positive fine shares. -/
theorem isShareVector_keepShares (μ : Merge G s H) {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) : H.IsShareVector (μ.keepShares m) := by
  classical
  refine isShareVector_rescaleRows fun A q => ?_
  split_ifs
  · exact μ.descendCharge_pos hm A q
  · exact one_pos

/-- **Merging copies returns the shares they were copied from**: the keep vector of the pullback
of a share vector `m` of the merged grammar is `m` (every fused component agrees on a pullback): the
round trip of pulling shares back to the copies and merging the copies, at the keep vector. -/
theorem keepShares_pullProdFun (μ : Merge G s H) {m : H.ProdFun}
    (hm : H.IsShareVector m) : μ.keepShares (μ.pullProdFun m) = m := by
  classical
  have hc : μ.ChargeConsistent (μ.pullProdFun m) := μ.chargeConsistent_pullback m
  have hpre : (fun A q => if μ.AgreesAt (μ.pullProdFun m) A then
      μ.descendCharge (μ.pullProdFun m) A q else 1) = m := by
    funext A q
    rw [if_pos ((μ.chargeConsistent_iff_forall_agreesAt _).1 hc A)]
    obtain ⟨R, p, h⟩ := μ.emap_onto A q
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h'
    exact μ.descendCharge_apply hc R p
  rw [keepShares, hpre, rescaleRows_of_isShareVector hm]

variable [DecidableEq W]

open Classical in
/-- **What a merge offers**: the keep vector `keepShares m`; the law vector, when the old
pricing `chart γ m` is consistent along the merge (every fused component's members have the same
rows), the share vector at a charge `γ'` of the merged grammar whose pricing is the descended
rows, and none otherwise (the carried law would have to read which member a node came from). -/
noncomputable def shareRules (μ : Merge G s H) (γ' : H.ProdFun) (γ m : G.ProdFun) :
    ShareRules H where
  keep := some (μ.keepShares m)
  law := if μ.ChargeConsistent (G.chart γ m) then
    some (H.lawShares γ' (μ.descendCharge (G.chart γ m))) else none

/-- The keep vector of a merge. -/
@[simp]
theorem shareRules_keep (μ : Merge G s H) (γ' : H.ProdFun) (γ m : G.ProdFun) :
    (μ.shareRules γ' γ m).keep = some (μ.keepShares m) := rfl

open Classical in
/-- The law vector of a merge. -/
theorem shareRules_law (μ : Merge G s H) (γ' : H.ProdFun) (γ m : G.ProdFun) :
    (μ.shareRules γ' γ m).law = if μ.ChargeConsistent (G.chart γ m) then
      some (H.lawShares γ' (μ.descendCharge (G.chart γ m))) else none := rfl

end Merge

namespace Skeleton

/-! ### Masks -/

section Mask

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The keep vector of a mask** by a kept set `A`, on the masked skeleton: every surviving
production keeps its share `m`, each row rescaled to its kept count (one factor per row). JUNK
VALUE: the rescaling's (`0` on a row whose surviving shares sum to `0`). -/
noncomputable def maskKeepShares (A : G.KeptSet) (m : G.ProdFun) :
    (G.maskSub A).ProdFun :=
  (G.maskSub A).rescaleRows (G.maskRestrict A m)

/-- **The keep vector of a mask at the start `s`**, on the mask as one step (the restriction along
the kept family `K` at `s`, `restrictToKept`, formed when `s` derives within `K`): every kept
production of a rule the start reaches keeps its share `m`, each row rescaled to its kept count; the
keep vector `rescaledKeptShares` along `K`. For a kept set `K` unrefused at `s`
(`¬ IsMaskRefused K s`) the restriction is the masked skeleton preconditioned at `s`
(`maskStepIso`), and these are the rows the masked keep vector has at the rules the start reaches.
JUNK VALUE: the rescaling's (`0` on a row whose kept shares sum to `0`).
-/
noncomputable def maskKeepSharesAt (s : V) (K : ∀ R, Finset (G.Production R))
    (hs : G.IsMaskProductive K s) (m : G.ProdFun) : (G.restrictToKept K s hs).ProdFun :=
  G.rescaledKeptShares K s hs m

variable {G}

/-- Unfolding the keep vector of a mask. -/
theorem maskKeepShares_apply (A : G.KeptSet) (m : G.ProdFun) (R : V)
    (p : (G.maskSub A).Production R) :
    G.maskKeepShares A m R p =
      ((G.maskSub A).n R : ℝ) * m R p.1 / ∑ q : (G.maskSub A).Production R, m R q.1 := rfl

/-- **The keep vector of a mask is a share vector** for positive shares. -/
theorem isShareVector_maskKeepShares (A : G.KeptSet) {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) : (G.maskSub A).IsShareVector (G.maskKeepShares A m) :=
  isShareVector_rescaleRows fun R p => hm R p.1

/-- The keep vector of a mask at the start `s`, on the restriction along the kept family, is a share
vector for positive shares. Here the start `s` derives within the kept family `K`. -/
theorem isShareVector_maskKeepSharesAt (s : V) (K : ∀ R, Finset (G.Production R))
    (hs : G.IsMaskProductive K s) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) :
    (G.restrictToKept K s hs).IsShareVector (G.maskKeepSharesAt s K hs m) :=
  isShareVector_rescaleRows fun R p => hm R.1 p.1

variable [DecidableEq V]

variable (G) in
/-- **What a mask offers**, on the masked skeleton: the keep vector `maskKeepShares`, and the
share vector at a charge `γ'` keeping the old law conditioned on using only kept productions
(`maskLawShares`). -/
noncomputable def maskShareRules (A : G.KeptSet) (γ' : (G.maskSub A).ProdFun)
    (γ m : G.ProdFun) : ShareRules (G.maskSub A) where
  keep := some (G.maskKeepShares A m)
  law := some (G.maskLawShares A γ' γ m)

variable (G) in
/-- **What a mask offers at the start `s`**, on the mask as one step (the restriction along the
kept family `K` at `s`, formed when `s` derives within `K`): the keep vector `maskKeepSharesAt`,
and the conditioned-law vector `maskLawSharesAt`. -/
noncomputable def maskShareRulesAt (s : V) (K : ∀ R, Finset (G.Production R))
    (hs : G.IsMaskProductive K s) (γ' : (G.restrictToKept K s hs).ProdFun) (γ m : G.ProdFun) :
    ShareRules (G.restrictToKept K s hs) where
  keep := some (G.maskKeepSharesAt s K hs m)
  law := some (G.maskLawSharesAt s K hs γ' γ m)

variable (G) in
/-- **The keep vector of the restriction to the productive part** at a start `s` that derives
(`hs`): every kept production keeps its share `m`, each row rescaled to its kept count (the
restriction's own rows, one factor per row). JUNK VALUE: the rescaling's (`0` on a row whose kept
shares sum to `0`). -/
noncomputable def restrictionKeepShares (s : V) (hs : G.IsProductive s) (m : G.ProdFun) :
    (G.restrictToProductive s hs).ProdFun :=
  (G.restrictToProductive s hs).rescaleRows fun R p => m R.1 p.1

variable (G) in
/-- **The rows of `Q` conditioned on the productive part**, read on the restriction at a start `s`
that derives (`hs`): at a kept production `p` of `R`, `Q(p | R) · Π_S z(S)^{c_p(S)} / z(R)` with
`z` the real part of the probability of finishing through the productive productions
(`keptProb Q G.productiveMask`). JUNK VALUES: the real division's (`0`) where `z(R) = 0`, and
where `z` is infinite (only for an improper `Q`). -/
noncomputable def restrictionConditionedRows (s : V) (hs : G.IsProductive s) (Q : G.ProdFun) :
    (G.restrictToProductive s hs).ProdFun :=
  fun R p => Q R.1 p.1 * (∏ S : V, (G.keptProb Q G.productiveMask S).toReal ^ G.mult R.1 p.1 S) /
    (G.keptProb Q G.productiveMask R.1).toReal

omit [DecidableEq V] in
/-- Unfolding the keep vector of the restriction. Here the restriction is the one to the productive
part, at a productive start `s`. -/
theorem restrictionKeepShares_apply (s : V) (hs : G.IsProductive s) (m : G.ProdFun)
    (R : {R : V // R ∈ G.productiveReachSet s hs})
    (p : (G.restrictToProductive s hs).Production R) :
    G.restrictionKeepShares s hs m R p =
      ((G.restrictToProductive s hs).n R : ℝ) * m R.1 p.1 /
        ∑ q : (G.restrictToProductive s hs).Production R, m R.1 q.1 := rfl

omit [DecidableEq V] in
/-- Unfolding the conditioned rows on the restriction. Here the restriction is the one to the
productive part, at a productive start `s`. -/
theorem restrictionConditionedRows_apply (s : V) (hs : G.IsProductive s) (Q : G.ProdFun)
    (R : {R : V // R ∈ G.productiveReachSet s hs})
    (p : (G.restrictToProductive s hs).Production R) :
    G.restrictionConditionedRows s hs Q R p =
      Q R.1 p.1 * (∏ S : V, (G.keptProb Q G.productiveMask S).toReal ^ G.mult R.1 p.1 S) /
        (G.keptProb Q G.productiveMask R.1).toReal := rfl

omit [DecidableEq V] in
/-- **The keep vector of the restriction to the productive part is a share vector** for positive
shares. Here the start `s` is productive. -/
theorem isShareVector_restrictionKeepShares (s : V) (hs : G.IsProductive s) {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) :
    (G.restrictToProductive s hs).IsShareVector (G.restrictionKeepShares s hs m) :=
  isShareVector_rescaleRows fun R p => hm R.1 p.1

variable (G) in
/-- **What the restriction to the productive part offers** at a start `s` that derives
(`hs`): the restriction's keep vector, and the share vector at a charge `γ'` of
`restrictToProductive s hs` whose pricing is the old law conditioned on finishing through the
productive productions, read at the surviving rules. -/
noncomputable def restrictionShareRules (s : V) (hs : G.IsProductive s)
    (γ' : (G.restrictToProductive s hs).ProdFun) (γ m : G.ProdFun) :
    ShareRules (G.restrictToProductive s hs) where
  keep := some (G.restrictionKeepShares s hs m)
  law := some ((G.restrictToProductive s hs).lawShares γ'
    (G.restrictionConditionedRows s hs (G.chart γ m)))

/-- The keep vector of a mask on the masked skeleton is offered. -/
@[simp]
theorem maskShareRules_keep (A : G.KeptSet) (γ' : (G.maskSub A).ProdFun)
    (γ m : G.ProdFun) : (G.maskShareRules A γ' γ m).keep = some (G.maskKeepShares A m) := rfl

/-- The conditioned-law vector of a mask on the masked skeleton is offered. -/
@[simp]
theorem maskShareRules_law (A : G.KeptSet) (γ' : (G.maskSub A).ProdFun)
    (γ m : G.ProdFun) : (G.maskShareRules A γ' γ m).law = some (G.maskLawShares A γ' γ m) := rfl

/-- The keep vector of a mask at the start `s`, on the restriction along the kept family, is
offered. Here the start `s` derives within the kept family `K`. -/
@[simp]
theorem maskShareRulesAt_keep (s : V) (K : ∀ R, Finset (G.Production R))
    (hs : G.IsMaskProductive K s) (γ' : (G.restrictToKept K s hs).ProdFun) (γ m : G.ProdFun) :
    (G.maskShareRulesAt s K hs γ' γ m).keep = some (G.maskKeepSharesAt s K hs m) := rfl

/-- The conditioned-law vector of a mask at the start `s`, on the restriction along the kept family,
is offered. Here the start `s` derives within the kept family `K`. -/
@[simp]
theorem maskShareRulesAt_law (s : V) (K : ∀ R, Finset (G.Production R))
    (hs : G.IsMaskProductive K s) (γ' : (G.restrictToKept K s hs).ProdFun) (γ m : G.ProdFun) :
    (G.maskShareRulesAt s K hs γ' γ m).law = some (G.maskLawSharesAt s K hs γ' γ m) := rfl

end Mask

end Skeleton

/-! ### The share record of a mask, and unmasking at the recorded shares -/

namespace ChangeRecord

open Skeleton

variable {U : Type} [Fintype U]

/-- **The shares a mask records** beside its record `r` of deleted productions: the share of
every deleted production, and at every rule the total share of the surviving productions. -/
structure ShareRecord (r : DeletedProductions U) where
  /-- The share of a deleted production. -/
  deleted : ∀ R, r.Del R → ℝ
  /-- The total share of the productions that survived at a rule. -/
  survivorTotal : U → ℝ

/-- **The keep vector of an unmask** reading the share record `ρ`, from shares `m'` of the masked
skeleton `H`: a reinstated production takes its recorded share; a surviving production keeps its
proportion of the row of `m'`, scaled to the recorded survivors' total; each row is then rescaled
to its production count (the identity when the record is consistent). JUNK VALUE: the
rescaling's, and `0` at the survivors of a row of `m'` whose total is `0`. -/
noncomputable def unmaskKeepShares (H : Skeleton U) (r : DeletedProductions U)
    (ρ : ShareRecord r) (m' : H.ProdFun) : (unmask H r).ProdFun :=
  (unmask H r).rescaleRows fun R e =>
    Sum.elim (fun q => m' R q * ρ.survivorTotal R / ∑ q' : H.Production R, m' R q') (ρ.deleted R) e

/-- **The keep vector of an unmask is a share vector** when the shares `m'` are positive, the
recorded shares are positive, and the recorded total is positive at every rule. -/
theorem isShareVector_unmaskKeepShares (H : Skeleton U) (r : DeletedProductions U)
    (ρ : ShareRecord r) {m' : H.ProdFun} (hm' : H.IsUnnormalizedShares m')
    (hd : ∀ R d, 0 < ρ.deleted R d) (ht : ∀ R, 0 < ρ.survivorTotal R) :
    (unmask H r).IsShareVector (unmaskKeepShares H r ρ m') := by
  refine isShareVector_rescaleRows fun R e => ?_
  cases e with
  | inl q =>
    exact div_pos (mul_pos (hm' R q) (ht R))
      (Finset.sum_pos (fun q' _ => hm' R q') ⟨q, Finset.mem_univ _⟩)
  | inr d => exact hd R d

/-- **What an unmask offers**: the keep vector reading the share record, and no law vector (the
reinstated productions carry derivations to which the old law gives probability zero). -/
noncomputable def unmaskShareRules (H : Skeleton U) (r : DeletedProductions U)
    (ρ : ShareRecord r) (m' : H.ProdFun) : ShareRules (unmask H r) where
  keep := some (unmaskKeepShares H r ρ m')
  law := none

/-- **Reading the keep vector of an unmask off its raw row**: when the raw row (recorded shares
at the reinstated productions, survivors scaled to the recorded total) is a production function
`f` whose rows already sum to the production counts, the keep vector is `f`. -/
theorem unmaskKeepShares_eq_of (H : Skeleton U) (r : DeletedProductions U)
    (ρ : ShareRecord r) (m' : H.ProdFun) {f : (unmask H r).ProdFun}
    (hraw : ∀ R (e : (unmask H r).Production R), Sum.elim
      (fun q => m' R q * ρ.survivorTotal R / ∑ q' : H.Production R, m' R q') (ρ.deleted R) e = f R
          e)
    (hsum : ∀ R, ∑ e : (unmask H r).Production R, f R e = (unmask H r).n R) :
    unmaskKeepShares H r ρ m' = f := by
  funext R e
  unfold unmaskKeepShares
  rw [show (fun R (e : (unmask H r).Production R) => Sum.elim
      (fun q => m' R q * ρ.survivorTotal R / ∑ q' : H.Production R, m' R q') (ρ.deleted R) e) = f
          from
    funext fun R => funext fun e => hraw R e]
  exact rescaleRows_of_sum_eq (hsum R) e

/-- **A row proportional to `g`, scaled to the total of `g`, is `g`**: if `f = c · g` with `c ≠ 0`
and `Σ g ≠ 0`, then `f(i) · Σ g / Σ f = g(i)`. -/
theorem mul_sum_div_sum_of_eq_smul {ι : Type*} [Fintype ι] {f g : ι → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hg : ∑ j, g j ≠ 0) (hfg : ∀ j, f j = c * g j) (i : ι) :
    f i * (∑ j, g j) / ∑ j, f j = g i := by
  simp_rw [hfg]
  rw [← Finset.mul_sum]
  field_simp

variable {V : Type} [Fintype V]

/-- **The share record a mask writes**: the old share of every deleted production, and at every
rule the total old share of the survivors. -/
noncomputable def maskShareRecord (G : Skeleton V) (A : G.KeptSet)
    (m : G.ProdFun) : ShareRecord (maskRecord G A) where
  deleted R d := m R d.1
  survivorTotal R := ∑ q : (G.maskSub A).Production R, m R q.1

/-- **Masking then unmasking, both at the keep vector, returns the shares**: for a share vector
`m` of `G` and a kept set `A`, unmasking the masked skeleton by the mask's own record and share
record, from the mask's keep vector, gives every production of `G` its share `m`, read through the
match `unmaskEquiv` of the reinstated productions with those of `G`. -/
theorem unmaskKeepShares_maskKeepShares (G : Skeleton V) (A : G.KeptSet)
    {m : G.ProdFun} (hm : G.IsShareVector m) (R : V)
    (e : (unmask (G.maskSub A) (maskRecord G A)).Production R) :
    unmaskKeepShares (G.maskSub A) (maskRecord G A) (maskShareRecord G A m)
      (G.maskKeepShares A m) R e = m R (unmaskEquiv G A R e) := by
  revert R e
  refine congrFun₂ (unmaskKeepShares_eq_of _ _ _ _ (fun R e => ?_) fun R => ?_)
  · cases e with
    | inl q =>
      have hk : (0 : ℝ) < (G.maskSub A).n R := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨q⟩
      have ht : 0 < ∑ q' : (G.maskSub A).Production R, m R q'.1 :=
        Finset.sum_pos (fun q' _ => hm.1 R q'.1) ⟨q, Finset.mem_univ _⟩
      exact mul_sum_div_sum_of_eq_smul (div_pos hk ht).ne' ht.ne'
        (fun j => by rw [maskKeepShares_apply, mul_div_right_comm]) q
    | inr d => rfl
  · rw [unmask_maskSub_n, Equiv.sum_comp (unmaskEquiv G A R) (m R)]
    exact hm.2 R

/-! ### Masks whose preconditioning prunes rules -/

/-- **The shares a mask records when preconditioning prunes rules**, beside its record `r`: the
rows of the pruned rules (the shares of their surviving productions) and the share record of the
deleted productions at every rule, pruned or not. -/
structure RestrictionShareRecord {H : Skeleton U} {D : Type} [Fintype D]
    (r : RestrictionRecord H D) where
  /-- The share of a surviving production of a pruned rule. -/
  rows : ∀ R, r.rules.Production R → ℝ
  /-- The shares of the deleted productions, and the survivors' totals. -/
  prods : ShareRecord r.prods

/-- **Shares on the skeleton with the pruned rules put back**: `m'` at the rules that survived,
the recorded rows at the pruned ones. -/
def reinstatedShares (H : Skeleton U) {D : Type} [Fintype D] (r : RuleRecord H D)
    (m' : H.ProdFun) (rows : ∀ R, r.Production R → ℝ) : (reinstateRules H r).ProdFun
  | .inl R, p => m' R p
  | .inr R, p => rows R p

/-- **The keep vector of undoing a mask whose preconditioning pruned rules**: the pruned rules put
back with their recorded rows, then the deleted productions unmasked at the recorded shares
(`unmaskKeepShares`). JUNK VALUE: those of `unmaskKeepShares`. -/
noncomputable def reinstateKeepShares (H : Skeleton U) {D : Type} [Fintype D]
    (r : RestrictionRecord H D) (ρ : RestrictionShareRecord r) (m' : H.ProdFun) :
    (reinstate H r).ProdFun :=
  unmaskKeepShares (reinstateRules H r.rules) r.prods ρ.prods
    (reinstatedShares H r.rules m' ρ.rows)

/-- **What undoing a mask with pruning offers**: the keep vector reading the share record, and no
law vector. -/
noncomputable def reinstateShareRules (H : Skeleton U) {D : Type} [Fintype D]
    (r : RestrictionRecord H D) (ρ : RestrictionShareRecord r) (m' : H.ProdFun) :
    ShareRules (reinstate H r) where
  keep := some (reinstateKeepShares H r ρ m')
  law := none

section Restriction

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The share record the restriction to the productive part writes** at a productive start `s` and
shares `m`, beside its record `restrictionRecord`: the old rows of the pruned rules on their whole
production lists, the old share of every production deleted at a surviving rule, and the total old
share of the productions a rule keeps (its kept productions at a surviving rule, its whole list at a
pruned one). -/
noncomputable def restrictionShareRecord (G : Skeleton V) (s : V) (hs : G.IsProductive s)
    (m : G.ProdFun) : RestrictionShareRecord (restrictionRecord G s hs) where
  rows R p := m R.1 p
  prods :=
    { deleted := fun
        | .inl R, d => m R.1 d.1
        | .inr _, d => nomatch d
      survivorTotal := fun
        | .inl R => ∑ q : {q : G.Production R.1 // q ∈ G.productiveMask R.1}, m R.1 q.1
        | .inr R => ∑ q : G.Production R.1, m R.1 q }

end Restriction

end ChangeRecord

/-! ### Lifts -/

namespace BlockLift

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The keep vector of a lift** of the block set `ℬ`: every old production keeps its share `m`
and every lifted production enters at share one; each row is then rescaled to its production
count (the identity for a share vector `m`, `liftKeepShares_inl`, `liftKeepShares_inr`). JUNK
VALUE: the rescaling's. -/
noncomputable def liftKeepShares (ℬ : BlockSet G) (m : G.ProdFun) : (liftGraph G ℬ).ProdFun :=
  (liftGraph G ℬ).rescaleRows fun R e => Sum.elim (m R) (fun _ => (1 : ℝ)) e

/-- **What a lift offers**: the keep vector, and no law vector (the lifted productions carry
derivations to which the old law gives probability zero). -/
noncomputable def liftShareRules (ℬ : BlockSet G) (m : G.ProdFun) :
    ShareRules (liftGraph G ℬ) where
  keep := some (liftKeepShares G ℬ m)
  law := none

variable {G}

/-- The keep vector of a lift is a share vector for positive shares. -/
theorem isShareVector_liftKeepShares (ℬ : BlockSet G) {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) : (liftGraph G ℬ).IsShareVector (liftKeepShares G ℬ m) := by
  refine isShareVector_rescaleRows fun R e => ?_
  cases e with
  | inl p => exact hm R p
  | inr _ => exact one_pos

/-- The raw lifted row of a share vector sums to the production count of the lift. -/
theorem sum_liftRow {ℬ : BlockSet G} {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) :
    ∑ e : (liftGraph G ℬ).Production R, Sum.elim (m R) (fun _ => (1 : ℝ)) e =
      ((liftGraph G ℬ).n R : ℝ) := by
  have hmR : ∑ p : G.Production R, m R p = G.n R := hm.2 R
  change ∑ e : G.Production R ⊕ blocksAt G ℬ R, Sum.elim (m R) (fun _ => (1 : ℝ)) e = _
  rw [Fintype.sum_sum_type, liftGraph_n]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hmR]
  simp

/-- **At a share vector an old production keeps its share** under the keep vector of a lift. -/
theorem liftKeepShares_inl {ℬ : BlockSet G} {m : G.ProdFun} (hm : G.IsShareVector m) (R : V)
    (p : G.Production R) : liftKeepShares G ℬ m R (Sum.inl p) = m R p := by
  exact rescaleRows_of_sum_eq (sum_liftRow hm R) _

/-- **At a share vector a lifted production enters at share one** under the keep vector. -/
theorem liftKeepShares_inr {ℬ : BlockSet G} {m : G.ProdFun} (hm : G.IsShareVector m) (R : V)
    (β : blocksAt G ℬ R) : liftKeepShares G ℬ m R (Sum.inr β) = 1 := by
  exact rescaleRows_of_sum_eq (sum_liftRow hm R) _

open scoped Classical in
/-- **Lifting then masking the lifted productions, both at the keep vector, returns the shares**:
for a share vector `m`, the keep vector of the mask to the inherited productions, applied to the
keep vector of the lift, gives every production of `G` its share `m`, read through the match
`inheritedEquiv`. -/
theorem maskKeepShares_liftKeepShares (ℬ : BlockSet G) {m : G.ProdFun} (hm : G.IsShareVector m)
    (R : V) (p : G.Production R) :
    (liftGraph G ℬ).maskKeepShares
        ⟨fun R => Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft,
          isKeptSet_inherited G ℬ⟩
        (liftKeepShares G ℬ m) R (inheritedEquiv G ℬ R p) = m R p := by
  set A : (liftGraph G ℬ).KeptSet :=
    ⟨fun R => Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft,
      isKeptSet_inherited G ℬ⟩
  have hsum : ∑ q : ((liftGraph G ℬ).maskSub A).Production R, liftKeepShares G ℬ m R q.1 =
      ((liftGraph G ℬ).maskSub A).n R := by
    rw [← Equiv.sum_comp (inheritedEquiv G ℬ R)]
    change ∑ q : G.Production R, liftKeepShares G ℬ m R (Sum.inl q) = _
    simp_rw [liftKeepShares_inl hm R]
    rw [hm.2 R]
    exact_mod_cast Fintype.card_congr (inheritedEquiv G ℬ R)
  have hk : (((liftGraph G ℬ).maskSub A).n R : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨inheritedEquiv G ℬ R p⟩).ne'
  rw [maskKeepShares_apply, hsum]
  change _ * liftKeepShares G ℬ m R (Sum.inl p) / _ = _
  rw [liftKeepShares_inl hm R, mul_div_cancel_left₀ _ hk]

end BlockLift

namespace Skeleton

/-! ### Factoring a production through a fresh rule -/

namespace Factoring

variable {V : Type*} [Fintype V] {G : Skeleton V} (f : G.Factoring)

/-- **The keep vector of a factoring is a share vector**: the old rows keep their shares and the
fresh rule's one production has share one. Here the old shares are a share vector. -/
theorem isShareVector_carriedShares {m : G.ProdFun} (hm : G.IsShareVector m) :
    f.graph.IsShareVector (f.carriedShares m) := by
  refine ⟨fun x p => ?_, fun x => ?_⟩
  · cases x with
    | none => exact one_pos
    | some R => exact hm.1 R p
  · cases x with
    | none =>
      change ∑ _u : Unit, (1 : ℝ) = (f.graph.n none : ℝ)
      rw [graph_n_none]
      simp
    | some R => exact hm.2 R

variable [DecidableEq V]

/-- **What a factoring offers**: the keep vector `carriedShares m` (the factored production keeps
its share, the fresh rule's production has share one), and the share vector at a charge `γ'` of the
factored skeleton whose pricing is the law carried along the bijection of derivations — the old
rows at the old rules and probability one at the fresh rule's only production. The rows name the
target; the installed object is the chart's read-off of them. -/
noncomputable def shareRules (γ' : f.graph.ProdFun) (γ m : G.ProdFun) : ShareRules f.graph where
  keep := some (f.carriedShares m)
  law := some (f.graph.lawShares γ' (f.liftProdFun (G.chart γ m) 1))

/-- The keep vector of a factoring. -/
@[simp]
theorem shareRules_keep (γ' : f.graph.ProdFun) (γ m : G.ProdFun) :
    (f.shareRules γ' γ m).keep = some (f.carriedShares m) := rfl

/-- The law vector of a factoring. -/
@[simp]
theorem shareRules_law (γ' : f.graph.ProdFun) (γ m : G.ProdFun) :
    (f.shareRules γ' γ m).law = some (f.graph.lawShares γ' (f.liftProdFun (G.chart γ m) 1)) := rfl

end Factoring

/-! ### Gathering productions under a fresh rule -/

namespace Grouping

variable {V : Type} [Fintype V] {G : Skeleton V} (g : G.Grouping)

/-- **The keep vector of a grouping**: the set `K` of grouped productions of a rule `R` moves to the
fresh rule `X` with its shares, rescaled to the fresh rule's count `|K|`; `R → ⟨X⟩` takes their
total; the grouped rule's row is rescaled to its new count. It is the carried-rows construction
applied to the shares `m`, rescaled (`keepShares_none`, `keepShares_some`). JUNK VALUE: the
rescaling's. -/
noncomputable def keepShares (m : G.ProdFun) : g.graph.ProdFun :=
  g.graph.rescaleRows (g.carriedLaw m)

/-- The grouped total of positive shares is positive. -/
theorem groupedMass_pos {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) : 0 < g.groupedMass m := by
  have hne : g.members.Nonempty := Finset.card_pos.mp (by have := g.two_le_card; omega)
  exact Finset.sum_pos (fun k _ => hm _ k) hne

/-- **The keep vector of a grouping is a share vector** for positive shares. -/
theorem isShareVector_keepShares {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) :
    g.graph.IsShareVector (g.keepShares m) := by
  refine isShareVector_rescaleRows fun x e => ?_
  have hK := g.groupedMass_pos hm
  cases x with
  | none => exact div_pos (hm _ _) hK
  | some R =>
    cases e with
    | inl q => exact hm R q.1
    | inr _ => exact hK

/-- **At the fresh rule a member takes `|K| · m_x / Σ_K m`.** Here the shares `m` are positive, `K`
is the set of grouped productions and `x` is the member. -/
theorem keepShares_none {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) (e : g.graph.Production
    none) :
    g.keepShares m none e = (g.members.card : ℝ) * m e.1.1 e.1.2 / g.groupedMass m := by
  have hK := (g.groupedMass_pos hm).ne'
  rw [keepShares, rescaleRows_apply, g.sum_carriedLaw_none m hK, div_one, graph_n_none,
    carriedLaw_copy, mul_div_assoc]

/-- **At an old rule the keep vector is the carried row rescaled from `n_R` to the new count**, for
a share vector `m`: a kept production takes `n'_R · m_p / n_R`, and `R → ⟨X⟩` takes
`n'_R · Σ_K m / n_R`. Here `n_R` and `n'_R` are the old and the new production count of the rule
`R`, `K` is the set of grouped productions and `X` is the fresh rule. -/
theorem keepShares_some {m : G.ProdFun} (hm : G.IsShareVector m) (R : V)
    (e : g.graph.Production (some R)) :
    g.keepShares m (some R) e = (g.graph.n (some R) : ℝ) * g.carriedLaw m (some R) e / G.n R := by
  rw [keepShares, rescaleRows_apply, g.sum_carriedLaw_some m R, hm.2 R]

variable [DecidableEq V]

/-- **What a grouping offers**: the keep vector, and the share vector at a charge `γ'` of the
grouped skeleton whose pricing is the law carried along the tree map (`carriedLaw` of the old
pricing). The rows name the target; the installed object is the chart's read-off of them. -/
noncomputable def shareRules (γ' : g.graph.ProdFun) (γ m : G.ProdFun) : ShareRules g.graph where
  keep := some (g.keepShares m)
  law := some (g.graph.lawShares γ' (g.carriedLaw (G.chart γ m)))

/-- The keep vector of a grouping. -/
@[simp]
theorem shareRules_keep (γ' : g.graph.ProdFun) (γ m : G.ProdFun) :
    (g.shareRules γ' γ m).keep = some (g.keepShares m) := rfl

/-- The law vector of a grouping. -/
@[simp]
theorem shareRules_law (γ' : g.graph.ProdFun) (γ m : G.ProdFun) :
    (g.shareRules γ' γ m).law = some (g.graph.lawShares γ' (g.carriedLaw (G.chart γ m))) := rfl

end Grouping

/-! ### Inlining a reference -/

namespace InlineSite

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (ι : G.InlineSite)

/-- **The shares before rescaling of an inlining**: every kept production keeps its share `m`,
and the inlined production `p[i := x]` takes `m_p · m_x / n_X` (`keepPreShares_liftedProduction`).
-/
noncomputable def keepPreShares (m : G.ProdFun) : ι.graph.ProdFun := fun R e =>
  match e with
  | ⟨.inl q, _⟩ => m R q
  | ⟨.inr β, _⟩ => β.1.nodeProd m / G.n ι.target

/-- Before the rescaling of an inlining, a kept production keeps its share. -/
@[simp]
theorem keepPreShares_baseProduction (m : G.ProdFun) {R : V} (q : G.Production R)
    (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩) :
    ι.keepPreShares m R (ι.baseProduction q hq) = m R q := rfl

/-- Before the rescaling of an inlining, the inlined production of `x` takes `m_p · m_x / n_X`. Here
`p` is the production holding the reference, `x` is a production of the inlined rule `X`, and `n_X`
is the production count of `X`. -/
theorem keepPreShares_liftedProduction (m : G.ProdFun) (x : G.Production ι.target) :
    ι.keepPreShares m ι.rule (ι.liftedProduction x) =
      m ι.rule ι.prod * m ι.target x / G.n ι.target := by
  change (ι.block x).nodeProd m / G.n ι.target = _
  rw [ι.block_nodeProd]

/-- The shares before rescaling of positive shares are positive. -/
theorem keepPreShares_pos {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) (R : V) (e :
    ι.graph.Production
    R) :
    0 < ι.keepPreShares m R e := by
  obtain ⟨e | β, he⟩ := e
  · exact hm R e
  · have hn : (0 : ℝ) < G.n ι.target := by exact_mod_cast G.n_pos ι.target
    exact div_pos (BlockLift.Fragment.nodeProd_pos hm β.1) hn

/-- **The keep vector of an inlining** on the preconditioned inlined skeleton at the start `s`:
the shares before rescaling, read at the reachable rules, each row rescaled to its production
count. JUNK VALUE: the rescaling's. -/
noncomputable def keepShares (s : V) (m : G.ProdFun) : (ι.graph.precondition s).ProdFun :=
  (ι.graph.precondition s).rescaleRows (ι.graph.restrictProdFun s (ι.keepPreShares m))

/-- **The keep vector of an inlining is a share vector** for positive shares. -/
theorem isShareVector_keepShares (s : V) {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) :
    (ι.graph.precondition s).IsShareVector (ι.keepShares s m) :=
  isShareVector_rescaleRows fun R e => ι.keepPreShares_pos hm R.1 e

/-- **What an inlining offers**, on the preconditioned inlined skeleton: the keep vector, and the
share vector at a charge `γ'` whose pricing is the law carried along the tree map
(`preconditionedRows` of the old pricing). The rows name the target; the installed object is the
chart's read-off of them. -/
noncomputable def shareRules (s : V) (γ' : (ι.graph.precondition s).ProdFun) (γ m : G.ProdFun) :
    ShareRules (ι.graph.precondition s) where
  keep := some (ι.keepShares s m)
  law := some ((ι.graph.precondition s).lawShares γ' (ι.preconditionedRows s (G.chart γ m)))

/-- The keep vector of an inlining. -/
@[simp]
theorem shareRules_keep (s : V) (γ' : (ι.graph.precondition s).ProdFun) (γ m : G.ProdFun) :
    (ι.shareRules s γ' γ m).keep = some (ι.keepShares s m) := rfl

/-- The law vector of an inlining. -/
@[simp]
theorem shareRules_law (s : V) (γ' : (ι.graph.precondition s).ProdFun) (γ m : G.ProdFun) :
    (ι.shareRules s γ' γ m).law =
      some ((ι.graph.precondition s).lawShares γ' (ι.preconditionedRows s (G.chart γ m))) := rfl

end InlineSite

/-! ### The product of two grammars along a synchronisation -/

namespace Synchronization

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  {G₁ : Skeleton V₁} {G₂ : Skeleton V₂} (sy : Synchronization G₁ G₂) (s₁ : V₁)
  (s₂ : V₂)

/-- **What a product offers** at a start pair `(s₁, s₂)` where it is not refused: no keep vector
(every production of the product is new; the keep policy falls back to equal shares), and the share
vector at a charge `γ'` of the product whose pricing is the product of experts of the two pricings
`chart γ₁ m₁` and `chart γ₂ m₂` (`expertShares`). -/
noncomputable def shareRules (hr : ¬ sy.IsProductRefused s₁ s₂)
    (γ' : (sy.product s₁ s₂ hr).ProdFun) (γ₁ m₁ : G₁.ProdFun) (γ₂ m₂ : G₂.ProdFun) :
    ShareRules (sy.product s₁ s₂ hr) where
  keep := none
  law := some (sy.expertShares s₁ s₂ hr γ' (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂))

/-- A product offers no keep vector. Here the product is not refused at the start pair `(s₁, s₂)`.
-/
@[simp]
theorem shareRules_keep (hr : ¬ sy.IsProductRefused s₁ s₂)
    (γ' : (sy.product s₁ s₂ hr).ProdFun) (γ₁ m₁ : G₁.ProdFun) (γ₂ m₂ : G₂.ProdFun) :
    (sy.shareRules s₁ s₂ hr γ' γ₁ m₁ γ₂ m₂).keep = none := rfl

/-- The law vector of a product is the product-of-experts share vector. Here the product is not
refused at the start pair `(s₁, s₂)`. -/
@[simp]
theorem shareRules_law (hr : ¬ sy.IsProductRefused s₁ s₂)
    (γ' : (sy.product s₁ s₂ hr).ProdFun) (γ₁ m₁ : G₁.ProdFun) (γ₂ m₂ : G₂.ProdFun) :
    (sy.shareRules s₁ s₂ hr γ' γ₁ m₁ γ₂ m₂).law =
      some (sy.expertShares s₁ s₂ hr γ' (G₁.chart γ₁ m₁) (G₂.chart γ₂ m₂)) := rfl

end Synchronization

/-! ### Unions and compositions -/

section Union

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : ι → Type*} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)

/-- **The shares of a union are a share vector** when every summand's shares are and the start
shares are positive and sum to the number of summands. -/
theorem isShareVector_unionProdFun {m : ∀ i, (G i).ProdFun} (hm : ∀ i, (G i).IsShareVector (m i))
    {m₀ : ι → ℝ} (hm₀ : ∀ i, 0 < m₀ i) (hsum : ∑ i, m₀ i = Fintype.card ι) :
    (unionGraph G s).IsShareVector (unionProdFun G s m m₀) := by
  refine ⟨fun x p => ?_, fun x => ?_⟩
  · rcases x with _ | ⟨i, R⟩
    · exact hm₀ p
    · exact (hm i).1 R p
  · rcases x with _ | ⟨i, R⟩
    · exact hsum
    · exact (hm i).2 R

/-- **What a union offers**: the keep vector — every summand keeps its shares, the fresh start's
row takes the start shares `m₀` (equal shares, or the start shares realising chosen mixture
weights, `startShares`) — and the share vector at a charge `γ'` of the union whose pricing is the
summands' pricings `chart (γ i) (m i)` below the start row `ν` (the mixture weights). The rows
name the target; the installed object is the chart's read-off of them. -/
noncomputable def unionShareRules (γ' : (unionGraph G s).ProdFun) (γ m : ∀ i, (G i).ProdFun)
    (m₀ ν : ι → ℝ) : ShareRules (unionGraph G s) where
  keep := some (unionProdFun G s m m₀)
  law := some ((unionGraph G s).lawShares γ'
    (unionProdFun G s (fun i => (G i).chart (γ i) (m i)) ν))

end Union

section Composition

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)

/-- **The shares of a composition are a share vector** when both grammars' shares are: no row
changes its production count under the substitution. -/
theorem isShareVector_composeProdFun {m₁ : G₁.ProdFun} {m₂ : G₂.ProdFun}
    (hm₁ : G₁.IsShareVector m₁) (hm₂ : G₂.IsShareVector m₂) :
    (composeGraph G₁ X G₂ s₂).IsShareVector (composeProdFun G₁ X G₂ s₂ m₁ m₂) := by
  refine ⟨fun x p => ?_, fun x => ?_⟩
  · rcases x with R | R
    · exact hm₁.1 R.1 p
    · exact hm₂.1 R p
  · rcases x with R | R
    · exact hm₁.2 R.1
    · exact hm₂.2 R

/-- **What a composition offers**: the keep vector — both grammars keep their shares — and no law
vector (a composition has no map of derivations). -/
def composeShareRules (m₁ : G₁.ProdFun) (m₂ : G₂.ProdFun) :
    ShareRules (composeGraph G₁ X G₂ s₂) where
  keep := some (composeProdFun G₁ X G₂ s₂ m₁ m₂)
  law := none

end Composition

/-! ### Constraining by a tree automaton -/

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q) (s : V)

/-- **The keep vector of a constraint** at a constrained start that derives (`hs`): every replica
`⟨p, c⟩` of every surviving state copy takes the annotation's refined share `m_p / q(p)`, `q(p)`
the number of state tuples on the occurrences of `p` (the per-row factor of the refined shares is
dropped, the rescaling ignoring it); the fresh start's row is equal; each row of the constrained
grammar is then rescaled to its production count. JUNK VALUE: the rescaling's. -/
noncomputable def keepShares (hs : ¬ 𝒜.IsConstrainRefused s) (m : G.ProdFun) :
    (𝒜.constrainedGrammar s hs).ProdFun :=
  (𝒜.constrainedGrammar s hs).rescaleRows (𝒜.constrainedProdFun s hs
    (fun R p => m R p / ((∏ S : V, Fintype.card Q ^ G.mult R p S : ℕ) : ℝ)) 1)

/-- **The keep vector of a constraint is a share vector** for positive shares. Here the constraint
is not refused at the start `s`. -/
theorem isShareVector_keepShares (hs : ¬ 𝒜.IsConstrainRefused s) {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) :
    (𝒜.constrainedGrammar s hs).IsShareVector (𝒜.keepShares s hs m) := by
  refine isShareVector_rescaleRows fun ⟨x, hx⟩ e => ?_
  cases x with
  | none => exact one_pos
  | some x =>
    have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x.2⟩
    refine div_pos (hm _ _) ?_
    exact_mod_cast Finset.prod_pos fun S _ => pow_pos hQ _

/-- **What a constraint offers** at a constrained start that derives (`hs`): the keep vector, and
the share vector at a charge `γ'` of the constrained grammar whose pricing is the old law
conditioned on acceptance (`conditionalRows` of the old pricing). -/
noncomputable def shareRules (hs : ¬ 𝒜.IsConstrainRefused s)
    (γ' : (𝒜.constrainedGrammar s hs).ProdFun) (γ m : G.ProdFun) :
    ShareRules (𝒜.constrainedGrammar s hs) where
  keep := some (𝒜.keepShares s hs m)
  law := some ((𝒜.constrainedGrammar s hs).lawShares γ' (𝒜.conditionalRows s hs (G.chart γ m)))

end TreeAutomaton

/-! ### Limiting the height -/

section DepthLimit

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V) (K : ℕ) [NeZero K]
  (hr : ¬ G.IsGrowRefused s K)

/-- **The keep vector of a depth limit** at a bound where the grow skeleton is not refused: every
surviving copy `(R, d)` takes the shares of `R` on the surviving copies of its productions, each row
rescaled to its production count. JUNK VALUE: the rescaling's. -/
noncomputable def depthKeepShares (m : G.ProdFun) : (G.growGrammar s K hr).ProdFun :=
  (G.growGrammar s K hr).rescaleRows (G.growCharge s m K hr)

variable {G s K hr} in
/-- **The keep vector of a depth limit is a share vector** for positive shares. Here the grow
skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem isShareVector_depthKeepShares {m : G.ProdFun} (hm : G.IsUnnormalizedShares m) :
    (G.growGrammar s K hr).IsShareVector (G.depthKeepShares s K hr m) :=
  isShareVector_rescaleRows fun _ _ => hm _ _

/-- **What a depth limit offers** at a bound `K` where the grow skeleton is not refused: the keep
vector, and the share vector at a charge `γ'` of the depth-limited skeleton keeping the old law
conditioned on height at most `K` (`depthLawShares`). -/
noncomputable def depthShareRules (γ' : (G.growGrammar s K hr).ProdFun) (γ m : G.ProdFun) :
    ShareRules (G.growGrammar s K hr) where
  keep := some (G.depthKeepShares s K hr m)
  law := some (G.depthLawShares s K hr γ' γ m)

end DepthLimit

/-! ### The fixed bases on an admissible skeleton -/

section Bases

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Every fixed base, recomputed on a productive skeleton preconditioned at its
start, is a share vector** — the flat base by the tuning of the Boltzmann law. -/
theorem isShareVector_baseShares (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) (b : PricingBase) : G.IsShareVector (G.baseShares s b) := by
  cases b with
  | unit => exact isShareVector_baseShares_unit s
  | flat => exact isShareVector_boltzmannShares hG hpre
  | effectiveNumber => exact isShareVector_baseShares_effectiveNumber s

/-- **A fixed base recomputed on an admissible skeleton prices safely**: its shares form a share
vector, the from-zero solve at them is a fixed point, and the pricing output is proper, strictly
positive and subcritical. -/
theorem baseShares_safe {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (b : PricedGrammars.Skeleton.PricingBase) :
    G.IsShareVector (G.baseShares s b)
        ∧ G.IsNonnegFixedPoint γ (G.baseShares s b) (G.chargedLfp γ
    (G.baseShares s b)) ∧ G.IsProperLaw (G.chart γ (G.baseShares s b)) ∧ G.IsPositiveLaw (G.chart γ
    (G.baseShares s b)) ∧ G.IsSubcriticalLaw (G.chart γ (G.baseShares s b)) := by
  have hm := isShareVector_baseShares hadm.productive hadm.preconditioned b
  exact ⟨hm,
      ChargedLfp.isNonnegFixedPoint_chargedLfp
          hadm.charge_pos hm.1
      hadm.productive,
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm⟩

end Bases

end Skeleton

open PricedGrammars.Skeleton in
/-- **The spread rows of a pricing are a pricing of the fine skeleton**: along a coarsening with
onto production maps, the spread rows of `chart γ m` are the pricing of the tied share lift of `m`
at the pulled charge. -/
theorem GrammarCoarsening.Coarsening.spreadRows_chart {V : Type*} {V' : Type*} [Fintype V]
    [Fintype V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G)
    (hsurj : ∀ (R' : V'), Function.Surjective (c.emap R')) (γ m : G.ProdFun) : c.spreadRows (G.chart
    γ m) = G'.chart (c.pullProdFun γ) (c.tiedShareLift m) := by
  have hW : G'.chargedLfp (c.pullProdFun γ) (c.tiedShareLift m) =
      c.tiedState (G.chargedLfp γ m) := funext fun R' =>
          c.chargedLfp_tiedShareLift hsurj γ m R'
  funext R' p'
  rw [chart_eq, chart_eq, hW, c.pricingOutput_tiedState]
  rfl

open PricedGrammars.Skeleton in
/-- The pullback of a positive charge is positive. -/
theorem GrammarCoarsening.Coarsening.isPositiveCharge_pullProdFun {V : Type*} {V' : Type*}
    [Fintype V] [Fintype V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) : G'.IsPositiveCharge (c.pullProdFun γ) :=
  fun R' p' => hγ (c.vmap R') (c.emap R' p')

open PricedGrammars.Skeleton in
/-- **What a change along a coarsening offers is safe**: along a coarsening onto the old grammar
with onto production maps, on a productive fine skeleton at a positive charge `γ'`, for
a positive old charge `γ` and old shares a share vector, the tied share lift is a share vector and
the law vector (the chart's read-off of the spread rows) is one. -/
theorem GrammarCoarsening.Coarsening.shareRules_isSafe {V : Type*} {V' : Type*} [Fintype V]
    [Fintype V'] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'} [DecidableEq V']
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G)
    (hsurj : ∀ (R' : V'), Function.Surjective (c.emap R')) (hp' : G'.Productive)
    {γ' : G'.ProdFun} (hγ' : G'.IsPositiveCharge γ') {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) : (c.shareRules γ' γ m).IsSafe := by
  refine ⟨c.isShareVector_shareRules_keep hsurj hm, ?_⟩
  rintro k ⟨⟩
  obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hp'
    (c.isPositiveCharge_pullProdFun hγ) (c.isShareVector_tiedShareLift hsurj hm)
  rw [← c.spreadRows_chart hsurj] at h1 h2 h3
  exact ChargedChartBijection.isShareVector_chartInv hγ' h1 h2 h3

/-- **What a duplication offers is safe** on a productive duplicated skeleton at a positive charge,
for a positive old charge and old shares a share vector. -/
theorem Skeleton.duplicationShareRules_isSafe {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (A : V) (F : Type*) [Fintype F]
    [DecidableEq F] (featOut : (R : V) → (p : G.Production R) → (S : V) × Fin (G.mult R p S) → F)
    (featSelf : (p : G.Production A) → (S : V) × Fin (G.mult A p S) → F → F)
    {γ' : (G.duplicate A F featOut featSelf).ProdFun}
    (hp' : (G.duplicate A F featOut featSelf).Productive)
    (hγ' : (G.duplicate A F featOut featSelf).IsPositiveCharge γ') : ((G.duplicationCoarsening A F
    featOut featSelf).shareRules γ' γ m).IsSafe :=
  (G.duplicationCoarsening A F featOut featSelf).shareRules_isSafe (fun _ p => ⟨p, rfl⟩)
    hp' hγ' hγ hm

open PricedGrammars.Skeleton in
/-- **What a lift offers is safe**: the keep vector is a share vector, and there is no law vector.
Here the old shares are a share vector. -/
theorem BlockLift.liftShareRules_isSafe {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    (ℬ : PricedGrammars.BlockLift.BlockSet G) {m : G.ProdFun} (hm : G.IsShareVector m) :
    (PricedGrammars.BlockLift.liftShareRules G ℬ m).IsSafe :=
  ⟨by rintro k ⟨⟩; exact isShareVector_liftKeepShares ℬ hm.1, by rintro k ⟨⟩⟩

/-- **What a composition offers is safe**: the keep vector is a share vector, and there is no law
vector. Here the shares of both grammars are share vectors. -/
theorem Skeleton.composeShareRules_isSafe {V₁ : Type*} {V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : PricedGrammars.Skeleton V₁)
    (X : V₁) (G₂ : PricedGrammars.Skeleton V₂) (s₂ : V₂) {m₁ : G₁.ProdFun}
    {m₂ : G₂.ProdFun} (hm₁ : G₁.IsShareVector m₁) (hm₂ : G₂.IsShareVector m₂) :
    (G₁.composeShareRules X G₂ s₂ m₁ m₂).IsSafe :=
  ⟨by rintro k ⟨⟩; exact isShareVector_composeProdFun G₁ X G₂ s₂ hm₁ hm₂, by rintro k ⟨⟩⟩

section

open PricedGrammars.Skeleton
variable {V : Type} [Fintype V] {G : Skeleton V}
variable [DecidableEq V]

omit [DecidableEq V] in
/-- **Where a rule keeps all its productions its keep shares are its shares**: for a mask by `K`
that is not refused at `s`, at a rule that the mask's output keeps and that keeps
every production, the keep vector of the mask carries the old share vector. -/
theorem Skeleton.maskKeepSharesAt_of_univ {m : G.ProdFun} (hm : G.IsShareVector m)
    (s : V) (K : ∀ R, Finset (G.Production R)) (h : ¬ G.IsMaskRefused K s) {R : V}
    (hR : R ∈ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h))
    (hx : K R = Finset.univ) (p : (G.maskStep K s h).Production ⟨R, hR⟩) :
    G.maskKeepSharesAt s K (G.isMaskProductive_of_not_isMaskRefused K h) m ⟨R, hR⟩ p =
      m R p.1 := by
  have hreach : CountFlow.UsedReaches G (fun T q => q ∈ K T) s R :=
    (G.usedReaches_keptProductiveMask_iff_of_not_isMaskRefused K h).1
      ((G.mem_keptReachSet K _).1 hR)
  have hall : ∀ q : G.Production R, q ∈ G.keptProductiveMask K R := fun q =>
    (G.mem_keptProductiveMask_iff_of_not_isMaskRefused K h hreach q).2
      (by rw [hx]; exact Finset.mem_univ q)
  have hsum : ∑ q : (G.maskStep K s h).Production ⟨R, hR⟩, m R q.1 = G.n R := by
    rw [← hm.2 R]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ fun _ => rfl
  have hn : ((G.maskStep K s h).n ⟨R, hR⟩ : ℝ) = G.n R := by
    exact_mod_cast Fintype.card_congr (Equiv.subtypeUnivEquiv hall)
  have hn0 : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  change ((G.maskStep K s h).n ⟨R, hR⟩ : ℝ) * m R p.1 /
    ∑ q : (G.maskStep K s h).Production ⟨R, hR⟩, m R q.1 = m R p.1
  rw [hsum, hn]
  field_simp

omit [DecidableEq V] in
/-- **Where a rule keeps all its productions its keep shares are its shares**, on the mask of a
kept set, unpruned: at a rule that keeps every production, the keep vector of the mask
(`maskKeepShares`) carries the old share vector, whether or not the start derives within the kept
set. It is an analogue of `maskKeepSharesAt_of_univ` at a kept set (the mask of a kept set, not
pruned), not a statement at the refused case: where the start does not derive within a family the
mask is refused and nothing is formed. -/
theorem Skeleton.maskKeepShares_of_univ {m : G.ProdFun} (hm : G.IsShareVector m)
    (K : G.KeptSet) {R : V} (hx : K R = Finset.univ) (p : (G.maskSub K).Production R) :
    G.maskKeepShares K m R p = m R p.1 := by
  have hall : ∀ q : G.Production R, q ∈ K R := fun q => by rw [hx]; exact Finset.mem_univ q
  have hsum : ∑ q : (G.maskSub K).Production R, m R q.1 = G.n R := by
    rw [← hm.2 R]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ fun _ => rfl
  have hn : ((G.maskSub K).n R : ℝ) = G.n R := by
    exact_mod_cast Fintype.card_congr (Equiv.subtypeUnivEquiv hall)
  have hn0 : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  rw [maskKeepShares_apply, hsum, hn]
  field_simp

open PricedGrammars.GrammarCoarsening in
/-- **The descended value at an agreeing component** is the value of any member: when the members of
the component of `R` agree on `f`, the descended value of `f` at the image of a production of `R` is
the value of `f` there. -/
theorem Merge.descendCharge_eq_of_agreesAt {V W : Type} [Fintype V] [Fintype W]
    {G : PricedGrammars.Skeleton V} {s : V}
    {H : PricedGrammars.Skeleton W} (μ : PricedGrammars.Merge G s H)
    {f : G.ProdFun} {R : V} (h : μ.AgreesAt f (μ.vmap R)) (p : G.Production R) : μ.descendCharge f
        (μ.vmap
    R) (μ.emap R p) = f R p := by
  have hex : ∃ e' : Prods G, μ.imgProd e' = ⟨μ.vmap R, μ.emap R p⟩ := ⟨⟨R, p⟩, rfl⟩
  rw [Coarsening.descendCharge, dif_pos hex]
  have hspec := hex.choose_spec
  exact h _ _ _ _ (congrArg Sigma.fst hspec) hspec

open PricedGrammars.GrammarCoarsening in
/-- **The keep vector at a single-member component** is the member's shares: along a bisimulation
merge, for shares a share vector, at a rule `S` alone in its component the keep vector at the image
of a production of `S` is its share. -/
theorem Merge.keepShares_apply_of_singleton {V W : Type} [Fintype V] [Fintype W]
    {G : PricedGrammars.Skeleton V} {s : V}
    {H : PricedGrammars.Skeleton W} (μ : PricedGrammars.Merge G s H)
    (hbis : μ.IsBisimulation) {m : G.ProdFun} (hm : G.IsShareVector m) {S : V}
    (hS : ∀ (R : V), μ.vmap R = μ.vmap S → R = S) (p : G.Production S) : μ.keepShares m (μ.vmap S)
        (μ.emap
    S p) = m S p := by
  classical
  have hagree : μ.AgreesAt m (μ.vmap S) := by
    intro R₁ S₁ p₁ q₁ h₁ he
    have h₂ : μ.vmap S₁ = μ.vmap S := (congrArg Sigma.fst he).symm.trans h₁
    obtain rfl := hS R₁ h₁
    obtain rfl := hS S₁ h₂
    obtain ⟨-, he'⟩ := Sigma.mk.inj_iff.1 he
    exact congrArg (m _) ((hbis _).1 (eq_of_heq he'))
  have hcard : H.n (μ.vmap S) = G.n S := (Fintype.card_of_bijective (hbis S)).symm
  have hrow : ∀ q : G.Production S, (fun A q => if μ.AgreesAt m A then μ.descendCharge m A q else 1)
      (μ.vmap S) (μ.emap S q) = m S q := fun q => by
    simp only [if_pos hagree]
    exact μ.descendCharge_eq_of_agreesAt hagree q
  have hsum : ∑ q : H.Production (μ.vmap S),
      (fun A q => if μ.AgreesAt m A then μ.descendCharge m A q else 1) (μ.vmap S) q =
        H.n (μ.vmap S) := by
    rw [← (hbis S).sum_comp, hcard, ← hm.2 S]
    exact Finset.sum_congr rfl fun q _ => hrow q
  rw [keepShares, rescaleRows_of_sum_eq hsum]
  exact hrow p

open PricedGrammars.GrammarCoarsening PricedGrammars.SplitGrammar in
/-- **The keep vector at a component whose members agree** is the members' shares: along a
bisimulation merge, for shares a share vector whose members agree at the component of `S`, the keep
vector at the image of a production of `S` is its share. -/
theorem Merge.keepShares_apply_of_agreesAt {V W : Type} [Fintype V] [Fintype W]
    {G : PricedGrammars.Skeleton V} {s : V}
    {H : PricedGrammars.Skeleton W} (μ : PricedGrammars.Merge G s H)
    (hbis : μ.IsBisimulation) {m : G.ProdFun} (hm : G.IsShareVector m) {S : V}
    (hagree : μ.AgreesAt m (μ.vmap S)) (p : G.Production S) : μ.keepShares m (μ.vmap S) (μ.emap S p)
        = m S
    p := by
  classical
  have hcard : H.n (μ.vmap S) = G.n S := (Fintype.card_of_bijective (hbis S)).symm
  have hrow : ∀ q : G.Production S, (fun A q => if μ.AgreesAt m A then μ.descendCharge m A q else 1)
      (μ.vmap S) (μ.emap S q) = m S q := fun q => by
    simp only [if_pos hagree]
    exact μ.descendCharge_eq_of_agreesAt hagree q
  have hsum : ∑ q : H.Production (μ.vmap S),
      (fun A q => if μ.AgreesAt m A then μ.descendCharge m A q else 1) (μ.vmap S) q =
        H.n (μ.vmap S) := by
    rw [← (hbis S).sum_comp, hcard, ← hm.2 S]
    exact Finset.sum_congr rfl fun q _ => hrow q
  rw [keepShares, rescaleRows_of_sum_eq hsum]
  exact hrow p

section

open Filter Topology PricedGrammars.GrammarCoarsening
open PricedGrammars.DerivationLaw
variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (s : V) {K : ℕ} [NeZero K]

/-- **Above the largest productive depth the keep vector is the row of the rule**: on a productive
skeleton, at a share vector `m` of `G`, the keep vector of the grow skeleton at a surviving copy
`(R, d)` with `dpt + d < K`, `dpt` the largest productive depth of a rule, gives every production of
the copy the share `m` gives the production of `R` it copies. Here the grow skeleton from the start
`s` is not refused at the bound `K ≥ 1`. -/
theorem Skeleton.depthKeepShares_of_sup_depth (hprod : G.Productive)
    (hr : ¬ G.IsGrowRefused s K) {m : G.ProdFun}
    (hm : G.IsShareVector m) (x : G.GrowRule s K hr)
    (hd : Finset.univ.sup G.depth + (x.1.2 : ℕ) < K)
    (q : (G.growGrammar s K hr).Production x) :
    G.depthKeepShares s K hr m x q = m x.1.1 (G.depthForgetProduction q.1) := by
  have hsum : ∑ q' : (G.growGrammar s K hr).Production x, G.growCharge s m K hr x q' =
      ((G.growGrammar s K hr).n x : ℝ) := by
    rw [growGrammar_n_of_sup_depth s hr hprod x hd, ← hm.2 x.1.1]
    exact Fintype.sum_equiv (growProductionEquivOfSupDepth s hr hprod x hd) _ _ fun _ => rfl
  exact rescaleRows_of_sum_eq hsum q

/-- **The keep vectors of the grow skeletons are bounded below uniformly**: at a share vector `m` of
`G` there is `c > 0` with every entry of the keep vector of every grow skeleton from the start `s`,
at every bound where it is not refused, at least `c`. -/
theorem Skeleton.exists_pos_le_depthKeepShares {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (s : V) {m : G.ProdFun}
    (hm : G.IsShareVector m) :
    ∃ c, (0 : ℝ) < c ∧ ∀ (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr)
    (e : (G.growGrammar s K hr).Production x), c ≤ G.depthKeepShares s K hr m x e := by
  set T : ℝ := ∑ R, ∑ p : G.Production R, (G.n R : ℝ) / m R p with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun p _ =>
    div_nonneg (Nat.cast_nonneg _) (hm.1 R p).le
  refine ⟨(1 + T)⁻¹, inv_pos.2 (by linarith), fun K _ hr x e => ?_⟩
  obtain ⟨⟨R, d⟩, hmem⟩ := x
  set p := G.depthForgetProduction e.1 with hp
  have hnR : (0 : ℝ) < G.n R := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨p⟩
  have hmp := hm.1 R p
  have hsum : ∑ q : (G.growGrammar s K hr).Production ⟨⟨R, d⟩, hmem⟩,
      G.growCharge s m K hr _ q ≤
      (G.n R : ℝ) := by
    classical
    rw [← hm.2 R]
    change ∑ q : (G.growGrammar s K hr).Production ⟨⟨R, d⟩, hmem⟩, m R (G.depthForgetProduction q.1)
        ≤ _
    rw [← Finset.sum_image (f := m R)
      (g := fun q : (G.growGrammar s K hr).Production ⟨⟨R, d⟩, hmem⟩ =>
      G.depthForgetProduction q.1) (fun a _ b _ h => Subtype.ext
        (eq_of_mem_depthMask (((G.depthReplicate K).mem_keptProductiveMask _).1 a.2).1
          (((G.depthReplicate K).mem_keptProductiveMask _).1 b.2).1 h))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => (hm.1 R b).le
  have hS : 0 < ∑ q : (G.growGrammar s K hr).Production ⟨⟨R, d⟩, hmem⟩,
      G.growCharge s m K hr _ q :=
    Finset.sum_pos (fun q _ => hm.1 _ _) ⟨e, Finset.mem_univ _⟩
  have hn1 : (1 : ℝ) ≤ (G.growGrammar s K hr).n ⟨⟨R, d⟩, hmem⟩ := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have h1 : (G.n R : ℝ) / m R p ≤ T :=
    (Finset.single_le_sum (f := fun p => (G.n R : ℝ) / m R p)
      (fun p _ => div_nonneg (Nat.cast_nonneg _) (hm.1 R p).le) (Finset.mem_univ p)).trans
    (Finset.single_le_sum (f := fun R => ∑ p : G.Production R, (G.n R : ℝ) / m R p)
      (fun R _ => Finset.sum_nonneg fun p _ => div_nonneg (Nat.cast_nonneg _) (hm.1 R p).le)
      (Finset.mem_univ R))
  have h2 : (1 + T)⁻¹ ≤ m R p / G.n R := by
    rw [← inv_div]
    exact inv_anti₀ (div_pos hnR hmp) (by linarith)
  calc (1 + T)⁻¹ ≤ m R p / G.n R := h2
    _ ≤ m R p / ∑ q : (G.growGrammar s K hr).Production ⟨⟨R, d⟩, hmem⟩,
          G.growCharge s m K hr _ q :=
        div_le_div_of_nonneg_left hmp.le hS hsum
    _ ≤ ((G.growGrammar s K hr).n ⟨⟨R, d⟩, hmem⟩ : ℝ) * m R p /
          ∑ q : (G.growGrammar s K hr).Production ⟨⟨R, d⟩, hmem⟩, G.growCharge s m K hr _ q :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left hmp.le hn1) hS.le
    _ = G.depthKeepShares s K hr m ⟨⟨R, d⟩, hmem⟩ e := rfl

end

end

end PricedGrammars
