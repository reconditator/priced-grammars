/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.Pricing.FamilyBaseReadout
public import PricedGrammars.StructureChange.ChangeRecord
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.Pricing.ReachAgreementSolve
import PricedGrammars.StructureChange.SkeletonIsoPricing

/-!
# Undoing a mask whose preconditioning prunes rules

A kept set `A` on a skeleton `G` deletes, at every rule, the productions outside `A R`. Deleting
productions can cut rules off from the start `s`: a rule reachable from `s` in `G` may no longer be
reachable in the masked skeleton `G.maskSub A`. Preconditioning the masked skeleton at `s` then
prunes those rules, leaving the skeleton `(G.maskSub A).precondition s` on the rules still
reachable. This file writes down what that two-stage deletion removed and proves that putting it
back returns `G`.

The inverse runs the two stages backwards: first reinstate the pruned rules, each with its MASKED
production list (the productions it keeps under `A`) and the references among them; then reinstate,
at every rule, the productions `A` deleted. Both stages are
`ChangeRecord.reinstate`, fed with the record built here. For a naming invariant family the round
trip returns the charge and, at equal shares, the pricing and the base readout.

## Main definitions

* `MaskOrphanRecord.orphanRule` — the rules of the reinstated skeleton, read as the rules of `G`:
  the surviving rules followed by the pruned ones.
* `MaskOrphanRecord.maskOrphanRecord` — the record a kept set followed by preconditioning writes:
  the pruned rules with their masked production lists, and at every rule the productions of `G`
  outside the kept set.
* `MaskOrphanRecord.orphanEquiv` — at every rule of the reinstated skeleton, its productions read
  as kept then deleted, matched with the productions of `G`.
* `MaskOrphanRecord.maskOrphanIso`, `MaskOrphanRecord.maskOrphanSkeletonIso` — the round trip as
  an isomorphism of grammars, and as an isomorphism of skeletons with starts.
* `Skeleton.SkeletonIso.maskSub` — an isomorphism of skeletons with starts restricted to
  kept sets that correspond through it.

## Main results

* `MaskOrphanRecord.maskOrphan_n`, `maskOrphan_mult`, `maskOrphan_cost` — **production counts,
  multiplicities and surcharges survive the round trip.**
* `MaskOrphanRecord.maskOrphanSkeletonIso` — **reinstating the pruned rules, then the deleted
  productions, returns `G`**, with the reinstated start sent to `s`.
* `MaskOrphanRecord.maskOrphan_charge` — at a naming-invariant family and a productive
  `G`, the charge of the reinstated skeleton is the charge of `G` through the matches
  (`MaskOrphanRecord.maskOrphan_charge_of_admissible`: the same for an admissible `G`).
* `MaskOrphanRecord.maskOrphan_pricing` — **the round trip returns the skeleton, its pricing and
  its base**: for a naming invariant family and `G` admissible at `s` under its charge, the
  charges correspond, the from-zero solves and the charts correspond at equal shares,
  the base readout corresponds, and the rules
  pruned are exactly the orphans.
* `MaskOrphanRecord.pruned_iff_isMaskOrphan` — at every family `A`, the rules reachable in `G`
  and not reached from the start along `A` are exactly the rules the mask orphans.
* `MaskOrphanRecord.productive_of_skeletonIso` — an isomorphism of skeletons reflects
  productivity.
* `Skeleton.SkeletonIso.isAdmissibleGrammar_of_familyCharge` — an isomorphism onto a skeleton
  admissible under a naming invariant family's charge reflects admissibility.
* `Skeleton.SkeletonIso.familyPricing_of_target` — along an isomorphism of skeletons with starts
  ONTO a productive skeleton, a naming-invariant family's charges correspond, the from-zero solves
  and the chart at equal shares correspond, and the base readout's solved charges and rows
  correspond. Admissibility is not assumed.
* `Skeleton.SkeletonIso.isShareVector_comp` — a share vector of the target, read through an
  isomorphism of skeletons with starts, is a share vector of the source; no further hypothesis.

## Modeling decisions

* **The record is exactly what the inverse needs.** A pruned rule carries its masked production
  list with the multiplicities and surcharges those productions have in `G`; the references of the
  surviving productions into pruned rules are recorded too (they are all zero, the reach being
  closed, but the record does not rely on it). The production field carries, at every rule of the
  reinstated skeleton, the productions outside `A` with their multiplicities and surcharges in
  `G`. No charge, share, solved charge or probability is recorded: the pricing is re-solved from
  the returned skeleton.
* **Reuse of the restriction's inverse.** Masking and then preconditioning has the shape of the
  restriction to the productive part (a mask, then a preconditioning), so the record is a
  `ChangeRecord.RestrictionRecord` and the inverse is `ChangeRecord.reinstate`, unchanged.
* **Sum types rather than casts**: the rules are `surviving ⊕ pruned`, matched with the rules of
  `G` by `Equiv.sumCompl`, and at each rule the productions are `kept ⊕ deleted`, matched with the
  productions of `G` by `Equiv.sumCompl`.
* **The masked grammar's own record.** The record here is read off the masked skeleton
  `G.maskSub A` itself, which is a grammar only at a kept set. Mask then prune read as one step
  at any family within which the start derives is the restriction along `A`
  (`Skeleton.restrictToKept`); the pricing of its round trip, and its reading as the orphan record
  when the mask is not refused, are in `MaskOrphanKeptRecord`.
* **Hypotheses on the target.** `familyPricing_of_target` asks productivity of
  the skeleton mapped TO; that of the source skeleton is reflected along the isomorphism
  (`productive_of_skeletonIso`).

## Scope

Every declaration that forms the masked skeleton `G.maskSub A` takes a kept set `A : G.KeptSet`
(a production kept at every rule of `G`); a family that keeps nothing at a
rule is not treated here. `pruned_iff_isMaskOrphan` forms no masked skeleton and holds at every
family. The isomorphism lemmas (`productive_of_skeletonIso`,
`isAdmissibleGrammar_of_familyCharge`, `familyPricing_of_target`,
`isShareVector_comp`) form no masked skeleton and are stated for any isomorphism of skeletons
with starts, under the hypotheses each names.
The pricing of the round trip is compared at equal shares only (`maskOrphan_pricing`), for a
naming invariant family and an admissible `G`. The charge statement `maskOrphan_charge` asks a
productive `G`. `familyPricing_of_target` reads the pricing at equal shares only, for a
naming-invariant family and a productive target. Nothing is said about the charge or
the pricing of the masked or preconditioned skeleton itself; the shares a mask hands on and their
round trip are not treated in this file (`MaskOrphanRecord.maskOrphan_keep_pricing`, in
`KeepRoundTripPricing`).

## Tags

mask, kept set, preconditioning, orphan, record, inverse, round trip
-/

@[expose] public section

namespace PricedGrammars

namespace MaskOrphanRecord

open Skeleton

/-! ### Isomorphisms reflect productivity -/

section Reflect

universe u v

variable {V : Type u} [Fintype V] {V' : Type v} [Fintype V']
  {G : Skeleton V} {G' : Skeleton V'} {s : V} {s' : V'}

/-- An isomorphism of skeletons keeps the production count of every rule. -/
theorem n_skeletonIso (e : G.SkeletonIso G' s s') (R : V) : G'.n (e.ruleEquiv R) = G.n R :=
  (Fintype.card_congr (e.productionEquiv R)).symm

/-- An isomorphism of skeletons reflects productivity at every rule. -/
theorem isProductive_of_skeletonIso (e : G.SkeletonIso G' s s') {R' : V'}
    (h : G'.IsProductive R') : G.IsProductive (e.ruleEquiv.symm R') := by
  induction h with
  | @step R' p' _ ih =>
    obtain ⟨R, rfl⟩ := e.ruleEquiv.surjective R'
    rw [Equiv.symm_apply_apply]
    refine IsProductive.step ((e.productionEquiv R).symm p') fun S hS => ?_
    have hm := e.mult_eq R ((e.productionEquiv R).symm p') S
    rw [Equiv.apply_symm_apply] at hm
    have := ih (e.ruleEquiv S) (by rw [hm]; exact hS)
    rwa [Equiv.symm_apply_apply] at this

/-- **An isomorphism of skeletons reflects productivity.** Here `G'` is productive. -/
theorem productive_of_skeletonIso (e : G.SkeletonIso G' s s') (h : G'.Productive) :
    G.Productive := fun R => by
  simpa using isProductive_of_skeletonIso e (h (e.ruleEquiv R))

end Reflect

/-! ### The record of a mask followed by preconditioning -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The rules of the reinstated skeleton, read as the rules of `G`**: the rules still reachable
from the start after the mask, followed by the rules preconditioning pruned. -/
noncomputable def orphanRule (G : Skeleton V) (A : G.KeptSet) (s : V) :
    {R : V // R ∈ (G.maskSub A).reachSet s} ⊕ {R : V // R ∉ (G.maskSub A).reachSet s} ≃ V :=
  Equiv.sumCompl _

/-- A surviving rule of the reinstated skeleton, read as a rule of `G`, is itself. -/
@[simp]
theorem orphanRule_inl (G : Skeleton V) (A : G.KeptSet) (s : V)
    (R : {R : V // R ∈ (G.maskSub A).reachSet s}) : orphanRule G A s (Sum.inl R) = R.1 := rfl

/-- A reinstated rule, read as a rule of `G`, is the rule that preconditioning pruned. -/
@[simp]
theorem orphanRule_inr (G : Skeleton V) (A : G.KeptSet) (s : V)
    (R : {R : V // R ∉ (G.maskSub A).reachSet s}) : orphanRule G A s (Sum.inr R) = R.1 := rfl

/-- **The record a kept set `A` of `G` followed by preconditioning at the start `s` writes**: the
rules preconditioning pruned, each with its masked production list (the productions of `G` in `A`)
with their multiplicities and surcharges in `G`, the references of the surviving productions into
them, and, at every rule of the skeleton with the pruned rules put back, the productions of `G`
outside `A` with their multiplicities and surcharges in `G`. -/
noncomputable def maskOrphanRecord (G : Skeleton V) (A : G.KeptSet) (s : V) :
    ChangeRecord.RestrictionRecord ((G.maskSub A).precondition s)
      {R : V // R ∉ (G.maskSub A).reachSet s} where
  rules :=
    { Production := fun R => (G.maskSub A).Production R.1
      productionFin := fun R => (G.maskSub A).eFin R.1
      nonempty := fun _ => inferInstance
      multKept := fun R p S => G.mult R.1 p.1 S.1
      multDel := fun R p S => G.mult R.1 p.1 S.1
      cost := fun R p => G.cost R.1 p.1
      cost_nonneg := fun R p => G.cost_nonneg R.1 p.1
      out := fun R p S => G.mult R.1 p.1 S.1 }
  prods :=
    { Del := fun x => {q : G.Production (orphanRule G A s x) // q ∉ A (orphanRule G A s x)}
      delFin := fun x =>
        Fintype.ofInjective
          (fun d : {q : G.Production (orphanRule G A s x) // q ∉ A (orphanRule G A s x)} => d.1)
          Subtype.val_injective
      delMult := fun x d y => G.mult (orphanRule G A s x) d.1 (orphanRule G A s y)
      delCost := fun x d => G.cost (orphanRule G A s x) d.1
      delCost_nonneg := fun x d => G.cost_nonneg (orphanRule G A s x) d.1 }

/-- **The productions of `G` at a rule, read as kept then deleted**, at every rule of the skeleton
reinstated from a mask followed by preconditioning: the equivalence through which the round trip
is stated. -/
noncomputable def orphanEquiv (G : Skeleton V) (A : G.KeptSet) (s : V)
    (x : {R : V // R ∈ (G.maskSub A).reachSet s} ⊕ {R : V // R ∉ (G.maskSub A).reachSet s}) :
    (ChangeRecord.reinstate ((G.maskSub A).precondition s) (maskOrphanRecord G A s)).Production x ≃
      G.Production (orphanRule G A s x) :=
  match x with
  | .inl R =>
      letI : DecidablePred (· ∈ A R.1) := Classical.decPred _
      Equiv.sumCompl (· ∈ A R.1)
  | .inr R =>
      letI : DecidablePred (· ∈ A R.1) := Classical.decPred _
      Equiv.sumCompl (· ∈ A R.1)

/-- **Multiplicities survive the round trip of a mask followed by preconditioning.** -/
theorem maskOrphan_mult (G : Skeleton V) (A : G.KeptSet) (s : V)
    (x y : {R : V // R ∈ (G.maskSub A).reachSet s} ⊕ {R : V // R ∉ (G.maskSub A).reachSet s})
    (p : (ChangeRecord.reinstate ((G.maskSub A).precondition s) (maskOrphanRecord G A s)).Production
        x) :
    (ChangeRecord.reinstate ((G.maskSub A).precondition s) (maskOrphanRecord G A s)).mult x p y =
      G.mult (orphanRule G A s x) (orphanEquiv G A s x p) (orphanRule G A s y) := by
  cases x <;> cases y <;> cases p <;> rfl

/-- **Surcharges survive the round trip of a mask followed by preconditioning.** -/
theorem maskOrphan_cost (G : Skeleton V) (A : G.KeptSet) (s : V)
    (x : {R : V // R ∈ (G.maskSub A).reachSet s} ⊕ {R : V // R ∉ (G.maskSub A).reachSet s})
    (p : (ChangeRecord.reinstate ((G.maskSub A).precondition s) (maskOrphanRecord G A s)).Production
        x) :
    (ChangeRecord.reinstate ((G.maskSub A).precondition s) (maskOrphanRecord G A s)).cost x p =
      G.cost (orphanRule G A s x) (orphanEquiv G A s x p) := by
  cases x <;> cases p <;> rfl

/-- **Production counts survive the round trip of a mask followed by preconditioning.** -/
theorem maskOrphan_n (G : Skeleton V) (A : G.KeptSet) (s : V)
    (x : {R : V // R ∈ (G.maskSub A).reachSet s} ⊕ {R : V // R ∉ (G.maskSub A).reachSet s}) :
    (ChangeRecord.reinstate ((G.maskSub A).precondition s) (maskOrphanRecord G A s)).n x =
      G.n (orphanRule G A s x) :=
  Fintype.card_congr (orphanEquiv G A s x)

/-- **Reinstating the rules a mask's preconditioning pruned, then the productions the mask
deleted, returns `G`**, as an isomorphism of grammars: the rules are the surviving rules followed
by the pruned ones, the productions of a rule are the kept ones followed by the deleted ones, and
multiplicities agree through those bijections. -/
noncomputable def maskOrphanIso (G : Skeleton V) (A : G.KeptSet) (s : V) :
    GrammarIso.Iso
      (ChangeRecord.reinstate ((G.maskSub A).precondition s) (maskOrphanRecord G A s)) G where
  vmap := orphanRule G A s
  emap := orphanEquiv G A s
  mult_eq x p y := (maskOrphan_mult G A s x y p).symm

/-- The start of the reinstated skeleton: the start `s`, a surviving rule. -/
def orphanStart (G : Skeleton V) (A : G.KeptSet) (s : V) :
    {R : V // R ∈ (G.maskSub A).reachSet s} ⊕ {R : V // R ∉ (G.maskSub A).reachSet s} :=
  Sum.inl ((G.maskSub A).reachStart s)

/-- The start of the reinstated skeleton, read as a rule of `G`, is the start `s`. -/
@[simp]
theorem orphanRule_orphanStart (G : Skeleton V) (A : G.KeptSet) (s : V) :
    orphanRule G A s (orphanStart G A s) = s := rfl

/-- **Reinstating the rules a mask's preconditioning pruned, then the productions the mask
deleted, returns `G` with its start**: an isomorphism of skeletons with starts, the reinstated
start going to `s`, transporting the references and the surcharges. -/
noncomputable def maskOrphanSkeletonIso (G : Skeleton V) (A : G.KeptSet) (s : V) :
    (ChangeRecord.reinstate ((G.maskSub A).precondition s) (maskOrphanRecord G A s)).SkeletonIso
      G (orphanStart G A s) s where
  ruleEquiv := orphanRule G A s
  ruleEquiv_start := rfl
  productionEquiv := orphanEquiv G A s
  mult_eq x p y := (maskOrphan_mult G A s x y p).symm
  cost_eq x p := (maskOrphan_cost G A s x p).symm

/-- **The charge survives the round trip of a mask followed by preconditioning** at a
naming-invariant family: on a productive `G`, the family charges each production of the reinstated
skeleton as it charges the production of `G` it is matched with. -/
theorem maskOrphan_charge (G : Skeleton V) (A : G.KeptSet) (s : V)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hprod : G.Productive)
    (x : {R : V // R ∈ (G.maskSub A).reachSet s} ⊕ {R : V // R ∉ (G.maskSub A).reachSet s})
    (p : (ChangeRecord.reinstate ((G.maskSub A).precondition s) (maskOrphanRecord G A s)).Production
        x) :
    (𝓕.family _).charge
        (ChangeRecord.reinstate ((G.maskSub A).precondition s) (maskOrphanRecord G A s)) x p =
      (𝓕.family V).charge G (orphanRule G A s x) (orphanEquiv G A s x p) :=
  (h𝓕 _ V _ G _ s (productive_of_skeletonIso (maskOrphanSkeletonIso G A s) hprod) hprod
    (maskOrphanSkeletonIso G A s) x p).symm

/-- **The charge survives the round trip of a mask followed by preconditioning** at a
naming-invariant family and an admissible `G`. -/
theorem maskOrphan_charge_of_admissible (G : Skeleton V) (A : G.KeptSet) (s : V)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    (x : {R : V // R ∈ (G.maskSub A).reachSet s} ⊕ {R : V // R ∉ (G.maskSub A).reachSet s})
    (p : (ChangeRecord.reinstate ((G.maskSub A).precondition s) (maskOrphanRecord G A s)).Production
        x) :
    (𝓕.family _).charge
        (ChangeRecord.reinstate ((G.maskSub A).precondition s) (maskOrphanRecord G A s)) x p =
      (𝓕.family V).charge G (orphanRule G A s x) (orphanEquiv G A s x p) :=
  maskOrphan_charge G A s 𝓕 h𝓕 hadm.productive x p

omit [DecidableEq V] in
/-- **The rules reachable in `G` but not reached from the start along the family `A` are exactly
the rules the mask orphans**, at every family `A`. -/
theorem pruned_iff_isMaskOrphan (G : Skeleton V) (A : ∀ R, Finset (G.Production R)) (s R : V) :
    (R ∈ G.reachSet s ∧ ¬ CountFlow.UsedReaches G (fun T q => q ∈ A T) s R) ↔
      G.IsMaskOrphan A s R := by
  rw [isMaskOrphan_iff, mem_reachSet]

end MaskOrphanRecord

universe u

namespace Skeleton

namespace SkeletonIso

section Compose

variable {V W : Type*} [Fintype V] [Fintype W] {G : Skeleton V} {H : Skeleton W} {s : V}
  {t : W}

/-- An **isomorphism of skeletons with starts restricted to kept sets** that correspond through
it: the masked skeletons are isomorphic through the same rule map and the restricted production
maps. -/
def maskSub (e : G.SkeletonIso H s t) (A : G.KeptSet) (B : H.KeptSet)
    (hAB : ∀ (R : V) (p : G.Production R), p ∈ A R ↔ e.productionEquiv R p ∈ B (e.ruleEquiv R)) :
    (G.maskSub A).SkeletonIso (H.maskSub B) s t where
  ruleEquiv := e.ruleEquiv
  ruleEquiv_start := e.ruleEquiv_start
  productionEquiv R := (e.productionEquiv R).subtypeEquiv fun p => hAB R p
  mult_eq R p S := e.mult_eq R p.1 S
  cost_eq R p := e.cost_eq R p.1

end Compose

variable {V W : Type u} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **An isomorphism onto an admissible skeleton reflects admissibility** at a naming invariant
family's charge: productivity and reachability from the start are reflected
by the isomorphism, and the family charges each production as it charges its image, which is
positive. -/
theorem isAdmissibleGrammar_of_familyCharge {G : Skeleton V} {H : Skeleton W} {s : V}
    {s' : W} (e : G.SkeletonIso H s s') (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : H.IsAdmissibleGrammar s' ((𝓕.family W).charge H)) :
    G.IsAdmissibleGrammar s ((𝓕.family V).charge G) := by
  have hpr : G.Productive := MaskOrphanRecord.productive_of_skeletonIso e hadm.productive
  refine ⟨fun R => ?_, hpr, fun R _ p => ?_⟩
  · have h := e.reach_symm (R := s) (S' := e.ruleEquiv R)
      (by rw [e.ruleEquiv_start]; exact hadm.preconditioned _)
    rwa [Equiv.symm_apply_apply] at h
  · rw [← h𝓕 V W G H s s' hpr hadm.productive e R p]
    exact hadm.charge_pos _ _

section Target

variable {G : Skeleton V} {H : Skeleton W} {s : V} {s' : W}

/-- **Along an isomorphism onto a productive skeleton, the pricing is read off the target**: a
naming-invariant family's charge of every production is the charge of its image; at equal shares the
chart and the from-zero solves are those of the images, and so are the base readout's solved charges
and rows. -/
theorem familyPricing_of_target (e : G.SkeletonIso H s s') (𝓕 : UniformCostFamily.{u})
    (h𝓕 : 𝓕.IsNamingInvariant) (hp : H.Productive) :
    (∀ (R : V) (p : G.Production R),
      (𝓕.family V).charge G R p = (𝓕.family W).charge H (e.ruleEquiv R) (e.productionEquiv R p) ∧
      G.chart ((𝓕.family V).charge G) G.equalShares R p =
        H.chart ((𝓕.family W).charge H) H.equalShares (e.ruleEquiv R) (e.productionEquiv R p)) ∧
    (∀ R : V,
      G.chargedLfp ((𝓕.family V).charge G) G.equalShares R =
        H.chargedLfp ((𝓕.family W).charge H) H.equalShares (e.ruleEquiv R)) ∧
    ((∀ R : V, (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge R =
        (PricingReadout.familyReadout (𝓕.family W) H).solvedCharge (e.ruleEquiv R)) ∧
      ∀ (R : V) (p : G.Production R),
        PricingReadout.familyBaseRows (𝓕.family V) G R p =
          PricingReadout.familyBaseRows (𝓕.family W) H (e.ruleEquiv R) (e.productionEquiv R p))
              := by
  have hcharge : ∀ (R : V) (p : G.Production R),
      (𝓕.family W).charge H (e.ruleEquiv R) (e.productionEquiv R p) = (𝓕.family V).charge G R p :=
    h𝓕 V W G H s s' (MaskOrphanRecord.productive_of_skeletonIso e hp) hp e
  refine ⟨fun R p => ⟨(hcharge R p).symm, ?_⟩, fun R => ?_, ⟨fun R => ?_, fun R p => ?_⟩⟩
  · exact ((e.toReachAgreement R).chart_eq (fun S _ p => hcharge S p) (fun _ _ _ => rfl) R
      CountFlow.UsedReaches.refl p).symm
  · exact ((e.toReachAgreement R).chargedLfp_eq (fun S _ p =>
      hcharge S p) (fun _ _ _ => rfl) R
      CountFlow.UsedReaches.refl).symm
  · exact ((e.toReachAgreement R).cut.chargedLfp_eq (γ := (𝓕.family V).charge G)
      (m := G.equalShares) (γ' := (𝓕.family W).charge H) (m' := H.equalShares)
      (fun S _ p => hcharge S p) (fun _ _ _ => rfl) R CountFlow.UsedReaches.refl).symm
  · exact ((e.toReachAgreement R).cut.chart_eq (γ := (𝓕.family V).charge G)
      (m := G.equalShares) (γ' := (𝓕.family W).charge H) (m' := H.equalShares)
      (fun S _ p => hcharge S p) (fun _ _ _ => rfl) R CountFlow.UsedReaches.refl p).symm

end Target

end SkeletonIso

end Skeleton

namespace MaskOrphanRecord

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The round trip of a mask that orphans rules returns the skeleton, its pricing and its base.**
For a naming invariant cost family and a `G` admissible under its charge, reinstating, from the
record of a mask followed by preconditioning, the pruned rules and the deleted productions keeps
production counts, multiplicities and surcharges through the matches `orphanRule` and `orphanEquiv`,
and is an isomorphism of skeletons with starts onto `G`; the charges correspond, at equal shares the
from-zero solves and the charts correspond, and the base readout corresponds; the rules
preconditioning pruned are exactly the orphans. -/
theorem maskOrphan_pricing (G : Skeleton V) (s : V) (A : G.KeptSet)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    (∀ x, (ChangeRecord.reinstate ((G.maskSub A).precondition s)
        (maskOrphanRecord G A s)).n x = G.n (orphanRule G A s x)) ∧
    (∀ x (p : (ChangeRecord.reinstate ((G.maskSub A).precondition s)
        (maskOrphanRecord G A s)).Production x) y,
      (ChangeRecord.reinstate ((G.maskSub A).precondition s)
          (maskOrphanRecord G A s)).mult x p y =
        G.mult (orphanRule G A s x) (orphanEquiv G A s x p) (orphanRule G A s y)) ∧
    (∀ x (p : (ChangeRecord.reinstate ((G.maskSub A).precondition s)
        (maskOrphanRecord G A s)).Production x),
      (ChangeRecord.reinstate ((G.maskSub A).precondition s)
          (maskOrphanRecord G A s)).cost x p =
        G.cost (orphanRule G A s x) (orphanEquiv G A s x p)) ∧
    Nonempty ((ChangeRecord.reinstate ((G.maskSub A).precondition s)
        (maskOrphanRecord G A s)).SkeletonIso G (orphanStart G A s) s) ∧
    (∀ x (p : (ChangeRecord.reinstate ((G.maskSub A).precondition s)
        (maskOrphanRecord G A s)).Production x),
      (𝓕.family _).charge (ChangeRecord.reinstate ((G.maskSub A).precondition s)
          (maskOrphanRecord G A s)) x p =
        (𝓕.family V).charge G (orphanRule G A s x) (orphanEquiv G A s x p)) ∧
    (∀ x,
      (ChangeRecord.reinstate ((G.maskSub A).precondition s)
          (maskOrphanRecord G A s)).chargedLfp
          ((𝓕.family _).charge (ChangeRecord.reinstate ((G.maskSub A).precondition s)
            (maskOrphanRecord G A s)))
          (ChangeRecord.reinstate ((G.maskSub A).precondition s)
            (maskOrphanRecord G A s)).equalShares x =
        G.chargedLfp ((𝓕.family V).charge G) G.equalShares (orphanRule G A s x)) ∧
    (∀ x (p : (ChangeRecord.reinstate ((G.maskSub A).precondition s)
        (maskOrphanRecord G A s)).Production x),
      (ChangeRecord.reinstate ((G.maskSub A).precondition s)
          (maskOrphanRecord G A s)).chart
          ((𝓕.family _).charge (ChangeRecord.reinstate ((G.maskSub A).precondition s)
            (maskOrphanRecord G A s)))
          (ChangeRecord.reinstate ((G.maskSub A).precondition s)
            (maskOrphanRecord G A s)).equalShares x p =
        G.chart ((𝓕.family V).charge G) G.equalShares (orphanRule G A s x)
          (orphanEquiv G A s x p)) ∧
    ((∀ x,
        (PricingReadout.familyReadout (𝓕.family _) (ChangeRecord.reinstate
            ((G.maskSub A).precondition s) (maskOrphanRecord G A s))).solvedCharge x =
          (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge (orphanRule G A s x)) ∧
      ∀ x (p : (ChangeRecord.reinstate ((G.maskSub A).precondition s)
          (maskOrphanRecord G A s)).Production x),
        PricingReadout.familyBaseRows (𝓕.family _) (ChangeRecord.reinstate
            ((G.maskSub A).precondition s) (maskOrphanRecord G A s)) x p =
          PricingReadout.familyBaseRows (𝓕.family V) G (orphanRule G A s x)
            (orphanEquiv G A s x p)) ∧
    (∀ R : V, R ∉ (G.maskSub A).reachSet s ↔ G.IsMaskOrphan A s R) := by
  have hadm' := (maskOrphanSkeletonIso G A s).isAdmissibleGrammar_of_familyCharge 𝓕 h𝓕 hadm
  obtain ⟨-, hW, hchart, hbase⟩ := SkeletonIso.familyPricing_transport _ G _ s
    (maskOrphanSkeletonIso G A s) 𝓕 h𝓕 hadm'
  refine ⟨maskOrphan_n G A s, fun x p y => maskOrphan_mult G A s x y p, maskOrphan_cost G A s,
    ⟨maskOrphanSkeletonIso G A s⟩, maskOrphan_charge_of_admissible G A s 𝓕 h𝓕 hadm,
    fun x => (hW x).symm, fun x p => (hchart x p).symm,
    ⟨fun x => (hbase.1 x).symm, fun x p => (hbase.2 x p).symm⟩,
    fun R => ?_⟩
  rw [isMaskOrphan_iff_maskSub, mem_reachSet]
  exact ⟨fun h => ⟨hadm.preconditioned R, h⟩, And.right⟩

end MaskOrphanRecord

/-- **Shares read through an isomorphism of skeletons are shares**: a share vector of the target,
read at the images of rules and productions, is a share vector of the source. -/
theorem Skeleton.SkeletonIso.isShareVector_comp {V : Type*} {W : Type*} [Fintype V]
    [Fintype W] {G : PricedGrammars.Skeleton V}
    {H : PricedGrammars.Skeleton W} {s : V} {s' : W} (e : G.SkeletonIso H s s')
    {m : H.ProdFun} (hm : H.IsShareVector m) : G.IsShareVector fun R p ↦ m ((e.ruleEquiv : V → W) R)
    ((e.productionEquiv R : G.Production R → H.Production ((e.ruleEquiv : V → W) R)) p) := by
  refine ⟨fun R p => hm.1 _ _, fun R => ?_⟩
  rw [Equiv.sum_comp (e.productionEquiv R) (m (e.ruleEquiv R)), hm.2 _,
    MaskOrphanRecord.n_skeletonIso e R]

end PricedGrammars
