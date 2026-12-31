/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.GrammarProductRecord
public import PricedGrammars.StructureChange.MergeDuplicationInverse

/-!
# The shares a record holds, and the duplication from a merge's record

A structure change whose own rule for carrying shares cannot hold a row it discards writes that row
down, and the inverse change reads it back. This file supplies the recorded rows and the keep
vectors that read them for three changes:

* **a merge of any number of classes.** A bisimulation merge `μ` of `G` onto `H` is undone by
  copying every merged rule at once, one copy per member of its class, every copy carrying the
  productions of its class's merged rule; an occurrence inside a copy is sent to the member that
  the copy's own fine production references there. This *joint duplication* is isomorphic to `G`
  start to start. The merge's *share record* is every member's row of the shares in force, read
  on the merged productions; at the keep vector each copy takes its member's recorded row.
* **a composition** `G₁[X := s₂]`. The record holds the substituted rule's row; cutting at the
  substituted rule and reinstating it keeps the shares of the rules of `G₁` and gives the
  reinstated rule its recorded row.
* **a product** of `G₁` and `G₂`. The record holds the first factor with its shares; re-rooting at
  the first factor's start with the factor reinstated gives the reinstated rules their recorded
  shares.

## Main definitions

* `Merge.JointRule`, `Merge.jointDuplicate`, `Merge.jointDupStart` — the
  rules of the joint duplication (a merged rule and a member of its class), the joint duplication
  from a bisimulation merge, and its start.
* `Merge.jointDupIso` — the isomorphism of skeletons with starts from the joint duplication
  onto `G`.
* `Merge.sharesRecord`, `Merge.jointDupKeepShares`, `Merge.jointDupShareRules`
  — the merge's share record, the keep vector of the duplication from it, and what that
  duplication offers.
* `ChangeRecord.compositionShareRecord`, `ChangeRecord.cutKeepShares`, `ChangeRecord.cutShareRules`
  — the row a composition records, the keep vector of cutting and reinstating, and its offer.
* `Skeleton.Synchronization.factorShareRecord`,
  `Skeleton.Synchronization.reRootKeepShares`,
  `Skeleton.Synchronization.reRootShareRules` — the first factor's recorded shares, the keep
  vector of re-rooting at its start with the factor reinstated, and its offer.

## Main results

* `Merge.jointDupIso` — for a bisimulation merge (every production map a bijection), the
  joint duplication is isomorphic to `G` start to start, multiplicities and the surcharge field
  included; no hypothesis on the merged grammar's surcharges.
* `Merge.jointDuplicate_mult_emap`, `Merge.jointDuplicate_cost_of` — the
  multiplicities are `G`'s, and under the data hypothesis (every fine production keeps its
  surcharge under the merge) the surcharges are also `H`'s.
* `Merge.jointDupKeepShares_eq_transport` — the keep vector is the transport of the shares
  `m` along `jointDupIso`, with no rescaling.
* `ChangeRecord.cutKeepShares_compositionShareRecord`, `ChangeRecord.isShareVector_cutKeepShares` —
  at the composition's keep vector `composeProdFun m₁ m₂` and the recorded row of `m₁`, the keep
  vector of the cut is `m₁` read through `ChangeRecord.cutAtComposeIso`; at any share vector of the
  composition and the recorded row of a share vector `m₁`, the keep vector of the cut is a share
  vector.
* `ChangeRecord.isShareVector_reinstatedShares` — shares on a skeleton with deleted rules put back
  are a share vector when the survivors' shares are and the recorded rows are positive and sum to
  their production counts.

## Modeling decisions

* **Copies are members, and carry the merged productions.** The rules of the joint duplication are
  the pairs `⟨A', R⟩` of a merged rule and a member of its class (`ClassMembers`), every member
  copied, singleton classes included. The copy of `R` carries the productions of `μ.vmap R` in
  `H`; an occurrence in a production `r` is sent to the member the fine production of `R`
  matching `r` (through the merge's production bijection) references there
  (`Merge.childAt`). So the assignment is read per copy, inside and outside the merged
  rules alike.
* **The production data is `G`'s.** A copy's production carries the surcharge of the matching
  production of `G`; under the data hypothesis of a merge used as a change (the merge keeps every
  production's surcharge) this is `H`'s, `jointDuplicate_cost_of`.
* **Records are rows, not laws.** The share record of a merge is, for every fine rule, the row of
  the shares `m` in force read on the merged productions of its class; the composition records the
  substituted rule's row of `m₁`; the product records `G₁`'s shares. A record is read only by the
  inverse's keep vector and is no part of a priced grammar.
* **Pricing coordinates only.** Every keep vector is built from shares. The law vector offered by
  the duplication from a merge's record is the chart's read-off (`Skeleton.lawShares`) of the
  old pricing's rows carried to the copies; the rows only name a target, the installed object is
  the share vector. Cutting a composition and re-rooting after a product offer no law vector.
* **Composition prunes nothing here.** `Skeleton.composeGraph` keeps every rule of `G₁`
  other than `X`; rules reachable only through `X` are dropped only by preconditioning afterwards.
  The composition record therefore holds `X`'s row alone; the rows of rules pruned with `X` have
  nothing to record on this skeleton.
* **No junk values.** Every definition here is total without a default: the copies, the recorded
  rows and the keep vectors read only data that exists at every argument; no row is rescaled.
* **Re-rooting is preconditioning.** As in `Synchronization.factorRecord_theory`, re-rooting the
  reinstated skeleton at `s₁` is preconditioning it there; the keep vector is read on the
  preconditioned skeleton through `Skeleton.restrictProdFun`. Before re-rooting, the
  product's rules keep the product's shares `m'`; they are dropped by the re-rooting. The
  product exists only where it is not refused, so its record and offer take that proof
  (`¬ sy.IsProductRefused s₁ s₂`).

## Scope

Definitions, unfoldings, the isomorphism of the joint duplication with `G`, the share-vector
property of the keep vector of the cut, and the identity of the keep vectors of the joint
duplication and of the cut with the transport of the recorded rows. Not proved here: that the
keep vector of the joint duplication or of the re-rooting is a share vector; any relation between
the joint duplication and the single-rule duplication `Skeleton.duplicate`, or
`Merge.inverseDuplicationIso`; that merge then
duplication from the record, or composition then cut, or product then re-root, return the solved
charges or the pricing (only the skeleton and the shares are identified); that the offered law
vector is a share vector or prices the carried rows; and anything about rules of `G₁` pruned with
the substituted rule, which `Skeleton.composeGraph` does not prune.

## Tags

merge, duplication, record, share vector, keep vector, composition, product, reversibility
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

/-! ### The joint duplication from a merge's record -/

namespace Merge

open Skeleton GrammarCoarsening

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : Skeleton V} {s : V} {H : Skeleton U}

/-- **The rules of the joint duplication**: a merged rule `A'` together with a member of its class.
Every merged rule is copied once per member, singleton classes included. -/
abbrev JointRule (μ : Merge G s H) : Type := Σ A' : U, ClassMembers μ A'

/-- **The copy a fine rule stands for**: the fine rule `R` as the copy of its class's merged rule
indexed by itself. -/
def jointRuleOf (μ : Merge G s H) (R : V) : μ.JointRule := ⟨μ.vmap R, ⟨R, rfl⟩⟩

/-- **The assignment of an occurrence in a copy**: the reference `z` of a merged production `r` of
the copy of `R` is sent to the copy of the member that the fine production of `R` matching `r`
references there. Here the merge is a bisimulation. -/
noncomputable def jointLab (μ : Merge G s H) (hbis : μ.IsBisimulation) (R : V)
    (r : H.Production (μ.vmap R)) (z : Σ T : U, Fin (H.mult (μ.vmap R) r T)) : μ.JointRule :=
  μ.jointRuleOf (μ.childAt hbis R rfl r z)

/-- **The joint duplication from a bisimulation merge**, the inverse of a merge of any number of
classes: the rules are the pairs of a merged rule and a member of its class; the copy of `R`
carries the productions of `μ.vmap R` in `H`, every occurrence assigned by `jointLab` (read in the
copy it sits in); a production carries the surcharge of the matching production of `G`. -/
noncomputable def jointDuplicate (μ : Merge G s H) (hbis : μ.IsBisimulation) :
    Skeleton μ.JointRule where
  Production x := H.Production (μ.vmap x.2.1)
  eFin x := H.eFin (μ.vmap x.2.1)
  nonempty _ := inferInstance
  mult x r y := Fintype.card {z : Σ T : U, Fin (H.mult (μ.vmap x.2.1) r T) //
    μ.jointLab hbis x.2.1 r z = y}
  cost x r := G.cost x.2.1 ((μ.productionEquiv hbis x.2.1).symm r)
  cost_nonneg x _ := G.cost_nonneg x.2.1 _

/-- **The start of the joint duplication**: the copy of the start (its class is a singleton). -/
def jointDupStart (μ : Merge G s H) : μ.JointRule := μ.jointRuleOf s

/-- The surcharge of a copy's production is that of the matching production of `G`. Here the merge
is a bisimulation. -/
theorem jointDuplicate_cost (μ : Merge G s H) (hbis : μ.IsBisimulation) (x : μ.JointRule)
    (r : H.Production (μ.vmap x.2.1)) :
    (μ.jointDuplicate hbis).cost x r = G.cost x.2.1 ((μ.productionEquiv hbis x.2.1).symm r) := rfl

/-- **The multiplicities of the joint duplication are those of `G`**: at the copy of `R`, the image
of a fine production `p` references the copy of `S` as often as `p` references `S`. Here the merge
is a bisimulation. -/
theorem jointDuplicate_mult_emap (μ : Merge G s H) (hbis : μ.IsBisimulation) (R : V)
    (p : G.Production R) (y : μ.JointRule) :
    (μ.jointDuplicate hbis).mult (μ.jointRuleOf R) (μ.emap R p) y = G.mult R p y.2.1 := by
  change Fintype.card {z // μ.jointLab hbis R (μ.emap R p) z = y} = _
  rw [← SplitGrammar.card_refAt G p y.2.1]
  refine Fintype.card_congr (Equiv.subtypeEquiv (μ.ref R p) fun z => ?_)
  unfold jointLab
  rw [μ.childAt_emap hbis R p z]
  obtain ⟨B, S, hS⟩ := y
  change (⟨μ.vmap (μ.ref R p z).1, ⟨(μ.ref R p z).1, rfl⟩⟩ : μ.JointRule) = ⟨B, S, hS⟩ ↔
    (μ.ref R p z).1 = S
  constructor
  · intro h
    exact congrArg (fun x : μ.JointRule => x.2.1) h
  · intro h
    subst h hS
    rfl

/-- **The joint duplication is isomorphic to `G`**, start to start: a copy is the member it stands
for, a copy's production is the matching production of `G` through the merge's production bijection,
and multiplicities and surcharges agree. Here the merge is a bisimulation. -/
noncomputable def jointDupIso (μ : Merge G s H) (hbis : μ.IsBisimulation) :
    (μ.jointDuplicate hbis).SkeletonIso G μ.jointDupStart s where
  ruleEquiv := Equiv.sigmaFiberEquiv μ.vmap
  ruleEquiv_start := rfl
  productionEquiv x := (μ.productionEquiv hbis x.2.1).symm
  mult_eq x r y := by
    obtain ⟨A', R, hR⟩ := x
    subst hR
    obtain ⟨p, rfl⟩ := (μ.productionEquiv hbis R).surjective r
    change G.mult R ((μ.productionEquiv hbis R).symm (μ.productionEquiv hbis R p)) y.2.1 = _
    rw [Equiv.symm_apply_apply]
    exact (μ.jointDuplicate_mult_emap hbis R p y).symm
  cost_eq _ _ := rfl

/-- **Under the data hypothesis the copies carry `H`'s surcharges**: when the merge keeps every
production's surcharge, a copy's production carries the surcharge of the merged production. Here the
merge is a bisimulation. -/
theorem jointDuplicate_cost_of (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p)
    (x : μ.JointRule) (r : H.Production (μ.vmap x.2.1)) :
    (μ.jointDuplicate hbis).cost x r = H.cost (μ.vmap x.2.1) r := by
  rw [jointDuplicate_cost, ← hcost]
  exact congrArg _ ((μ.productionEquiv hbis x.2.1).apply_symm_apply r)

/-! #### The share record and the keep vector of the duplication from it -/

/-- **The share record of a merge**: the row of the shares `m` in force at every member `R` of
every class, read on the merged productions of its class through the merge's production bijection.
It is recorded beside the member assignment and read only by the duplication from the record. Here
the merge is a bisimulation. -/
noncomputable def sharesRecord (μ : Merge G s H) (hbis : μ.IsBisimulation) (m : G.ProdFun)
    (R : V) : H.Production (μ.vmap R) → ℝ :=
  fun r => m R ((μ.productionEquiv hbis R).symm r)

/-- **The keep vector of the duplication from a merge's record**: each copy takes its member's
recorded row. No rescaling acts: a recorded row of a share vector already sums to its production
count. Here the merge is a bisimulation. -/
noncomputable def jointDupKeepShares (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (m : G.ProdFun) : (μ.jointDuplicate hbis).ProdFun :=
  fun x r => μ.sharesRecord hbis m x.2.1 r

/-- **The keep vector is the transport of the shares along `jointDupIso`**: at every copy and
production it is the share of the matching rule and production of `G`. Here the merge is a
bisimulation. -/
theorem jointDupKeepShares_eq_transport (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (m : G.ProdFun) (x : μ.JointRule) (r : (μ.jointDuplicate hbis).Production x) :
    μ.jointDupKeepShares hbis m x r =
      m ((μ.jointDupIso hbis).ruleEquiv x) ((μ.jointDupIso hbis).productionEquiv x r) := rfl

/-- **What the duplication from a merge's record offers**: the keep vector reading the share record
of `m`; and the law vector, the share vector at a charge `γ'` of the joint duplication whose pricing
is the old pricing's rows `chart γ m` carried to the copies (a target only; the installed object is
the chart's read-off of them). Here the merge is a bisimulation. -/
noncomputable def jointDupShareRules (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (γ' : (μ.jointDuplicate hbis).ProdFun) (γ m : G.ProdFun) :
    ShareRules (μ.jointDuplicate hbis) where
  keep := some (μ.jointDupKeepShares hbis m)
  law := some ((μ.jointDuplicate hbis).lawShares γ' (μ.jointDupKeepShares hbis (G.chart γ m)))

/-- The keep vector offered by the duplication from a merge's record. Here the merge is a
bisimulation. -/
@[simp]
theorem jointDupShareRules_keep (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (γ' : (μ.jointDuplicate hbis).ProdFun) (γ m : G.ProdFun) :
    (μ.jointDupShareRules hbis γ' γ m).keep = some (μ.jointDupKeepShares hbis m) := rfl

/-- The law vector offered by the duplication from a merge's record. Here the merge is a
bisimulation. -/
@[simp]
theorem jointDupShareRules_law (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (γ' : (μ.jointDuplicate hbis).ProdFun) (γ m : G.ProdFun) :
    (μ.jointDupShareRules hbis γ' γ m).law =
      some ((μ.jointDuplicate hbis).lawShares γ' (μ.jointDupKeepShares hbis (G.chart γ m))) :=
  rfl

end Merge

/-! ### Shares on a skeleton with deleted rules put back -/

namespace ChangeRecord

open Skeleton

/-- **Shares with recorded rows put back are a share vector** when the survivors' shares `m'` are
a share vector and every recorded row is positive and sums to its production count. -/
theorem isShareVector_reinstatedShares {U : Type} [Fintype U] {H : Skeleton U} {D : Type}
    [Fintype D] (r : RuleRecord H D) {m' : H.ProdFun} (hm' : H.IsShareVector m')
    {rows : ∀ R, r.Production R → ℝ} (hpos : ∀ R p, 0 < rows R p)
    (hsum : ∀ R, ∑ p : (reinstateRules H r).Production (Sum.inr R), rows R p =
      ((reinstateRules H r).n (Sum.inr R) : ℝ)) :
    (reinstateRules H r).IsShareVector (reinstatedShares H r m' rows) := by
  refine ⟨fun x p => ?_, fun x => ?_⟩
  · rcases x with R | R
    · exact hm'.1 R p
    · exact hpos R p
  · rcases x with R | R
    · exact hm'.2 R
    · exact hsum R

/-- The rows of a share vector sum to the production counts. -/
theorem sum_eq_n_of_isShareVector {V : Type} [Fintype V] {G : Skeleton V} {m : G.ProdFun}
    (hm : G.IsShareVector m) (R : V) : ∑ p : G.Production R, m R p = (G.n R : ℝ) := by
  exact hm.2 R

/-! ### The row a composition records, and cutting at the substituted rule -/

variable {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- **The row a composition `G₁[X := s₂]` records**, beside its record of the substituted rule's
production list: the row of the shares `m₁` of `G₁` at `X`. -/
def compositionShareRecord (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)
    (m₁ : G₁.ProdFun) : ∀ R, (compositionRecord G₁ X G₂ s₂).Production R → ℝ :=
  fun R p => m₁ R.1 p

/-- **The keep vector of cutting a composition and reinstating the substituted rule**, from the
shares `m'` in force on the composition and a recorded row `rows`: the rules of `G₁` keep their
shares in `m'`, the reinstated rule takes the recorded row. No rescaling acts: no row of `G₁`
changes its production count. -/
def cutKeepShares (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)
    (m' : (Skeleton.composeGraph G₁ X G₂ s₂).ProdFun)
    (rows : ∀ R, (compositionRecord G₁ X G₂ s₂).Production R → ℝ) :
    (cutAt (Skeleton.composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).ProdFun :=
  reinstatedShares (leftSummand (Skeleton.composeGraph G₁ X G₂ s₂))
    (compositionRecord G₁ X G₂ s₂) (fun R p => m' (Sum.inl R) p) rows

/-- **What cutting a composition and reinstating the substituted rule offers**: the keep vector
reading the recorded row, and no law vector. -/
def cutShareRules (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)
    (m' : (Skeleton.composeGraph G₁ X G₂ s₂).ProdFun)
    (rows : ∀ R, (compositionRecord G₁ X G₂ s₂).Production R → ℝ) :
    ShareRules (cutAt (Skeleton.composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂))
    where
  keep := some (cutKeepShares G₁ X G₂ s₂ m' rows)
  law := none

/-- The keep vector at a rule of `G₁` other than the substituted one is the composition's share. -/
@[simp]
theorem cutKeepShares_inl (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)
    (m' : (Skeleton.composeGraph G₁ X G₂ s₂).ProdFun)
    (rows : ∀ R, (compositionRecord G₁ X G₂ s₂).Production R → ℝ) (R : {R : V₁ // R ≠ X})
    (p : G₁.Production R.1) : cutKeepShares G₁ X G₂ s₂ m' rows (Sum.inl R) p = m' (Sum.inl R) p
        := rfl

/-- The keep vector at the reinstated rule is the recorded row. -/
@[simp]
theorem cutKeepShares_inr (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)
    (m' : (Skeleton.composeGraph G₁ X G₂ s₂).ProdFun)
    (rows : ∀ R, (compositionRecord G₁ X G₂ s₂).Production R → ℝ) (R : {R : V₁ // ¬ (R ≠ X)})
    (p : G₁.Production R.1) : cutKeepShares G₁ X G₂ s₂ m' rows (Sum.inr R) p = rows R p := rfl

/-- The offer of the cut carries its keep vector. -/
@[simp]
theorem cutShareRules_keep (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)
    (m' : (Skeleton.composeGraph G₁ X G₂ s₂).ProdFun)
    (rows : ∀ R, (compositionRecord G₁ X G₂ s₂).Production R → ℝ) :
    (cutShareRules G₁ X G₂ s₂ m' rows).keep = some (cutKeepShares G₁ X G₂ s₂ m' rows) := rfl

/-- The cut offers no law vector. -/
@[simp]
theorem cutShareRules_law (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)
    (m' : (Skeleton.composeGraph G₁ X G₂ s₂).ProdFun)
    (rows : ∀ R, (compositionRecord G₁ X G₂ s₂).Production R → ℝ) :
    (cutShareRules G₁ X G₂ s₂ m' rows).law = none := rfl

/-- **At the composition's keep vector of shares `m₁` of `G₁` and `m₂` of `G₂` and the recorded row
of `m₁`, the cut's keep vector is the transport of `m₁`** through `cutAtComposeIso`: every rule of
the cut skeleton carries the shares of the rule of `G₁` it is read as. -/
theorem cutKeepShares_compositionShareRecord (G₁ : Skeleton V₁) (X : V₁)
    (G₂ : Skeleton V₂) (s₂ : V₂) (m₁ : G₁.ProdFun) (m₂ : G₂.ProdFun)
    (x : {R : V₁ // R ≠ X} ⊕ {R : V₁ // ¬ (R ≠ X)})
    (p : (cutAt (Skeleton.composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).Production
        x) :
    cutKeepShares G₁ X G₂ s₂ (Skeleton.composeProdFun G₁ X G₂ s₂ m₁ m₂)
        (compositionShareRecord G₁ X G₂ s₂ m₁) x p =
      m₁ (restoredComposeRule X x) (cutAtComposeEquiv G₁ X G₂ s₂ x p) := by
  cases x <;> rfl

/-- **The keep vector of the cut is a share vector** when the composition's shares are and the
recorded row is that of a share vector of `G₁`. -/
theorem isShareVector_cutKeepShares (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂)
    (s₂ : V₂) {m' : (Skeleton.composeGraph G₁ X G₂ s₂).ProdFun}
    (hm' : (Skeleton.composeGraph G₁ X G₂ s₂).IsShareVector m') {m₁ : G₁.ProdFun}
    (hm₁ : G₁.IsShareVector m₁) :
    (cutAt (Skeleton.composeGraph G₁ X G₂ s₂) (compositionRecord G₁ X G₂ s₂)).IsShareVector
      (cutKeepShares G₁ X G₂ s₂ m' (compositionShareRecord G₁ X G₂ s₂ m₁)) :=
  isShareVector_reinstatedShares (compositionRecord G₁ X G₂ s₂)
    ⟨fun R p => hm'.1 (Sum.inl R) p, fun R => hm'.2 (Sum.inl R)⟩
    (fun (R : {R : V₁ // ¬ (R ≠ X)}) p => hm₁.1 R.1 p)
    fun (R : {R : V₁ // ¬ (R ≠ X)}) => sum_eq_n_of_isShareVector hm₁ R.1

end ChangeRecord

/-! ### The shares a product records, and re-rooting at the first factor -/

namespace Skeleton

namespace Synchronization

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  {G₁ : Skeleton V₁} {G₂ : Skeleton V₂} (sy : Synchronization G₁ G₂) (s₁ : V₁)
  (s₂ : V₂) (hr : ¬ sy.IsProductRefused s₁ s₂)

/-- **The shares a product records** beside the first factor: the shares `m₁` of `G₁`, on the
productions of the recorded rules. Here the product is unrefused. -/
def factorShareRecord (m₁ : G₁.ProdFun) : ∀ R, (sy.factorRecord s₁ s₂ hr).Production R → ℝ :=
  fun R p => m₁ R p

/-- **The keep vector of re-rooting at the first factor's start with the factor reinstated**, from
the shares `m'` in force on the product and recorded rows `rows`: on the reinstated skeleton the
product's rules keep `m'` and the reinstated rules take the recorded rows; the keep vector is that,
read on the rules the reinstated start reaches. Here the product is unrefused. -/
noncomputable def reRootKeepShares (m' : (sy.product s₁ s₂ hr).ProdFun)
    (rows : ∀ R, (sy.factorRecord s₁ s₂ hr).Production R → ℝ) :
    ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
      (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).ProdFun :=
  (ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).restrictProdFun
    (Sum.inr s₁)
    (ChangeRecord.reinstatedShares (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr) m' rows)

/-- **What re-rooting at the first factor's start with the factor reinstated offers**: the keep
vector reading the recorded shares, and no law vector. Here the product is unrefused. -/
noncomputable def reRootShareRules (m' : (sy.product s₁ s₂ hr).ProdFun)
    (rows : ∀ R, (sy.factorRecord s₁ s₂ hr).Production R → ℝ) :
    ShareRules ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
      (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)) where
  keep := some (sy.reRootKeepShares s₁ s₂ hr m' rows)
  law := none

/-- The offer of the re-rooting carries its keep vector. Here the product is unrefused. -/
@[simp]
theorem reRootShareRules_keep (m' : (sy.product s₁ s₂ hr).ProdFun)
    (rows : ∀ R, (sy.factorRecord s₁ s₂ hr).Production R → ℝ) :
    (sy.reRootShareRules s₁ s₂ hr m' rows).keep =
      some (sy.reRootKeepShares s₁ s₂ hr m' rows) := rfl

/-- The re-rooting offers no law vector. Here the product is unrefused. -/
@[simp]
theorem reRootShareRules_law (m' : (sy.product s₁ s₂ hr).ProdFun)
    (rows : ∀ R, (sy.factorRecord s₁ s₂ hr).Production R → ℝ) :
    (sy.reRootShareRules s₁ s₂ hr m' rows).law = none := rfl

end Synchronization

end Skeleton

end PricedGrammars
