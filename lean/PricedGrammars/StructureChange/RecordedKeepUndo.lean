/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.CarriedTriple
public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.ForgetShares
public import PricedGrammars.StructureChange.KeptRestrictionRecord
public import PricedGrammars.StructureChange.RecordShares
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.RecordedInverseData
import PricedGrammars.StructureChange.ReplicatingPricing
import PricedGrammars.StructureChange.SkeletonIsoPricing

/-!
# Recorded inverses at the keep vector return the shares and the pricing

A structure change that deletes skeleton writes a record, and beside it a share record: the
shares of what it deleted. Undoing the change reads both. This file follows the keep vector — the
shares each step hands on when it keeps the shares in force — through the change and its recorded
inverse, for the restriction to the productive part, a composition, a product, a constraint by a
tree automaton and a depth limit, and shows that the shares one started from come back, and with
them the from-zero solves and the pricing output.

## Main results

* `ChangeRecord.reinstateKeepShares_restrictionShareRecord` — for a share vector `m`, the keep
  vector of the reinstatement reading the share record the restriction to the productive part writes
  at a start that derives (`ChangeRecord.restrictionShareRecord`), at the restriction's keep vector,
  is `m`.
* `ChangeRecord.reinstate_restriction_keep_pricing` — for a productive `G`, a share
  vector `m` and a naming-invariant family: the restriction's keep vector, then the reinstatement
  of the pruned rules reading the share record the restriction writes at `m`, return `m` along the
  isomorphism `ChangeRecord.reinstateRestrictionSkeletonIso`, and the family's chart and from-zero
  solves at the returned shares are `G`'s at `m`.
* `ChangeRecord.compose_undo_keep_pricing` — for share vectors `m₁`, `m₂`, `G₁` admissible under a
  naming-invariant family and a composition at a rule other than the start of `G₁`, whose own start
  derives: the composition's keep vector, the restriction at its start, the reinstatement from the
  restriction's share record, the shares carried back along `ChangeRecord.reinstateRestrictionIso`,
  and the cut at the substituted rule reading the composition's share record return `m₁` along
  `ChangeRecord.cutAtComposeSkeletonIso`, with `G₁`'s chart and solved charges at `m₁`.
* `Skeleton.Synchronization.factor_undo_keep_pricing` — for any shares `m₁`, `m₂`, any
  charge `γ₂` of the second factor and any charge of the product, `G₁` admissible under a
  naming-invariant family and a product that is not refused: re-rooting at the first factor's
  start, reading the factor's share record, returns `m₁` along
  `Synchronization.factorSkeletonIso`, with `G₁`'s chart and solved charges at `m₁`.
* `Skeleton.TreeAutomaton.constrain_undo_keep` — for a share vector `m`, any charges and a
  constraint that is not refused: the constraint's keep vector, the reinstatement of the
  restriction along the transitions from its share record
  (`ChangeRecord.keptRestrictionShareRecord`), read at the old rules of the product skeleton, and
  the forgetting of the states, each at its keep vector, return `m` on `G` itself.
* `Skeleton.depth_undo_keep` — at a bound `K ≠ 0` that is not refused, the depth limit's keep vector
  exists, and the inverse whose record is the rows themselves hands those rows back; this clause
  holds by definition.

## Modeling decisions

* **The share records are those the changes write.** The restriction's holds the old rows of the
  pruned rules and the old shares of the deleted productions, `ChangeRecord.restrictionShareRecord`,
  written at the shares in force; the composition's holds the row of the substituted rule
  (`ChangeRecord.compositionShareRecord`); the product's holds the first factor's shares
  (`Synchronization.factorShareRecord`); the constraint's is the restriction along the transitions'
  (`ChangeRecord.keptRestrictionShareRecord`), written at the annotation's refined shares with `1`
  at each fresh start production.
* **Steps between inverses carry shares along isomorphisms.** Where an inverse returns a skeleton
  only up to an isomorphism of grammars, the shares are pulled back along its inverse
  (`GrammarCoarsening.Coarsening.pullProdFun` of `GrammarIso.Iso.symm`, read back by
  `GrammarIso.Iso.symm_pullProdFun_eq` in `SkeletonIsoInverse`); deleting the fresh start
  of a constraint keeps the rows of the old rules.
* **Pricing coordinates only.** Every object compared is a share vector, a charge, a from-zero
  solve or the pricing output.

## Scope

The pricing clauses read the family's charges: the restriction needs `G` productive,
the composition and the product need `G₁` admissible under a naming-invariant family. The
restriction, the composition and the constraint need the starting shares to be share vectors; the
product reads no property of `m₁`. The constraint's statement is about shares only: it returns `m`
on `G` itself, so `G`'s charge and pricing at `m` come back with it; it uses no admissibility, and
asks only that the constraint not be refused, so that the restriction is formed. Each restriction,
product and depth limit is formed only where it is not refused: the composition asks that its start
derive, the product that it not be refused, the depth limit that its bound not be refused. The
depth-limit statement is bookkeeping (the record is the rows), and says nothing about the depth
replication; that the forgotten rows of the depth replication reinstated from the
restriction's record do not return `m` is `DepthKeepWitness.depth_keep_witness`. Only the keep
vector is followed; the law vectors of the steps are not read.

## Tags

record, share record, keep vector, restriction, composition, product, constraint, depth limit,
reinstatement, pricing transport
-/

@[expose] public section

namespace PricedGrammars

namespace ChangeRecord

open Skeleton MaskOrphanRecord

section Restriction

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The restriction and its reinstatement, both at the keep vector, return the shares**: for a
share vector `m` of `G` and a start that derives, the keep vector of reinstating the pruned rules
and the deleted productions from the restriction's record and share record, applied to the
restriction's keep vector, gives every production its share `m`, read through `restoredRule` and
`reinstateRestrictionEquiv`. -/
theorem reinstateKeepShares_restrictionShareRecord (G : Skeleton V) (s : V)
    (hs : G.IsProductive s) {m : G.ProdFun} (hm : G.IsShareVector m) :
    reinstateKeepShares (G.restrictToProductive s hs) (restrictionRecord G s hs)
        (restrictionShareRecord G s hs m)
        (G.restrictionKeepShares s hs m) =
      fun x e => m (restoredRule G s hs x) (reinstateRestrictionEquiv G s hs x e) := by
  refine unmaskKeepShares_eq_of _ _ _ _ (fun x e => ?_) fun x => ?_
  · rcases x with R | R <;> rcases e with q | d
    · have ht : 0 < ∑ q' : (G.restrictToProductive s hs).Production R, m R.1 q'.1 :=
        Finset.sum_pos (fun q' _ => hm.1 _ q'.1) ⟨q, Finset.mem_univ _⟩
      have hk : (0 : ℝ) < (G.restrictToProductive s hs).n R := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨q⟩
      change G.restrictionKeepShares s hs m R q *
          (∑ q' : (G.restrictToProductive s hs).Production R, m R.1 q'.1) /
          ∑ q' : (G.restrictToProductive s hs).Production R,
            G.restrictionKeepShares s hs m R q' =
        m R.1 q.1
      exact mul_sum_div_sum_of_eq_smul (div_pos hk ht).ne' ht.ne'
        (fun j => (rescaleRows_apply _ _ R j).trans (mul_div_right_comm _ _ _)) q
    · rfl
    · have ht : 0 < ∑ q' : G.Production R.1, m R.1 q' :=
        Finset.sum_pos (fun q' _ => hm.1 _ q') ⟨q, Finset.mem_univ _⟩
      change m R.1 q * (∑ q' : G.Production R.1, m R.1 q') /
          ∑ q' : G.Production R.1, m R.1 q' = m R.1 q
      exact mul_sum_div_sum_of_eq_smul one_ne_zero ht.ne' (fun j => (one_mul _).symm) q
    · exact PEmpty.elim d
  · have hn : (unmask (reinstateRules (G.restrictToProductive s hs)
        (restrictionRecord G s hs).rules) (restrictionRecord G s hs).prods).n x =
        G.n (restoredRule G s hs x) := reinstate_restriction_n G s hs x
    rw [hn, ← hm.2 _]
    exact Equiv.sum_comp (reinstateRestrictionEquiv G s hs x) (m (restoredRule G s hs x))

/-- **The restriction at KEEP, undone at KEEP, returns the shares and the pricing.** For a
productive `G`, a share vector `m` and a naming-invariant family, the restriction's keep vector and
the reinstatement reading the share record the restriction writes at `m` hand on shares whose last
is `m` along the isomorphism of the reinstated restriction with `G`; along it the family's chart and
from-zero solves at those shares are `G`'s at `m`. -/
theorem reinstate_restriction_keep_pricing (G : Skeleton V) (s : V) (m : G.ProdFun)
    (hm : G.IsShareVector m) (hp : G.Productive)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant) :
    ∃ (m₁ : (G.restrictToProductive s (hp s)).ProdFun)
      (m₂ : (ChangeRecord.reinstate (G.restrictToProductive s (hp s))
        (ChangeRecord.restrictionRecord G s (hp s))).ProdFun),
      handOn (G.restrictionShareRules s (hp s)
          ((𝓕.family _).charge (G.restrictToProductive s (hp s)))
          ((𝓕.family V).charge G) m) .keep = some m₁ ∧
      handOn (ChangeRecord.reinstateShareRules (G.restrictToProductive s (hp s))
          (ChangeRecord.restrictionRecord G s (hp s))
          (ChangeRecord.restrictionShareRecord G s (hp s) m) m₁) .keep =
        some m₂ ∧
      ∃ e : (ChangeRecord.reinstate (G.restrictToProductive s (hp s))
          (ChangeRecord.restrictionRecord G s (hp s))).SkeletonIso G
          (Sum.inl (G.restrictStart s (hp s))) s,
        (∀ x (p : (ChangeRecord.reinstate (G.restrictToProductive s (hp s))
            (ChangeRecord.restrictionRecord G s (hp s))).Production x),
          (⟨e.ruleEquiv x, e.productionEquiv x p⟩ : Σ R, G.Production R) =
            ⟨ChangeRecord.restoredRule G s (hp s) x,
              ChangeRecord.reinstateRestrictionEquiv G s (hp s) x p⟩) ∧
        (∀ x (p : (ChangeRecord.reinstate (G.restrictToProductive s (hp s))
            (ChangeRecord.restrictionRecord G s (hp s))).Production x),
          m₂ x p = m (e.ruleEquiv x) (e.productionEquiv x p) ∧
          (ChangeRecord.reinstate (G.restrictToProductive s (hp s))
              (ChangeRecord.restrictionRecord G s (hp s))).chart
              ((𝓕.family _).charge (ChangeRecord.reinstate
                (G.restrictToProductive s (hp s))
                (ChangeRecord.restrictionRecord G s (hp s)))) m₂ x p =
            G.chart ((𝓕.family V).charge G) m (e.ruleEquiv x) (e.productionEquiv x p)) ∧
        ∀ x,
          (ChangeRecord.reinstate (G.restrictToProductive s (hp s))
              (ChangeRecord.restrictionRecord G s (hp s))).chargedLfp
              ((𝓕.family _).charge (ChangeRecord.reinstate
                (G.restrictToProductive s (hp s))
                (ChangeRecord.restrictionRecord G s (hp s)))) m₂ x =
            G.chargedLfp ((𝓕.family V).charge G) m (e.ruleEquiv x) := by
  set hs := hp s
  set e := reinstateRestrictionSkeletonIso G s hs
  have hm₂ : ∀ x p, reinstateKeepShares (G.restrictToProductive s hs) (restrictionRecord G s hs)
      (restrictionShareRecord G s hs m)
      (G.restrictionKeepShares s hs m) x p =
        m (e.ruleEquiv x) (e.productionEquiv x p) := by
    intro x p
    refine (congrFun (congrFun
      (reinstateKeepShares_restrictionShareRecord G s hs hm) x) p).trans ?_
    rcases x with R | R <;> rfl
  have hγ := (e.familyPricing_of_target 𝓕 h𝓕 hp).1
  have key := e.chargedLfp_chart_eq (γ := (𝓕.family _).charge _)
    (γ' := (𝓕.family V).charge G) (m' := m) (fun R p => ((hγ R p).1).symm)
    (fun R p => (hm₂ R p).symm)
  exact ⟨_, _, handOn_keep_some _ rfl, handOn_keep_some _ rfl, e, fun _ _ => rfl,
    fun x p => ⟨hm₂ x p, ((key.2 x p)).symm⟩, fun x => (key.1 x).symm⟩

end Restriction

section Compose

variable {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- **A composition at KEEP, undone at KEEP, returns `G₁`'s shares and pricing.** The composition's
keep vector, the restriction at its start (which derives), the reinstatement from the restriction's
share record, the shares carried back to the composition, and the cut reading the composition's
share record hand on shares whose last is `m₁` along the isomorphism of the cut with `G₁`; along it
the family's chart and from-zero solves at those shares are `G₁`'s at `m₁`. Here `𝓕` is naming
invariant, `G₁` is admissible from `s₁` at the family's charge, `m₁` and `m₂` are share vectors and
the rule `X`, at which `G₂` is composed, is not the start `s₁`. -/
theorem compose_undo_keep_pricing (G₁ : Skeleton V₁) (s₁ X : V₁) (hX : s₁ ≠ X)
    (G₂ : Skeleton V₂) (s₂ : V₂) (m₁ : G₁.ProdFun) (hm₁ : G₁.IsShareVector m₁)
    (m₂ : G₂.ProdFun) (hm₂ : G₂.IsShareVector m₂) (𝓕 : UniformCostFamily.{0})
    (h𝓕 : 𝓕.IsNamingInvariant) (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁))
    (hs : (composeGraph G₁ X G₂ s₂).IsProductive (composeStart X s₁ hX)) :
    ∃ (m' : (composeGraph G₁ X G₂ s₂).ProdFun)
      (m'₁ : ((composeGraph G₁ X G₂ s₂).restrictToProductive (composeStart X s₁ hX) hs).ProdFun)
      (m'₂ : (ChangeRecord.reinstate ((composeGraph G₁ X G₂ s₂).restrictToProductive
        (composeStart X s₁ hX) hs) (ChangeRecord.restrictionRecord (composeGraph G₁ X G₂ s₂)
          (composeStart X s₁ hX) hs)).ProdFun)
      (m'' : (ChangeRecord.cutAt (composeGraph G₁ X G₂ s₂)
        (ChangeRecord.compositionRecord G₁ X G₂ s₂)).ProdFun),
      handOn (composeShareRules G₁ X G₂ s₂ m₁ m₂) .keep = some m' ∧
      handOn ((composeGraph G₁ X G₂ s₂).restrictionShareRules (composeStart X s₁ hX) hs
          ((𝓕.family _).charge ((composeGraph G₁ X G₂ s₂).restrictToProductive
            (composeStart X s₁ hX) hs))
          ((𝓕.family _).charge (composeGraph G₁ X G₂ s₂)) m') .keep = some m'₁ ∧
      handOn (ChangeRecord.reinstateShareRules ((composeGraph G₁ X G₂ s₂).restrictToProductive
          (composeStart X s₁ hX) hs) (ChangeRecord.restrictionRecord (composeGraph G₁ X G₂ s₂)
            (composeStart X s₁ hX) hs)
          (ChangeRecord.restrictionShareRecord (composeGraph G₁ X G₂ s₂)
            (composeStart X s₁ hX) hs m') m'₁) .keep =
        some m'₂ ∧
      handOn (ChangeRecord.cutShareRules G₁ X G₂ s₂
          ((ChangeRecord.reinstateRestrictionIso (composeGraph G₁ X G₂ s₂)
            (composeStart X s₁ hX) hs).symm.coarsening.pullProdFun m'₂)
          (ChangeRecord.compositionShareRecord G₁ X G₂ s₂ m₁)) .keep = some m'' ∧
      ∃ e : (ChangeRecord.cutAt (composeGraph G₁ X G₂ s₂)
          (ChangeRecord.compositionRecord G₁ X G₂ s₂)).SkeletonIso G₁ (Sum.inl ⟨s₁, hX⟩) s₁,
        (∀ x (p : (ChangeRecord.cutAt (composeGraph G₁ X G₂ s₂)
            (ChangeRecord.compositionRecord G₁ X G₂ s₂)).Production x),
          (⟨e.ruleEquiv x, e.productionEquiv x p⟩ : Σ R, G₁.Production R) =
            ⟨ChangeRecord.restoredComposeRule X x,
              ChangeRecord.cutAtComposeEquiv G₁ X G₂ s₂ x p⟩) ∧
        (∀ x (p : (ChangeRecord.cutAt (composeGraph G₁ X G₂ s₂)
            (ChangeRecord.compositionRecord G₁ X G₂ s₂)).Production x),
          m'' x p = m₁ (e.ruleEquiv x) (e.productionEquiv x p) ∧
          (ChangeRecord.cutAt (composeGraph G₁ X G₂ s₂)
              (ChangeRecord.compositionRecord G₁ X G₂ s₂)).chart
              ((𝓕.family _).charge (ChangeRecord.cutAt (composeGraph G₁ X G₂ s₂)
                (ChangeRecord.compositionRecord G₁ X G₂ s₂))) m'' x p =
            G₁.chart ((𝓕.family V₁).charge G₁) m₁ (e.ruleEquiv x) (e.productionEquiv x p)) ∧
        ∀ x,
          (ChangeRecord.cutAt (composeGraph G₁ X G₂ s₂)
              (ChangeRecord.compositionRecord G₁ X G₂ s₂)).chargedLfp
              ((𝓕.family _).charge (ChangeRecord.cutAt (composeGraph G₁ X G₂ s₂)
                (ChangeRecord.compositionRecord G₁ X G₂ s₂))) m'' x =
            G₁.chargedLfp ((𝓕.family V₁).charge G₁) m₁ (e.ruleEquiv x) := by
  set C := composeGraph G₁ X G₂ s₂
  set c := composeStart X s₁ hX
  set m' := composeProdFun G₁ X G₂ s₂ m₁ m₂
  have hm' : C.IsShareVector m' := isShareVector_composeProdFun G₁ X G₂ s₂ hm₁ hm₂
  have hpull : (reinstateRestrictionIso C c hs).symm.coarsening.pullProdFun
      (reinstateKeepShares (C.restrictToProductive c hs) (restrictionRecord C c hs)
        (restrictionShareRecord C c hs m')
        (C.restrictionKeepShares c hs m')) = m' := by
    refine GrammarIso.Iso.symm_pullProdFun_eq _ fun x p => ?_
    refine (congrFun (congrFun
      (reinstateKeepShares_restrictionShareRecord C c hs hm') x) p).trans ?_
    rcases x with R | R <;> rfl
  set e := cutAtComposeSkeletonIso G₁ X G₂ s₂ s₁ hX
  have hm : ∀ x p, cutKeepShares G₁ X G₂ s₂ m' (compositionShareRecord G₁ X G₂ s₂ m₁) x p =
      m₁ (e.ruleEquiv x) (e.productionEquiv x p) :=
    cutKeepShares_compositionShareRecord G₁ X G₂ s₂ m₁ m₂
  have hγ := (e.familyPricing_of_target 𝓕 h𝓕 hadm₁.productive).1
  have key := e.chargedLfp_chart_eq (γ := (𝓕.family _).charge _)
    (γ' := (𝓕.family V₁).charge G₁) (m' := m₁) (fun R p => ((hγ R p).1).symm)
    (fun R p => (hm R p).symm)
  refine ⟨m', _, _, cutKeepShares G₁ X G₂ s₂ m' (compositionShareRecord G₁ X G₂ s₂ m₁),
    handOn_keep_some _ rfl, handOn_keep_some _ rfl, handOn_keep_some _ rfl,
    handOn_keep_some _ ?_, e, fun _ _ => rfl,
    fun x p => ⟨hm x p, (key.2 x p).symm⟩, fun x => (key.1 x).symm⟩
  rw [cutShareRules_keep, hpull]

end Compose

end ChangeRecord

namespace Skeleton

namespace Synchronization

open ChangeRecord

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]

/-- **A product at KEEP, undone at KEEP, returns `G₁`'s shares and pricing.** For `G₁` admissible
under a naming-invariant family and a product that is not refused, re-rooting at the first factor's
start with the factor reinstated reads the recorded shares `m₁`: along the isomorphism of the
re-rooted skeleton with `G₁` the returned shares are `m₁`, and the family's chart and from-zero
solves at them are `G₁`'s at `m₁`. -/
theorem factor_undo_keep_pricing (G₁ : Skeleton V₁) (G₂ : Skeleton V₂) (s₁ : V₁)
    (s₂ : V₂) (sy : Synchronization G₁ G₂) (hr : ¬ sy.IsProductRefused s₁ s₂) (m₁ : G₁.ProdFun)
    (γ₂ m₂ : G₂.ProdFun) (γ' : (sy.product s₁ s₂ hr).ProdFun) (𝓕 : UniformCostFamily.{0})
    (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁)) :
    ∃ (m' : (sy.product s₁ s₂ hr).ProdFun)
      (m'' : ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
        (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).ProdFun),
      handOn (sy.shareRules s₁ s₂ hr γ' ((𝓕.family V₁).charge G₁) m₁ γ₂ m₂) .keep = some m' ∧
      handOn (sy.reRootShareRules s₁ s₂ hr m' (sy.factorShareRecord s₁ s₂ hr m₁)) .keep = some m'' ∧
      ∃ e : ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
          (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).SkeletonIso G₁
          ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).reachStart
            (Sum.inr s₁)) s₁,
        (∀ (R : V₁) (hx : Sum.inr R ∈ (ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
            (sy.factorRecord s₁ s₂ hr)).reachSet (Sum.inr s₁)) (p : G₁.Production R),
          (⟨e.ruleEquiv ⟨Sum.inr R, hx⟩, e.productionEquiv ⟨Sum.inr R, hx⟩ p⟩ : Σ R', G₁.Production
              R') =
            ⟨R, p⟩) ∧
        (∀ x (p : ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
            (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).Production x),
          m'' x p = m₁ (e.ruleEquiv x) (e.productionEquiv x p) ∧
          ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
              (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).chart
              ((𝓕.family _).charge ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
                (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁))) m'' x p =
            G₁.chart ((𝓕.family V₁).charge G₁) m₁ (e.ruleEquiv x) (e.productionEquiv x p)) ∧
        ∀ x,
          ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
              (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁)).chargedLfp
              ((𝓕.family _).charge ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
                (sy.factorRecord s₁ s₂ hr)).precondition (Sum.inr s₁))) m'' x =
            G₁.chargedLfp ((𝓕.family V₁).charge G₁) m₁ (e.ruleEquiv x) := by
  set e := sy.factorSkeletonIso s₁ s₂ hr hadm₁.preconditioned
  set m' := (sy.shareRules s₁ s₂ hr γ' ((𝓕.family V₁).charge G₁) m₁ γ₂ m₂).keep.getD
    (sy.product s₁ s₂ hr).equalShares
  have hm : ∀ x p, sy.reRootKeepShares s₁ s₂ hr m' (sy.factorShareRecord s₁ s₂ hr m₁) x p =
      m₁ (e.ruleEquiv x) (e.productionEquiv x p) := by
    rintro ⟨T | R, h⟩ p
    · exact absurd h (sy.inl_not_mem_reachSet_reinstate s₁ s₂ hr T)
    · rfl
  have hγ := (e.familyPricing_of_target 𝓕 h𝓕 hadm₁.productive).1
  have key := e.chargedLfp_chart_eq (γ := (𝓕.family _).charge _)
    (γ' := (𝓕.family V₁).charge G₁) (m' := m₁) (fun R p => ((hγ R p).1).symm)
    (fun R p => (hm R p).symm)
  exact ⟨m', _, rfl, handOn_keep_some _ rfl, e, fun _ _ _ => rfl,
    fun x p => ⟨hm x p, (key.2 x p).symm⟩, fun x => (key.1 x).symm⟩

end Synchronization

section DepthLimit

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A depth limit at KEEP and its recorded rows.** At a bound `K ≠ 0` that is not refused, the
depth limit's keep vector is handed on, and the inverse offering the recorded rows `m` at KEEP hands
back `m`; at whatever vector it hands back, the chart and the from-zero solves are `G`'s at `m`. The
clauses on the inverse hold by definition. -/
theorem depth_undo_keep (G : Skeleton V) (s : V) (m : G.ProdFun) (K : ℕ) [NeZero K]
    (hr : ¬ G.IsGrowRefused s K) {γ' : (G.growGrammar s K hr).ProdFun} {γ : G.ProdFun} :
    (∃ m₀ : (G.growGrammar s K hr).ProdFun,
      handOn (G.depthShareRules s K hr γ' γ m) .keep = some m₀) ∧
    handOn (⟨some m, none⟩ : ShareRules G) .keep = some m ∧
    ∀ m' : G.ProdFun, handOn (⟨some m, none⟩ : ShareRules G) .keep = some m' →
      G.chart γ m' = G.chart γ m ∧ G.chargedLfp γ m' = G.chargedLfp γ m :=
  ⟨⟨_, rfl⟩, rfl, fun _ h => by obtain rfl := Option.some.inj h; exact ⟨rfl, rfl⟩⟩

end DepthLimit

namespace TreeAutomaton

open ChangeRecord MaskOrphanRecord GrammarCoarsening

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A constraint at KEEP, undone at KEEP, returns the shares.** For a share vector `m` and a
constraint that is not refused: the constraint's keep vector; the reinstatement of the restriction
along the transitions of the product skeleton with the fresh start, from the share record written
at that skeleton's shares (the annotation's refined shares, `1` at each fresh start production),
read back on the product skeleton with the fresh start and at its old rules; and the forgetting of
the states, each at its keep vector, hand on `m` on `G` itself. -/
theorem constrain_undo_keep (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hm : G.IsShareVector m)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)
    (hs : ¬ 𝒜.IsConstrainRefused s)
    (γ' : (𝒜.constrainedGrammar s hs).ProdFun)
    (γ'' : (ReplicatingDuplication.replicateGraph G fun _ => Q).ProdFun) :
    ∃ (m₀ : (𝒜.constrainedGrammar s hs).ProdFun)
      (m₂ : (ChangeRecord.reinstate (𝒜.constrainedGrammar s hs)
        (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
          (𝒜.isMaskProductive_of_not_isConstrainRefused hs))).ProdFun),
      handOn (𝒜.shareRules s hs γ' γ m) .keep = some m₀ ∧
      handOn (ChangeRecord.reinstateShareRules (𝒜.constrainedGrammar s hs)
          (ChangeRecord.keptRestrictionRecord (productStart G Q s) (𝒜.constraintKept s) none
            (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
          (ChangeRecord.keptRestrictionShareRecord (productStart G Q s) (𝒜.constraintKept s) none
            (𝒜.isMaskProductive_of_not_isConstrainRefused hs)
            ((ReplicatingDuplication.replicateGraph G fun _ => Q).addStartProdFun
              (stateTarget s)
              ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).tiedShareLift m)
              fun _ => 1))
          m₀) .keep = some m₂ ∧
      handOn ((ReplicatingAnnotation.eraseCoarsening G fun _ => Q).forgetShareRules γ γ''
          fun x e => (ChangeRecord.reinstateKeptRestrictionIso (productStart G Q s)
            (𝒜.constraintKept s) none
            (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).symm.coarsening.pullProdFun
              m₂ (some x) e) .keep = some m := by
  set Rp := ReplicatingDuplication.replicateGraph G fun _ => Q
  set E := ReplicatingAnnotation.eraseCoarsening G fun _ => Q
  set P := productStart G Q s
  set hK := 𝒜.isMaskProductive_of_not_isConstrainRefused hs
  set T := E.tiedShareLift m
  have hT : Rp.IsShareVector T :=
    E.isShareVector_tiedShareLift (ReplicatingPricing.eraseCoarsening_emap_surjective G _) hm
  set B : P.ProdFun := Rp.addStartProdFun (stateTarget s) T fun _ => 1
  have hB : P.IsShareVector B := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · rcases R with _ | x
      · exact one_pos
      · exact hT.1 x p
    · rcases R with _ | x
      · change ∑ _ : Q, (1 : ℝ) = _
        simp [P, Skeleton.n, addStart]
      · exact hT.2 x
  have hm₀ : 𝒜.keepShares s hs m = P.rescaledKeptShares (𝒜.constraintKept s) none hK B := by
    funext R e
    change (𝒜.constrainedGrammar s hs).rescaleRows _ R e =
      (P.restrictToKept (𝒜.constraintKept s) none hK).rescaleRows
        (P.keptProdFun (𝒜.constraintKept s) none hK B) R e
    unfold rescaleRows
    obtain ⟨_ | x, hR⟩ := R
    · rfl
    · obtain ⟨R, j⟩ := x
      set κ : ℝ := (Rp.n ⟨R, j⟩ : ℝ) / G.n R
      have key : ∀ q : (P.restrictToKept (𝒜.constraintKept s) none hK).Production
          ⟨some ⟨R, j⟩, hR⟩,
          P.keptProdFun (𝒜.constraintKept s) none hK B ⟨some ⟨R, j⟩, hR⟩ q = κ *
            𝒜.constrainedProdFun s hs
              (fun R p => m R p / ((∏ S : V, Fintype.card Q ^ G.mult R p S : ℕ) : ℝ)) 1
              ⟨some ⟨R, j⟩, hR⟩ q := by
        rintro ⟨⟨pc, c⟩, hq⟩
        refine (StructureChange.tiedShareLift_eraseCoarsening (G := G) (fun _ => Q) m R j pc
          c).trans ?_
        change _ = κ * (m R pc / ((∏ S : V, Fintype.card Q ^ G.mult R pc S : ℕ) : ℝ))
        simp only [κ]
        field_simp
        rfl
      have hκ : κ ≠ 0 := by
        have h₂ : 0 < Rp.n ⟨R, j⟩ := Fintype.card_pos_iff.mpr ⟨e.1⟩
        have h₃ : 0 < G.n R := Fintype.card_pos_iff.mpr ⟨e.1.1⟩
        positivity
      have arith : ∀ {ι : Type} [Fintype ι] (n : ℝ) (f g : ι → ℝ) (i : ι),
          (∀ q, g q = κ * f q) → n * f i / ∑ q, f q = n * g i / ∑ q, g q := by
        intro ι _ n f g i h
        simp only [h, ← Finset.mul_sum]
        rw [mul_left_comm, mul_div_mul_left _ _ hκ]
      exact arith _ _ _ e key
  have hpull :
      (reinstateKeptRestrictionIso P (𝒜.constraintKept s) none hK).symm.coarsening.pullProdFun
      (reinstateKeepShares (P.restrictToKept (𝒜.constraintKept s) none hK)
        (keptRestrictionRecord P (𝒜.constraintKept s) none hK)
        (keptRestrictionShareRecord P (𝒜.constraintKept s) none hK B)
        (P.rescaledKeptShares (𝒜.constraintKept s) none hK B)) = B :=
    GrammarIso.Iso.symm_pullProdFun_eq _ fun x p =>
      congrFun (congrFun
        (reinstateKeepShares_keptRestrictionShareRecord P (𝒜.constraintKept s) none hK hB) x) p
  refine ⟨𝒜.keepShares s hs m, _, rfl, handOn_keep_some _ rfl, ?_⟩
  erw [hm₀, hpull]
  change handOn (E.forgetShareRules γ γ'' T) .keep = some m
  exact handOn_keep_some _ ((E.forgetShareRules_keep γ γ'' T).trans
    (congrArg some (ReplicatingAnnotation.forgetKeepShares_eraseCoarsening_tiedShareLift hm)))

end TreeAutomaton

end Skeleton

end PricedGrammars
