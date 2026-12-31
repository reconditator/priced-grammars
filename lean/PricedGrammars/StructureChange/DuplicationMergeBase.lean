/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.Pricing.FamilyBaseReadout
public import PricedGrammars.StructureChange.CarriedTriple
public import PricedGrammars.StructureChange.Duplication
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.BisimulationMergePricing
import PricedGrammars.StructureChange.ChargedSplit
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.CutPreservingCoarsening

/-!
# A duplication whose reached copies share one component carries a merge-invariant family base, and
its pricing at every share vector

Duplicate a rule `A` (not the start) of an admissible grammar `G` into a finite set `F` of copies,
with any copy-aware assignment of the occurrences of `A` to copies, and precondition the duplicated
grammar at its start (the copies no reached production references are pruned). If any two copies in
the reach of the start lie in one component of the duplicated grammar, then forgetting the copies is
a merge of the preconditioned duplicate onto `G` that fuses no components: its rule map is onto,
only the start lies over the start, every production map is the identity, the surcharge field is
kept, and a rule lies in the component of another exactly when their images do. A merge-invariant
cost family therefore charges every production of the preconditioned duplicate as its image, and the
pricing is carried with the charge: the base readout of the family — the cut pricing at its charge
and equal shares — is that of `G` read at the images, and at every share vector `m` of `G`, at the
refined shares at the carried charge (each copy takes the shares of its original), the from-zero
solves and the chart of the preconditioned duplicate, and the solved charges and pricing
output of its cut skeleton, are those of `G` at `m`, read at the images.

## Main definitions

* `Skeleton.preconditionCoarsening` — the embedding of a preconditioned skeleton into the
  skeleton, as a coarsening.
* `Skeleton.preconditionDuplicationMerge` — forgetting the copies of the preconditioned duplicate,
  as a merge onto the original grammar, when that grammar is preconditioned at its start.

## Main results

The merge and the base:

* `Skeleton.mem_component_precondition_iff` — the components of a preconditioned skeleton are
  those of the skeleton.
* `Skeleton.reach_forgetCopies_of_reach_duplicate`,
  `Skeleton.exists_reach_duplicate_of_reach` — forgetting copies maps reachability onto
  reachability, and every path of the original grammar lifts from any rule over its start.
* `Skeleton.preconditionDuplicationMerge_fusesNoComponents` — when the original grammar is
  preconditioned at its start and the reached copies share one component, the merge fuses no
  components.
* `Skeleton.duplicate_familyBase_of_oneComponent` — for a merge-invariant family and `G`
  admissible under its charge, with the reached copies in one component: the family's charge on the
  preconditioned duplicate is its charge on `G` at the images, and so are its base solved charges
  and base rows.

The pricing at every share vector:

* `Skeleton.duplicate_familyPricing_of_oneComponent` — under the same hypotheses, at the
  refined shares of any `m : G.ProdFun`, the solved charges and the chart of the preconditioned
  duplicate, and the solved charges and pricing output of its cut skeleton, equal those of `G`
  (resp. its cut skeleton) at `m`, at the image rule and production.

## Modeling decisions

* **Pricing coordinates only.** The family charges the new skeleton (nothing is carried by hand);
  the base is the family's cut pricing at its charge and equal shares, and the share vector
  installed at a general `m` is the refined shares of `m`; the solved charges and rows are what
  the pricing computes on each side.
* **The preconditioned duplicate.** The merge is built on the duplicate preconditioned at its
  start, where every rule is reachable, so the rule map onto an admissible `G` is onto.
* **One component, among the reached copies only.** The hypothesis reads the copies in the reach of
  the start; unreached copies are pruned and read nothing. Components are compared through mutual
  reachability, which is another module's lemma (`Condensation.mem_component_iff_reach_and_reach` of
  `ReachAcyclicDerivations`).
* **The refined shares** are `tiedShareLift m` along `Skeleton.duplicationMerge`, restricted
  to the preconditioned skeleton by `Skeleton.restrictProdFun`. Every production map of the
  forgetting arrow is a bijection, so these are `m` read at the image production. The merge used is
  `Skeleton.preconditionDuplicationMerge`; it fuses no components when the reached copies
  share one component, hence is cut preserving.

## Scope

The family's contract is used only through its merge invariance, and only to identify the family's
charge on the duplicate with the pullback of its charge on `G`; the
productivity of both skeletons is derived from the admissibility of `G`. No hypothesis on `m` is
needed: the pricing equalities hold for every production function `m`, a share vector or not. A
duplication whose reached copies lie in distinct components is not treated here: forgetting its
copies fuses components, and merge invariance says nothing about it.

## Tags

duplication, merge, fuses no components, merge invariance, cost family, base readout,
share vector, refined shares, cut skeleton
-/

@[expose] public section
section DuplicationMergeFamilyBase

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening SplitGrammar

section Precondition

variable {W : Type*} [Fintype W]

/-- **The embedding of a preconditioned skeleton**, as a coarsening onto the skeleton: a
reachable rule goes to itself, a production to itself, and a reference to the same reference (every
child of a reachable rule is reachable). -/
noncomputable def preconditionCoarsening (H : Skeleton W) (s : W) :
    Coarsening (H.precondition s) H where
  vmap := Subtype.val
  emap := fun _ p => p
  ref := fun R p =>
    { toFun := fun x => ⟨⟨x.1, (H.mem_reachSet).mpr
          (((H.mem_reachSet).mp R.2).step p trivial fun h0 => (Fin.cast h0 x.2).elim0)⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ref_fst := fun _ _ _ => rfl

/-- The rule map of the embedding of a preconditioned skeleton is the inclusion. -/
@[simp] theorem preconditionCoarsening_vmap (H : Skeleton W) (s : W)
    (R : {R : W // R ∈ H.reachSet s}) : (H.preconditionCoarsening s).vmap R = R.1 := rfl

variable [DecidableEq W]

/-- **The components of a preconditioned skeleton are those of the skeleton.** -/
theorem mem_component_precondition_iff (H : Skeleton W) (s : W)
    (R S : {R : W // R ∈ H.reachSet s}) :
    S ∈ Condensation.component (H.precondition s) R ↔ S.1 ∈ Condensation.component H R.1 := by
  rw [Condensation.mem_component_iff_reach_and_reach,
      Condensation.mem_component_iff_reach_and_reach]
  exact ⟨fun h => ⟨H.reach_of_reach_precondition s h.1, H.reach_of_reach_precondition s h.2⟩,
    fun h => ⟨H.reach_precondition_of_reach_from s R h.1,
      H.reach_precondition_of_reach_from s S h.2⟩⟩

end Precondition

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : Type*} [Fintype F] [DecidableEq F]

/-- **Forgetting copies keeps reachability**: a rule reachable from another in the duplicated
grammar forgets to a rule reachable from the other's image. -/
theorem reach_forgetCopies_of_reach_duplicate (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    {R' S' : SplitRule V A F} (h : (G.duplicate A F featOut featSelf).Reach R' S') :
    G.Reach (forgetCopies A F R') (forgetCopies A F S') := by
  induction h with
  | refl => exact CountFlow.UsedReaches.refl
  | @step T' U' _ q _ hm ih =>
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hm)
    have hfx : forgetCopies A F U' = x.1 := hx ▸ forgetCopies_dupLab G A featOut featSelf T' q x
    refine ih.step q trivial ?_
    rw [hfx]
    exact fun h0 => (Fin.cast h0 x.2).elim0

/-- **Paths of the original grammar lift**: a rule reachable from the image of a rule of the
duplicated grammar is the image of a rule reachable from it. -/
theorem exists_reach_duplicate_of_reach (G : Skeleton V) (A : V)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (R' : SplitRule V A F) {T : V} (h : G.Reach (forgetCopies A F R') T) :
    ∃ T' : SplitRule V A F, forgetCopies A F T' = T ∧
      (G.duplicate A F featOut featSelf).Reach R' T' := by
  induction h with
  | refl => exact ⟨R', rfl, CountFlow.UsedReaches.refl⟩
  | @step U S _ q _ hm ih =>
    obtain ⟨U', hU', hR'U'⟩ := ih
    subst hU'
    let x0 : Σ S : V, Fin (G.mult (forgetCopies A F U') q S) := ⟨S, ⟨0, Nat.pos_of_ne_zero hm⟩⟩
    refine ⟨dupLab G A featOut featSelf U' q x0, forgetCopies_dupLab G A featOut featSelf U' q x0,
      hR'U'.step q trivial ?_⟩
    exact (Fintype.card_pos_iff.mpr ⟨⟨x0, rfl⟩⟩).ne'

omit [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] in
/-- Two rules of the duplicated alphabet with the same image are equal or both copies. -/
theorem eq_or_copies_of_forgetCopies_eq (A : V) {X Y : SplitRule V A F}
    (h : forgetCopies A F X = forgetCopies A F Y) :
    X = Y ∨ ∃ j k : F, X = Sum.inr j ∧ Y = Sum.inr k := by
  cases X with
  | inl v =>
    cases Y with
    | inl w => exact Or.inl (congrArg Sum.inl (Subtype.ext h))
    | inr k => exact absurd h v.2
  | inr j =>
    cases Y with
    | inl w => exact absurd h.symm w.2
    | inr k => exact Or.inr ⟨j, k, rfl, rfl⟩

/-- **When the reached copies share one component, forgetting copies matches the components** of the
reached rules: a reached rule lies in the component of another reached rule of the duplicated
grammar exactly when their images lie in one component of the original grammar. Here the duplicated
rule is not the start. -/
theorem mem_component_duplicate_iff_of_oneComponent (G : Skeleton V) {s : V} (A : V)
    (hs : s ≠ A)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hone : ∀ j k : F,
      (Sum.inr j : SplitRule V A F) ∈
          (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs) →
        (Sum.inr k : SplitRule V A F) ∈
          (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs) →
        (Sum.inr k : SplitRule V A F) ∈
          Condensation.component (G.duplicate A F featOut featSelf) (Sum.inr j))
    {R' S' : SplitRule V A F}
    (hR : R' ∈ (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs))
    (hS : S' ∈ (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs)) :
    S' ∈ Condensation.component (G.duplicate A F featOut featSelf) R' ↔
      forgetCopies A F S' ∈ Condensation.component G (forgetCopies A F R') := by
  set D := G.duplicate A F featOut featSelf
  rw [Condensation.mem_component_iff_reach_and_reach,
      Condensation.mem_component_iff_reach_and_reach]
  refine ⟨fun h => ⟨reach_forgetCopies_of_reach_duplicate G A featOut featSelf h.1,
    reach_forgetCopies_of_reach_duplicate G A featOut featSelf h.2⟩, fun h => ?_⟩
  -- two reached copies reach each other
  have hcop : ∀ X Y : SplitRule V A F, X ∈ D.reachSet (dupStart A F hs) →
      Y ∈ D.reachSet (dupStart A F hs) → forgetCopies A F X = forgetCopies A F Y →
      D.Reach X Y := by
    intro X Y hX hY hXY
    rcases eq_or_copies_of_forgetCopies_eq A hXY with rfl | ⟨j, k, rfl, rfl⟩
    · exact CountFlow.UsedReaches.refl
    · exact (Condensation.mem_component_iff_reach_and_reach D).mp (hone j k hX hY) |>.1
  have hreached : ∀ X Y : SplitRule V A F, X ∈ D.reachSet (dupStart A F hs) → D.Reach X Y →
      Y ∈ D.reachSet (dupStart A F hs) := fun X Y hX hXY =>
    (D.mem_reachSet).mpr (((D.mem_reachSet).mp hX).trans hXY)
  obtain ⟨T1, hT1, hRT1⟩ := exists_reach_duplicate_of_reach G A featOut featSelf R' h.1
  obtain ⟨T2, hT2, hST2⟩ := exists_reach_duplicate_of_reach G A featOut featSelf S' h.2
  exact ⟨hRT1.trans (hcop T1 S' (hreached R' T1 hR hRT1) hS hT1),
    hST2.trans (hcop T2 R' (hreached S' T2 hS hST2) hR hT2)⟩

/-- **Forgetting the copies of the preconditioned duplicate is a merge** onto the original grammar,
when the original grammar is preconditioned at its start: the rule map (forget the copies) is onto
because every rule of the original grammar lies over a reached rule, only the start lies over the
start, every production map is the identity, and the surcharge field is kept. Here the duplicated
rule is not the start. -/
noncomputable def preconditionDuplicationMerge (G : Skeleton V) {s : V} (A : V)
    (hs : s ≠ A)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hpre : G.IsPreconditioned s) :
    ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs)).SkeletonMerge G
      ((G.duplicate A F featOut featSelf).reachStart (dupStart A F hs)) s where
  toCoarsening := ((G.duplicate A F featOut featSelf).preconditionCoarsening
    (dupStart A F hs)).comp (duplicationCoarsening G A F featOut featSelf)
  vmap_surjective := fun R => by
    obtain ⟨T', hT', hreach⟩ :=
      exists_reach_duplicate_of_reach G A featOut featSelf (dupStart A F hs) (hpre R)
    exact ⟨⟨T', ((G.duplicate A F featOut featSelf).mem_reachSet).mpr hreach⟩, hT'⟩
  vmap_start := rfl
  start_fiber := fun R h => Subtype.ext (dupStart_fiber A F hs R.1 h)
  emap_bijective := fun _ => Function.bijective_id
  cost_eq := fun _ _ => rfl

/-- The rule map of the merge of the preconditioned duplicate onto the original grammar forgets the
copies. Here the original grammar is preconditioned at its start and the duplicated rule is not the
start. -/
@[simp] theorem preconditionDuplicationMerge_vmap (G : Skeleton V) {s : V} (A : V)
    (hs : s ≠ A)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hpre : G.IsPreconditioned s)
    (R : {R // R ∈ (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs)}) :
    (G.preconditionDuplicationMerge A hs featOut featSelf hpre).vmap R = forgetCopies A F R.1 :=
  rfl

/-- **The merge of the preconditioned duplicate onto the original grammar fuses no components** when
any two copies in the reach of the start lie in one component of the duplicated grammar. Here the
original grammar is preconditioned at its start and the duplicated rule is not the start. -/
theorem preconditionDuplicationMerge_fusesNoComponents (G : Skeleton V) {s : V} (A : V)
    (hs : s ≠ A)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hpre : G.IsPreconditioned s)
    (hone : ∀ j k : F,
      (Sum.inr j : SplitRule V A F) ∈
          (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs) →
        (Sum.inr k : SplitRule V A F) ∈
          (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs) →
        (Sum.inr k : SplitRule V A F) ∈
          Condensation.component (G.duplicate A F featOut featSelf) (Sum.inr j)) :
    (G.preconditionDuplicationMerge A hs featOut featSelf hpre).FusesNoComponents := by
  intro R S
  rw [mem_component_precondition_iff]
  exact mem_component_duplicate_iff_of_oneComponent G A hs featOut featSelf hone R.2 S.2

universe u

/-- **A duplication whose reached copies share one component carries a merge-invariant family's
base.** Let the cost family `𝓕` be merge invariant and `G` admissible under it with start `s`, and
duplicate a rule `A ≠ s`. If any two copies in the reach of the start lie in one component of the
duplicated grammar, then on the duplicated grammar preconditioned at its start the family charges
every production as its image in `G`, and the family's base readout — base solved charges and base
rows of the cut pricing at its charge and equal shares — is that of `G` at the images. -/
theorem duplicate_familyBase_of_oneComponent {V : Type u} [Fintype V] [DecidableEq V]
    (G : Skeleton V) {s : V} (A : V)
    (hs : s ≠ A) (F : Type u) [Fintype F] [DecidableEq F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsMergeInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    (hone : ∀ j k : F,
      (Sum.inr j : SplitRule V A F) ∈
          (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs) →
        (Sum.inr k : SplitRule V A F) ∈
          (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs) →
        (Sum.inr k : SplitRule V A F) ∈
          Condensation.component (G.duplicate A F featOut featSelf) (Sum.inr j)) :
    (∀ (R' : (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs))
      (p' : G.Production (forgetCopies A F R'.1)),
      (𝓕.family _).charge ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs))
          R' p' =
        (𝓕.family V).charge G (forgetCopies A F R'.1) p') ∧
    (∀ R' : (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs),
      (PricingReadout.familyReadout (𝓕.family _)
          ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs))).solvedCharge R' =
        (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge (forgetCopies A F R'.1)) ∧
    ∀ (R' : (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs))
      (p' : G.Production (forgetCopies A F R'.1)),
      PricingReadout.familyBaseRows (𝓕.family _)
          ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs)) R' p' =
        PricingReadout.familyBaseRows (𝓕.family V) G (forgetCopies A F R'.1) p' := by
  set D := G.duplicate A F featOut featSelf with hD
  set G'' := D.precondition (dupStart A F hs) with hG''
  let μ := G.preconditionDuplicationMerge A hs featOut featSelf hadm.preconditioned
  have hfuse := G.preconditionDuplicationMerge_fusesNoComponents A hs featOut featSelf
    hadm.preconditioned hone
  have hbijD : ∀ R', Function.Bijective ((duplicationCoarsening G A F featOut featSelf).emap R') :=
    fun _ => Function.bijective_id
  have hDprod : D.Productive :=
    Condensation.productive_of_isRowBijective D G _ hbijD hadm.productive
  have hprod'' :=
    D.productive_precondition (dupStart A F hs) (fun R _ => hDprod R)
  have hcharge : ∀ (R' : D.reachSet (dupStart A F hs)) (p' : G.Production (forgetCopies A F R'.1)),
      (𝓕.family _).charge G'' R' p' = (𝓕.family V).charge G (forgetCopies A F R'.1) p' :=
    fun R' p' => (h𝓕 _ _ G'' G _ s hprod'' hadm.productive μ hfuse R' p').symm
  have hbij : ∀ R', Function.Bijective (μ.emap R') := μ.emap_bijective
  have hcut : μ.IsCutPreserving := μ.isCutPreserving_of_component_iff hfuse
  have hchargeEq : (𝓕.family _).charge G'' = μ.pullProdFun ((𝓕.family V).charge G) :=
    funext fun R' => funext fun p' => hcharge R' p'
  have hexpCharge : ∀ R' : D.reachSet (dupStart A F hs),
      (PricingReadout.familyReadout (𝓕.family _) G'').solvedCharge R' =
        (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge (forgetCopies A F R'.1) := by
    intro R'
    rw [PricingReadout.familyReadout_solvedCharge, PricingReadout.familyReadout_solvedCharge,
        hchargeEq,
      show G''.equalShares = μ.pullProdFun G.equalShares from rfl]
    exact μ.cut_chargedLfp_pullProdFun hbij hcut _ _ R'
  refine ⟨hcharge, hexpCharge, fun R' p' => ?_⟩
  have hW : (PricingReadout.familyReadout (𝓕.family _) G'').solvedCharge =
      μ.tiedState (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge :=
          funext hexpCharge
  rw [PricingReadout.familyBaseRows_eq, PricingReadout.familyBaseRows_eq, hW, hchargeEq,
    show G''.equalShares = μ.pullProdFun G.equalShares from rfl]
  exact μ.cut_pricingOutput_pullProdFun hbij hcut _ _ _ R' p'

end Skeleton

end PricedGrammars

end DuplicationMergeFamilyBase

section MatchedSharesPricing

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening SplitGrammar

universe u

/-- **A duplication whose reached copies share one component carries the pricing at every share
vector.** Let a family be merge invariant and `G` admissible under its charge, and duplicate a rule
that is not the start. If any two copies in the reach of the start lie in one component of the
duplicated grammar, then at the refined shares of any production function `m` of `G`, a share vector
or not, the solved charges and the chart of the preconditioned duplicate, and the solved charges and
pricing output of its cut skeleton, are those of `G` at `m`, read at the images. -/
theorem duplicate_familyPricing_of_oneComponent {V : Type u} [Fintype V] [DecidableEq V]
    (G : Skeleton V) {s : V} (A : V)
    (hs : s ≠ A) (F : Type u) [Fintype F] [DecidableEq F] [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsMergeInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    (hone : ∀ j k : F,
      (Sum.inr j : SplitRule V A F) ∈
          (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs) →
        (Sum.inr k : SplitRule V A F) ∈
          (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs) →
        (Sum.inr k : SplitRule V A F) ∈
          Condensation.component (G.duplicate A F featOut featSelf) (Sum.inr j))
    (m : G.ProdFun) :
    (∀ R' : (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs),
      ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs)).chargedLfp
          ((𝓕.family _).charge ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs)))
          ((G.duplicate A F featOut featSelf).restrictProdFun (dupStart A F hs)
            ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m)) R' =
        G.chargedLfp ((𝓕.family V).charge G) m (forgetCopies A F R'.1)) ∧
    (∀ (R' : (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs))
      (p' : G.Production (forgetCopies A F R'.1)),
      ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs)).chart
          ((𝓕.family _).charge ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs)))
          ((G.duplicate A F featOut featSelf).restrictProdFun (dupStart A F hs)
            ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m)) R' p' =
        G.chart ((𝓕.family V).charge G) m (forgetCopies A F R'.1) p') ∧
    (∀ R' : (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs),
      (Condensation.cutGraph ((G.duplicate A F featOut featSelf).precondition
          (dupStart A F hs))).chargedLfp
          ((𝓕.family _).charge ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs)))
          ((G.duplicate A F featOut featSelf).restrictProdFun (dupStart A F hs)
            ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m)) R' =
        (Condensation.cutGraph G).chargedLfp ((𝓕.family V).charge G) m
          (forgetCopies A F R'.1)) ∧
    ∀ (R' : (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs))
      (p' : G.Production (forgetCopies A F R'.1)),
      (Condensation.cutGraph ((G.duplicate A F featOut featSelf).precondition
          (dupStart A F hs))).pricingOutput
          ((𝓕.family _).charge ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs)))
          ((G.duplicate A F featOut featSelf).restrictProdFun (dupStart A F hs)
            ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m))
          ((Condensation.cutGraph ((G.duplicate A F featOut featSelf).precondition
              (dupStart A F hs))).chargedLfp
            ((𝓕.family _).charge ((G.duplicate A F featOut featSelf).precondition
              (dupStart A F hs)))
            ((G.duplicate A F featOut featSelf).restrictProdFun (dupStart A F hs)
              ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m))) R' p' =
        (Condensation.cutGraph G).pricingOutput ((𝓕.family V).charge G) m
          ((Condensation.cutGraph G).chargedLfp ((𝓕.family V).charge G) m)
          (forgetCopies A F R'.1) p' := by
  set D := G.duplicate A F featOut featSelf with hD
  set G'' := D.precondition (dupStart A F hs) with hG''
  let μ := G.preconditionDuplicationMerge A hs featOut featSelf hadm.preconditioned
  have hcharge := (G.duplicate_familyBase_of_oneComponent A hs F featOut featSelf 𝓕 h𝓕 hadm hone).1
  have hfuse := G.preconditionDuplicationMerge_fusesNoComponents A hs featOut featSelf
    hadm.preconditioned hone
  have hbij : ∀ R', Function.Bijective (μ.emap R') := μ.emap_bijective
  have hcut : μ.IsCutPreserving := μ.isCutPreserving_of_component_iff hfuse
  have hchargeEq : (𝓕.family _).charge G'' = μ.pullProdFun ((𝓕.family V).charge G) :=
    funext fun R' => funext fun p' => hcharge R' p'
  have hshares : D.restrictProdFun (dupStart A F hs)
      ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m) = μ.pullProdFun m := by
    rw [(G.duplicationMerge A F featOut featSelf hs).toCoarsening.tiedShareLift_eq_pullProdFun
      (fun _ => Function.bijective_id) m]
    rfl
  rw [hchargeEq, hshares]
  have hsolve : ∀ R', G''.chargedLfp (μ.pullProdFun ((𝓕.family V).charge G))
      (μ.pullProdFun m) R' = G.chargedLfp ((𝓕.family V).charge G) m (μ.vmap R') :=
    μ.chargedLfp_pullProdFun_of_bijective hbij _ _
  have hcutSolve : ∀ R', (Condensation.cutGraph G'').chargedLfp
      (μ.pullProdFun ((𝓕.family V).charge G)) (μ.pullProdFun m) R' =
        (Condensation.cutGraph G).chargedLfp ((𝓕.family V).charge G) m (μ.vmap R') :=
    μ.cut_chargedLfp_pullProdFun hbij hcut _ _
  refine ⟨hsolve, fun R' p' => ?_, hcutSolve, fun R' p' => ?_⟩
  · rw [chart_eq, chart_eq, show G''.chargedLfp (μ.pullProdFun ((𝓕.family V).charge G))
      (μ.pullProdFun m) = G.chargedLfp ((𝓕.family V).charge G) m ∘ μ.vmap from
        funext hsolve]
    exact μ.toCoarsening.pricingOutput_comp_vmap hbij _ _ _ R' p'
  · rw [show (Condensation.cutGraph G'').chargedLfp
        (μ.pullProdFun ((𝓕.family V).charge G)) (μ.pullProdFun m) =
        μ.tiedState ((Condensation.cutGraph G).chargedLfp
          ((𝓕.family V).charge G) m) from funext hcutSolve]
    exact μ.cut_pricingOutput_pullProdFun hbij hcut _ _ _ R' p'

end Skeleton

end PricedGrammars

end MatchedSharesPricing
