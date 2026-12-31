/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Acyclic
public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.Duplication
public import PricedGrammars.StructureChange.KeptRestrictionRecord
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.Classical.NonnegMatrix.Lumping
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.StructureChange.BisimulationMergePricing
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.GroupingCarriedLaw
import PricedGrammars.StructureChange.InlineCarriedLaw
import PricedGrammars.StructureChange.ProductOfExperts
import PricedGrammars.StructureChange.ProductiveRestrictionAdmissible
import PricedGrammars.StructureChange.ReplicatingPricing
import PricedGrammars.StructureChange.TreeAutomatonEvaluation
import PricedGrammars.StructureChange.UnionPricing

/-!
# The shares a structure change hands on are safe

A structure change offers at most two vectors of its own on the new skeleton `G'` — a keep vector
and a law vector — and a caller picks one of four policies (`handOn`). This file shows that every
vector handed on under a policy other than LAW is a share vector at which `G'` prices safely,
checks the offers of the changes listed below, and shows that KEEP followed by the change undoing
it returns the original shares.

## Main results

* `handOn_safe_of_ne_law` — for an offer whose keep vector is a share vector, on a productive
  skeleton at a positive charge: every vector handed on under a policy other than LAW
  is a share vector at which the from-zero solve is a fixed point and the pricing output is
  proper, strictly positive and subcritical.
* The offers are safe (`…_isSafe`): the annotation, the bisimulation merge, factoring, grouping,
  inlining, the product, the mask at a start (on the restriction along the kept family, formed
  when the start derives within it), the unmask of a mask by a kept set and the reinstatement of
  the restriction from its own record, the union, the constraint by a tree automaton and the
  depth limit; `restrictionShareRules_safe` (with `restrictionShareRules_isSafe`) for the
  restriction to the productive part, formed under the proof that the start derives.
* The law targets are safe laws: `Merge.isSubcriticalLaw_descendCharge` (by lumping,
  `Matrix.spectralRadius_eq_of_lumping`),
  `Factoring.isSubcriticalLaw_liftProdFun_one`, `isSubcriticalLaw_keptConditionedRows` (the
  conditioned rows on the restriction along a family, from the certificate on the plain family
  `exists_one_add_sum_keptConditioned_le`),
  `isSubcriticalLaw_of_rankDecreasing` (every law on a skeleton with a decreasing rank, so every
  law of a depth limit), `unionProdFun_chart_eq_chart` (the mixture of the summands' pricings is a
  pricing of the union), and the conditioned rows of a pricing on the restriction to the
  productive part (`restrictionConditionedRows_chart_safe`; a rule that derives derives within
  the productive productions, `isMaskProductive_productiveMask_of_isProductive`).
* KEEP round trips: `duplication_merge_keep_roundTrip`, `mask_unmask_keep_roundTrip`,
  `BlockLift.lift_mask_keep_roundTrip`, `Factoring.factor_inline_keep_roundTrip`,
  `Grouping.group_inline_keep_roundTrip`.

## Modeling decisions

* **Safety is read off the chart.** A share vector prices safely by the fixed point of the
  from-zero solve and the chart's image (`chart_mem`); a law vector is the chart's read-off of a
  proper, strictly positive, subcritical law and so a share vector (`isShareVector_chartInv`).
  A law target is shown safe either by exhibiting it as a pricing of the new skeleton at some
  positive charge and share vector, or by an affine certificate `x ≥ 0`, `1 + M x ≤ x`, carried
  from a certificate of the old law.
* **Pricing coordinates.** No probability row is installed or edited: the law targets only name
  the law; what a skeleton is handed is a share vector.

## Scope

Share-vector safety of every vector handed on under a policy other than LAW, the offers of the
changes listed above and the KEEP round trips. The safety of every handed-on vector under every
policy, the fixed bases, and the offers along a coarsening with onto production maps, of a
duplication, a lift and a composition are proved with the share policies and the change-specific
share rules. That the law vector keeps the carried law along the change's derivation map (the
likelihood identities) is not stated here.

## Tags

structure change, share policy, keep, law, share vector, safe pricing, subcritical, certificate
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

/-! ### Changes along a coarsening onto the old grammar -/

namespace Skeleton

/-! ### Duplication and annotation -/

section Annotation

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **What an annotation offers is safe** on a productive annotated skeleton at a
positive charge, for an admissible old grammar and old shares a share vector. -/
theorem annotationShareRules_isSafe (G : Skeleton V) {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    {γ' : (ReplicatingDuplication.replicateGraph G Φ).ProdFun}
    (hp' : (ReplicatingDuplication.replicateGraph G Φ).Productive)
    (hγ' : (ReplicatingDuplication.replicateGraph G Φ).IsPositiveCharge γ') :
    ((ReplicatingAnnotation.eraseCoarsening G Φ).shareRules γ' γ m).IsSafe :=
  (ReplicatingAnnotation.eraseCoarsening G Φ).shareRules_isSafe
    (ReplicatingPricing.eraseCoarsening_emap_surjective G Φ) hp' hγ' hadm.charge_pos hm

end Annotation

/-! ### Grouping, inlining, product -/

namespace Grouping

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **What a grouping offers is safe**: the keep vector is a share vector, and the law vector is the
chart's read-off of the carried law, which is proper, strictly positive and subcritical. Here `G` is
admissible from `s` at the charge `γ`, `m` is a share vector and `γ'` is a positive charge of the
grouped skeleton. -/
theorem shareRules_isSafe (g : G.Grouping) {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {γ' : g.graph.ProdFun}
    (hγ' : g.graph.IsPositiveCharge γ') : (g.shareRules γ' γ m).IsSafe := by
  refine ⟨?_, ?_⟩
  · rintro k ⟨⟩
    exact g.isShareVector_keepShares hm.1
  · rintro k ⟨⟩
    obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hadm.productive
      hadm.charge_pos hm
    exact ChargedChartBijection.isShareVector_chartInv hγ'
      (g.isProperLaw_carriedLaw h1 (g.groupedMass_pos h2).ne') (g.isPositiveLaw_carriedLaw h2)
      (g.isSubcriticalLaw_carriedLaw h1 h2 h3)

end Grouping

namespace InlineSite

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **What an inlining offers is safe**: the keep vector is a share vector, and the law vector is
the chart's read-off of the preconditioned carried rows, which are safe. Here `G` is admissible from
`s` at the charge `γ`, `m` is a share vector, and `γ'` is a positive charge of the preconditioned
result. -/
theorem shareRules_isSafe (ι : G.InlineSite) {s : V} {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    {γ' : (ι.graph.precondition s).ProdFun} (hγ' : (ι.graph.precondition s).IsPositiveCharge γ') :
    (ι.shareRules s γ' γ m).IsSafe := by
  refine ⟨?_, ?_⟩
  · rintro k ⟨⟩
    exact ι.isShareVector_keepShares s hm.1
  · rintro k ⟨⟩
    obtain ⟨-, h1, h2, h3⟩ := ι.preconditionedRows_safe hadm hm
    exact ChargedChartBijection.isShareVector_chartInv hγ' h1 h2 h3

end InlineSite

namespace Synchronization

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  {G₁ : Skeleton V₁} {G₂ : Skeleton V₂}

/-- **What a product offers is safe**: no keep vector, and the law vector is the product-of-experts
share vector of the two pricings. Here `G₁` is admissible from `s₁` at the charge `γ₁` and `G₂` from
`s₂` at `γ₂`, `m₁` and `m₂` are share vectors, the product is not refused at `(s₁, s₂)`, and `γ'` is
a positive charge of the product. -/
theorem shareRules_isSafe (sy : Synchronization G₁ G₂) {s₁ : V₁} {s₂ : V₂}
    (hnr : ¬ sy.IsProductRefused s₁ s₂) {γ₁ m₁ : G₁.ProdFun} {γ₂ m₂ : G₂.ProdFun}
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ γ₁) (hadm₂ : G₂.IsAdmissibleGrammar s₂ γ₂)
    (hm₁ : G₁.IsShareVector m₁) (hm₂ : G₂.IsShareVector m₂)
    {γ' : (sy.product s₁ s₂ hnr).ProdFun} (hγ' : (sy.product s₁ s₂ hnr).IsPositiveCharge γ') :
    (sy.shareRules s₁ s₂ hnr γ' γ₁ m₁ γ₂ m₂).IsSafe := by
  refine ⟨?_, ?_⟩
  · rintro k ⟨⟩
  · rintro k ⟨⟩
    obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hadm₁.productive
      hadm₁.charge_pos hm₁
    obtain ⟨h1', h2', -⟩ := ChargedChartBijection.chart_mem hadm₂.productive
      hadm₂.charge_pos hm₂
    exact sy.isShareVector_expertShares s₁ s₂ hnr h1 h1' h2 h2' h3 hγ'

end Synchronization

/-! ### Lift, composition, unmask -/

end Skeleton

namespace Skeleton

section Union

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : ι → Type*}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- **The mixture of the summands' pricings is a pricing of the union**: for admissible summands
priced at share vectors and mixture weights in the open simplex, the rows that take the weights `ν`
at the fresh start and each summand's pricing below it are the pricing of the union at the unit
start charges, the start shares realising `ν` and the summands' own charges and shares. -/
theorem unionProdFun_chart_eq_chart (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)
    {γ m : ∀ i, (G i).ProdFun} (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (γ i))
    (hm : ∀ i, (G i).IsShareVector (m i)) {ν : ι → ℝ} (hν : ∀ i, 0 < ν i)
    (hνs : ∑ i, ν i = 1) :
    unionProdFun G s (fun i => (G i).chart (γ i) (m i)) ν =
      (unionGraph G s).chart (unionProdFun G s γ fun _ => 1)
        (unionProdFun G s m (startShares (fun _ =>
            1) (componentStartChargedLfp G s γ m) ν)) := by
  have hstart := unionGraph_chart_none_startShares G s γ m hadm hm (fun _ => one_pos) hν hνs
  funext x p
  rcases x with _ | ⟨i, R⟩
  · exact (hstart p).symm
  · exact ((unionGraph_keeps_pricing G s γ hadm (fun _ => 1) (fun _ => one_pos)).2 m _ i R).2 p
      |>.symm

/-- **What a union offers is safe**: the keep vector is a share vector, and the law vector is the
chart's read-off of the mixture of the summands' pricings, itself a pricing of the union. Here every
`G i` is admissible from `s i` at the charge `γ i` with share vector `m i`, and `γ'` is a positive
charge of the union. The weights `m₀` and `ν` are strictly positive, `m₀` summing to the number of
summands and `ν` to one. -/
theorem unionShareRules_isSafe (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)
    {γ m : ∀ i, (G i).ProdFun} (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (γ i))
    (hm : ∀ i, (G i).IsShareVector (m i)) {m₀ ν : ι → ℝ} (hm₀ : ∀ i, 0 < m₀ i)
    (hm₀s : ∑ i, m₀ i = Fintype.card ι) (hν : ∀ i, 0 < ν i) (hνs : ∑ i, ν i = 1)
    {γ' : (unionGraph G s).ProdFun} (hγ' : (unionGraph G s).IsPositiveCharge γ') :
    (unionShareRules G s γ' γ m m₀ ν).IsSafe := by
  refine ⟨?_, ?_⟩
  · rintro k ⟨⟩
    exact isShareVector_unionProdFun G s hm hm₀ hm₀s
  · rintro k ⟨⟩
    have hp := unionGraph_productive G s fun i => (hadm i).productive
    have hγ := ((unionGraph_keeps_pricing G s γ hadm (fun _ => 1) (fun _ => one_pos)).1).charge_pos
    obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hp hγ
      (isShareVector_unionProdFun G s hm
        (startShares_componentStartChargedLfp_pos G s γ m hadm hm (fun _ => one_pos) hν)
        (sum_startShares_componentStartChargedLfp G s γ m hadm hm (fun _ => one_pos) hν))
    rw [← unionProdFun_chart_eq_chart G s hadm hm hν hνs] at h1 h2 h3
    exact ChargedChartBijection.isShareVector_chartInv hγ' h1 h2 h3

end Union

end Skeleton

namespace ChangeRecord

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **What the unmask of a mask offers is safe**: reading the mask's own record and share record of
a share vector `m`, from any share vector of the skeleton masked to a kept set, the keep vector is a
share vector (an unmask offers no law vector, by the definition `ChangeRecord.unmaskShareRules`). -/
theorem unmaskShareRules_maskRecord_isSafe (G : Skeleton V) (A : G.KeptSet)
    {m : G.ProdFun} (hm : G.IsShareVector m) {m' : (G.maskSub A).ProdFun}
    (hm' : (G.maskSub A).IsShareVector m') :
    (unmaskShareRules (G.maskSub A) (maskRecord G A) (maskShareRecord G A m) m').IsSafe := by
  refine ⟨?_, by rintro k ⟨⟩⟩
  rintro k ⟨⟩
  exact isShareVector_unmaskKeepShares _ _ _ hm'.1 (fun R d => hm.1 R d.1)
    fun R => by
      obtain ⟨q⟩ := (G.maskSub A).nonempty R
      exact Finset.sum_pos (fun q' _ => hm.1 R q'.1) ⟨q, Finset.mem_univ _⟩

/-- **What the reinstatement of a mask at a start offers is safe**: the mask at `s` is the
restriction along the kept family `K` (formed when `s` derives within `K`); reading its own record
and share record of a share vector `m`, from any share vector of the restriction, the keep vector is
a share vector (a reinstatement offers no law vector, by the definition
`ChangeRecord.reinstateShareRules`). -/
theorem reinstateShareRules_maskOrphanRecord_isSafe (G : Skeleton V)
    (K : ∀ R, Finset (G.Production R)) (s : V) (hs : G.IsMaskProductive K s) {m : G.ProdFun}
    (hm : G.IsShareVector m) {m' : (G.restrictToKept K s hs).ProdFun}
    (hm' : (G.restrictToKept K s hs).IsShareVector m') :
    (reinstateShareRules (G.restrictToKept K s hs) (keptRestrictionRecord G K s hs)
      (keptRestrictionShareRecord G K s hs m) m').IsSafe := by
  refine ⟨?_, by rintro k ⟨⟩⟩
  rintro k ⟨⟩
  refine isShareVector_unmaskKeepShares _ _ _ (fun x e => ?_) (fun x d => ?_) fun x => ?_
  · rcases x with R | R
    · exact hm'.1 R e
    · exact hm.1 R.1 e
  · rcases x with R | R
    · exact hm.1 _ d.1
    · exact PEmpty.elim d
  · rcases x with R | R
    · obtain ⟨q⟩ := (G.restrictToKept K s hs).nonempty R
      exact Finset.sum_pos (fun q' _ => hm.1 _ q'.1) ⟨q, Finset.mem_univ _⟩
    · obtain ⟨q⟩ := G.nonempty R.1
      exact Finset.sum_pos (fun q' _ => hm.1 _ q') ⟨q, Finset.mem_univ _⟩

end ChangeRecord

namespace Skeleton

/-! ### Keep round trips -/

section RoundTrips

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A duplication and the merge of its copies, both at KEEP, return the shares**: the keep vector
of the duplication is the pullback of the shares along the forgetting arrow, and the keep vector of
the merge of a pullback is the shares. The charges are arbitrary (KEEP reads none). Here `m` is a
share vector and the duplicated rule `A` is not the start `s`. -/
theorem duplication_merge_keep_roundTrip (G : Skeleton V) {s : V} {m : G.ProdFun}
    (hm : G.IsShareVector m) (A : V) (hs : s ≠ A) (F : Type*) [Fintype F] [DecidableEq F]
    [Nonempty F] (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (γ : G.ProdFun) (γ' : (G.duplicate A F featOut featSelf).ProdFun) (γ'' : G.ProdFun) :
    ∃ m₁ : (G.duplicate A F featOut featSelf).ProdFun,
      handOn ((G.duplicationCoarsening A F featOut featSelf).shareRules γ' γ m) .keep = some m₁ ∧
      handOn ((G.duplicationMerge A F featOut featSelf hs).shareRules γ'' γ' m₁) .keep =
        some m := by
  refine ⟨(G.duplicationCoarsening A F featOut featSelf).tiedShareLift m, rfl, ?_⟩
  have h : (G.duplicationCoarsening A F featOut featSelf).tiedShareLift m =
      (G.duplicationMerge A F featOut featSelf hs).pullProdFun m :=
    (G.duplicationCoarsening A F featOut featSelf).tiedShareLift_eq_pullProdFun
      (fun _ => ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩) m
  rw [h]
  exact congrArg some ((G.duplicationMerge A F featOut featSelf hs).keepShares_pullProdFun hm)

end RoundTrips

section MaskRoundTrips

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A mask and its undoing, both at KEEP, return the shares**, on both arms: where the family `A`
is a kept set, a mask followed by the unmask reading its own record and share record gives every
production its share, read through `ChangeRecord.unmaskEquiv`; where the start derives within `A`,
the mask at the start (the restriction along `A`), then the reinstatement reading its record and
share record, gives every production its share, read through `ChangeRecord.keptRestoredRule` and
`ChangeRecord.reinstateKeptRestrictionEquiv`. Here `m` is a share vector. -/
theorem mask_unmask_keep_roundTrip (G : Skeleton V) (s : V) (γ : G.ProdFun) {m : G.ProdFun}
    (hm : G.IsShareVector m) (A : ∀ R, Finset (G.Production R)) :
    (∀ (hA : G.IsKeptSet A) (γ' : (G.maskSub ⟨A, hA⟩).ProdFun),
      ∃ (m₁ : (G.maskSub ⟨A, hA⟩).ProdFun)
        (m₂ : (ChangeRecord.unmask (G.maskSub ⟨A, hA⟩) (ChangeRecord.maskRecord G A)).ProdFun),
        handOn (G.maskShareRules ⟨A, hA⟩ γ' γ m) .keep = some m₁ ∧
        handOn (ChangeRecord.unmaskShareRules (G.maskSub ⟨A, hA⟩) (ChangeRecord.maskRecord G A)
          (ChangeRecord.maskShareRecord G ⟨A, hA⟩ m) m₁) .keep = some m₂ ∧
        ∀ R e, m₂ R e = m R (ChangeRecord.unmaskEquiv G ⟨A, hA⟩ R e)) ∧
    ∀ (hs : G.IsMaskProductive A s) (γ' : (G.restrictToKept A s hs).ProdFun),
      ∃ (m₁ : (G.restrictToKept A s hs).ProdFun)
        (m₂ : (ChangeRecord.reinstate (G.restrictToKept A s hs)
          (ChangeRecord.keptRestrictionRecord G A s hs)).ProdFun),
        handOn (G.maskShareRulesAt s A hs γ' γ m) .keep = some m₁ ∧
        handOn (ChangeRecord.reinstateShareRules (G.restrictToKept A s hs)
          (ChangeRecord.keptRestrictionRecord G A s hs)
          (ChangeRecord.keptRestrictionShareRecord G A s hs m) m₁) .keep = some m₂ ∧
        ∀ x e, m₂ x e = m (ChangeRecord.keptRestoredRule G A s hs x)
          (ChangeRecord.reinstateKeptRestrictionEquiv G A s hs x e) :=
  ⟨fun hA _ => ⟨_, _, rfl, rfl, ChangeRecord.unmaskKeepShares_maskKeepShares G ⟨A, hA⟩ hm⟩,
    fun hs _ => ⟨_, _, rfl, rfl, fun x e =>
      congrFun₂ (ChangeRecord.reinstateKeepShares_keptRestrictionShareRecord G A s hs hm) x e⟩⟩

end MaskRoundTrips

end Skeleton

namespace BlockLift

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **A lift and the mask of its lifted productions, both at KEEP, return the shares**, read through
the match `inheritedEquiv` of the productions of `G` with the kept ones; the inherited productions
are a kept set (`isKeptSet_inherited`). Here `m` is a share vector. -/
theorem lift_mask_keep_roundTrip (G : Skeleton V) {m : G.ProdFun} (hm : G.IsShareVector m)
    (ℬ : BlockSet G) (γ' : (liftGraph G ℬ).ProdFun)
    (γ'' : ((liftGraph G ℬ).maskSub ⟨fun R =>
      Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft,
        isKeptSet_inherited G ℬ⟩).ProdFun) :
    ∃ (m₁ : (liftGraph G ℬ).ProdFun)
      (m₂ : ((liftGraph G ℬ).maskSub ⟨fun R =>
        Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft,
          isKeptSet_inherited G ℬ⟩).ProdFun),
      handOn (liftShareRules G ℬ m) .keep = some m₁ ∧
      handOn ((liftGraph G ℬ).maskShareRules
        ⟨fun R => Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft,
          isKeptSet_inherited G ℬ⟩
        γ'' γ' m₁) .keep = some m₂ ∧
      ∀ (R : V) (p : G.Production R), m₂ R (inheritedEquiv G ℬ R p) = m R p :=
  ⟨_, _, rfl, rfl, maskKeepShares_liftKeepShares ℬ hm⟩

end BlockLift

namespace Skeleton

/-! ### Masks and the restriction to the productive part -/

section GenericLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Every vector handed on under a policy other than LAW is safe** when the offer's keep vector
(where present) is a share vector, whatever its law vector: on a productive skeleton at
a positive charge, the vector is a share vector at which the from-zero solve is a fixed point and
the pricing output is proper, strictly positive and subcritical. -/
theorem handOn_safe_of_ne_law (hp : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {r : ShareRules G} (hk : ∀ m ∈ r.keep, G.IsShareVector m)
    (π : SharePolicy G) (m' : G.ProdFun) (hπ : π ≠ .law) (h : handOn r π = some m') :
    G.IsShareVector m' ∧ (G.IsNonnegFixedPoint γ m' (G.chargedLfp γ m') ∧
      G.IsProperLaw (G.chart γ m') ∧ G.IsPositiveLaw (G.chart γ m') ∧
        G.IsSubcriticalLaw (G.chart γ m')) := by
  have hr' : ShareRules.IsSafe (⟨r.keep, none⟩ : ShareRules G) := ⟨hk, by rintro _ ⟨⟩⟩
  have h' : handOn (⟨r.keep, none⟩ : ShareRules G) π = some m' := by
    cases π with
    | law => exact absurd rfl hπ
    | _ => exact h
  exact (handOn_safe hp hγ hr').1 π m' h'

end GenericLaw

section Precondition

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-- **Every rule the start reaches is productive** when the preconditioned skeleton is
productive. -/
theorem isProductive_of_reach_of_precondition {s : V}
    (hp : (H.precondition s).Productive) {R : V} (hR : H.Reach s R) : H.IsProductive R :=
  H.isProductive_of_isProductive_precondition s (R := ⟨R, (H.mem_reachSet).2 hR⟩)
    (hp _)

end Precondition

section MaskLaw

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- A product of powers of numbers in `[0, 1]` is at most any factor it raises to a positive
power. -/
theorem prod_pow_le_of_mult_ne_zero {z : V → ℝ} (hz0 : ∀ T, 0 ≤ z T) (hz1 : ∀ T, z T ≤ 1)
    {c : V → ℕ} {S : V} (hS : c S ≠ 0) : ∏ T, z T ^ c T ≤ z S := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun T => z T ^ c T) (Finset.mem_univ S)]
  have h1 : ∏ T ∈ Finset.univ.erase S, z T ^ c T ≤ 1 :=
    Finset.prod_le_one (fun T _ => pow_nonneg (hz0 T) _) fun T _ => pow_le_one₀ (hz0 T) (hz1 T)
  calc z S ^ c S * ∏ T ∈ Finset.univ.erase S, z T ^ c T ≤ z S ^ c S * 1 :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (hz0 S) _)
    _ = z S ^ c S := mul_one _
    _ ≤ z S := pow_le_of_le_one (hz0 S) (hz1 S) hS

omit [DecidableEq V] in
/-- The conditioned rows of a proper law are nonnegative, on the restriction along `K` at a start
that derives within `K`. -/
theorem keptConditionedRows_nonneg {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (K : ∀ R, Finset (G.Production R)) {s : V} (hs : G.IsMaskProductive K s)
    (R : {R : V // R ∈ G.keptReachSet K s hs}) (p : (G.restrictToKept K s hs).Production R) :
    0 ≤ G.keptConditionedRows Q K s hs R p :=
  div_nonneg (mul_nonneg (hQ.1 R.1 p.1) (Finset.prod_nonneg fun _ _ =>
    pow_nonneg ENNReal.toReal_nonneg _)) ENNReal.toReal_nonneg

/-- **A certificate for the rows conditioned on a family**, on the plain family (no grammar is
formed). For a proper subcritical law `Q` and any family `K` of productions, with `z` the real
kept probability, some `y ≥ 0` has `1 + Σ_{p ∈ K(R)} Q(p | R)·Π_S z(S)^{c_p(S)}/z(R) ·
Σ_S c_p(S)·y(S) ≤ y(R)` at every rule: a certificate `x ≥ 0`, `1 + M_Q x ≤ x` of `Q` gives
`y = x / z` (`1` where `z` vanishes, where the rows vanish); each child's factor `z(S)` in the
conditioned row cancels its division, and `z ≤ 1`. -/
theorem exists_one_add_sum_keptConditioned_le {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (K : ∀ R, Finset (G.Production R)) :
    ∃ y : V → ℝ, (∀ R, 0 ≤ y R) ∧ ∀ R, 1 + ∑ p ∈ K R,
      Q R p * (∏ S, (G.keptProb Q K S).toReal ^ G.mult R p S) / (G.keptProb Q K R).toReal *
        ∑ S, (G.mult R p S : ℝ) * y S ≤ y R := by
  obtain ⟨x, hx0, hx⟩ := (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ.1).1 hsub
  set z : V → ℝ := fun R => (G.keptProb Q K R).toReal with hz
  have hz0 : ∀ R, 0 ≤ z R := fun R => ENNReal.toReal_nonneg
  have hz1 : ∀ R, z R ≤ 1 := fun R => by
    have := (ENNReal.toReal_le_toReal (keptProb_ne_top hQ K R) ENNReal.one_ne_top).2
      (keptProb_le_one hQ K R)
    simpa using this
  classical
  set y : V → ℝ := fun R => if z R = 0 then 1 else x R / z R with hy
  have hy0 : ∀ R, 0 ≤ y R := fun R => by
    simp only [hy]; split_ifs
    · exact zero_le_one
    · exact div_nonneg (hx0 R) (hz0 R)
  refine ⟨y, hy0, fun R => ?_⟩
  by_cases hzR : z R = 0
  · have h0 : ∀ p : G.Production R,
        Q R p * (∏ S, z S ^ G.mult R p S) / z R * ∑ S, (G.mult R p S : ℝ) * y S = 0 :=
      fun p => by rw [hzR, div_zero, zero_mul]
    rw [Finset.sum_eq_zero fun p _ => h0 p, add_zero]
    simp only [hy, hzR, if_true, le_refl]
  have hzRpos : 0 < z R := lt_of_le_of_ne (hz0 R) (Ne.symm hzR)
  -- the term bound
  have hterm : ∀ (p : G.Production R) (S : V),
      Q R p * (∏ T, z T ^ G.mult R p T) / z R * ((G.mult R p S : ℝ) * y S) ≤
        Q R p * ((G.mult R p S : ℝ) * x S) / z R := by
    intro p S
    by_cases hm : G.mult R p S = 0
    · simp [hm]
    by_cases hzS : z S = 0
    · have hprod : ∏ T, z T ^ G.mult R p T = 0 :=
        le_antisymm (hzS ▸ prod_pow_le_of_mult_ne_zero hz0 hz1 hm)
          (Finset.prod_nonneg fun T _ => pow_nonneg (hz0 T) _)
      rw [hprod, mul_zero, zero_div, zero_mul]
      exact div_nonneg (mul_nonneg (hQ.1 R p) (mul_nonneg (Nat.cast_nonneg _) (hx0 S)))
        hzRpos.le
    have hzSpos : 0 < z S := lt_of_le_of_ne (hz0 S) (Ne.symm hzS)
    have hyS : y S = x S / z S := by simp only [hy, hzS, if_false]
    rw [hyS]
    have hle := prod_pow_le_of_mult_ne_zero hz0 hz1 hm
    have hA : 0 ≤ Q R p * ((G.mult R p S : ℝ) * x S) :=
      mul_nonneg (hQ.1 R p) (mul_nonneg (Nat.cast_nonneg _) (hx0 S))
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hzRpos]
    calc Q R p * (∏ T, z T ^ G.mult R p T) * ((G.mult R p S : ℝ) * (x S / z S))
        = Q R p * ((G.mult R p S : ℝ) * x S) * ((∏ T, z T ^ G.mult R p T) / z S) := by
          ring
      _ ≤ Q R p * ((G.mult R p S : ℝ) * x S) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hzSpos).2 hle) hA
      _ = Q R p * ((G.mult R p S : ℝ) * x S) := mul_one _
  have hsum : ∑ p ∈ K R, Q R p * (∏ S, z S ^ G.mult R p S) / z R *
        ∑ S, (G.mult R p S : ℝ) * y S ≤
      (∑ p : G.Production R, Q R p * ∑ S, (G.mult R p S : ℝ) * x S) / z R := by
    calc _ ≤ ∑ p ∈ K R, (Q R p * ∑ S, (G.mult R p S : ℝ) * x S) / z R := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_le_sum fun S _ => hterm p S
      _ = (∑ p ∈ K R, Q R p * ∑ S, (G.mult R p S : ℝ) * x S) / z R := by
          rw [← Finset.sum_div]
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ hzRpos.le
          exact Finset.sum_le_univ_sum_of_nonneg fun p =>
            mul_nonneg (hQ.1 R p) (Finset.sum_nonneg fun S _ =>
              mul_nonneg (Nat.cast_nonneg _) (hx0 S))
  have hxR := hx R
  rw [Skeleton.mulVec_meanMatrix_apply] at hxR
  have hyR : y R = x R / z R := by simp only [hy, hzR, if_false]
  rw [hyR]
  calc 1 + _ ≤ 1 + (∑ p : G.Production R, Q R p * ∑ S, (G.mult R p S : ℝ) * x S) / z R :=
        add_le_add le_rfl hsum
    _ ≤ 1 + (x R - 1) / z R := by
        gcongr
        linarith
    _ ≤ x R / z R := by
        rw [sub_div]
        have := one_le_one_div hzRpos (hz1 R)
        linarith

/-- **The conditioned rows of a proper subcritical law are subcritical** on the restriction along
the family `K` at a start `s` that derives within `K` (the mask at `s` as one step): the
certificate `exists_one_add_sum_keptConditioned_le`, read at the rules of the restriction, whose
productions are kept ones and whose references are among the rules of `G`. -/
theorem isSubcriticalLaw_keptConditionedRows {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (K : ∀ R, Finset (G.Production R)) {s : V}
    (hs : G.IsMaskProductive K s) :
    (G.restrictToKept K s hs).IsSubcriticalLaw (G.keptConditionedRows Q K s hs) := by
  obtain ⟨y, hy0, hy⟩ := exists_one_add_sum_keptConditioned_le hQ hsub K
  refine ((G.restrictToKept K s hs).isSubcriticalLaw_iff_exists_one_add_mulVec_le
    (keptConditionedRows_nonneg hQ K hs)).2 ⟨fun R => y R.1, fun R => hy0 R.1, fun R => ?_⟩
  rw [Skeleton.mulVec_meanMatrix_apply]
  have hF : ∀ p : G.Production R.1, 0 ≤ Q R.1 p * (∏ S, (G.keptProb Q K S).toReal ^
      G.mult R.1 p S) / (G.keptProb Q K R.1).toReal * ∑ S, (G.mult R.1 p S : ℝ) * y S :=
    fun p => mul_nonneg (div_nonneg (mul_nonneg (hQ.1 R.1 p) (Finset.prod_nonneg fun _ _ =>
      pow_nonneg ENNReal.toReal_nonneg _)) ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy0 S))
  refine le_trans (add_le_add_right ?_ 1) (hy R.1)
  calc ∑ p : (G.restrictToKept K s hs).Production R, G.keptConditionedRows Q K s hs R p *
        ∑ S, ((G.restrictToKept K s hs).mult R p S : ℝ) * y S.1
      ≤ ∑ p : (G.restrictToKept K s hs).Production R, G.keptConditionedRows Q K s hs R p *
        ∑ S, (G.mult R.1 p.1 S : ℝ) * y S := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_
          (keptConditionedRows_nonneg hQ K hs R p)
        exact (Finset.sum_coe_sort (G.keptReachSet K s hs)
          fun S => (G.mult R.1 p.1 S : ℝ) * y S).le.trans
            (Finset.sum_le_univ_sum_of_nonneg fun S => mul_nonneg (Nat.cast_nonneg _) (hy0 S))
    _ = ∑ p ∈ G.keptProductiveMask K R.1, Q R.1 p * (∏ S, (G.keptProb Q K S).toReal ^
          G.mult R.1 p S) / (G.keptProb Q K R.1).toReal * ∑ S, (G.mult R.1 p S : ℝ) * y S :=
        Finset.sum_coe_sort (G.keptProductiveMask K R.1) fun p => Q R.1 p *
          (∏ S, (G.keptProb Q K S).toReal ^ G.mult R.1 p S) / (G.keptProb Q K R.1).toReal *
            ∑ S, (G.mult R.1 p S : ℝ) * y S
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => ((G.mem_keptProductiveMask K).1 hp).1) fun p _ _ => hF p

/-- **The conditioned rows of a pricing are safe on the mask at a start**: when `G` is priced
(productive, at a positive charge and a share vector) and the start `s` derives within
the family `K`, the conditioned rows of the pricing are proper, strictly positive and subcritical
on the restriction along `K` at `s`. -/
theorem maskConditionedRowsAt_chart_safe (hp : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (s : V) (K : ∀ R, Finset (G.Production R))
    (hs : G.IsMaskProductive K s) :
    (G.restrictToKept K s hs).IsProperLaw (G.maskConditionedRowsAt s (G.chart γ m) K hs) ∧
      (G.restrictToKept K s hs).IsPositiveLaw (G.maskConditionedRowsAt s (G.chart γ m) K hs) ∧
      (G.restrictToKept K s hs).IsSubcriticalLaw
        (G.maskConditionedRowsAt s (G.chart γ m) K hs) := by
  obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hp hγ hm
  have hpos : ∀ R, ∀ p ∈ K R, 0 < G.chart γ m R p := fun R p _ => h2 R p
  exact ⟨isProperLaw_keptConditionedRows h1 hpos hs,
    isPositiveLaw_maskConditionedRowsAt h1 hpos hs, isSubcriticalLaw_keptConditionedRows h1 h3 K hs⟩

/-- **What a mask at a start offers is safe**: when the start `s` derives within the family `K`, at
a positive charge of the restriction along `K` at `s`, the keep vector is a share vector and the law
vector is the chart's read-off of safe conditioned rows. Here `G` is productive, `γ` is a positive
charge of `G` and `m` is a share vector. -/
theorem maskShareRulesAt_isSafe (hp : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (s : V) (K : ∀ R, Finset (G.Production R))
    (hs : G.IsMaskProductive K s) {γ' : (G.restrictToKept K s hs).ProdFun}
    (hγ' : (G.restrictToKept K s hs).IsPositiveCharge γ') :
    (G.maskShareRulesAt s K hs γ' γ m).IsSafe := by
  refine ⟨?_, ?_⟩
  · rintro k ⟨⟩
    exact isShareVector_maskKeepSharesAt s K hs hm.1
  · rintro k ⟨⟩
    obtain ⟨h1, h2, h3⟩ := maskConditionedRowsAt_chart_safe hp hγ hm s K hs
    exact ChargedChartBijection.isShareVector_chartInv hγ' h1 h2 h3

omit [DecidableEq V] in
/-- **A rule that derives derives within the productive productions**: the production it finishes
by references productive rules only, so it is one of them. -/
theorem isMaskProductive_productiveMask_of_isProductive {R : V} (h : G.IsProductive R) :
    G.IsMaskProductive G.productiveMask R := by
  induction h with
  | @step R p hp ih => exact .step p ((G.mem_productiveMask).2 hp) ih

/-- **The conditioned rows of a pricing are safe on the restriction to the productive part**: when
`G` is priced (productive, at a positive charge and a share vector), the rows of the
pricing conditioned on the productive part, read on the restriction, are proper, strictly positive
and subcritical there. -/
theorem restrictionConditionedRows_chart_safe (hp : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (s : V)
    (hs : G.IsProductive s) :
    (G.restrictToProductive s hs).IsProperLaw (G.restrictionConditionedRows s hs (G.chart γ m)) ∧
      (G.restrictToProductive s hs).IsPositiveLaw
        (G.restrictionConditionedRows s hs (G.chart γ m)) ∧
      (G.restrictToProductive s hs).IsSubcriticalLaw
        (G.restrictionConditionedRows s hs (G.chart γ m)) := by
  obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hp hγ hm
  have hz : ∀ R, G.IsProductive R → G.keptProb (G.chart γ m) G.productiveMask R ≠ 0 :=
    fun R hR => keptProb_ne_zero_of_isMaskProductive (fun R p _ => h2 R p)
      (isMaskProductive_productiveMask_of_isProductive hR)
  -- on a productive `G` the productive productions are a kept set
  have hk : G.IsKeptSet G.productiveMask := fun R => by
    cases hp R with
    | step p hch => exact ⟨p, (G.mem_productiveMask).2 hch⟩
  have hpos : ∀ R (q : (G.restrictToProductive s hs).Production R),
      0 < G.restrictionConditionedRows s hs (G.chart γ m) R q := fun R q =>
    maskConditionedRows_pos (A := ⟨G.productiveMask, hk⟩) h1 q (h2 R.1 q.1)
      (hz R.1 (G.isProductive_of_mem_productiveReachSet hs R.2)) fun S hS =>
        hz S ((G.mem_productiveMask).1 q.2 S hS)
  refine ⟨⟨fun R q => (hpos R q).le,
    fun R => sum_maskConditionedRows (A := ⟨G.productiveMask, hk⟩) h1
      (hz R.1 (G.isProductive_of_mem_productiveReachSet hs R.2))⟩, hpos, ?_⟩
  obtain ⟨y, hy0, hy⟩ := exists_one_add_sum_keptConditioned_le h1 h3 G.productiveMask
  refine ((G.restrictToProductive s hs).isSubcriticalLaw_iff_exists_one_add_mulVec_le
    fun R q => (hpos R q).le).2 ⟨fun R => y R.1, fun R => hy0 R.1, fun R => ?_⟩
  rw [Skeleton.mulVec_meanMatrix_apply]
  refine le_trans (add_le_add_right ?_ 1) (hy R.1)
  calc ∑ p : (G.restrictToProductive s hs).Production R,
        G.restrictionConditionedRows s hs (G.chart γ m) R p *
          ∑ S, ((G.restrictToProductive s hs).mult R p S : ℝ) * y S.1
      ≤ ∑ p : (G.restrictToProductive s hs).Production R,
        G.restrictionConditionedRows s hs (G.chart γ m) R p *
          ∑ S, (G.mult R.1 p.1 S : ℝ) * y S := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hpos R p).le
        exact (Finset.sum_coe_sort (G.productiveReachSet s hs)
          fun S => (G.mult R.1 p.1 S : ℝ) * y S).le.trans
            (Finset.sum_le_univ_sum_of_nonneg fun S => mul_nonneg (Nat.cast_nonneg _) (hy0 S))
    _ = _ := Finset.sum_coe_sort (G.productiveMask R.1) fun p => G.chart γ m R.1 p *
          (∏ S, (G.keptProb (G.chart γ m) G.productiveMask S).toReal ^ G.mult R.1 p S) /
            (G.keptProb (G.chart γ m) G.productiveMask R.1).toReal *
              ∑ S, (G.mult R.1 p S : ℝ) * y S

/-- **What the restriction to the productive part offers is safe** where `G` is priced: when `G`
is productive and priced at a positive charge and a share vector, at a positive charge
of the restriction, the keep vector is a share vector and the law vector is the
chart's read-off of safe conditioned rows. -/
theorem restrictionShareRules_isSafe (hp : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (s : V) (hs : G.IsProductive s)
    {γ' : (G.restrictToProductive s hs).ProdFun}
    (hγ' : (G.restrictToProductive s hs).IsPositiveCharge γ') :
    (G.restrictionShareRules s hs γ' γ m).IsSafe := by
  refine ⟨?_, ?_⟩
  · rintro k ⟨⟩
    exact isShareVector_restrictionKeepShares s hs hm.1
  · rintro k ⟨⟩
    obtain ⟨h1, h2, h3⟩ := restrictionConditionedRows_chart_safe hp hγ hm s hs
    exact ChargedChartBijection.isShareVector_chartInv hγ' h1 h2 h3

/-- **What the restriction to the productive part offers is safe**: KEEP, EQUAL and GIVEN hand on
share vectors at which the restriction prices safely, with no hypothesis on `G` beyond the share
vector of `G` and the proof `hs` that the start derives, under which the restriction is formed; KEEP
and EQUAL are never refused; a given share vector is handed on and a given non-share vector refused;
and where `G` is priced (productive, at a positive charge) the law vector is a share vector at which
the restriction prices safely. Here the charge of the restriction is positive. -/
theorem restrictionShareRules_safe (G : Skeleton V) (s : V) (hs : G.IsProductive s) (γ : G.ProdFun)
    {m : G.ProdFun}
    (hm : G.IsShareVector m) {γ' : (G.restrictToProductive s hs).ProdFun}
    (hγ' : (G.restrictToProductive s hs).IsPositiveCharge γ') :
    (∀ (π : SharePolicy (G.restrictToProductive s hs)) (m' : (G.restrictToProductive s hs).ProdFun),
      π ≠ .law → handOn (G.restrictionShareRules s hs γ' γ m) π = some m' →
        (G.restrictToProductive s hs).IsShareVector m' ∧
          ((G.restrictToProductive s hs).IsNonnegFixedPoint γ' m'
              ((G.restrictToProductive s hs).chargedLfp γ' m') ∧
            (G.restrictToProductive s hs).IsProperLaw ((G.restrictToProductive s hs).chart γ' m') ∧
            (G.restrictToProductive s hs).IsPositiveLaw
              ((G.restrictToProductive s hs).chart γ' m') ∧
            (G.restrictToProductive s hs).IsSubcriticalLaw
              ((G.restrictToProductive s hs).chart γ' m'))) ∧
    (∃ m' : (G.restrictToProductive s hs).ProdFun,
      handOn (G.restrictionShareRules s hs γ' γ m) .keep = some m') ∧
    (∃ m' : (G.restrictToProductive s hs).ProdFun,
      handOn (G.restrictionShareRules s hs γ' γ m) .equal = some m') ∧
    (∀ m' : (G.restrictToProductive s hs).ProdFun,
      (G.restrictToProductive s hs).IsShareVector m' →
      handOn (G.restrictionShareRules s hs γ' γ m) (.given m') = some m') ∧
    (∀ m' : (G.restrictToProductive s hs).ProdFun,
      ¬ (G.restrictToProductive s hs).IsShareVector m' →
      handOn (G.restrictionShareRules s hs γ' γ m) (.given m') = none) ∧
    (G.Productive → G.IsPositiveCharge γ →
      ∀ m' : (G.restrictToProductive s hs).ProdFun,
        handOn (G.restrictionShareRules s hs γ' γ m) .law = some m' →
          (G.restrictToProductive s hs).IsShareVector m' ∧
            ((G.restrictToProductive s hs).IsNonnegFixedPoint γ' m'
                ((G.restrictToProductive s hs).chargedLfp γ' m') ∧
              (G.restrictToProductive s hs).IsProperLaw
                ((G.restrictToProductive s hs).chart γ' m') ∧
              (G.restrictToProductive s hs).IsPositiveLaw
                ((G.restrictToProductive s hs).chart γ' m') ∧
              (G.restrictToProductive s hs).IsSubcriticalLaw
                ((G.restrictToProductive s hs).chart γ' m'))) := by
  have hp' : (G.restrictToProductive s hs).Productive := G.isProductive_restrictToProductive hs
  refine ⟨handOn_safe_of_ne_law hp' hγ' ?_, ⟨_, rfl⟩, ⟨_, rfl⟩,
    fun m' hm' => handOn_given_of_isShareVector _ hm', fun m' hm' => handOn_given_of_not _ hm',
    fun hp hγ => (handOn_safe hp' hγ'
      (restrictionShareRules_isSafe hp hγ hm s hs hγ')).1 .law⟩
  rintro k ⟨⟩
  exact isShareVector_restrictionKeepShares s hs hm.1

end MaskLaw

/-! ### Depth limits -/

section Rank

variable {W : Type*} [Fintype W] [DecidableEq W] {H : Skeleton W}

/-- **On a skeleton with a rank that decreases along every reference, all nonnegative rows are
subcritical.** With `B(R) = Σ_p Q(p|R) Σ_S c_p(S)` and `c = 1 + Σ_R B(R)`, the vector `c^{rank}`
certifies `1 + M_Q x ≤ x`. -/
theorem isSubcriticalLaw_of_rankDecreasing {Q : H.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    {rank : W → ℕ} (hrank : H.RankDecreasing rank) : H.IsSubcriticalLaw Q := by
  set B : W → ℝ := fun R => ∑ p, Q R p * ∑ S, (H.mult R p S : ℝ) with hB
  have hB0 : ∀ R, 0 ≤ B R := fun R => Finset.sum_nonneg fun p _ =>
    mul_nonneg (hQ R p) (Finset.sum_nonneg fun S _ => Nat.cast_nonneg _)
  set c : ℝ := 1 + ∑ R, B R with hc
  have hc1 : 1 ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun R _ => hB0 R)
  have hBc : ∀ R, B R ≤ c - 1 := fun R => by
    rw [hc, add_sub_cancel_left]
    exact Finset.single_le_sum (fun R _ => hB0 R) (Finset.mem_univ R)
  refine (H.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ).2
    ⟨fun R => c ^ rank R, fun R => pow_nonneg (zero_le_one.trans hc1) _, fun R => ?_⟩
  rw [Skeleton.mulVec_meanMatrix_apply]
  change 1 + _ ≤ c ^ rank R
  rcases hR : rank R with _ | r
  · have h0 : ∀ (p : H.Production R) S, H.mult R p S = 0 := fun p S => by
      by_contra hne
      have := hrank p hne
      omega
    simp [h0]
  · have hle : ∀ p : H.Production R, Q R p * ∑ S, (H.mult R p S : ℝ) * c ^ rank S ≤
        Q R p * ∑ S, (H.mult R p S : ℝ) * c ^ r := fun p =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => by
        by_cases hm : H.mult R p S = 0
        · simp [hm]
        · have := hrank p hm
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc1 (by omega))
            (Nat.cast_nonneg _)) (hQ R p)
    have heq : ∑ p : H.Production R, Q R p * ∑ S, (H.mult R p S : ℝ) * c ^ r = B R * c ^ r := by
      rw [hB, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_mul, mul_assoc]
    rw [hR] at *
    calc 1 + ∑ p : H.Production R, Q R p * ∑ S, (H.mult R p S : ℝ) * c ^ rank S
        ≤ 1 + B R * c ^ r := by
          rw [← heq]; exact add_le_add le_rfl (Finset.sum_le_sum fun p _ => hle p)
      _ ≤ c ^ r + (c - 1) * c ^ r :=
          add_le_add (one_le_pow₀ hc1)
            (mul_le_mul_of_nonneg_right (hBc R) (pow_nonneg (zero_le_one.trans hc1) _))
      _ = c ^ (r + 1) := by ring

end Rank

section DepthLaw

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The depth-limited skeleton has a decreasing rank**: with the depth limit `K`, the number of
levels left below a copy, `K - d`, decreases along every reference, since a copy at depth `d`
references only copies at depth `d + 1`. Here `K` is at least one and the depth limit is not
refused. -/
theorem growGrammar_rankDecreasing (s : V) (K : ℕ) [NeZero K] (hr : ¬ G.IsGrowRefused s K) :
    (G.growGrammar s K hr).RankDecreasing fun x => K - (x.1.2 : ℕ) := by
  rintro ⟨⟨R, d⟩, hx⟩ e ⟨⟨S, k⟩, hy⟩ h
  change (G.depthReplicate K).mult ⟨R, d⟩ e.1 ⟨S, k⟩ ≠ 0 at h
  have hk : (k : ℕ) = (d : ℕ) + 1 :=
    (depthReplicate_mult_ne_zero (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1 h).1
  have := k.isLt
  change K - (k : ℕ) < K - (d : ℕ)
  omega

/-- **What a depth limit offers is safe**: for an admissible grammar priced at a share vector and a
depth limit of at least one that is not refused, at a positive charge of the depth-limited skeleton,
the keep vector is a share vector and the law vector is the chart's read-off of the conditioned
rows, which are proper, strictly positive and (the skeleton having a decreasing rank) subcritical.
-/
theorem depthShareRules_isSafe (s : V) (K : ℕ) [NeZero K] {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (hnr : ¬ G.IsGrowRefused s K)
    {γ' : (G.growGrammar s K hnr).ProdFun} (hγ' : (G.growGrammar s K hnr).IsPositiveCharge γ') :
    (G.depthShareRules s K hnr γ' γ m).IsSafe := by
  refine ⟨?_, ?_⟩
  · rintro k ⟨⟩
    exact isShareVector_depthKeepShares hm.1
  · rintro k ⟨⟩
    obtain ⟨-, h2, -⟩ := ChargedChartBijection.chart_mem hadm.productive
      hadm.charge_pos hm
    have hP := isProperLaw_depthConditionedRows h2 hnr
    exact ChargedChartBijection.isShareVector_chartInv hγ' hP
      (isPositiveLaw_depthConditionedRows h2 hnr)
      (isSubcriticalLaw_of_rankDecreasing hP.1 (growGrammar_rankDecreasing s K hnr))

end DepthLaw

/-! ### Factoring a production through a fresh rule -/

namespace Factoring

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (f : G.Factoring)

omit [DecidableEq V] in
/-- **The law carried to a factoring of a proper law is proper**: the old rows at the old rules,
probability one at the fresh rule's only production. -/
theorem isProperLaw_liftProdFun_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    f.graph.IsProperLaw (f.liftProdFun Q 1) := by
  refine ⟨fun x p => ?_, fun x => ?_⟩
  · cases x with
    | none => exact zero_le_one
    | some R => exact hQ.1 R p
  · cases x with
    | none =>
      change ∑ _u : Unit, (1 : ℝ) = 1
      simp
    | some R => exact hQ.2 R

omit [DecidableEq V] in
/-- The law carried to a factoring of a positive law is positive. -/
theorem isPositiveLaw_liftProdFun_one {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) :
    f.graph.IsPositiveLaw (f.liftProdFun Q 1)
  | none, _ => one_pos
  | some R, p => hQ R p

omit [DecidableEq V] in
open Classical in
/-- The references of an old production, weighed, for a vector `x` on the rules of `G`, by `2x` on
old rules and by `1 + Σ_S moved(S) · 2x(S)` at the fresh rule: twice the old weighed references,
plus one at the factored production. -/
theorem sum_graph_mult_certificate (x : V → ℝ) (R : V) (p : G.Production R) :
    ∑ T : Option V, (f.graph.mult (some R) (f.oldProduction p) T : ℝ) *
        (Option.elim T (1 + ∑ S, (f.moved S : ℝ) * (2 * x S)) fun S => 2 * x S) =
      2 * ∑ S, (G.mult R p S : ℝ) * x S + if f.IsFactored R p then 1 else 0 := by
  classical
  rw [Fintype.sum_option]
  by_cases h : f.IsFactored R p
  · rw [if_pos h]
    change (f.graph.mult (some R) (f.oldProduction p) none : ℝ) * _ +
      ∑ S, (f.graph.mult (some R) (f.oldProduction p) (some S) : ℝ) * (2 * x S) = _
    rw [f.graph_mult_factored_none_of h]
    simp only [f.graph_mult_factored_of h, Nat.cast_one, one_mul, Option.elim]
    have hk : ∀ S, (G.mult R p S : ℝ) = f.kept S + f.moved S := fun S => by
      rw [f.mult_eq_of_isFactored h S, ← f.kept_add_moved S, Nat.cast_add]
    simp only [hk, add_mul, Finset.sum_add_distrib]
    ring_nf
    simp only [Finset.sum_mul]
    ring
  · rw [if_neg h]
    change (f.graph.mult (some R) (f.oldProduction p) none : ℝ) * _ +
      ∑ S, (f.graph.mult (some R) (f.oldProduction p) (some S) : ℝ) * (2 * x S) = _
    rw [f.graph_mult_some_none_of_not h]
    simp only [f.graph_mult_some_some_of_not h, Nat.cast_zero, zero_mul, zero_add, add_zero,
      Option.elim, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring

/-- **The law carried to a factoring of a proper subcritical law is subcritical.** A certificate
`x ≥ 0`, `1 + M_Q x ≤ x` of `Q` gives the certificate `2x` on the old rules and
`1 + Σ_S moved(S) · 2x(S)` at the fresh rule: the factored production gains one node. -/
theorem isSubcriticalLaw_liftProdFun_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) : f.graph.IsSubcriticalLaw (f.liftProdFun Q 1) := by
  classical
  obtain ⟨x, hx0, hx⟩ := (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ.1).1 hsub
  set y : Option V → ℝ := fun T =>
    Option.elim T (1 + ∑ S, (f.moved S : ℝ) * (2 * x S)) fun S => 2 * x S with hy
  have hy0 : 0 ≤ y := fun T => by
    cases T with
    | none => exact add_nonneg zero_le_one (Finset.sum_nonneg fun S _ =>
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (hx0 S)))
    | some S => exact mul_nonneg zero_le_two (hx0 S)
  refine (f.graph.isSubcriticalLaw_iff_exists_one_add_mulVec_le
    (f.isProperLaw_liftProdFun_one hQ).1).2 ⟨y, hy0, fun T => ?_⟩
  rw [Skeleton.mulVec_meanMatrix_apply]
  cases T with
  | none =>
    change 1 + ∑ _u : Unit, (1 : ℝ) * ∑ T, (f.graph.mult none () T : ℝ) * y T ≤ y none
    rw [Fintype.sum_option]
    have h1 : (f.graph.mult none () none : ℝ) = 0 := by exact_mod_cast f.graph_mult_none_none ()
    have h2 : ∀ S, (f.graph.mult none () (some S) : ℝ) = f.moved S := fun S => by
      exact_mod_cast f.graph_mult_none_some () S
    simp only [hy, h1, h2, zero_mul, zero_add, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_unit, one_smul, Option.elim, le_refl]
  | some R =>
    have hxR := hx R
    rw [Skeleton.mulVec_meanMatrix_apply] at hxR
    change 1 + ∑ p : G.Production R, Q R p * ∑ T, (f.graph.mult (some R) (f.oldProduction p) T : ℝ)
        * y T ≤
      2 * x R
    have hrow : ∀ p : G.Production R,
        Q R p * ∑ T, (f.graph.mult (some R) (f.oldProduction p) T : ℝ) * y T =
          Q R p * (2 * ∑ S, (G.mult R p S : ℝ) * x S) +
            Q R p * (if f.IsFactored R p then (1 : ℝ) else 0) := fun p => by
      rw [hy, f.sum_graph_mult_certificate x R p, mul_add]
    rw [Finset.sum_congr rfl fun p _ => hrow p, Finset.sum_add_distrib]
    have hind : ∑ p : G.Production R, Q R p * (if f.IsFactored R p then (1 : ℝ) else 0) ≤ 1 := by
      calc _ ≤ ∑ p : G.Production R, Q R p := Finset.sum_le_sum fun p _ => by
              split_ifs
              · rw [mul_one]
              · rw [mul_zero]; exact hQ.1 R p
          _ = 1 := hQ.2 R
    have h2 : ∑ p : G.Production R, Q R p * (2 * ∑ S, (G.mult R p S : ℝ) * x S) =
        2 * ∑ p : G.Production R, Q R p * ∑ S, (G.mult R p S : ℝ) * x S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [h2]
    linarith

/-- **What a factoring offers is safe**: the keep vector is a share vector, and the law vector is
the chart's read-off of the carried law, which is proper, strictly positive and subcritical. Here
`G` is admissible from `s` at the charge `γ`, `m` is a share vector and `γ'` is a positive charge of
the factored skeleton. -/
theorem shareRules_isSafe {s : V} {γ m : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) {γ' : f.graph.ProdFun} (hγ' : f.graph.IsPositiveCharge γ') :
    (f.shareRules γ' γ m).IsSafe := by
  refine ⟨?_, ?_⟩
  · rintro k ⟨⟩
    exact f.isShareVector_carriedShares hm
  · rintro k ⟨⟩
    obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hadm.productive
      hadm.charge_pos hm
    exact ChargedChartBijection.isShareVector_chartInv hγ'
      (f.isProperLaw_liftProdFun_one h1) (f.isPositiveLaw_liftProdFun_one h2)
      (f.isSubcriticalLaw_liftProdFun_one h1 h3)

end Factoring

end Skeleton

/-! ### Bisimulation merges -/

namespace Merge

open Skeleton

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W] {G : Skeleton V} {s : V}
  {H : Skeleton W}

omit [DecidableEq W] in
/-- A consistent law descends along a merge to its value at the image of each fine production. -/
theorem descendCharge_of_emap_onto (μ : Merge G s H) {Q : G.ProdFun}
    (hc : μ.ChargeConsistent Q) (A : W) (q : H.Production A) :
    ∃ (R : V) (p : G.Production R), μ.descendCharge Q A q = Q R p := by
  obtain ⟨R, p, h⟩ := μ.emap_onto A q
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h'
  exact ⟨R, p, μ.descendCharge_apply hc R p⟩

omit [DecidableEq W] in
/-- **A consistent proper law descends to a proper law** along a bisimulation merge. -/
theorem isProperLaw_descendCharge (μ : Merge G s H) (hbis : μ.IsBisimulation)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hc : μ.ChargeConsistent Q) :
    H.IsProperLaw (μ.descendCharge Q) := by
  classical
  refine ⟨fun A q => ?_, fun A => ?_⟩
  · obtain ⟨R, p, h⟩ := μ.descendCharge_of_emap_onto hc A q
    rw [h]
    exact hQ.1 R p
  · obtain ⟨R, rfl⟩ := μ.vmap_surjective A
    rw [← (hbis R).sum_comp]
    rw [Finset.sum_congr rfl fun p _ => μ.descendCharge_apply hc R p]
    exact hQ.2 R

omit [DecidableEq W] in
/-- A consistent positive law descends to a positive law along a merge. -/
theorem isPositiveLaw_descendCharge (μ : Merge G s H) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) (hc : μ.ChargeConsistent Q) :
    H.IsPositiveLaw (μ.descendCharge Q) := by
  classical
  intro A q
  obtain ⟨R, p, h⟩ := μ.descendCharge_of_emap_onto hc A q
  rw [h]
  exact hQ R p

/-- **A consistent proper subcritical law descends to a subcritical law** along a bisimulation
merge: the coarse mean matrix is a lumping of the fine one, and a lumping along an onto rule map
keeps the spectral radius. -/
theorem isSubcriticalLaw_descendCharge [DecidableEq V] (μ : Merge G s H)
    (hbis : μ.IsBisimulation) {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hc : μ.ChargeConsistent Q)
    (hsub : G.IsSubcriticalLaw Q) : H.IsSubcriticalLaw (μ.descendCharge Q) := by
  have hpull : μ.pullProdFun (μ.descendCharge Q) = Q :=
    funext fun R => funext fun p => μ.descendCharge_apply hc R p
  have hL := GrammarCoarsening.Coarsening.isLumpingOf_meanMatrix_pullProdFun μ.toCoarsening
    hbis (μ.descendCharge Q)
  rw [hpull] at hL
  unfold IsSubcriticalLaw
  rw [← Matrix.spectralRadius_eq_of_lumping μ.vmap_surjective (G.meanMatrix_nonneg hQ.1)
    (Merge.isLumpingOf_iff.1 hL)]
  exact hsub

/-- **What a bisimulation merge offers is safe**: the keep vector is a share vector, and the law
vector, offered when the old pricing is consistent along the merge, is the chart's read-off of the
descended pricing, which is proper, strictly positive and subcritical. Here `G` is admissible from
`s` at the charge `γ`, `m` is a share vector and `γ'` is a positive charge of the merged skeleton
`H`. -/
theorem shareRules_isSafe (μ : Merge G s H) (hbis : μ.IsBisimulation) {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    {γ' : H.ProdFun} (hγ' : H.IsPositiveCharge γ') : (μ.shareRules γ' γ m).IsSafe := by
  classical
  refine ⟨?_, ?_⟩
  · rintro k ⟨⟩
    exact μ.isShareVector_keepShares hm.1
  · intro k hk
    rw [shareRules_law] at hk
    split_ifs at hk with hc
    · cases hk
      obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hadm.productive
        hadm.charge_pos hm
      exact ChargedChartBijection.isShareVector_chartInv hγ'
        (μ.isProperLaw_descendCharge hbis h1 hc) (μ.isPositiveLaw_descendCharge h2 hc)
        (μ.isSubcriticalLaw_descendCharge hbis h1 hc h3)
    · cases hk

end Merge

namespace Skeleton

/-! ### The keep vector of an inlining at a share vector -/

namespace InlineSite

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (ι : G.InlineSite)

/-- At a rule other than the rule `rule` of the inline site the shares before rescaling of a share
vector sum to the production count. -/
theorem sum_keepPreShares_of_ne {m : G.ProdFun} (hm : G.IsShareVector m) {R : V}
    (hR : R ≠ ι.rule) :
    ∑ e : ι.graph.Production R, ι.keepPreShares m R e = ι.graph.n R := by
  rw [ι.sum_graph_production_of_ne hR, ι.graph_n_of_ne hR]
  exact hm.2 R

/-- At the rule `rule` of the inline site the shares before rescaling of a share vector sum to the
production count of `rule` in `G`: the inlined production's share is spread over the lifted
productions in proportion to the shares of the inlined rule. -/
theorem sum_keepPreShares_rule {m : G.ProdFun} (hm : G.IsShareVector m) :
    ∑ e : ι.graph.Production ι.rule, ι.keepPreShares m ι.rule e = G.n ι.rule := by
  classical
  have hT : (G.n ι.target : ℝ) ≠ 0 := by
    exact_mod_cast G.n_ne_zero ι.target
  rw [ι.sum_graph_production_rule]
  simp only [keepPreShares_baseProduction, keepPreShares_liftedProduction]
  have hlift : ∑ x : G.Production ι.target, m ι.rule ι.prod * m ι.target x / G.n ι.target =
      m ι.rule ι.prod := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hm.2 _, mul_div_assoc,
      div_self hT, mul_one]
  rw [hlift, ι.sum_ne_prod_add (fun q => m ι.rule q)]
  exact hm.2 _

/-- **At a rule other than the rule `rule` of the inline site the keep vector of a share vector
keeps its shares.** Here the start reaches the rule in the inlined skeleton. -/
theorem keepShares_baseProduction_of_ne {m : G.ProdFun} (hm : G.IsShareVector m) (s : V) {R : V}
    (hR : R ≠ ι.rule) (hx : R ∈ ι.graph.reachSet s) (q : G.Production R)
    (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩) :
    ι.keepShares s m ⟨R, hx⟩ (ι.baseProduction q hq) = m R q := by
  exact rescaleRows_of_sum_eq (ι.sum_keepPreShares_of_ne hm hR) (ι.baseProduction q hq)

/-- **At the rule `rule` of the inline site the keep vector of a share vector rescales a kept
production's share** from the production count of `rule` in `G` to the one in the inlined skeleton.
Here the start reaches `rule` in the inlined skeleton.
-/
theorem keepShares_baseProduction_of_eq {m : G.ProdFun} (hm : G.IsShareVector m) (s : V) {R : V}
    (hR : R = ι.rule) (hx : R ∈ ι.graph.reachSet s) (q : G.Production R)
    (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩) :
    ι.keepShares s m ⟨R, hx⟩ (ι.baseProduction q hq) = (ι.graph.n R : ℝ) * m R q / G.n R := by
  subst hR
  change ι.graph.rescaleRows (ι.keepPreShares m) ι.rule (ι.baseProduction q hq) = _
  rw [rescaleRows_apply, ι.sum_keepPreShares_rule hm]
  rfl

/-- **At the rule `rule` of the inline site the keep vector of a share vector gives a lifted
production** the share of the inlined production times the share of the inlined rule's production,
rescaled. Here the start reaches `rule` in the inlined skeleton. -/
theorem keepShares_liftedProduction {m : G.ProdFun} (hm : G.IsShareVector m) (s : V)
    (hx : ι.rule ∈ ι.graph.reachSet s) (x : G.Production ι.target) :
    ι.keepShares s m ⟨ι.rule, hx⟩ (ι.liftedProduction x) =
      (ι.graph.n ι.rule : ℝ) * (m ι.rule ι.prod * m ι.target x / G.n ι.target) /
        G.n ι.rule := by
  change ι.graph.rescaleRows (ι.keepPreShares m) ι.rule (ι.liftedProduction x) = _
  rw [rescaleRows_apply, ι.sum_keepPreShares_rule hm, keepPreShares_liftedProduction]

end InlineSite

/-! ### Grouping or factoring, then inlining the fresh rule, at KEEP -/

namespace Factoring

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A factoring and the inlining of its fresh rule, both at KEEP, return the shares**: every
production of an old rule other than the factored one carries its share, and the lifted production
carries the share of the factored production. Here `m` is a share vector. -/
theorem factor_inline_keep_roundTrip (s : V) (γ : G.ProdFun) {m : G.ProdFun}
    (hm : G.IsShareVector m) (f : G.Factoring) (γ' : f.graph.ProdFun)
    (γ'' : (f.inlineSite.graph.precondition (some s)).ProdFun) :
    ∃ (m₁ : f.graph.ProdFun) (m₂ : (f.inlineSite.graph.precondition (some s)).ProdFun),
      handOn (f.shareRules γ' γ m) .keep = some m₁ ∧
      handOn (f.inlineSite.shareRules (some s) γ'' γ' m₁) .keep = some m₂ ∧
      (∀ (R : V) (hx : some R ∈ f.inlineSite.graph.reachSet (some s)) (q : G.Production R)
          (hq : (⟨some R, f.oldProduction q⟩ : Σ R', f.graph.Production R') ≠
            ⟨f.inlineSite.rule, f.inlineSite.prod⟩),
        m₂ ⟨some R, hx⟩ (f.inlineSite.baseProduction (f.oldProduction q) hq) = m R q) ∧
      ∀ (hx : f.inlineSite.rule ∈ f.inlineSite.graph.reachSet (some s))
        (u : f.graph.Production f.inlineSite.target),
        m₂ ⟨f.inlineSite.rule, hx⟩ (f.inlineSite.liftedProduction u) = m f.rule f.prod := by
  have hm₁ := f.isShareVector_carriedShares hm
  have hN : (f.inlineSite.graph.n f.inlineSite.rule : ℝ) = G.n f.rule := by
    have h := f.inlineSite.graph_n_rule
    change f.inlineSite.graph.n f.inlineSite.rule + 1 = G.n f.rule + f.graph.n none at h
    rw [graph_n_none] at h
    exact_mod_cast Nat.add_right_cancel h
  have hn : (G.n f.rule : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨f.prod⟩).ne'
  refine ⟨_, _, rfl, rfl, fun R hx q hq => ?_, fun hx u => ?_⟩
  · by_cases hR : some R = f.inlineSite.rule
    · refine (f.inlineSite.keepShares_baseProduction_of_eq hm₁ (some s) hR hx (f.oldProduction q)
          hq).trans ?_
      have hR' : R = f.rule := Option.some_injective _ hR
      subst hR'
      change (f.inlineSite.graph.n f.inlineSite.rule : ℝ) * m f.rule q / G.n f.rule = m f.rule q
      rw [hN, mul_div_cancel_left₀ _ hn]
    · exact f.inlineSite.keepShares_baseProduction_of_ne hm₁ (some s) hR hx (f.oldProduction q) hq
  · refine (f.inlineSite.keepShares_liftedProduction hm₁ (some s) hx u).trans ?_
    change (f.inlineSite.graph.n f.inlineSite.rule : ℝ) *
      (m f.rule f.prod * 1 / f.graph.n none) / G.n f.rule = m f.rule f.prod
    rw [graph_n_none, hN, Nat.cast_one, mul_one, div_one, mul_div_cancel_left₀ _ hn]

end Factoring

namespace Grouping

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A grouping and the inlining of its fresh rule, both at KEEP, return the shares**: every kept
production of an old rule carries its share, and the lifted production of each copy carries the
share of the member it copies. Here `m` is a share vector. -/
theorem group_inline_keep_roundTrip (s : V) (γ : G.ProdFun) {m : G.ProdFun}
    (hm : G.IsShareVector m) (g : G.Grouping) (γ' : g.graph.ProdFun) (ι : g.graph.InlineSite)
    (hι : (⟨ι.rule, ι.prod⟩ : Σ R, g.graph.Production R) = ⟨some g.rule, g.groupProduction⟩)
    (ht : ι.target = none) (γ'' : (ι.graph.precondition (some s)).ProdFun) :
    ∃ (m₁ : g.graph.ProdFun) (m₂ : (ι.graph.precondition (some s)).ProdFun),
      handOn (g.shareRules γ' γ m) .keep = some m₁ ∧
      handOn (ι.shareRules (some s) γ'' γ' m₁) .keep = some m₂ ∧
      (∀ (R : V) (hx : some R ∈ ι.graph.reachSet (some s)) (q : G.Production R)
          (h : ¬ g.IsGrouped R q)
          (hq : (⟨some R, g.keptProduction q h⟩ : Σ R', g.graph.Production R') ≠ ⟨ι.rule, ι.prod⟩),
        m₂ ⟨some R, hx⟩ (ι.baseProduction (g.keptProduction q h) hq) = m R q) ∧
      ∀ (hx : ι.rule ∈ ι.graph.reachSet (some s)) (c : g.graph.Production ι.target),
        m₂ ⟨ι.rule, hx⟩ (ι.liftedProduction c) = m (ht ▸ c).1.1 (ht ▸ c).1.2 := by
  have hm₁ := g.isShareVector_keepShares hm.1
  have hM := (g.groupedMass_pos hm.1).ne'
  have hK : (g.members.card : ℝ) ≠ 0 := by
    have := g.two_le_card
    exact_mod_cast (show g.members.card ≠ 0 by omega)
  have hn : (G.n g.rule : ℝ) ≠ 0 := by
    have := g.two_le_n_rule
    exact_mod_cast (show G.n g.rule ≠ 0 by omega)
  have hn' : (g.graph.n (some g.rule) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨g.groupProduction⟩).ne'
  have hrule : ι.rule = some g.rule := congrArg Sigma.fst hι
  have hnt : g.graph.n ι.target = g.members.card := by rw [ht, graph_n_none]
  have hnr : g.graph.n ι.rule = g.graph.n (some g.rule) := by rw [hrule]
  have hN : ι.graph.n ι.rule = G.n g.rule := by
    have h1 := ι.graph_n_rule
    have h2 := g.graph_n_rule
    rw [hnr, hnt] at h1
    omega
  have hN' : (ι.graph.n (some g.rule) : ℝ) = G.n g.rule := by
    rw [← hrule]; exact_mod_cast hN
  have hprod : g.keepShares m ι.rule ι.prod =
      (g.graph.n (some g.rule) : ℝ) * g.groupedMass m / G.n g.rule := by
    have key : ∀ e : Σ R, g.graph.Production R, e = ⟨some g.rule, g.groupProduction⟩ →
        g.keepShares m e.1 e.2 = (g.graph.n (some g.rule) : ℝ) * g.groupedMass m / G.n g.rule := by
      rintro _ rfl
      rw [g.keepShares_some hm]
      rfl
    exact key ⟨ι.rule, ι.prod⟩ hι
  have htarget : ∀ c : g.graph.Production ι.target, g.keepShares m ι.target c =
      (g.members.card : ℝ) * m (ht ▸ c).1.1 (ht ▸ c).1.2 / g.groupedMass m := by
    have key : ∀ (t : Option V) (ht' : t = none) (c : g.graph.Production t), g.keepShares m t c =
        (g.members.card : ℝ) * m (ht' ▸ c).1.1 (ht' ▸ c).1.2 / g.groupedMass m := by
      rintro t rfl c
      exact g.keepShares_none hm.1 c
    exact key _ ht
  refine ⟨_, _, rfl, rfl, fun R hx q h hq => ?_, fun hx c => ?_⟩
  · by_cases hR : some R = ι.rule
    · refine (ι.keepShares_baseProduction_of_eq hm₁ (some s) hR hx (g.keptProduction q h) hq).trans
          ?_
      obtain rfl : R = g.rule := Option.some_injective _ (hR.trans hrule)
      rw [g.keepShares_some hm, carriedLaw_kept, hN']
      field_simp
    · have hR' : R ≠ g.rule := fun h' => hR (h' ▸ hrule.symm)
      refine (ι.keepShares_baseProduction_of_ne hm₁ (some s) hR hx (g.keptProduction q h) hq).trans
          ?_
      rw [g.keepShares_some hm, carriedLaw_kept, g.graph_n_some_of_ne hR']
      have hnR : (G.n R : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨q⟩).ne'
      rw [mul_div_cancel_left₀ _ hnR]
  · refine (ι.keepShares_liftedProduction hm₁ (some s) hx c).trans ?_
    rw [hprod, htarget, hnt, hnr, hN]
    field_simp

end Grouping

/-! ### Constraints by a tree automaton -/

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- Every copy has positive evaluation probability when every rule of the constraint's product
skeleton derives within the constraint's kept family. Here the rows `P` are proper, strictly
positive and subcritical. -/
theorem evalProb_pos_of_forall_isMaskProductive {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) {s : V} (hpos : G.IsPositiveLaw P)
    (hall : ∀ y, (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) y)
    (x : Σ _ : V, Q) :
    0 < 𝒜.evalProb P x.1 x.2 :=
  𝒜.evalProb_pos_of_isMaskProductive hP hsub hpos
    ((𝒜.isMaskProductive_productStart_some_iff s).1 (hall (some x)))

/-- **What a constraint offers is safe**: for an admissible grammar priced at a share vector and a
constraint that is not refused, on a constrained grammar at a positive charge, the
keep vector is a share vector and the law vector is the chart's read-off of the conditional rows,
which are proper, strictly positive and subcritical there. -/
theorem shareRules_isSafe {s : V} {γ m : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (hnr : ¬ 𝒜.IsConstrainRefused s)
    {γ' : (𝒜.constrainedGrammar s hnr).ProdFun}
    (hγ' : (𝒜.constrainedGrammar s hnr).IsPositiveCharge γ') :
    (𝒜.shareRules s hnr γ' γ m).IsSafe := by
  refine ⟨?_, ?_⟩
  · rintro k ⟨⟩
    exact 𝒜.isShareVector_keepShares s _ hm.1
  · rintro k ⟨⟩
    obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hadm.productive
      hadm.charge_pos hm
    exact ChargedChartBijection.isShareVector_chartInv hγ'
      (𝒜.isProperLaw_conditionalRows h1 h3 hnr h2)
      (𝒜.isPositiveLaw_conditionalRows h1 h3 hnr h2)
      (𝒜.isSubcriticalLaw_conditionalRows h1 h3 hnr h2)

end TreeAutomaton

end Skeleton

end PricedGrammars
