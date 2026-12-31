/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ChangeRecord
public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.MergeDuplicationInverse
public import PricedGrammars.StructureChange.TwinMergeSplitWitness
import PricedGrammars.Skeleton.SkeletonIsoInverse
import PricedGrammars.StructureChange.ChangeEmphasis
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.KeepLawAgreement
import PricedGrammars.StructureChange.SkeletonIsoPricing

/-!
# Round trips: a union and a selection, a merge and a duplication, at handed-on shares

Two structure changes followed by their inverses return the priced grammar at the shares the
changes hand on.

* **Union, then selection.** The union of grammars `G i` under a fresh start, at its keep vector
  or at its law vector, followed by the selection of one summand (deleting the fresh start and the
  other summands, `ChangeRecord.unionSummand`), which hands on the union's rows at the summand's
  rules: the summand comes back isomorphic to `G i` start to start, with its own shares, and with
  the family charge, the chart, the from-zero solves and the base readout of `G i`.
* **Merge, then duplication.** A bisimulation merge fusing one component, followed by the copy-aware
  duplication of the merged rule that names each occurrence's member, both at the keep vector:
  when the members' rows of the shares agree, the grammar comes back with its shares and its
  pricing. When they disagree they do not: on the twin skeleton the merged rule holds equal shares
  and both copies inherit them.

The twin skeleton guards the agreement hypothesis of `Merge.merge_duplicate_keep_pricing`: when the
members disagree on the shares, the round trip loses them
(`TwinMergeWitness.twin_merge_duplicate_keep_witness`).

## Main results

* `ChangeRecord.unionSummand_pricing_of_rows` — for a naming invariant family under which every
  summand is admissible, and any shares of the union whose rows at the rules of `G i` are `m i`, the
  selection of `G i` has the charge and base readout of `G i` and, at `m i`, its chart and solved
  charges.
* `ChangeRecord.unionSummand_keep_pricing` — the union at KEEP and the selection return `G i`;
  naming invariant family, summands admissible; start shares and mixture weights arbitrary.
* `ChangeRecord.unionSummand_law_pricing` — the same at LAW, for a family satisfying the contract
  and summand shares that are share vectors.
* `Merge.merge_duplicate_keep_pricing` — a bisimulation merge of one component (not the
  start's) keeping every surcharge, then the inverse duplication, both at KEEP, return `G` with
  its surcharges, its shares `m` and its pricing, when the members agree on `m`; naming invariant
  family, `G` admissible, `m` a share vector.
* `TwinMergeWitness.twin_merge_duplicate_keep_witness` — on the twin skeleton at the disagreeing
  shares `TwinMergeWitness.twinShares` (in `TwinMergeSplitWitness`), every bisimulation merge of
  exactly the twins has disagreeing members, keep vector `1` on the merged rule, and the inverse
  duplication hands `1` to every production of every copy.

The isomorphism of a summand with its selection (`ChangeRecord.unionSummandSkeletonIso`) is in
`SkeletonIsoPricing`; the keep vector at an agreeing component
(`Merge.keepShares_apply_of_agreesAt`) is in `ChangeShares`; the reading of a function of
the merged grammar's productions through the inverse duplication
(`Merge.apply_inverseDuplicationIso`) is in `MergeDuplicationInverse`.

## Modeling decisions

* **The selection hands on rows.** The selection is not a change with a share rule of its own; it
  hands on the union's rows at the rules of the summand kept, which is how the returned shares
  are read (`fun R p => k (some ⟨i, R⟩) p`).
* **Isomorphisms with starts.** The return of a skeleton is an isomorphism of skeletons with
  starts (`Skeleton.SkeletonIso`), which also keeps the surcharge field; the grammar
  isomorphisms `ChangeRecord.unionSummandIso` and `Merge.inverseDuplicationIso` carry
  neither start nor surcharge, so the start and surcharge facts are supplied beside them
  (`ChangeRecord.unionSummandSkeletonIso` for the selection; for the merge, the hypothesis `hcost`
  read through `Skeleton.SkeletonIso.ofIso`).
* **Pricing transport.** Charges, solved charges, the chart and the base readout move along the
  isomorphism by `Skeleton.SkeletonIso.familyPricing_transport_shares` and
  `Skeleton.SkeletonIso.familyPricing_transport`, at shares matched through it.
* **The law vector of a union** does not read the start shares; its agreement with the keep vector
  at summand rows is `Skeleton.unionShareRules_keep_eq_law_some`, read at start shares one. The
  mixture weights are arbitrary: the law vector's rows at the summands' rules do not read them
  (`ChangeRecord.unionSummand_law_pricing`).
* **The surcharges across a merge** are a hypothesis (`hcost`): the merge object does not force a
  fused production to carry its members' surcharges.

## Scope

The union round trip is stated at KEEP for naming invariant families and at LAW for families
satisfying the whole contract; summands are asked to be admissible under the family, and at LAW
their shares to be share vectors. The merge round trip needs a bisimulation merge that fuses one
component only, a component other than the start's (the duplication copies a rule other than the
start), surcharges kept across the merge, the members' agreement on the shares, and shares that are
a share vector; only KEEP is treated, not the law vector of the merge or of the duplication. The
witness shows the agreement cannot be dropped, on one concrete skeleton; it says nothing about the
charges (KEEP reads none).

## Tags

witness, union, selection, merge, duplication, round trip, keep vector, law vector, isomorphism
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ChangeRecord

open Skeleton

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)]

/-- **The selection of a summand returns it priced at the union's rows.** For a naming invariant
family under which every summand is admissible, and shares `k` of the union whose rows at the rules
of `G i` are the summand's shares `m i`: the selected summand is isomorphic to `G i` start to start,
and its family charge, its chart and its from-zero solves at the rows of `k`, and its base readout,
are those of `G i` at `m i`. -/
theorem unionSummand_pricing_of_rows [Nonempty ι] (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) ((𝓕.family (V i)).charge (G i)))
    (m : ∀ i, (G i).ProdFun) (k : (unionGraph G s).ProdFun) (i : ι)
    (hk : ∀ (R : V i) (p : (G i).Production R), k (some ⟨i, R⟩) p = m i R p) :
    Nonempty ((unionSummand (unionGraph G s) i).SkeletonIso (G i) (s i) (s i)) ∧
      (∀ (R : V i) (p : (G i).Production R),
        k (some ⟨i, R⟩) p = m i R p ∧
        (𝓕.family (V i)).charge (unionSummand (unionGraph G s) i) R p =
          (𝓕.family (V i)).charge (G i) R p ∧
        (unionSummand (unionGraph G s) i).chart
            ((𝓕.family (V i)).charge (unionSummand (unionGraph G s) i))
            (fun R' p' => k (some ⟨i, R'⟩) p') R p =
          (G i).chart ((𝓕.family (V i)).charge (G i)) (m i) R p) ∧
      (∀ R : V i,
        (unionSummand (unionGraph G s) i).chargedLfp
            ((𝓕.family (V i)).charge (unionSummand (unionGraph G s) i))
            (fun R' p' => k (some ⟨i, R'⟩) p') R =
          (G i).chargedLfp ((𝓕.family (V i)).charge (G i)) (m i) R) ∧
      ((∀ R : V i,
          (PricingReadout.familyReadout (𝓕.family (V i)) (unionSummand (unionGraph G s)
              i)).solvedCharge
              R =
            (PricingReadout.familyReadout (𝓕.family (V i)) (G i)).solvedCharge R) ∧
        ∀ (R : V i) (p : (G i).Production R),
          PricingReadout.familyBaseRows (𝓕.family (V i)) (unionSummand (unionGraph G s) i) R p =
            PricingReadout.familyBaseRows (𝓕.family (V i)) (G i) R p) := by
  set e := unionSummandSkeletonIso G s i
  obtain ⟨hch, hsw, hchart⟩ := SkeletonIso.familyPricing_transport_shares (G i) _ (s i) (s i) e
    𝓕 h𝓕 (hadm i) (m := m i) (m' := fun R' p' => k (some ⟨i, R'⟩) p') hk
  obtain ⟨-, -, -, hbase⟩ := SkeletonIso.familyPricing_transport (G i) _ (s i) (s i) e 𝓕 h𝓕
    (hadm i)
  exact ⟨⟨SkeletonIso.ofIso (unionSummandIso G s i) rfl fun _ _ => rfl⟩,
    fun R p => ⟨hk R p, hch R p, hchart R p⟩, hsw, hbase⟩

/-- **A union and a selection at KEEP return the summand.** A union at its keep vector (start shares
`m₀` and mixture weights `ν` arbitrary), followed by the selection of the summand `G i`, which hands
on the union's rows at the rules of `G i`: the selection is isomorphic to `G i` start to start, the
keep vector holds `m i` at those rows, the family charge and the base readout are those of `G i`,
and the chart and the from-zero solves at the rows handed on are those of `G i` at `m i`, for a
naming invariant family under which every summand is admissible. -/
theorem unionSummand_keep_pricing [Nonempty ι] (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) ((𝓕.family (V i)).charge (G i)))
    (m : ∀ i, (G i).ProdFun) (m₀ ν : ι → ℝ) (i : ι) :
    ∃ k : (unionGraph G s).ProdFun,
      handOn (unionShareRules G s ((𝓕.family _).charge (unionGraph G s))
          (fun j => (𝓕.family (V j)).charge (G j)) m m₀ ν) .keep = some k ∧
      Nonempty ((unionSummand (unionGraph G s) i).SkeletonIso (G i) (s i) (s i)) ∧
      (∀ (R : V i) (p : (G i).Production R),
        k (some ⟨i, R⟩) p = m i R p ∧
        (𝓕.family (V i)).charge (unionSummand (unionGraph G s) i) R p =
          (𝓕.family (V i)).charge (G i) R p ∧
        (unionSummand (unionGraph G s) i).chart
            ((𝓕.family (V i)).charge (unionSummand (unionGraph G s) i))
            (fun R' p' => k (some ⟨i, R'⟩) p') R p =
          (G i).chart ((𝓕.family (V i)).charge (G i)) (m i) R p) ∧
      (∀ R : V i,
        (unionSummand (unionGraph G s) i).chargedLfp
            ((𝓕.family (V i)).charge (unionSummand (unionGraph G s) i))
            (fun R' p' => k (some ⟨i, R'⟩) p') R =
          (G i).chargedLfp ((𝓕.family (V i)).charge (G i)) (m i) R) ∧
      ((∀ R : V i,
          (PricingReadout.familyReadout (𝓕.family (V i)) (unionSummand (unionGraph G s)
              i)).solvedCharge
              R =
            (PricingReadout.familyReadout (𝓕.family (V i)) (G i)).solvedCharge R) ∧
        ∀ (R : V i) (p : (G i).Production R),
          PricingReadout.familyBaseRows (𝓕.family (V i)) (unionSummand (unionGraph G s) i) R p =
            PricingReadout.familyBaseRows (𝓕.family (V i)) (G i) R p) :=
  ⟨unionProdFun G s m m₀, rfl,
    unionSummand_pricing_of_rows G s 𝓕 h𝓕 hadm m _ i fun R p => unionProdFun_some G s m m₀ i R p⟩

/-- **A union and a selection at LAW return the summand.** For a family satisfying the contract,
summands admissible under it and their shares `m i` share vectors: the union's law vector exists and
holds `m i` at the rows of `G i` (whatever the start shares `m₀` and the mixture weights `ν`), and
the selection of `G i`, handed the law vector's rows there, is isomorphic to `G i` start to start
with the family charge and the base readout of `G i` and, at those rows, the chart and the from-zero
solves of `G i` at `m i`. -/
theorem unionSummand_law_pricing [Nonempty ι] (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)
    (𝓕 : UniformCostFamily.{0}) (hc : 𝓕.SatisfiesContract)
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) ((𝓕.family (V i)).charge (G i)))
    (m : ∀ i, (G i).ProdFun) (hm : ∀ i, (G i).IsShareVector (m i)) (m₀ ν : ι → ℝ)
    (i : ι) :
    ∃ l : (unionGraph G s).ProdFun,
      (unionShareRules G s ((𝓕.family _).charge (unionGraph G s))
          (fun j => (𝓕.family (V j)).charge (G j)) m m₀ ν).law = some l ∧
      Nonempty ((unionSummand (unionGraph G s) i).SkeletonIso (G i) (s i) (s i)) ∧
      (∀ (R : V i) (p : (G i).Production R),
        l (some ⟨i, R⟩) p = m i R p ∧
        (𝓕.family (V i)).charge (unionSummand (unionGraph G s) i) R p =
          (𝓕.family (V i)).charge (G i) R p ∧
        (unionSummand (unionGraph G s) i).chart
            ((𝓕.family (V i)).charge (unionSummand (unionGraph G s) i))
            (fun R' p' => l (some ⟨i, R'⟩) p') R p =
          (G i).chart ((𝓕.family (V i)).charge (G i)) (m i) R p) ∧
      (∀ R : V i,
        (unionSummand (unionGraph G s) i).chargedLfp
            ((𝓕.family (V i)).charge (unionSummand (unionGraph G s) i))
            (fun R' p' => l (some ⟨i, R'⟩) p') R =
          (G i).chargedLfp ((𝓕.family (V i)).charge (G i)) (m i) R) ∧
      ((∀ R : V i,
          (PricingReadout.familyReadout (𝓕.family (V i)) (unionSummand (unionGraph G s)
              i)).solvedCharge
              R =
            (PricingReadout.familyReadout (𝓕.family (V i)) (G i)).solvedCharge R) ∧
        ∀ (R : V i) (p : (G i).Production R),
          PricingReadout.familyBaseRows (𝓕.family (V i)) (unionSummand (unionGraph G s) i) R p =
            PricingReadout.familyBaseRows (𝓕.family (V i)) (G i) R p) := by
  obtain ⟨k, l, hk, hl, hkl⟩ := unionShareRules_keep_eq_law_some G s 𝓕 hc hadm m hm
    (fun _ => 1) ν (fun _ => one_pos) (by simp)
  obtain rfl : unionProdFun G s m (fun _ => 1) = k := Option.some_inj.1 hk
  have hrow : ∀ (R : V i) (p : (G i).Production R), l (some ⟨i, R⟩) p = m i R p := fun R p =>
    (hkl i R p).symm.trans (unionProdFun_some G s m _ i R p)
  exact ⟨l, hl, unionSummand_pricing_of_rows G s 𝓕 hc.isNamingInvariant hadm m l i hrow⟩

end ChangeRecord

namespace Merge

open Skeleton GrammarCoarsening SplitGrammar

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : Skeleton V} {s : V} {H : Skeleton U}

/-- **A merge and the inverse duplication at KEEP return the grammar, when the members agree.** A
bisimulation merge `μ` fusing only the component over `A'` (not the start's component) and keeping
every production's surcharge, followed by the copy-aware duplication of `A'` that names each
occurrence's member, both at KEEP: for shares `m` a share vector whose members agree at `A'`, the
duplicated skeleton is isomorphic to `G` start to start, and through `inverseDuplicationIso` the
surcharges, the handed-on shares (equal to `m`), the family charge, the chart, the from-zero solves
and the base readout are those of `G`, for a naming invariant family under which `G` is admissible.
-/
theorem merge_duplicate_keep_pricing (G : Skeleton V) (s : V) (H : Skeleton U)
    (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p) (A' : U)
    (hclass : ∀ R S : V, μ.vmap R = μ.vmap S → μ.vmap R ≠ A' → R = S) (hs' : μ.vmap s ≠ A')
    (m : G.ProdFun) (hm : G.IsShareVector m) (hagree : μ.AgreesAt m A')
    (𝓕 : UniformCostFamily.{0}) (h𝓕 : 𝓕.IsNamingInvariant)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) :
    ∃ (m₁ : H.ProdFun) (m₂ : (H.duplicate A' (ClassMembers μ A')
        (μ.inverseFeatOut A' hbis) (μ.inverseFeatSelf A' hbis)).ProdFun),
      handOn (μ.shareRules ((𝓕.family U).charge H) ((𝓕.family V).charge G) m) .keep = some m₁ ∧
      handOn ((H.duplicationCoarsening A' (ClassMembers μ A')
          (μ.inverseFeatOut A' hbis) (μ.inverseFeatSelf A' hbis)).shareRules
          ((𝓕.family _).charge (H.duplicate A' (ClassMembers μ A')
            (μ.inverseFeatOut A' hbis) (μ.inverseFeatSelf A' hbis)))
          ((𝓕.family U).charge H) m₁) .keep = some m₂ ∧
      Nonempty ((H.duplicate A' (ClassMembers μ A') (μ.inverseFeatOut A' hbis)
        (μ.inverseFeatSelf A' hbis)).SkeletonIso G
          (dupStart A' (ClassMembers μ A') hs') s) ∧
      (∀ (R : V) (p : G.Production R),
        (H.duplicate A' (ClassMembers μ A') (μ.inverseFeatOut A' hbis)
            (μ.inverseFeatSelf A' hbis)).cost ((μ.inverseDuplicationIso A' hbis hclass).vmap R)
            ((μ.inverseDuplicationIso A' hbis hclass).emap R p) = G.cost R p) ∧
      (∀ (R : V) (p : G.Production R),
        m₂ ((μ.inverseDuplicationIso A' hbis hclass).vmap R)
            ((μ.inverseDuplicationIso A' hbis hclass).emap R p) = m R p ∧
        (𝓕.family _).charge (H.duplicate A' (ClassMembers μ A')
            (μ.inverseFeatOut A' hbis) (μ.inverseFeatSelf A' hbis))
            ((μ.inverseDuplicationIso A' hbis hclass).vmap R)
            ((μ.inverseDuplicationIso A' hbis hclass).emap R p) =
          (𝓕.family V).charge G R p ∧
        (H.duplicate A' (ClassMembers μ A') (μ.inverseFeatOut A' hbis)
            (μ.inverseFeatSelf A' hbis)).chart
            ((𝓕.family _).charge (H.duplicate A' (ClassMembers μ A')
              (μ.inverseFeatOut A' hbis) (μ.inverseFeatSelf A' hbis))) m₂
            ((μ.inverseDuplicationIso A' hbis hclass).vmap R)
            ((μ.inverseDuplicationIso A' hbis hclass).emap R p) =
          G.chart ((𝓕.family V).charge G) m R p) ∧
      (∀ R : V,
        (H.duplicate A' (ClassMembers μ A') (μ.inverseFeatOut A' hbis)
            (μ.inverseFeatSelf A' hbis)).chargedLfp
            ((𝓕.family _).charge (H.duplicate A' (ClassMembers μ A')
              (μ.inverseFeatOut A' hbis) (μ.inverseFeatSelf A' hbis))) m₂
            ((μ.inverseDuplicationIso A' hbis hclass).vmap R) =
          G.chargedLfp ((𝓕.family V).charge G) m R) ∧
      ((∀ R : V,
          (PricingReadout.familyReadout (𝓕.family _) (H.duplicate A'
              (ClassMembers μ A') (μ.inverseFeatOut A' hbis)
              (μ.inverseFeatSelf A' hbis))).solvedCharge
              ((μ.inverseDuplicationIso A' hbis hclass).vmap R) =
            (PricingReadout.familyReadout (𝓕.family V) G).solvedCharge R) ∧
        ∀ (R : V) (p : G.Production R),
          PricingReadout.familyBaseRows (𝓕.family _) (H.duplicate A'
              (ClassMembers μ A') (μ.inverseFeatOut A' hbis)
              (μ.inverseFeatSelf A' hbis))
              ((μ.inverseDuplicationIso A' hbis hclass).vmap R)
              ((μ.inverseDuplicationIso A' hbis hclass).emap R p) =
            PricingReadout.familyBaseRows (𝓕.family V) G R p) := by
  set ψ := μ.inverseDuplicationIso A' hbis hclass
  set c := H.duplicationCoarsening A' (ClassMembers μ A') (μ.inverseFeatOut A' hbis)
    (μ.inverseFeatSelf A' hbis)
  have hcost' : ∀ (R : V) (p : G.Production R),
      (H.duplicate A' (ClassMembers μ A') (μ.inverseFeatOut A' hbis)
        (μ.inverseFeatSelf A' hbis)).cost (ψ.vmap R) (ψ.emap R p) = G.cost R p := fun R p =>
    (μ.apply_inverseDuplicationIso A' hbis hclass H.cost R p).trans (hcost R p)
  have hstart : ψ.vmap s = dupStart A' (ClassMembers μ A') hs' := μ.toDupRule_of_ne A' hs'
  let e := SkeletonIso.ofIso ψ hstart hcost'
  have hlift : c.tiedShareLift (μ.keepShares m) = c.pullProdFun (μ.keepShares m) :=
    c.tiedShareLift_eq_pullProdFun (fun _ => Function.bijective_id) _
  have hm₂ : ∀ (R : V) (p : G.Production R),
      c.tiedShareLift (μ.keepShares m) (e.ruleEquiv R) (e.productionEquiv R p) = m R p := by
    intro R p
    rw [hlift, Coarsening.pullProdFun_apply]
    refine (μ.apply_inverseDuplicationIso A' hbis hclass (μ.keepShares m) R p).trans ?_
    by_cases h : μ.vmap R = A'
    · exact μ.keepShares_apply_of_agreesAt hbis hm (by rw [h]; exact hagree) p
    · exact μ.keepShares_apply_of_singleton hbis hm (fun R' h' => hclass R' R h' (h' ▸ h)) p
  obtain ⟨hch, hsw, hchart⟩ := SkeletonIso.familyPricing_transport_shares G _ s _ e 𝓕 h𝓕 hadm
    (m := m) (m' := c.tiedShareLift (μ.keepShares m)) hm₂
  obtain ⟨-, -, -, hbase⟩ := SkeletonIso.familyPricing_transport G _ s _ e 𝓕 h𝓕 hadm
  exact ⟨μ.keepShares m, c.tiedShareLift (μ.keepShares m), rfl, rfl, ⟨e.symm⟩, hcost',
    fun R p => ⟨hm₂ R p, hch R p, hchart R p⟩, hsw, hbase⟩

end Merge

namespace TwinMergeWitness

open Skeleton GrammarCoarsening SplitGrammar

/-- **The twins' members disagree, and the round trip loses their shares.** At the disagreeing
shares `twinShares`, along every bisimulation merge of the twin skeleton that identifies exactly
`A` and `B`, the members' rows disagree at the fused rule, the merge's keep vector is `1` at every
production of the fused rule, and the keep vector of the inverse duplication of the fused rule is
`1` at every production of every copy, at any charges. -/
theorem twin_merge_duplicate_keep_witness :
    twinGraph.IsShareVector twinShares ∧
    (∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : Skeleton U)
      (μ : Merge twinGraph 0 H),
      (∀ R S : Fin 3, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2))) ∧
      μ.IsBisimulation) ∧
    ∀ {U : Type} [Fintype U] [DecidableEq U] (H : Skeleton U)
      (μ : Merge twinGraph 0 H) (hbis : μ.IsBisimulation),
      (∀ R S : Fin 3, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2))) →
      ¬ μ.AgreesAt twinShares (μ.vmap 1) ∧
      ∀ (γ : twinGraph.ProdFun) (γ' : H.ProdFun)
        (γ'' : (H.duplicate (μ.vmap 1) (Merge.ClassMembers μ (μ.vmap 1))
          (μ.inverseFeatOut (μ.vmap 1) hbis) (μ.inverseFeatSelf (μ.vmap 1) hbis)).ProdFun),
        ∃ (m₁ : H.ProdFun) (m₂ : (H.duplicate (μ.vmap 1) (Merge.ClassMembers μ (μ.vmap 1))
            (μ.inverseFeatOut (μ.vmap 1) hbis) (μ.inverseFeatSelf (μ.vmap 1) hbis)).ProdFun),
          handOn (μ.shareRules γ' γ twinShares) .keep = some m₁ ∧
          (∀ q : H.Production (μ.vmap 1), m₁ (μ.vmap 1) q = 1) ∧
          handOn ((H.duplicationCoarsening (μ.vmap 1) (Merge.ClassMembers μ (μ.vmap 1))
              (μ.inverseFeatOut (μ.vmap 1) hbis) (μ.inverseFeatSelf (μ.vmap 1) hbis)).shareRules
              γ'' γ' m₁) .keep = some m₂ ∧
          ∀ (j : Merge.ClassMembers μ (μ.vmap 1))
            (q : (H.duplicate (μ.vmap 1) (Merge.ClassMembers μ (μ.vmap 1))
              (μ.inverseFeatOut (μ.vmap 1) hbis) (μ.inverseFeatSelf (μ.vmap 1) hbis)).Production
                (Sum.inr j)),
            m₂ (Sum.inr j) q = 1 := by
  refine ⟨twinShares_isShareVector, twin_split_witness.1, ?_⟩
  intro U _ _ H μ hbis hvmap
  have hdis : ¬ μ.AgreesAt twinShares (μ.vmap 1) := by
    intro hagree
    have h21 : μ.vmap 2 = μ.vmap 1 := (hvmap 2 1).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
    have key : ∀ (T : U) (_ : μ.vmap 2 = T) (y : H.Production T),
        ∃ q : twinGraph.Production 2, (⟨μ.vmap 2, μ.emap 2 q⟩ : Σ X, H.Production X) = ⟨T, y⟩ := by
      rintro T rfl y
      obtain ⟨q, hq⟩ := (hbis 2).2 y
      exact ⟨q, by rw [hq]⟩
    let p₀ : twinGraph.Production 1 := (⟨0, by decide⟩ : Fin 2)
    obtain ⟨q, hq⟩ := key _ h21 (μ.emap 1 p₀)
    have hval : twinShares 1 p₀ = twinShares 2 q := hagree 1 2 p₀ q rfl hq.symm
    have htot := congrArg (fun x : Σ X, H.Production X => ∑ S, H.mult x.1 x.2 S) hq
    simp only at htot
    rw [ProdCorrespondence.sum_mult_emap μ.toCoarsening 2 q,
      ProdCorrespondence.sum_mult_emap μ.toCoarsening 1 p₀] at htot
    by_cases hq0 : q.val = 0
    · simp [twinShares, hq0] at hval
      norm_num at hval
    · simp [twinGraph, hq0, p₀] at htot
  classical
  have hHn : H.n (μ.vmap 1) = 2 := (Fintype.card_of_bijective (hbis 1)).symm
  have hsum : ∑ q : H.Production (μ.vmap 1), (fun A q => if μ.AgreesAt twinShares A then
      μ.descendCharge twinShares A q else 1) (μ.vmap 1) q = H.n (μ.vmap 1) := by
    simp only [hdis, if_false]
    simp [Skeleton.n]
  have hm₁ : ∀ q : H.Production (μ.vmap 1), μ.keepShares twinShares (μ.vmap 1) q = 1 := fun q => by
    rw [Merge.keepShares, rescaleRows_of_sum_eq hsum]
    simp only [hdis, if_false]
  refine ⟨hdis, fun γ γ' γ'' => ?_⟩
  set c := H.duplicationCoarsening (μ.vmap 1) (Merge.ClassMembers μ (μ.vmap 1))
    (μ.inverseFeatOut (μ.vmap 1) hbis) (μ.inverseFeatSelf (μ.vmap 1) hbis)
  refine ⟨μ.keepShares twinShares, c.tiedShareLift (μ.keepShares twinShares), rfl, hm₁, rfl,
    fun j q => ?_⟩
  rw [c.tiedShareLift_eq_pullProdFun (fun _ => Function.bijective_id),
    Coarsening.pullProdFun_apply]
  exact hm₁ q

end TwinMergeWitness

end PricedGrammars
