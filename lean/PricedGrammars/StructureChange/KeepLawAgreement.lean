/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.PreconditionAdmissible
public import PricedGrammars.StructureChange.ChangeShares
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.Diversity.DiversityBaseInvariance
import PricedGrammars.Diversity.DiversityUnitReading
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.BisimulationMergeTransport
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.FactoringDerivations
import PricedGrammars.StructureChange.GroupingDiversityBase
import PricedGrammars.StructureChange.HandOnSafety
import PricedGrammars.StructureChange.ReferenceInliningDiversity
import PricedGrammars.StructureChange.ReplicatingPricing
import PricedGrammars.StructureChange.StructureChangeAdmissibility

/-!
# Where the keep vector and the law vector of a structure change agree

A structure change offers two share vectors on the new skeleton: the keep vector (the old shares,
rescaled where a row changed) and the law vector (the share vector whose pricing is the carried
law). This file shows where the two agree: everywhere under a data charge (a duplication, an
annotation, a merge whose members agree), and, under a cost family satisfying the contract, at every
rule from which no altered rule is reachable (a duplication, factoring, grouping, inlining, a mask,
a union). They differ in general: a grouping on a witness grammar where they do is proved in another
module (`GroupingTripleWitness.shareRules_keep_law_groupProduction`).

## Main results

* `Skeleton.ReachAgreement.lawShares_eq_of_agree` — across an agreement of the old skeleton below a
  rule with the new skeleton below its image, on a productive new skeleton, at a positive new charge
  equal to the old one there, a new share vector equal to the old shares there and carried rows
  equal to the old pricing there, the chart's read-off of the carried rows is that share vector at
  every rule the image reaches.
* `GrammarCoarsening.Coarsening.shareRules_keep_eq_law`,
  `Skeleton.duplication_shareRules_keep_eq_law`, `Skeleton.annotation_shareRules_keep_eq_law`,
  `Merge.shareRules_keep_eq_law` — under a data charge (the pullback of the old charge along the
  change's forgetting arrow; for a merge, the old charge is the pullback of the new one), at old
  shares a share vector, the two offered vectors are equal: for a coarsening, when its production
  maps are onto, the old skeleton is productive and the old charge is positive; for the other three,
  when the old grammar is admissible at the old charge; for a merge, also when it is a bisimulation
  and the shares agree on every fused component.
* `Skeleton.duplication_shareRules_keep_eq_law_of_not_reach`,
  `Skeleton.Factoring.shareRules_keep_eq_law_of_not_reach`,
  `Skeleton.Grouping.shareRules_keep_eq_law_of_not_reach`,
  `Skeleton.InlineSite.shareRules_keep_eq_law_of_not_reach`,
  `Skeleton.maskShareRulesAt_keep_eq_law_of_univ`, `Skeleton.unionShareRules_keep_eq_law_some` —
  charged by a family satisfying the contract on both skeletons, at old shares a share vector and on
  an old grammar admissible at its start (for a mask not refused at the start, only productive; for
  a duplication, the duplicated skeleton is productive too; for a union, every summand, with
  positive start shares whose total is the number of summands), the two vectors agree at every
  production of every rule from which no altered rule is reachable (for the union: every summand
  rule; for a duplication: every rule whose image does not reach the duplicated rule once its copies
  are forgotten).
* `Skeleton.duplicateAgreementOfNotReach` — a rule of `G` from which the duplicated rule is
  not reachable agrees, below it, with its uncopied image in the duplicated grammar; built from
  `Skeleton.duplicateLeftEmbed` (the rules it reaches, embedded as uncopied rules),
  `duplicateLeftEmbed_injective` and `exists_duplicateLeftEmbed_of_mult_ne_zero` (below such a
  rule a production of the duplicated grammar references only uncopied images).
* `Skeleton.maskStepAgreement` — for a family not refused at the start, a rule of the mask's
  output every rule of whose reach keeps all its productions agrees, below it, with itself in the
  mask's output (the family may empty rules elsewhere; no masked grammar is formed).
* `Merge.reflTransGen_refs_vmap_of_reach` — along a merge, a rule reachable from `R` has
  its image reachable from the image of `R`.

## Modeling decisions

* **The law vector is the chart's read-off of the carried rows.** The chart's read-off at a rule
  reads the rows only on the rules that rule reaches, so it is enough to see that the carried rows
  are a pricing there; the pricing of the new skeleton at the keep vector is transported from the
  old pricing along the agreement, the family's locality giving the charges.
* **Reachability is reflexive.** "No altered rule reachable from `R`" counts `R` itself, so the
  altered rule is excluded; for a mask it reads "every rule reached from `R` keeps all its
  productions".
* **The duplication's agreement is assembled.** The agreement of `G` with its preconditioning at
  the rule, followed by the embedding of the rules it reaches into the duplicated alphabet as
  uncopied rules (`ReachAgreement.ofEmbedding`).
* **Pricing coordinates.** No probability row is edited: both vectors are share vectors, and the
  carried rows only name the law.

## Scope

Agreement is shown where the skeleton below a rule is unchanged, for families satisfying the
contract, and everywhere under a data charge. Where an altered rule is reachable nothing is
claimed here.

## Tags

structure change, keep vector, law vector, chart, read-off, reach agreement, locality, data charge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace ReachAgreement

variable {V : Type*} [Fintype V] {V' : Type*} [Fintype V'] [DecidableEq V']
  {G : Skeleton V} {G' : Skeleton V'} {R₀ : V} {R₀' : V'}

/-- **The chart's read-off of carried rows that agree with a pricing below a rule.** Across an
agreement of `G` below `R₀` with `G'` below `R₀'`, on a productive `G'` at a positive
charge `γ'`, for a share vector `k` of `G'`: when `γ'` and `k` read `γ` and `m` along the
agreement, and the rows `Q'` read the pricing `G.chart γ m` along it, the chart's read-off of `Q'`
is `k` at every rule `R₀'` reaches. -/
theorem lawShares_eq_of_agree (a : G.ReachAgreement G' R₀ R₀')
    (hp' : G'.Productive) {γ' k Q' : G'.ProdFun} (hγ' : G'.IsPositiveCharge γ')
    (hk : G'.IsShareVector k) {γ m : G.ProdFun}
    (hγ : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      γ' (a.ruleEquiv ⟨S, hS⟩) (a.productionEquiv ⟨S, hS⟩ p) = γ S p)
    (hkm : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      k (a.ruleEquiv ⟨S, hS⟩) (a.productionEquiv ⟨S, hS⟩ p) = m S p)
    (hQ : ∀ (S : V) (hS : G.Reach R₀ S) (p : G.Production S),
      Q' (a.ruleEquiv ⟨S, hS⟩) (a.productionEquiv ⟨S, hS⟩ p) = G.chart γ m S p) :
    ∀ T : V', G'.Reach R₀' T → ∀ e : G'.Production T, G'.lawShares γ' Q' T e = k T e := by
  have hreach : ∀ Y : {X : V' // G'.Reach R₀' X}, ∀ q : G'.Production Y.1,
      Q' Y.1 q = G'.chart γ' k Y.1 q := by
    intro Y
    obtain ⟨⟨S, hS⟩, rfl⟩ := a.ruleEquiv.surjective Y
    intro q
    obtain ⟨p, rfl⟩ := (a.productionEquiv ⟨S, hS⟩).surjective q
    rw [hQ S hS p, a.chart_eq hγ hkm S hS p]
  have hdc : ∀ X ∈ Condensation.downClosure G' R₀', ∀ q : G'.Production X,
      Q' X q = G'.chart γ' k X q := fun X hX q =>
    hreach ⟨X, (G'.reach_iff_eq_or_reach).2 ((Condensation.mem_downClosure G' R₀' X).1 hX)⟩ q
  intro T hT e
  have hTd : T ∈ Condensation.downClosure G' R₀' :=
    (Condensation.mem_downClosure G' R₀' T).2 ((G'.reach_iff_eq_or_reach).1 hT)
  rw [lawShares_eq_chartInv, G'.chartInv_congr_of_eqOn_downClosure hdc T hTd e,
    ← lawShares_eq_chartInv, lawShares_chart hp' hγ' hk]

end ReachAgreement

end Skeleton

namespace GrammarCoarsening.Coarsening

open Skeleton

variable {V : Type*} {V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V}
  {G' : Skeleton V'}

/-- **Under a data charge, KEEP and LAW of a change along a coarsening agree.** Along a coarsening
with onto production maps onto a productive `G`, at a positive old charge `γ` and old
shares a share vector, when the fine skeleton is charged the pullback of `γ`, the keep vector (the
tied share lift: every fine production takes its image's share, spread evenly over the fibre and
rescaled to the fine production count) and the law vector (the chart's read-off of the spread rows)
are equal. -/
theorem shareRules_keep_eq_law [DecidableEq V'] (c : Coarsening G' G)
    (hsurj : ∀ R' : V', Function.Surjective (c.emap R')) (hp : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    (c.shareRules (c.pullProdFun γ) γ m).keep = (c.shareRules (c.pullProdFun γ) γ m).law := by
  have hp' : G'.Productive := fun R' => (c.isProductive_iff_isProductive_vmap hsurj R').2 (hp _)
  rw [shareRules_keep, shareRules_law, c.spreadRows_chart hsurj,
    lawShares_chart hp' (c.isPositiveCharge_pullProdFun hγ)
      (c.isShareVector_tiedShareLift hsurj hm)]

end GrammarCoarsening.Coarsening

namespace Skeleton

/-- **Under a data charge, KEEP and LAW of a duplication agree.** At an admissible charge `γ`
and old shares a share vector, when the duplicated skeleton is charged the pullback of `γ` along
the forgetting arrow, the keep vector and the law vector of the duplication are equal. -/
theorem duplication_shareRules_keep_eq_law {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) {s : V} (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (A : V) (F : Type*) [Fintype F] [DecidableEq F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) :
    ((G.duplicationCoarsening A F featOut featSelf).shareRules
        ((G.duplicationCoarsening A F featOut featSelf).pullProdFun γ) γ m).keep =
      ((G.duplicationCoarsening A F featOut featSelf).shareRules
        ((G.duplicationCoarsening A F featOut featSelf).pullProdFun γ) γ m).law :=
  (G.duplicationCoarsening A F featOut featSelf).shareRules_keep_eq_law
    (fun R' p => ⟨p, G.duplicationCoarsening_emap A featOut featSelf R' p⟩)
    hadm.productive hadm.charge_pos hm

/-- **Under a data charge, KEEP and LAW of an annotation agree.** At an admissible charge `γ`
and old shares a share vector, when the annotated skeleton is charged the pullback of `γ` along
forgetting the values, the keep vector and the law vector of the annotation are equal. -/
theorem annotation_shareRules_keep_eq_law {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) {s : V} (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)]
    [∀ R, Nonempty (Φ R)] :
    ((ReplicatingAnnotation.eraseCoarsening G Φ).shareRules
        ((ReplicatingAnnotation.eraseCoarsening G Φ).pullProdFun γ) γ m).keep =
      ((ReplicatingAnnotation.eraseCoarsening G Φ).shareRules
        ((ReplicatingAnnotation.eraseCoarsening G Φ).pullProdFun γ) γ m).law :=
  (ReplicatingAnnotation.eraseCoarsening G Φ).shareRules_keep_eq_law
    (ReplicatingPricing.eraseCoarsening_emap_surjective G Φ) hadm.productive
    hadm.charge_pos hm

end Skeleton

namespace Merge

open Skeleton GrammarCoarsening

variable {V W : Type*} [Fintype V] [Fintype W] {G : Skeleton V} {s : V}
  {H : Skeleton W}

/-- **Under a data charge, KEEP and LAW of a merge whose members agree coincide.** Along a
bisimulation merge, when the fine grammar is charged the pullback of a charge `γ'` of the merged
grammar and is admissible there, for fine shares a share vector on which every fused component
agrees, the keep vector and the law vector of the merge are equal. -/
theorem shareRules_keep_eq_law [DecidableEq W] (μ : Merge G s H)
    (hbis : μ.IsBisimulation) {m : G.ProdFun} (hm : G.IsShareVector m) {γ' : H.ProdFun}
    (hadm : G.IsAdmissibleGrammar s (μ.pullProdFun γ')) (hagree : μ.ChargeConsistent m) :
    (μ.shareRules γ' (μ.pullProdFun γ') m).keep = (μ.shareRules γ' (μ.pullProdFun γ') m).law := by
  classical
  set mH := μ.descendCharge m with hmH
  have hpull : μ.pullProdFun mH = m :=
    funext fun R => funext fun p => μ.descendCharge_apply hagree R p
  have hcard : ∀ R : V, H.n (μ.vmap R) = G.n R := fun R =>
    (Fintype.card_of_bijective (hbis R)).symm
  have hp : H.Productive := by
    intro A
    obtain ⟨R, rfl⟩ := μ.vmap_surjective A
    exact (μ.isProductive_iff_isProductive_vmap (fun R => (hbis R).2) R).1 (hadm.productive R)
  have hγ' : H.IsPositiveCharge γ' := by
    intro A q
    obtain ⟨R, p, h⟩ := μ.emap_onto A q
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h'
    exact hadm.charge_pos R p
  have hmH : H.IsShareVector mH := by
    refine ⟨fun A q => μ.descendCharge_pos hm.1 A q, fun A => ?_⟩
    obtain ⟨R, rfl⟩ := μ.vmap_surjective A
    rw [← (hbis R).sum_comp (mH (μ.vmap R)), hcard R]
    have h := hm.2 R
    rw [← h]
    exact Finset.sum_congr rfl fun p _ => μ.descendCharge_apply hagree R p
  have hchart : G.chart (μ.pullProdFun γ') m = μ.pullProdFun (H.chart γ' mH) := by
    have h := μ.spreadRows_chart (fun R => (hbis R).2) γ' mH
    rw [μ.spreadRows_eq_pullProdFun (fun R => (hbis R).1), μ.tiedShareLift_eq_pullProdFun hbis,
      hpull] at h
    exact h.symm
  have hcons : μ.ChargeConsistent (μ.pullProdFun (H.chart γ' mH)) :=
    μ.chargeConsistent_pullback _
  rw [shareRules_keep, shareRules_law, hchart, if_pos hcons,
    μ.descendCharge_pullProdFun, lawShares_chart hp hγ' hmH]
  congr 1
  calc μ.keepShares m = μ.keepShares (μ.pullProdFun mH) := by rw [hpull]
    _ = mH := μ.keepShares_pullProdFun hmH

end Merge

namespace Skeleton

section Union

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : ι → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)]

/-- **KEEP and LAW of a union agree on every summand rule.** Charged by a family satisfying the
contract on every summand and on the union, for summand shares that are share vectors and start
shares positive with total the number of summands, the keep vector and the law vector of the union
agree at every production of every summand rule, whatever the mixture weights. Here every summand is
admissible from its start at the family's charge. -/
theorem unionShareRules_keep_eq_law_some (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)
    (𝓕 : UniformCostFamily.{0}) (hc : 𝓕.SatisfiesContract)
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) ((𝓕.family (V i)).charge (G i)))
    (m : ∀ i, (G i).ProdFun) (hm : ∀ i, (G i).IsShareVector (m i)) (m₀ ν : ι → ℝ)
    (hm₀ : ∀ i, 0 < m₀ i) (hm₀s : ∑ i, m₀ i = Fintype.card ι) :
    ∃ k l : (unionGraph G s).ProdFun,
      (unionShareRules G s ((𝓕.family _).charge (unionGraph G s))
          (fun i => (𝓕.family (V i)).charge (G i)) m m₀ ν).keep = some k ∧
      (unionShareRules G s ((𝓕.family _).charge (unionGraph G s))
          (fun i => (𝓕.family (V i)).charge (G i)) m m₀ ν).law = some l ∧
      ∀ (i : ι) (R : V i) (e : (unionGraph G s).Production (some ⟨i, R⟩)),
        k (some ⟨i, R⟩) e = l (some ⟨i, R⟩) e := by
  have hprod : ∀ i, (G i).Productive := fun i => (hadm i).productive
  have hUprod := unionGraph_productive G s hprod
  have hUacc : (unionGraph G s).IsAdmissibleGrammar none
      ((𝓕.family _).charge (unionGraph G s)) :=
    (hc.ticket _).isAdmissibleGrammar
      (unionGraph_isPreconditioned G s fun i => (hadm i).preconditioned) hUprod
  refine ⟨unionProdFun G s m m₀, _, rfl, rfl, fun i R e => ?_⟩
  refine ((unionAgreement G s i R).lawShares_eq_of_agree hUprod hUacc.charge_pos
    (isShareVector_unionProdFun G s hm hm₀ hm₀s) (γ := (𝓕.family (V i)).charge (G i))
    (m := m i) (fun S hS p => ?_) (fun S hS p => ?_) (fun S hS p => ?_) (some ⟨i, R⟩)
    CountFlow.UsedReaches.refl e).symm
  · exact hc.isLocal.charge_eq_of_reach (hprod i) hUprod (unionAgreement G s i R)
      hS p
  · exact unionProdFun_some G s m m₀ i S p
  · exact unionProdFun_some G s _ ν i S p

end Union

end Skeleton

namespace Skeleton

namespace Factoring

/-- **KEEP and LAW of a factoring agree away from the factored rule.** Charged by a family
satisfying the contract on both skeletons, at old shares a share vector, the keep vector and the law
vector of a factoring agree at every production of every rule from which the factored rule is not
reachable. Here the grammar `G` is admissible from the start `s` at the family's charge. -/
theorem shareRules_keep_eq_law_of_not_reach {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (𝓕 : UniformCostFamily.{0}) (hc : 𝓕.SatisfiesContract)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) (m : G.ProdFun)
    (hm : G.IsShareVector m) (f : G.Factoring) :
    ∃ k l : f.graph.ProdFun,
      (f.shareRules ((𝓕.family (Option V)).charge f.graph) ((𝓕.family V).charge G) m).keep =
        some k ∧
      (f.shareRules ((𝓕.family (Option V)).charge f.graph) ((𝓕.family V).charge G) m).law =
        some l ∧
      ∀ R : V, ¬ Relation.ReflTransGen (Condensation.Refs G) R f.rule →
        ∀ e : f.graph.Production (some R), k (some R) e = l (some R) e := by
  obtain ⟨⟨-, hp'⟩, hadm'⟩ := f.graph_isAdmissibleGrammar hadm
  refine ⟨f.carriedShares m, _, f.shareRules_keep _ _ _, f.shareRules_law _ _ _,
    fun R hR e => ?_⟩
  have hR' : ¬ G.Reach R f.rule := fun h => hR (Skeleton.reach_iff_reflTransGen_refs.1 h)
  refine ((f.agreementOfNotReach R hR').lawShares_eq_of_agree hp'
    (hadm' 𝓕 hc.ticket).charge_pos (f.isShareVector_carriedShares hm)
    (γ := (𝓕.family V).charge G) (m := m) (fun S hS p => ?_) (fun S hS p => ?_)
    (fun S hS p => ?_) (some R) CountFlow.UsedReaches.refl e).symm
  · exact hc.isLocal.charge_eq_of_reach hadm.productive hp'
      (f.agreementOfNotReach R hR') hS p
  · rw [f.carriedShares_eq]
    exact f.liftProdFun_some m 1 S p
  · exact f.liftProdFun_some _ 1 S p

end Factoring

end Skeleton

namespace Skeleton

namespace Grouping

variable {V : Type} [Fintype V] {G : Skeleton V} (g : G.Grouping)

/-- **KEEP and LAW of a grouping agree away from the grouped rule.** Charged by a family satisfying
the contract on both skeletons, at old shares a share vector, the keep vector and the law vector of
a grouping agree at every production of every rule from which the grouped rule is not reachable.
Here the grammar `G` is admissible from the start `s` at the family's charge. -/
theorem shareRules_keep_eq_law_of_not_reach [DecidableEq V] (s : V) (𝓕 : UniformCostFamily.{0})
    (hc : 𝓕.SatisfiesContract) (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    (m : G.ProdFun) (hm : G.IsShareVector m) :
    ∃ k l : g.graph.ProdFun,
      (g.shareRules ((𝓕.family (Option V)).charge g.graph) ((𝓕.family V).charge G) m).keep =
        some k ∧
      (g.shareRules ((𝓕.family (Option V)).charge g.graph) ((𝓕.family V).charge G) m).law =
        some l ∧
      ∀ R : V, ¬ Relation.ReflTransGen (Condensation.Refs G) R g.rule →
        ∀ e : g.graph.Production (some R), k (some R) e = l (some R) e := by
  obtain ⟨⟨-, hp'⟩, hadm'⟩ := g.graph_isAdmissibleGrammar hadm
  refine ⟨g.keepShares m, _, g.shareRules_keep _ _ _, g.shareRules_law _ _ _,
    fun R hR e => ?_⟩
  have hR' : ¬ G.Reach R g.rule := fun h => hR (Skeleton.reach_iff_reflTransGen_refs.1 h)
  have hne : ∀ S, G.Reach R S → S ≠ g.rule := fun S hS h => hR' (h ▸ hS)
  refine ((g.agreementOfNotReach R hR').lawShares_eq_of_agree hp'
    (hadm' 𝓕 hc.ticket).charge_pos (g.isShareVector_keepShares hm.1)
    (γ := (𝓕.family V).charge G) (m := m) (fun S hS p => ?_) (fun S hS p => ?_)
    (fun S hS p => ?_) (some R) CountFlow.UsedReaches.refl e).symm
  · exact hc.isLocal.charge_eq_of_reach hadm.productive hp'
      (g.agreementOfNotReach R hR') hS p
  · change g.keepShares m (some S) (g.keptProduction p _) = m S p
    have hn : (G.n S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero S)
    rw [g.keepShares_some hm, g.graph_n_some_of_ne (hne S hS), g.carriedLaw_kept]
    field_simp
  · exact g.carriedLaw_kept _ p _

end Grouping

end Skeleton

namespace Skeleton

namespace InlineSite

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (ι : G.InlineSite)

/-- **KEEP and LAW of an inlining agree away from the rule holding the reference.** On the
preconditioned inlined skeleton, charged by a family satisfying the contract on both skeletons, at
old shares a share vector, the keep vector and the law vector of an inlining agree at every
production of every reachable rule from which the rule holding the inlined reference is not
reachable. Here the grammar `G` is admissible from the start `s` at the family's charge. -/
theorem shareRules_keep_eq_law_of_not_reach (s : V) (𝓕 : UniformCostFamily.{0})
    (hc : 𝓕.SatisfiesContract) (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    (m : G.ProdFun) (hm : G.IsShareVector m) :
    ∃ k l : (ι.graph.precondition s).ProdFun,
      (ι.shareRules s ((𝓕.family _).charge (ι.graph.precondition s))
          ((𝓕.family V).charge G) m).keep = some k ∧
      (ι.shareRules s ((𝓕.family _).charge (ι.graph.precondition s))
          ((𝓕.family V).charge G) m).law = some l ∧
      ∀ x : {R : V // R ∈ ι.graph.reachSet s},
        ¬ Relation.ReflTransGen (Condensation.Refs G) x.1 ι.rule →
        ∀ e : (ι.graph.precondition s).Production x, k x e = l x e := by
  obtain ⟨hp', -⟩ := ι.preconditionedRows_safe hadm hm
  have hpre := (precondition_isPreconditioned_productive s
    (ι.graph_productive hadm.productive)).1
  have hadm' := (hc.ticket _).isAdmissibleGrammar hpre hp'
  refine ⟨ι.keepShares s m, _, rfl, rfl, fun x hR e => ?_⟩
  have hR' : ¬ G.Reach x.1 ι.rule := fun h => hR (Skeleton.reach_iff_reflTransGen_refs.1 h)
  have hne : ∀ S, G.Reach x.1 S → S ≠ ι.rule := fun S hS h => hR' (h ▸ hS)
  let a := (ι.agreementOfNotReach x.1 hR').trans (ι.graph.preconditionAgreement s x)
  refine (a.lawShares_eq_of_agree hp' hadm'.charge_pos (ι.isShareVector_keepShares s hm.1)
    (γ := (𝓕.family V).charge G) (m := m) (fun S hS p => ?_) (fun S hS p => ?_)
    (fun S hS p => ?_) x CountFlow.UsedReaches.refl e).symm
  · exact hc.isLocal.charge_eq_of_reach hadm.productive hp' a hS p
  · exact ι.keepShares_baseProduction_of_ne hm s (hne S hS) _ p (ι.sigma_ne_of_ne (hne S hS) p)
  · exact ι.carriedRows_baseProduction (G.chart ((𝓕.family V).charge G) m) p
      (ι.sigma_ne_of_ne (hne S hS) p)

end InlineSite

end Skeleton

namespace Skeleton

section Mask

variable {V : Type} [Fintype V] {G : Skeleton V}

variable [DecidableEq V]

/-- **Where every production is kept, a skeleton agrees with its mask as one step**: for a family
`K` not refused at the start `s` and a rule `x` of the mask's output every rule of whose reach in
`G` keeps all its productions, the rules `G` reaches from `x` are the rules the mask's output
reaches from `x`, with the same productions, multiplicities and surcharges. -/
noncomputable def maskStepAgreement (K : ∀ R, Finset (G.Production R)) (s : V)
    (h : ¬ G.IsMaskRefused K s)
    (x : {R : V // R ∈ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h)})
    (hU : ∀ T : V, G.Reach x.1 T → K T = Finset.univ) :
    G.ReachAgreement (G.maskStep K s h) x.1 x :=
  have hs := G.isMaskProductive_of_not_isMaskRefused K h
  have hall : ∀ T : V, G.Reach x.1 T → T ∈ G.keptReachSet K s hs →
      ∀ q : G.Production T, q ∈ G.keptProductiveMask K T := fun T hT hTk q =>
    (G.mem_keptProductiveMask_iff_of_not_isMaskRefused K h
      ((G.usedReaches_keptProductiveMask_iff_of_not_isMaskRefused K h).1
        ((G.mem_keptReachSet K hs).1 hTk)) q).2 (by rw [hU T hT]; exact Finset.mem_univ q)
  have fwd : ∀ T : V, G.Reach x.1 T →
      ∃ hT : T ∈ G.keptReachSet K s hs, (G.maskStep K s h).Reach x ⟨T, hT⟩ := by
    intro T hT
    induction hT with
    | refl => exact ⟨x.2, CountFlow.UsedReaches.refl⟩
    | @step U S hU' q _ hm ih =>
      obtain ⟨hUk, hUr⟩ := ih
      have hq := hall U hU' hUk q
      exact ⟨(G.mem_keptReachSet K hs).2 (((G.mem_keptReachSet K hs).1 hUk).step q hq hm),
        hUr.step ⟨q, hq⟩ trivial hm⟩
  have bwd : ∀ T, (G.maskStep K s h).Reach x T → G.Reach x.1 T.1 := by
    intro T hT
    induction hT with
    | refl => exact CountFlow.UsedReaches.refl
    | @step U S _ q _ hm ih => exact ih.step q.1 trivial hm
  { ruleEquiv :=
      { toFun := fun T => ⟨⟨T.1, (fwd T.1 T.2).fst⟩, (fwd T.1 T.2).snd⟩
        invFun := fun T => ⟨T.1.1, bwd T.1 T.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    ruleEquiv_root := rfl
    productionEquiv := fun T => ((Equiv.subtypeUnivEquiv
      (hall T.1 T.2 (fwd T.1 T.2).fst)).symm :
        G.Production T.1 ≃ {q : G.Production T.1 // q ∈ G.keptProductiveMask K T.1})
    mult_eq := fun _ _ _ => rfl
    cost_eq := fun _ _ => rfl }

/-- **KEEP and LAW of a mask agree away from the altered rules.** On the mask as one step by a
family `K` (a finite set of kept productions at every rule, possibly empty) not refused at the start
`s` (`maskStep`, the restriction along `K` at `s`, which is productive), charged by a family
satisfying the contract on both skeletons, for a productive `G` and old shares a share vector, the
keep vector and the law vector of the mask agree at every production of every rule `x` of the mask's
output such that every rule `G` reaches from `x` keeps all its productions. -/
theorem maskShareRulesAt_keep_eq_law_of_univ (G : Skeleton V) (s : V)
    (𝓕 : UniformCostFamily.{0}) (hc : 𝓕.SatisfiesContract) (hp : G.Productive)
    (m : G.ProdFun) (hm : G.IsShareVector m) (K : ∀ R, Finset (G.Production R))
    (h : ¬ G.IsMaskRefused K s) :
    ∃ k l : (G.maskStep K s h).ProdFun,
      (G.maskShareRulesAt s K (G.isMaskProductive_of_not_isMaskRefused K h)
          ((𝓕.family _).charge (G.maskStep K s h)) ((𝓕.family V).charge G) m).keep = some k ∧
      (G.maskShareRulesAt s K (G.isMaskProductive_of_not_isMaskRefused K h)
          ((𝓕.family _).charge (G.maskStep K s h)) ((𝓕.family V).charge G) m).law = some l ∧
      ∀ x : {R : V // R ∈ G.keptReachSet K s (G.isMaskProductive_of_not_isMaskRefused K h)},
        (∀ T : V, G.Reach x.1 T → K T = Finset.univ) →
        ∀ e : (G.maskStep K s h).Production x, k x e = l x e := by
  refine ⟨G.maskKeepSharesAt s K _ m, _, G.maskShareRulesAt_keep _ _ _ _ _ _,
    G.maskShareRulesAt_law _ _ _ _ _ _, fun x hA e => ?_⟩
  obtain ⟨-, hp'⟩ := Skeleton.restrictToKept_isPreconditioned_productive G K
    (G.isMaskProductive_of_not_isMaskRefused K h)
  have hγ' := hc.isLocal.isPositiveCharge_of_hasSkeletonTickets hc.ticket hp'
  have hγ := hc.isLocal.isPositiveCharge_of_hasSkeletonTickets hc.ticket hp
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hp hγ hm
  let a := G.maskStepAgreement K s h x hA
  refine (a.lawShares_eq_of_agree hp' hγ'
    (isShareVector_maskKeepSharesAt s K _ hm.1)
    (γ := (𝓕.family V).charge G) (m := m) (fun S hS p => ?_) (fun S hS p => ?_)
    (fun S hS p => ?_) x CountFlow.UsedReaches.refl e).symm
  · exact hc.isLocal.charge_eq_of_reach hp hp' a hS p
  · exact maskKeepSharesAt_of_univ hm s K h _ (hA S hS) _
  · have hS' : ∀ T, G.Reach S T → K T = Finset.univ := fun T hT =>
      hA T (CountFlow.UsedReaches.trans hS hT)
    change G.chart _ m S p * (∏ T : V, (G.keptProb (G.chart _ m) K T).toReal ^
      G.mult S p T) / (G.keptProb (G.chart _ m) K S).toReal = _
    rw [keptProb_eq_one_of_reach hP hsub K hS', ENNReal.toReal_one, div_one,
      Finset.prod_eq_one, mul_one]
    intro T _
    by_cases hT : G.mult S p T = 0
    · rw [hT, pow_zero]
    · rw [keptProb_eq_one_of_reach hP hsub K fun U hU =>
        hS' U (CountFlow.UsedReaches.trans (CountFlow.UsedReaches.refl.step p trivial hT) hU),
        ENNReal.toReal_one, one_pow]

open PricedGrammars.GrammarCoarsening PricedGrammars.SplitGrammar in
/-- The embedding of the rules reachable from a rule `R` that does not reach the duplicated rule `A`
into the duplicated alphabet, each as its own uncopied rule. -/
def duplicateLeftEmbed {V : Type} [Fintype V] (G : PricedGrammars.Skeleton V) (A : V)
    {F : Type} {R : V} (hR : ¬G.Reach R A) (u : ↥(G.reachSet R)) :
    PricedGrammars.SplitGrammar.SplitRule V A F :=
  Sum.inl ⟨u.1, ne_of_reach_of_not_reach G A hR (G.mem_reachSet.1 u.2)⟩

section

open PricedGrammars.GrammarCoarsening PricedGrammars.SplitGrammar
variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (A : V) {F : Type}
  [Fintype F] [DecidableEq F]
  (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
  (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)

omit [DecidableEq V] [DecidableEq F] [Fintype F] in
/-- The embedding of the rules reachable from `R` into the duplicated alphabet is injective. Here
`R` does not reach the duplicated rule `A`. -/
theorem duplicateLeftEmbed_injective {R : V} (hR : ¬ G.Reach R A) :
    Function.Injective (duplicateLeftEmbed (F := F) G A hR) := by
  intro u v h
  simp only [duplicateLeftEmbed, Sum.inl.injEq, Subtype.mk.injEq] at h
  exact Subtype.ext h

/-- Below a rule that does not reach the duplicated rule `A`, a production of the duplicated grammar
references only uncopied images of rules reachable from that rule. -/
theorem exists_duplicateLeftEmbed_of_mult_ne_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (A : V) {F : Type} [Fintype F] [DecidableEq F]
    (featOut : (R : V) → (p : G.Production R) → (S : V) × Fin (G.mult R p S) → F)
    (featSelf : (p : G.Production A) → (S : V) × Fin (G.mult A p S) → F → F) {R : V} (hR : ¬G.Reach
        R A)
    (u : ↥(G.reachSet R)) (p : (G.precondition R).Production u)
    (T : PricedGrammars.SplitGrammar.SplitRule V A F)
    (h : (G.duplicate A F featOut featSelf).mult (G.duplicateLeftEmbed A hR u) p T ≠ (0 : ℕ)) : ∃ v,
    G.duplicateLeftEmbed A hR v = T := by
  have hu : G.Reach R u.1 := G.mem_reachSet.1 u.2
  rcases T with S | k
  · rw [duplicate_mult_inl G A featOut featSelf (duplicateLeftEmbed G A hR u) p S] at h
    exact ⟨⟨S.1, G.mem_reachSet.2 (G.reach_of_reach_of_mult_ne_zero hu p h)⟩, rfl⟩
  · exfalso
    rw [duplicate_mult_inr G A featOut featSelf (duplicateLeftEmbed G A hR u) p k] at h
    obtain ⟨⟨x, hx, -⟩⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h)
    have hA : G.mult u.1 p A ≠ 0 := by
      obtain ⟨S, i⟩ := x
      change S = A at hx
      subst hx
      exact Nat.pos_iff_ne_zero.1 (Fin.pos i)
    exact hR (G.reach_of_reach_of_mult_ne_zero hu p hA)

/-- **Away from the duplicated rule the duplicated grammar agrees with `G`**: from a rule `R` that
does not reach the duplicated rule `A`, the rules reachable in `G` and their uncopied images in the
duplicated grammar correspond, every production kept, with the same multiplicities and surcharges.
-/
noncomputable def duplicateAgreementOfNotReach {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (A : V) {F : Type} [Fintype F] [DecidableEq F]
    (featOut : (R : V) → (p : G.Production R) → (S : V) × Fin (G.mult R p S) → F)
    (featSelf : (p : G.Production A) → (S : V) × Fin (G.mult A p S) → F → F) (R : V) (hRA : R ≠ A)
    (hR : ¬G.Reach R A) : G.ReachAgreement (G.duplicate A F featOut featSelf) R (Sum.inl (Subtype.mk
    R hRA)) :=
  (G.preconditionAgreement R (G.reachStart R)).trans
    (ReachAgreement.ofEmbedding (G := G.precondition R) (G' := G.duplicate A F featOut featSelf)
      (duplicateLeftEmbed G A hR) (fun _ => Equiv.refl _) (duplicateLeftEmbed_injective G A hR)
      (fun u p _ => duplicate_mult_inl G A featOut featSelf (duplicateLeftEmbed G A hR u) p _)
      (fun u p T h => exists_duplicateLeftEmbed_of_mult_ne_zero G A featOut featSelf hR u p T h)
      (fun _ _ => rfl) (G.reachStart R))

/-- **KEEP and LAW of a duplication agree away from the duplicated rule.** Charged by a family
satisfying the contract on `G` and on the duplicated skeleton, which is assumed productive, at old
shares a share vector, the keep vector (the refined shares) and the law vector (the chart's read-off
of the spread old pricing) of the forgetting arrow agree at every production of every rule whose
forgotten image does not reach the duplicated rule. Here the grammar `G` is admissible from the
start `s` at the family's charge. -/
theorem duplication_shareRules_keep_eq_law_of_not_reach {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (A : V) {F : Type} [Fintype F] [DecidableEq F]
    (featOut : (R : V) → (p : G.Production R) → (S : V) × Fin (G.mult R p S) → F)
    (featSelf : (p : G.Production A) → (S : V) × Fin (G.mult A p S) → F → F) (s : V)
    (𝓕 : PricedGrammars.UniformCostFamily) (hc : 𝓕.SatisfiesContract)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) (m : G.ProdFun) (hm :
        G.IsShareVector m)
    (hp' : (G.duplicate A F featOut featSelf).Productive) : ∃ k l, ((G.duplicationCoarsening A F
    featOut featSelf).shareRules ((𝓕.family (PricedGrammars.SplitGrammar.SplitRule V A
    F)).charge (G.duplicate A F featOut featSelf)) ((𝓕.family V).charge G) m).keep = Option.some k ∧
    ((G.duplicationCoarsening A F featOut featSelf).shareRules ((𝓕.family
    (PricedGrammars.SplitGrammar.SplitRule V A F)).charge (G.duplicate A F featOut
    featSelf)) ((𝓕.family V).charge G) m).law = Option.some l ∧ ∀ (R' :
    PricedGrammars.SplitGrammar.SplitRule V A F), ¬Relation.ReflTransGen
    (PricedGrammars.Condensation.Refs G) ((G.duplicationCoarsening A F featOut
    featSelf).vmap R') A → ∀ (e : (G.duplicate A F featOut featSelf).Production R'), k R' e = l R' e
        := by
  set c := G.duplicationCoarsening A F featOut featSelf
  have hbij : ∀ R' : SplitRule V A F, Function.Bijective (c.emap R') :=
    fun _ => Function.bijective_id
  refine ⟨c.tiedShareLift m, _, c.shareRules_keep _ _ _, c.shareRules_law _ _ _,
    fun R' hR' e => ?_⟩
  rcases R' with ⟨R, hRA⟩ | j
  · have hR : ¬ G.Reach R A := fun h => hR' (Skeleton.reach_iff_reflTransGen_refs.1 h)
    have hpos := hc.isLocal.isPositiveCharge_of_hasSkeletonTickets hc.ticket hp'
    have hk : (G.duplicate A F featOut featSelf).IsShareVector (c.tiedShareLift m) :=
      c.isShareVector_tiedShareLift (fun R' => (hbij R').2) hm
    refine ((G.duplicateAgreementOfNotReach A featOut featSelf R hRA hR).lawShares_eq_of_agree
      hp' hpos hk (γ := (𝓕.family V).charge G) (m := m) (fun S hS p => ?_)
      (fun S hS p => ?_) (fun S hS p => ?_) _ CountFlow.UsedReaches.refl e).symm
    · exact hc.isLocal.charge_eq_of_reach hadm.productive hp'
        (G.duplicateAgreementOfNotReach A featOut featSelf R hRA hR) hS p
    · rw [c.tiedShareLift_eq_pullProdFun hbij]
      rfl
    · rw [c.spreadRows_eq_pullProdFun (fun R' => (hbij R').1)]
      rfl
  · exact absurd Relation.ReflTransGen.refl hR'

end

end Mask

end Skeleton

open PricedGrammars.Skeleton PricedGrammars.GrammarCoarsening in
/-- **Reachability passes to images**: a rule reachable from `R` in `G` has its image reachable,
by references, from the image of `R` in `H`. -/
theorem Merge.reflTransGen_refs_vmap_of_reach {V W : Type} [Fintype V] [Fintype W]
    {G : PricedGrammars.Skeleton V} {s : V}
    {H : PricedGrammars.Skeleton W} (μ : PricedGrammars.Merge G s H)
    {R S : V} (h : G.Reach R S) : Relation.ReflTransGen (PricedGrammars.Condensation.Refs
        H)
    (μ.vmap R) (μ.vmap S) :=
  (Skeleton.reach_iff_reflTransGen_refs.1 h).lift μ.vmap fun _ _ hr => μ.refs_vmap hr

end PricedGrammars
