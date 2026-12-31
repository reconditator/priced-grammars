/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.DerivationLaw.Divergence.TreeTailDivergence
public import PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL
public import PricedGrammars.Pricing.FamilyBaseReadout
public import PricedGrammars.Pricing.MaskShares
public import PricedGrammars.StructureChange.LiftCharge
public import PricedGrammars.StructureChange.StructureChangeInverses
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.DerivationLaw.Divergence.DivergenceTransport
import PricedGrammars.DerivationLaw.Divergence.VisitWeightedLedger
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.AddedProductions
import PricedGrammars.StructureChange.BisimulationMergeComponents
import PricedGrammars.StructureChange.BisimulationMergePricing
import PricedGrammars.StructureChange.DuplicationCutPreserving
import PricedGrammars.StructureChange.DuplicationMergeBase
import PricedGrammars.StructureChange.DuplicationPricing
import PricedGrammars.StructureChange.LiftKeepsStructure
import PricedGrammars.StructureChange.ReplicatingLaw
import PricedGrammars.StructureChange.UnionEmbedDerivations
import PricedGrammars.StructureChange.UnionMixtureLaw
import PricedGrammars.StructureChange.UnionPricing

/-!
# The derivation divergence across a change of skeleton

A change of skeleton whose derivation map is a bijection and which carries the pricing moves
nothing: the law of the new grammar and the law of the old one read on the new derivations are the
same rows, so the Kullback–Leibler divergence between them is zero in both directions. This file
states that for a duplication of a rule (under a charge pulled back along the forgetting arrow,
under a merge-invariant family when the reached copies share one component, and under the Diversity
charge when the forgetting arrow is cut-preserving) and for a bisimulation merge (under the carried
charge, and under a merge-invariant family when the merge fuses no components). It then reads three
changes whose derivation map is not a bijection of like laws:

* **Replication by values** is lossless: forgetting the values carries the matched law onto the
  law of the base grammar, and any proper rows on the base, subcritical or not, with the masses of
  that carried law are at zero divergence from its pricing output.
* **A lift** changes the derivation set: the base law read on the lift (zero on the lifted
  productions) is the law whose derivation measure is the pushforward of the base law along the
  block-free embedding; on the mask keeping the inherited productions it is proper, strictly
  positive and subcritical, hence the pricing output of exactly one share vector there (under a
  charge read off the production data, the base shares); and its divergence from the pricing
  output of the lift is finite.
* **A union** read from a summand: the summand's law with the fresh root prepended sits at
  divergence `−ln ν_i` from the union's pricing output, `ν_i` the start rule's value at the summand.

## Main results

* `Skeleton.duplicate_pricing_divergence`, `Skeleton.duplicate_familyBase_divergence`,
  `Skeleton.duplicate_diversityBase_divergence` — duplications.
* `Merge.bisimulation_pricing_divergence`, `Merge.familyBase_divergence` —
  bisimulation merges.
* `Skeleton.replicate_law_divergence` — replication by values.
* `Skeleton.unionGraph_summand_divergence` — the union.
* `BlockLift.relabel_isProperLaw`, `BlockLift.relabel_isPositiveLaw`,
  `BlockLift.relabel_isSubcriticalLaw`, `BlockLift.relabel_existsUnique_chart_eq`,
  `BlockLift.chart_relabel`, `BlockLift.lift_law_divergence` — the lift.

## Modeling decisions

* **The old law read on the new derivations** is, at a duplication and at a bisimulation merge, the
  pullback of its rows along the rule map (the production maps are bijections there), so both laws
  are rows on one skeleton and the divergence is `VisitKL.treeDivergence` on the new skeleton.
* **The equality of the rows, or of the two laws at a replication, is stated beside each zero
  divergence**, so a zero is never a junk value.
* **Finiteness** of a divergence is stated in `ℝ≥0∞` (`TreeTail.treeDivergenceTop ≠ ⊤`), which
  cannot hide an infinite value.

## Scope

Every zero divergence here is zero because the two laws agree; nothing is claimed about a change
that moves the pricing. The divergence of the union's pricing output from a summand's law (the
reverse order) is not stated, nor is any reverse reading of a lift.

## Tags

duplication, bisimulation merge, replication, lift, union, Kullback–Leibler divergence
-/

@[expose] public section

open scoped BigOperators

universe u

namespace PricedGrammars

open GrammarCoarsening

namespace Skeleton

section Duplication

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) {s : V} (A : V)
  (hs : s ≠ A) (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F]
  (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
  (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)

/-- **A duplication at the matched pricing moves nothing**: at a pulled-back charge, the matched
shares and the matched values of any fixed point, the pricing output of the duplicated skeleton is
the pullback of the old one, and the divergence between the two is zero in both directions. Here the
duplicated rule `A` is not the start `s`, and the fixed point is nonnegative. -/
theorem duplicate_pricing_divergence (γ m : G.ProdFun) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    (G.duplicate A F featOut featSelf).pricingOutput
        ((G.duplicationMerge A F featOut featSelf hs).pullProdFun γ)
        ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m)
        ((G.duplicationMerge A F featOut featSelf hs).tiedState Γ) =
      (G.duplicationMerge A F featOut featSelf hs).pullProdFun (G.pricingOutput γ m Γ) ∧
    VisitKL.treeDivergence (G.duplicate A F featOut featSelf) (dupStart A F hs)
        ((G.duplicate A F featOut featSelf).pricingOutput
          ((G.duplicationMerge A F featOut featSelf hs).pullProdFun γ)
          ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m)
          ((G.duplicationMerge A F featOut featSelf hs).tiedState Γ))
        ((G.duplicationMerge A F featOut featSelf hs).pullProdFun (G.pricingOutput γ m Γ)) = 0 ∧
    VisitKL.treeDivergence (G.duplicate A F featOut featSelf) (dupStart A F hs)
        ((G.duplicationMerge A F featOut featSelf hs).pullProdFun (G.pricingOutput γ m Γ))
        ((G.duplicate A F featOut featSelf).pricingOutput
          ((G.duplicationMerge A F featOut featSelf hs).pullProdFun γ)
          ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m)
          ((G.duplicationMerge A F featOut featSelf hs).tiedState Γ)) = 0 := by
  have h : (G.duplicate A F featOut featSelf).pricingOutput
        ((G.duplicationMerge A F featOut featSelf hs).pullProdFun γ)
        ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m)
        ((G.duplicationMerge A F featOut featSelf hs).tiedState Γ) =
      (G.duplicationMerge A F featOut featSelf hs).pullProdFun (G.pricingOutput γ m Γ) :=
    funext fun R' => funext fun p' =>
      ((duplicate_pricing_carried G A hs F featOut featSelf).1 γ m Γ hΓ).2.2.2.2 R' p'
  refine ⟨h, ?_, ?_⟩ <;> rw [h] <;> exact VisitKL.treeDivergence_self _ _ _

/-- **A duplication whose reached copies share one component moves nothing under a merge-invariant
family**: on the duplicated skeleton pruned at its start, the family's base rows are those of `G` at
the image rule, and the divergence between the two is zero in both directions. Here the family
satisfies the cost-family contract, `G` is admissible from its start `s` at the family's charge, and
the duplicated rule `A` is not `s`. -/
theorem duplicate_familyBase_divergence {V : Type u} [Fintype V] [DecidableEq V]
    (G : Skeleton V) {s : V} (A : V) (hs : s ≠ A) (F : Type u) [Fintype F] [DecidableEq F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G))
    (hone : ∀ j k : F,
      (Sum.inr j : SplitGrammar.SplitRule V A F) ∈
          (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs) →
        (Sum.inr k : SplitGrammar.SplitRule V A F) ∈
          (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs) →
        (Sum.inr k : SplitGrammar.SplitRule V A F) ∈
          Condensation.component (G.duplicate A F featOut featSelf) (Sum.inr j)) :
    (∀ (R' : (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs))
      (p' : G.Production (forgetCopies A F R'.1)),
      PricingReadout.familyBaseRows (𝓕.family _)
          ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs)) R' p' =
        PricingReadout.familyBaseRows (𝓕.family V) G (forgetCopies A F R'.1) p') ∧
    VisitKL.treeDivergence ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs))
        ((G.duplicate A F featOut featSelf).reachStart (dupStart A F hs))
        (PricingReadout.familyBaseRows (𝓕.family _)
          ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs)))
        (fun R' p' => PricingReadout.familyBaseRows (𝓕.family V) G (forgetCopies A F R'.1) p') = 0 ∧
    VisitKL.treeDivergence ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs))
        ((G.duplicate A F featOut featSelf).reachStart (dupStart A F hs))
        (fun R' p' => PricingReadout.familyBaseRows (𝓕.family V) G (forgetCopies A F R'.1) p')
        (PricingReadout.familyBaseRows (𝓕.family _)
          ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs))) = 0 := by
  have hrows := (duplicate_familyBase_of_oneComponent G A hs F featOut featSelf 𝓕
    h𝓕.isMergeInvariant hadm hone).2.2
  have h : PricingReadout.familyBaseRows (𝓕.family _)
        ((G.duplicate A F featOut featSelf).precondition (dupStart A F hs)) =
      fun R' p' => PricingReadout.familyBaseRows (𝓕.family V) G (forgetCopies A F R'.1) p' :=
    funext fun R' => funext fun p' => hrows R' p'
  refine ⟨hrows, ?_, ?_⟩ <;> rw [h] <;> exact VisitKL.treeDivergence_self _ _ _

/-- **A cut-preserving duplication moves nothing under the Diversity charge**: the Diversity base
rows of the duplicated skeleton are those of `G` at the image rule, and the divergence between the
two is zero in both directions. Here the duplicated rule is not the start. -/
theorem duplicate_diversityBase_divergence {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) {s : V} (A : V) (hs : s ≠ A) (F : Type*) [Fintype F] [DecidableEq F]
    [Nonempty F] (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hcut : (G.duplicationMerge A F featOut featSelf hs).IsCutPreserving) :
    (G.duplicate A F featOut featSelf).diversityBase.rows =
        (fun R' p' => G.diversityBase.rows (forgetCopies A F R') p') ∧
    VisitKL.treeDivergence (G.duplicate A F featOut featSelf) (dupStart A F hs)
        (G.duplicate A F featOut featSelf).diversityBase.rows
        (fun R' p' => G.diversityBase.rows (forgetCopies A F R') p') = 0 ∧
    VisitKL.treeDivergence (G.duplicate A F featOut featSelf) (dupStart A F hs)
        (fun R' p' => G.diversityBase.rows (forgetCopies A F R') p')
        (G.duplicate A F featOut featSelf).diversityBase.rows = 0 := by
  have h : (G.duplicate A F featOut featSelf).diversityBase.rows =
      fun R' p' => G.diversityBase.rows (forgetCopies A F R') p' :=
    funext fun R' => funext fun p' =>
      (duplicate_diversityBase_of_isCutPreserving G A hs F featOut featSelf hcut).2.2.2 R' p'
  refine ⟨h, ?_, ?_⟩ <;> rw [h] <;> exact VisitKL.treeDivergence_self _ _ _

end Duplication

end Skeleton

namespace Merge

/-- **A bisimulation merge under the carried charge moves nothing**: at a pulled-back positive
charge and pulled-back share vector, the pricing output of the fine grammar at any nonnegative fixed
point is the pullback of the coarse output at any nonnegative fixed point, and the divergence
between the two is zero in both directions. -/
theorem bisimulation_pricing_divergence {V U : Type*} [Fintype V] [Fintype U]
    {G : Skeleton V} {s : V} {H : Skeleton U}
    (μ : Merge G s H) (hbis : μ.IsBisimulation) (γ' m' : H.ProdFun) (hγ' : H.IsPositiveCharge γ')
    (hm' : H.IsShareVector m') (Γ : V → ℝ) (Γ' : U → ℝ)
    (hΓ : G.IsNonnegFixedPoint (μ.pullProdFun γ') (μ.pullProdFun m') Γ)
    (hΓ' : H.IsNonnegFixedPoint γ' m' Γ') :
    G.pricingOutput (μ.pullProdFun γ') (μ.pullProdFun m') Γ =
        μ.pullProdFun (H.pricingOutput γ' m' Γ') ∧
      VisitKL.treeDivergence G s (G.pricingOutput (μ.pullProdFun γ') (μ.pullProdFun m') Γ)
        (μ.pullProdFun (H.pricingOutput γ' m' Γ')) = 0 ∧
      VisitKL.treeDivergence G s (μ.pullProdFun (H.pricingOutput γ' m' Γ'))
        (G.pricingOutput (μ.pullProdFun γ') (μ.pullProdFun m') Γ) = 0 := by
  classical
  have h : G.pricingOutput (μ.pullProdFun γ') (μ.pullProdFun m') Γ =
      μ.pullProdFun (H.pricingOutput γ' m' Γ') :=
    funext fun R => funext fun p =>
      μ.pricingOutput_pullProdFun_eq hbis hγ' hm' hΓ hΓ' R p
  refine ⟨h, ?_, ?_⟩ <;> rw [h] <;> exact VisitKL.treeDivergence_self _ _ _

variable {V U : Type u} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {G : Skeleton V} {s : V} {H : Skeleton U}

/-- **A bisimulation merge fusing no components moves nothing under the re-based charge**: the base
rows pull back, and the divergence between the fine base rows and the pulled-back coarse ones is
zero in both directions. Here `G` is productive, the merge preserves the costs of the productions
and the family `𝓕` satisfies the cost-family contract. -/
theorem familyBase_divergence (μ : Merge G s H) (hprod : G.Productive)
    (hbis : μ.IsBisimulation)
    (hcomp : ∀ R S : V, μ.vmap S ∈ Condensation.component H (μ.vmap R) → S ∈ Condensation.component
        G R)
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p)
    (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract) :
    PricingReadout.familyBaseRows (𝓕.family V) G =
        μ.pullProdFun (PricingReadout.familyBaseRows (𝓕.family U) H) ∧
      VisitKL.treeDivergence G s (PricingReadout.familyBaseRows (𝓕.family V) G)
        (μ.pullProdFun (PricingReadout.familyBaseRows (𝓕.family U) H)) = 0 ∧
      VisitKL.treeDivergence G s (μ.pullProdFun (PricingReadout.familyBaseRows (𝓕.family U) H))
        (PricingReadout.familyBaseRows (𝓕.family V) G) = 0 := by
  have h := μ.familyBaseRows_pullProdFun hprod hbis hcomp hcost 𝓕 h𝓕
  refine ⟨h, ?_, ?_⟩ <;> rw [h] <;> exact VisitKL.treeDivergence_self _ _ _

end Merge

namespace Skeleton

/-- **An annotation is lossless**: at the matched pricing of a priced grammar `P` on the annotated
skeleton, forgetting the values carries the law from `(s, j)` onto the law of `P` from `s`, and any
proper rows on `G`, subcritical or not, that give every derivation from `s` its mass under that
carried law are at zero divergence from the output of `P`, in both directions. -/
theorem replicate_law_divergence {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (P : G.PricedGrammar) (s : V) (j : Φ s) :
    ∃ hQ : (ReplicatingDuplication.replicateGraph G Φ).IsProperLaw
        ((ReplicatingDuplication.replicateGraph G Φ).pricingOutput
          ((ReplicatingAnnotation.eraseCoarsening G Φ).pullProdFun P.charge)
          ((ReplicatingAnnotation.eraseCoarsening G Φ).tiedShareLift P.shares)
          ((ReplicatingAnnotation.eraseCoarsening G Φ).tiedState P.solvedCharge)),
      MeasureTheory.Measure.map ((ReplicatingAnnotation.eraseCoarsening G Φ).forget ⟨s, j⟩)
          ((ReplicatingDuplication.replicateGraph G Φ).derivationMeasure _ hQ ⟨s, j⟩) =
        G.derivationMeasure P.output P.output_isProperLaw s ∧
      ∀ Q : G.ProdFun, G.IsProperLaw Q →
        (∀ τ : G.Derivation s,
          MeasureTheory.Measure.map ((ReplicatingAnnotation.eraseCoarsening G Φ).forget ⟨s, j⟩)
            ((ReplicatingDuplication.replicateGraph G Φ).derivationMeasure _ hQ ⟨s, j⟩) {τ} =
              ENNReal.ofReal (τ.prob Q)) →
          VisitKL.treeDivergence G s Q P.output = 0 ∧
            VisitKL.treeDivergence G s P.output Q = 0 := by
  obtain ⟨hQ, hmap, -⟩ := ReplicatingLaw.replicate_law G Φ P s j
  refine ⟨hQ, hmap, fun Q hQ' h => treeDivergence_eq_zero_of_prob_eq fun τ => ?_⟩
  have h1 : G.derivationMeasure P.output P.output_isProperLaw s {τ} = ENNReal.ofReal (τ.prob Q) :=
    (congrArg (fun m : MeasureTheory.Measure (G.Derivation s) => m {τ}) hmap).symm.trans (h τ)
  rw [RootConditioning.derivationMeasure_singleton G P.output_isProperLaw
    P.isSubcriticalLaw_output, ENNReal.ofReal_eq_ofReal_iff
      (Derivation.prob_nonneg P.output_isProperLaw.1 τ) (Derivation.prob_nonneg hQ'.1 τ)] at h1
  exact h1.symm

end Skeleton

namespace Skeleton

/-- **A summand read through the prepended root sits at divergence `−ln ν_i` from the union.**
On the union of admissible grammars, at share vectors of the summands, positive start charges and
positive start shares (no sum condition is asked of them), let `ν_i` be the pricing output of the
union at the start production of the summand `i`. The rows that put all the start mass on the
summand `i` and are each summand's pricing output below diverge from the pricing output of the
union by exactly `−ln ν_i`, from the fresh start. -/
theorem unionGraph_summand_divergence {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (G : ∀ i, Skeleton (V i))
    (s : ∀ i, V i) (γ m : ∀ i, (G i).ProdFun) (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (γ i))
    (hm : ∀ i, (G i).IsShareVector (m i)) (γ₀ : ι → ℝ) (hγ₀ : ∀ i : ι, 0 < γ₀ i) (m₀ : ι → ℝ)
    (hm₀ : ∀ i : ι, 0 < m₀ i) (i : ι) :
    VisitKL.treeDivergence (unionGraph G s) none
        (unionProdFun G s (fun j => (G j).chart (γ j) (m j)) fun j => if j = i then 1 else 0)
        ((unionGraph G s).chart (unionProdFun G s γ γ₀) (unionProdFun G s m m₀)) =
      -Real.log
        ((unionGraph G s).chart (unionProdFun G s γ γ₀) (unionProdFun G s m m₀) none i) := by
  set Q := unionProdFun G s (fun j => (G j).chart (γ j) (m j)) fun j => if j = i then 1 else 0
    with hQdef
  set P := (unionGraph G s).chart (unionProdFun G s γ γ₀) (unionProdFun G s m m₀) with hPdef
  have hUacc := (unionGraph_keeps_pricing G s γ hadm γ₀ hγ₀).1
  have hbij := unionEmbed_bijective G s
  obtain ⟨hPi, -, hSi⟩ := ChargedChartBijection.chart_mem (hadm i).productive
    (hadm i).charge_pos (hm i)
  have hν : 0 < P none i := by
    rw [hPdef, unionGraph_chart_none_normalized G s (fun j => (hadm j).charge_pos) hγ₀
      (fun j => (hm j).1) hm₀ (fun j => (hadm j).productive) i]
    have hw : ∀ j, 0 < γ₀ j + (G j).chargedLfp (γ j) (m j) (s j) := fun j =>
      add_pos_of_pos_of_nonneg (hγ₀ j) (ChargedLfp.chargedLfp_nonneg
        (fun R p => ((hadm j).charge_pos R p).le) (fun R p => ((hm j).1 R p).le) _)
    exact div_pos (mul_pos (hm₀ i) (inv_pos.2 (hw i)))
      (Finset.sum_pos (fun j _ => mul_pos (hm₀ j) (inv_pos.2 (hw j))) Finset.univ_nonempty)
  have hQemb : ∀ j (τ : (G j).Derivation (s j)),
      (unionEmbed G s j τ).prob Q = Q none j * τ.prob ((G j).chart (γ j) (m j)) :=
    fun j τ => prob_unionEmbed G s j (fun _ _ => rfl) τ
  have hPemb : ∀ τ : (G i).Derivation (s i),
      (unionEmbed G s i τ).prob P = P none i * τ.prob ((G i).chart (γ i) (m i)) :=
    fun τ => prob_unionEmbed G s i (fun R p => unionGraph_chart_some G s γ m γ₀ m₀ i R p) τ
  rw [treeDivergence_eq_tsum_prob]
  have hsupp : (Function.support fun t : (unionGraph G s).Derivation none =>
      t.prob Q * (Real.log (t.prob Q) - Real.log (t.prob P))) ⊆
        Set.range (unionEmbed G s i) := by
    intro t ht
    obtain ⟨⟨j, τ⟩, rfl⟩ := hbij.2 t
    by_cases hj : j = i
    · subst hj
      exact ⟨τ, rfl⟩
    · exfalso
      apply ht
      simp only
      rw [hQemb j τ]
      simp [hQdef, hj]
  rw [← (unionEmbed_injective G s i).tsum_eq hsupp]
  have hterm : ∀ τ : (G i).Derivation (s i),
      (unionEmbed G s i τ).prob Q *
          (Real.log ((unionEmbed G s i τ).prob Q) - Real.log ((unionEmbed G s i τ).prob P)) =
        τ.prob ((G i).chart (γ i) (m i)) * -Real.log (P none i) := by
    intro τ
    have hQi : Q none i = 1 := by simp [hQdef]
    rw [hQemb i τ, hPemb τ, hQi, one_mul]
    rcases (Derivation.prob_nonneg hPi.1 τ).lt_or_eq with hpos | hzero
    · rw [Real.log_mul hν.ne' hpos.ne']
      ring
    · rw [← hzero, zero_mul, zero_mul]
  rw [tsum_congr hterm, tsum_mul_right, tsum_prob_eq_one hPi hSi, one_mul]

end Skeleton

namespace BlockLift

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (ℬ : BlockSet G)

omit [DecidableEq V] in
/-- **Proper rows read through a production relabelling are proper.** Let `H` have the rules of `G`
and, rule by rule, productions in bijection `ι` with those of `G`. Rows `Qm` on `H` reading proper
rows `B` of `G` through `ι` are proper. -/
theorem relabel_isProperLaw {H : Skeleton V} (ι : ∀ R, G.Production R ≃ H.Production R)
    {B : G.ProdFun} (hBp : G.IsProperLaw B) (Qm : H.ProdFun)
    (hQm : ∀ R (q : G.Production R), Qm R (ι R q) = B R q) : H.IsProperLaw Qm := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · rw [← Equiv.apply_symm_apply (ι R) p, hQm]
    exact hBp.1 R _
  · rw [← (ι R).sum_comp]
    simp only [hQm]
    exact hBp.2 R

omit [DecidableEq V] in
/-- **Strictly positive rows read through a production relabelling are strictly positive** (with
`ι` a bijection of productions rule by rule). -/
theorem relabel_isPositiveLaw {H : Skeleton V} (ι : ∀ R, G.Production R ≃ H.Production R)
    {B : G.ProdFun} (hBpos : G.IsPositiveLaw B) (Qm : H.ProdFun)
    (hQm : ∀ R (q : G.Production R), Qm R (ι R q) = B R q) : H.IsPositiveLaw Qm := fun R p => by
  rw [← Equiv.apply_symm_apply (ι R) p, hQm]
  exact hBpos R _

/-- **Subcritical rows read through a production relabelling keeping multiplicities are
subcritical**: the two mean matrices agree. -/
theorem relabel_isSubcriticalLaw {H : Skeleton V}
    (ι : ∀ R, G.Production R ≃ H.Production R)
    (hmult : ∀ R (q : G.Production R) S, H.mult R (ι R q) S = G.mult R q S) {B : G.ProdFun}
    (hBsub : G.IsSubcriticalLaw B) (Qm : H.ProdFun)
    (hQm : ∀ R (q : G.Production R), Qm R (ι R q) = B R q) : H.IsSubcriticalLaw Qm := by
  have hmat : H.meanMatrix Qm = G.meanMatrix B := by
    ext R S
    rw [meanMatrix_apply, meanMatrix_apply, ← (ι R).sum_comp]
    simp only [hQm, hmult]
  unfold IsSubcriticalLaw
  rw [hmat]
  exact hBsub

/-- **Rows read through a production relabelling are the pricing output of exactly one share
vector.** Let `H` have the rules of `G` and, rule by rule, productions in bijection `ι` with those
of `G` keeping multiplicities and surcharges. On a productive `G`, rows `Qm` on `H`
reading proper, strictly positive, subcritical rows `B` of `G` through `ι` are, at every positive
charge of `H`, the pricing output of exactly one share vector. -/
theorem relabel_existsUnique_chart_eq {H : Skeleton V}
    (ι : ∀ R, G.Production R ≃ H.Production R)
    (hmult : ∀ R (q : G.Production R) S, H.mult R (ι R q) S = G.mult R q S)
    (hcost : ∀ R (q : G.Production R), H.cost R (ι R q) = G.cost R q) {s : V}
    (hprod : G.Productive) {B : G.ProdFun} (hBp : G.IsProperLaw B)
    (hBpos : G.IsPositiveLaw B) (hBsub : G.IsSubcriticalLaw B) (Qm : H.ProdFun)
    (hQm : ∀ R (q : G.Production R), Qm R (ι R q) = B R q) (γm : H.ProdFun)
    (hγm : H.IsPositiveCharge γm) :
    ∃! m' : H.ProdFun, H.IsShareVector m' ∧ H.chart γm m' = Qm := by
  have hHprod : H.Productive :=
    SkeletonIso.productive (s := s) (s' := s) ⟨Equiv.refl V, rfl, ι, hmult, hcost⟩ hprod
  obtain ⟨hbij, -, -, -⟩ := ChargedChartBijection.chart_bijection H hHprod γm hγm
  obtain ⟨m', hm', hchart⟩ := hbij.surjOn ⟨relabel_isProperLaw G ι hBp Qm hQm,
    relabel_isPositiveLaw G ι hBpos Qm hQm, relabel_isSubcriticalLaw G ι hmult hBsub Qm hQm⟩
  exact ⟨m', ⟨hm', hchart⟩, fun m'' hm'' => hbij.injOn hm''.1 hm' (hm''.2.trans hchart.symm)⟩

omit [DecidableEq V] in
/-- **The pricing output is read through a production relabelling**: if `H` has the rules of `G`
and, rule by rule, productions in bijection `ι` with those of `G` keeping multiplicities, then the
pricing output of `H` at the charge and shares read through `ι` is the pricing output of `G` read
through `ι`. -/
theorem chart_relabel {H : Skeleton V} (ι : ∀ R, G.Production R ≃ H.Production R)
    (hmult : ∀ R (q : G.Production R) S, H.mult R (ι R q) S = G.mult R q S) (γ m : G.ProdFun)
    (γm ms Qm : H.ProdFun) (hγ : ∀ R (q : G.Production R), γm R (ι R q) = γ R q)
    (hms : ∀ R (q : G.Production R), ms R (ι R q) = m R q)
    (hQm : ∀ R (q : G.Production R), Qm R (ι R q) = G.chart γ m R q) : H.chart γm ms = Qm := by
  have hcomap := chart_comap (H := H) (G := G) (f := id) (e := fun u => (ι u).symm)
    Function.injective_id
    (fun u p v => by
      change G.mult u ((ι u).symm p) v = H.mult u p v
      rw [← hmult u ((ι u).symm p) v, Equiv.apply_symm_apply])
    (fun _ _ T _ => ⟨T, rfl⟩) γ m
  have hγ' : γm = fun u p => γ u ((ι u).symm p) := funext fun u => funext fun p => by
    rw [← hγ, Equiv.apply_symm_apply]
  have hms' : ms = fun u p => m u ((ι u).symm p) := funext fun u => funext fun p => by
    rw [← hms, Equiv.apply_symm_apply]
  funext u p
  rw [hγ', hms']
  refine (hcomap u p).trans ?_
  rw [← hQm]
  exact congrArg (Qm u) ((ι u).apply_symm_apply p)

open scoped Classical in
/-- **A lift changes the derivation set; the base law read on the lift has finite divergence from
the lifted law.** At an admissible `G` under a family holding the skeleton ticket and a share
vector `m`, the base law extended by zero on the lifted productions is the law whose derivation
measure is the pushforward of the base law along the block-free embedding; restricted to the mask
of the lift keeping the inherited productions it is proper, strictly positive and subcritical, so
it is the mask's pricing output at exactly one share vector (at the mask of the lifted charge),
which under a data charge is `m` read on the mask; and its divergence from the pricing output of
the lift at any share vector is finite. -/
theorem lift_law_divergence (s : V) (F : CostFamily V) (hF : F.HasSkeletonTicket)
    (hadm : G.IsAdmissibleGrammar s (F.charge G)) (m : G.ProdFun) (hm : G.IsShareVector m) :
    (∃ (hP : G.IsProperLaw (G.chart (F.charge G) m))
        (hQ : (BlockLift.liftGraph G ℬ).IsProperLaw
          (fun R e => Sum.elim (G.chart (F.charge G) m R) (fun _ => 0) e)),
      MeasureTheory.Measure.map (BlockLift.embed G ℬ (R := s)) (G.derivationMeasure _ hP s) =
        (BlockLift.liftGraph G ℬ).derivationMeasure _ hQ s) ∧
    ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
        Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
        isKeptSet_inherited G ℬ⟩).IsProperLaw
      (fun R e => Sum.elim (G.chart (F.charge G) m R) (fun _ => 0) e.1) ∧
    ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
        Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
        isKeptSet_inherited G ℬ⟩).IsPositiveLaw
      (fun R e => Sum.elim (G.chart (F.charge G) m R) (fun _ => 0) e.1) ∧
    ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
        Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
        isKeptSet_inherited G ℬ⟩).IsSubcriticalLaw
      (fun R e => Sum.elim (G.chart (F.charge G) m R) (fun _ => 0) e.1) ∧
    (∃! m' : ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
        Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
        isKeptSet_inherited G ℬ⟩).ProdFun,
      ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
          Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
          isKeptSet_inherited G ℬ⟩).IsShareVector
        m' ∧
      ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
          Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
          isKeptSet_inherited G ℬ⟩).chart
          ((BlockLift.liftGraph G ℬ).maskCharge (BlockLift.liftFamilyCharge G ℬ F) ⟨fun R =>
            Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
            isKeptSet_inherited G ℬ⟩) m' =
        fun R e => Sum.elim (G.chart (F.charge G) m R) (fun _ => 0) e.1) ∧
    (∀ φ : ℝ → ℕ → ℝ,
      (∀ (H : Skeleton V) (R : V) (p : H.Production R),
        F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)) →
      ((BlockLift.liftGraph G ℬ).maskSub ⟨fun R =>
          Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
          isKeptSet_inherited G ℬ⟩).chart
          ((BlockLift.liftGraph G ℬ).maskCharge (BlockLift.liftFamilyCharge G ℬ F) ⟨fun R =>
            Finset.univ.filter fun e : (BlockLift.liftGraph G ℬ).Production R => e.isLeft,
            isKeptSet_inherited G ℬ⟩)
          (fun R e => Sum.elim (m R) (fun _ => 0) e.1) =
        fun R e => Sum.elim (G.chart (F.charge G) m R) (fun _ => 0) e.1) ∧
    ∀ m' : (BlockLift.liftGraph G ℬ).ProdFun, (BlockLift.liftGraph G ℬ).IsShareVector m' →
      TreeTail.treeDivergenceTop (BlockLift.liftGraph G ℬ) s
          (fun R e => Sum.elim (G.chart (F.charge G) m R) (fun _ => 0) e)
          ((BlockLift.liftGraph G ℬ).chart (BlockLift.liftFamilyCharge G ℬ F) m') ≠ ⊤ := by
  obtain ⟨hBp, hBpos, hBsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have hl := liftGraph_isPreconditioned_productive G ℬ hadm.preconditioned
    hadm.productive
  have hLpos : ∀ R (e : (liftGraph G ℬ).Production R), 0 < liftFamilyCharge G ℬ F R e := by
    rw [liftFamilyCharge_eq]
    exact (hF.isAdmissibleGrammar hl.1 hl.2).charge_pos
  have hm1 := relabel_isProperLaw G (inheritedEquiv G ℬ) hBp
    (fun R e => Sum.elim (G.chart (F.charge G) m R) (fun _ => 0) e.1) (fun _ _ => rfl)
  have hm2 := relabel_isPositiveLaw G (inheritedEquiv G ℬ) hBpos
    (fun R e => Sum.elim (G.chart (F.charge G) m R) (fun _ => 0) e.1) (fun _ _ => rfl)
  have hm3 := relabel_isSubcriticalLaw G (inheritedEquiv G ℬ) (fun _ _ _ => rfl) hBsub
    (fun R e => Sum.elim (G.chart (F.charge G) m R) (fun _ => 0) e.1) (fun _ _ => rfl)
  have hm4 := relabel_existsUnique_chart_eq G (inheritedEquiv G ℬ) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (s := s) hadm.productive hBp hBpos hBsub
    (fun R e => Sum.elim (G.chart (F.charge G) m R) (fun _ => 0) e.1) (fun _ _ => rfl)
    ((liftGraph G ℬ).maskCharge (liftFamilyCharge G ℬ F) ⟨fun R =>
      Finset.univ.filter fun e : (liftGraph G ℬ).Production R => e.isLeft,
      isKeptSet_inherited G ℬ⟩)
    (fun R e => hLpos R e.1)
  set B := G.chart (F.charge G) m with hB
  set Q : (liftGraph G ℬ).ProdFun := fun R e => Sum.elim (B R) (fun _ => 0) e with hQdef
  have hQl : ∀ R (p : G.Production R), Q R (Sum.inl p) = B R p := fun _ _ => rfl
  have hQr : ∀ R (β : blocksAt G ℬ R), Q R (Sum.inr β) = 0 := fun _ _ => rfl
  have hsplit : ∀ R (f : (liftGraph G ℬ).Production R → ℝ),
      ∑ e, f e = ∑ p : G.Production R, f (Sum.inl p) + ∑ β : blocksAt G ℬ R, f (Sum.inr β) :=
    fun R f => Fintype.sum_sum_type f
  have hQp : (liftGraph G ℬ).IsProperLaw Q := by
    refine ⟨fun R e => ?_, fun R => ?_⟩
    · cases e with
      | inl p => exact (hBp.1 R p).trans_eq (hQl R p).symm
      | inr β => exact le_of_eq (hQr R β).symm
    · rw [hsplit]
      simp only [hQl, hQr, Finset.sum_const_zero, add_zero]
      exact hBp.2 R
  have hQsub : (liftGraph G ℬ).IsSubcriticalLaw Q := by
    have hmat : (liftGraph G ℬ).meanMatrix Q = G.meanMatrix B := by
      ext R S
      rw [meanMatrix_apply, meanMatrix_apply, hsplit]
      simp only [hQl, hQr, zero_mul, Finset.sum_const_zero, add_zero, liftGraph_mult_inl]
    unfold IsSubcriticalLaw
    rw [hmat]
    exact hBsub
  refine ⟨⟨hBp, hQp, ?_⟩, hm1, hm2, hm3, hm4, ?_, ?_⟩
  · -- the pushforward along the block-free embedding
    refine MeasureTheory.Measure.ext_of_singleton fun t => ?_
    rw [MeasureTheory.Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete),
      RootConditioning.derivationMeasure_singleton _ hQp hQsub]
    by_cases ht : IsBlockFree G ℬ t
    · have hpre : embed G ℬ ⁻¹' {t} = {unfold G ℬ t} := by
        ext ρ
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · rintro rfl
          exact (unfold_embed G ℬ ρ).symm
        · rintro rfl
          exact embed_unfold_of_isBlockFree G ℬ t ht
      rw [hpre, RootConditioning.derivationMeasure_singleton _ hBp hBsub]
      conv_rhs => rw [← embed_unfold_of_isBlockFree G ℬ t ht]
      rw [prob_embed_of_inl G ℬ B Q hQl]
    · have hpre : embed G ℬ ⁻¹' {t} = ∅ := by
        ext ρ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro rfl
        exact ht (isBlockFree_embed G ℬ ρ)
      rw [hpre, MeasureTheory.measure_empty, prob_eq_zero_of_not_isBlockFree G ℬ Q hQr t ht,
        ENNReal.ofReal_zero]
  · -- under a data charge the base shares price the mask
    intro φ hφ
    exact chart_relabel G (inheritedEquiv G ℬ) (fun _ _ _ => rfl) (F.charge G) m _ _ _
      (fun R q => by
        have h1 := congrFun (congrFun (liftFamilyCharge_eq G ℬ F) R) (Sum.inl q)
        have h2 := hφ (liftGraph G ℬ) R (Sum.inl q)
        have h3 := hφ G R q
        exact h1.trans (h2.trans h3.symm))
      (fun _ _ => rfl) (fun _ _ => rfl)
  · -- the divergence to the lifted law is finite
    intro m' hm'
    obtain ⟨hPp, hPpos, -⟩ := ChargedChartBijection.chart_mem hl.2 hLpos hm'
    rw [Ne, TreeTail.treeDivergenceTop_eq_top_iff hQp.1 hPpos s, not_not]
    have h1 := summable_prob_mul_log_ratio hQp hQsub hPpos s
    simp only [EntropyLedger.prob_eq_treeProb] at h1
    exact (h1.sub (TreeTail.summable_treeProb hQp.1 hQp.2 s)).add
      (TreeTail.summable_treeProb hPp.1 hPp.2 s)

end BlockLift

open MeasureTheory in
open scoped ENNReal in
/-- **The divergence of two derivation laws, on point masses.** For a proper subcritical law `Q`
and a proper, strictly positive, subcritical law `M`, the countable divergence of the point-mass
tables of the two derivation laws is finite and is the derivation divergence `treeDivergence`. -/
theorem Skeleton.discDiv_derivationMeasure_eq_ofReal {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q M : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQsub : G.IsSubcriticalLaw Q) (hM : G.IsProperLaw M) (hMpos : G.IsPositiveLaw M)
    (hMsub : G.IsSubcriticalLaw M) (s : V) : (InformationTheory.discDiv (fun τ
    ↦ (G.derivationMeasure Q hQ s : Set (G.Derivation s) → ENNReal) {τ}) fun τ ↦
    (G.derivationMeasure
    M hM s : Set (G.Derivation s) → ENNReal) {τ}) = ENNReal.ofReal
    (PricedGrammars.VisitKL.treeDivergence G s Q M) ∧
    (InformationTheory.discDiv (fun τ ↦ (G.derivationMeasure Q hQ s : Set
    (G.Derivation s) → ENNReal) {τ}) fun τ ↦ (G.derivationMeasure M hM s : Set (G.Derivation s)
    → ENNReal) {τ}) ≠ ⊤ := by
  have htop : InformationTheory.discDiv (fun τ => G.derivationMeasure Q hQ s {τ})
      (fun τ => G.derivationMeasure M hM s {τ}) = TreeTail.treeDivergenceTop G s Q M := by
    unfold InformationTheory.discDiv TreeTail.treeDivergenceTop
    refine tsum_congr fun τ => ?_
    beta_reduce
    rw [RootConditioning.derivationMeasure_singleton G hQ hQsub,
      RootConditioning.derivationMeasure_singleton G hM hMsub,
      ENNReal.toReal_ofReal (EntropyLedger.prob_nonneg hQ τ),
      ENNReal.toReal_ofReal (EntropyLedger.prob_nonneg hM τ), EntropyLedger.prob_eq_treeProb,
      EntropyLedger.prob_eq_treeProb]
  have hfin : TreeTail.treeDivergenceTop G s Q M ≠ ⊤ := by
    rw [Ne, TreeTail.treeDivergenceTop_eq_top_iff hQ.1 hMpos s, not_not]
    have h1 := summable_prob_mul_log_ratio hQ hQsub hMpos s
    simp only [EntropyLedger.prob_eq_treeProb] at h1
    exact (h1.sub (TreeTail.summable_treeProb hQ.1 hQ.2 s)).add
      (TreeTail.summable_treeProb hM.1 hM.2 s)
  have hreal : (TreeTail.treeDivergenceTop G s Q M).toReal = VisitKL.treeDivergence G s Q M := by
    rw [TreeTail.toReal_treeDivergenceTop hQ.1 hQ.2 hMpos s
      (TreeTail.summable_treeProb hM.1 hM.2 s) hfin]
    have h1 := tsum_prob_eq_one hQ hQsub s
    have h2 := tsum_prob_eq_one hM hMsub s
    simp only [EntropyLedger.prob_eq_treeProb] at h1 h2
    rw [h1, h2]
    ring
  rw [htop]
  exact ⟨by rw [← hreal, ENNReal.ofReal_toReal hfin], hfin⟩

end PricedGrammars
