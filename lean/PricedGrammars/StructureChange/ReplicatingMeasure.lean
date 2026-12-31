/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL
public import PricedGrammars.StructureChange.ChangeShares
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropy
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.ReplicatingDerivationCount
import PricedGrammars.StructureChange.ReplicatingPricing

/-!
# The replicated grammar: the share vector reproducing the base law, and the divergence of the
  law an annotation hands on

Let `G` be an admissible grammar at a charge `γ`, `m` a share vector of `G`, and `G^Φ` the
replicating duplication of `G` by nonempty finite value sets. Read the law `P = χ_γ(m)` of `G`
on `G^Φ` by giving every replica `⟨p, c⟩` the value `P(p) / n^Φ_p`, `n^Φ_p` the number of replicas
of `p`. This assignment `Q` is a proper, strictly positive and subcritical law on `G^Φ`, so at
every positive charge of `G^Φ` exactly one share vector prices to it: the chart's read-off of `Q`.
At the pulled-back charge this share vector is the refined shares of `m`
(`GrammarCoarsening.Coarsening.tiedShareLift`: each replica takes its production's share divided by
its replica count, rescaled to the copy's production count).

With a single value at the start `s`, whatever share vector `m'` of `G^Φ` is handed on, and at
whatever positive charge `γ'` of `G^Φ`, the visit-weighted divergence from the start copy of the
law `χ_{γ'}(m')` from `Q` is zero exactly when the two laws agree, and that happens exactly when
`m'` is the chart's read-off of `Q`. The KEEP vector the annotation offers, priced at the
pulled-back charge, has divergence zero.

## Main results

* `ReplicatingMeasure.replicate_measure_chart` — for an admissible `G` at `γ` and a share vector
  `m`: `Q` is proper, strictly positive and subcritical, the chart's read-off of `Q` is the unique
  share vector pricing to it at every positive charge, and at the pulled-back charge it is the
  refined shares of `m`.
* `DivergenceRigidity.replicate_treeDivergence_eq_zero_iff` — with a single value at the start,
  at every positive charge of `G^Φ` the visit-weighted divergence from the start copy of the
  equal-share law from `Q` is zero exactly when the two laws are equal.
* `DivergenceRigidity.replicate_treeDivergence_policy` — with a single value at the start: at every
  positive charge `γ'` and every share vector `m'` of `G^Φ`, divergence zero iff `χ_{γ'}(m') = Q`
  iff `m' = chartInv γ' Q`; and the annotation's offer along `eraseCoarsening` at the pulled-back
  charge hands on, under the KEEP policy, a vector whose law at that charge has divergence zero.

## Modeling decisions

* **The law is a hypothesis on an arbitrary `Q`.** No production function of `G^Φ` is built from
  probabilities; `Q` is any assignment equal to `χ_γ(m) / n^Φ` replica by replica.
* **The divergence is `VisitKL.treeDivergence` from the start copy `⟨s, j⟩`**, the law at the
  handed-on vector in the first argument. A single value at the start (`Subsingleton (Φ s)`) makes
  the start copy the only start, so that the divergence there sees every copy.
* **A policy's vector is read as an arbitrary share vector `m'` of `G^Φ`** at an arbitrary
  positive charge `γ'`; the KEEP clause is the vector `handOn … .keep` of the annotation's offer
  `Coarsening.shareRules` along `ReplicatingAnnotation.eraseCoarsening` at the pulled-back charge.

## Scope

* The divergence results need the start to carry a single value. With several values at the start
  the copies other than the root copy need not be reachable from it, and a zero divergence from one
  copy is not claimed to force the laws to agree; the base grammar of a counterexample is
  `ReplicatingDivergenceWitness.divGraph`, and the counterexample itself is not proved here.
* Only the KEEP policy is shown to have divergence zero; for another policy the first clause says
  only that its divergence is zero exactly when its vector is the chart's read-off of `Q`.
* The divergence is read only through its vanishing: nothing is said about the size of a nonzero
  divergence, and no value of it is computed.
-/

@[expose] public section
section ReplicaChartInverse

open scoped BigOperators

namespace PricedGrammars

namespace ReplicatingMeasure

open Skeleton ReplicatingDuplication ReplicatingAnnotation GrammarCoarsening
open ReplicatingPricing ReplicatingLaw ReplicatingDerivationCount ChargedChartBijection

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The share vector at which the replicated grammar reproduces the base law.** On an admissible
grammar `G` at charge `γ`, with a share vector `m`, the base law `χ_γ(m)` read on the replicating
duplication `G^Φ` replica by replica (`Q = χ_γ(m) / n^Φ`, `n^Φ` the number of replicas of a
production) is proper, strictly positive and subcritical; at every positive charge `γ'` of `G^Φ` the
chart's read-off of `Q` is a share vector pricing to `Q`, and the only one; and at the pulled-back
charge that read-off is the refined shares of `m`. -/
theorem replicate_measure_chart (G : Skeleton V) (s : V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (Q : (replicateGraph G Φ).ProdFun)
    (hQ : ∀ (R : V) (jj : Φ R) (p : G.Production R) (c : ValueTuple G Φ p),
      Q ⟨R, jj⟩ ⟨p, c⟩ =
        G.chart γ m R p / ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ)) :
    ((replicateGraph G Φ).IsProperLaw Q ∧
      (replicateGraph G Φ).IsPositiveLaw Q ∧
      (replicateGraph G Φ).IsSubcriticalLaw Q) ∧
    (∀ γ' : (replicateGraph G Φ).ProdFun,
      (replicateGraph G Φ).IsPositiveCharge γ' →
        (replicateGraph G Φ).IsShareVector ((replicateGraph G Φ).chartInv γ' Q) ∧
          (replicateGraph G Φ).chart γ' ((replicateGraph G Φ).chartInv γ' Q) = Q ∧
          ∀ m' : (replicateGraph G Φ).ProdFun,
            (replicateGraph G Φ).IsShareVector m' →
            (replicateGraph G Φ).chart γ' m' = Q →
              m' = (replicateGraph G Φ).chartInv γ' Q) ∧
    (replicateGraph G Φ).chartInv ((eraseCoarsening G Φ).pullProdFun γ) Q =
      (eraseCoarsening G Φ).tiedShareLift m := by
  have hQ' : IsReplicaLaw G Φ (G.chart γ m) Q := hQ
  obtain ⟨hP, hPos, hSub⟩ := chart_mem hadm.productive hadm.charge_pos hm
  have hQp := isProperLaw_replica hQ' hP
  have hQpos := isPositiveLaw_replica hQ' hPos
  have hQsub := isSubcriticalLaw_replica hQ' hP.1 hSub
  have hpr := productive_replicate G Φ hadm.productive
  refine ⟨⟨hQp, hQpos, hQsub⟩, fun γ' hγ' => ⟨isShareVector_chartInv hγ' hQp hQpos hQsub,
    chart_chartInv hγ' hQp hQpos hQsub,
    fun m' hm' h => ImportedLaw.eq_chartInv_of_chart_eq hpr hγ' hm' h⟩, ?_⟩
  have hγp : (replicateGraph G Φ).IsPositiveCharge ((eraseCoarsening G Φ).pullProdFun γ) :=
    fun x e => hadm.charge_pos x.1 e.1
  have hchart : (replicateGraph G Φ).chart ((eraseCoarsening G Φ).pullProdFun γ)
      ((eraseCoarsening G Φ).tiedShareLift m) = Q := by
    funext x e
    obtain ⟨R, jj⟩ := x
    obtain ⟨p, c⟩ := e
    exact (chart_replicate G Φ γ m R jj p c).trans (hQ R jj p c).symm
  exact (ImportedLaw.eq_chartInv_of_chart_eq hpr hγp
    ((eraseCoarsening G Φ).isShareVector_tiedShareLift (eraseCoarsening_emap_surjective G Φ) hm)
    hchart).symm

end ReplicatingMeasure

namespace DivergenceRigidity

open Skeleton ReplicatingDuplication ReplicatingAnnotation ReplicatingDerivationCount
open ChargedChartBijection

section Replicate

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **What the annotation moved, measured.** On an admissible grammar `G` at charge `γ` with a share
vector `m`, a single value at the start `s`, and the base law `χ_γ(m)` read on the replicating
duplication `G^Φ` replica by replica as `Q`, each replica of a production `p` having the value of
`p` divided by its number of replicas: at every positive charge `γ'` of `G^Φ`, the visit-weighted
divergence from `⟨s, j⟩` of the equal-share law `χ_{γ'}(𝟙)` from `Q` is zero exactly when the two
laws are equal. -/
theorem replicate_treeDivergence_eq_zero_iff (G : Skeleton V) (s : V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] [Subsingleton (Φ s)]
    (j : Φ s) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (Q : (replicateGraph G Φ).ProdFun)
    (hQ : ∀ (R : V) (jj : Φ R) (p : G.Production R) (c : ValueTuple G Φ p),
      Q ⟨R, jj⟩ ⟨p, c⟩ =
        G.chart γ m R p / ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ)) :
    ∀ γ' : (replicateGraph G Φ).ProdFun,
      (replicateGraph G Φ).IsPositiveCharge γ' →
        (VisitKL.treeDivergence (replicateGraph G Φ) ⟨s, j⟩
            ((replicateGraph G Φ).chart γ' (replicateGraph G Φ).equalShares) Q = 0 ↔
          (replicateGraph G Φ).chart γ' (replicateGraph G Φ).equalShares = Q) := by
  intro γ' hγ'
  obtain ⟨⟨hQp, hQpos, _⟩, _⟩ := ReplicatingMeasure.replicate_measure_chart G s Φ γ m hadm hm Q hQ
  obtain ⟨hA, hApos, hAsub⟩ := chart_mem
    (productive_replicate G Φ hadm.productive) hγ' isShareVector_equalShares
  exact treeDivergence_eq_zero_iff (replicate_isPreconditioned G s Φ j hadm.preconditioned)
    hA hApos hAsub hQp hQpos

end Replicate

end DivergenceRigidity

end PricedGrammars

end ReplicaChartInverse

section HandedOnDivergence

open scoped BigOperators

namespace PricedGrammars

namespace DivergenceRigidity

open Skeleton ReplicatingDuplication ReplicatingAnnotation ReplicatingDerivationCount
open ChargedChartBijection GrammarCoarsening ReplicatingPricing

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The divergence of a handed-on law from the law-keeping law.** On an admissible grammar `G` at
charge `γ` with a share vector `m`, a single value at the start `s`, and the base law `χ_γ(m)` read
on the replicating duplication `G^Φ` replica by replica as `Q`, each replica of a production `p`
having the value of `p` divided by its number of replicas: at every positive charge `γ'` and every
share vector `m'` of `G^Φ`, the visit-weighted divergence from `⟨s, j⟩` of `χ_{γ'}(m')` from `Q` is
zero exactly when `χ_{γ'}(m') = Q`, which holds exactly when `m'` is the chart's read-off of `Q`;
and the KEEP vector of the annotation's offer at the pulled-back charge prices to a law at
divergence zero from `Q`. -/
theorem replicate_treeDivergence_policy (G : Skeleton V) (s : V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] [Subsingleton (Φ s)]
    (j : Φ s) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (Q : (replicateGraph G Φ).ProdFun)
    (hQ : ∀ (R : V) (jj : Φ R) (p : G.Production R) (c : ValueTuple G Φ p),
      Q ⟨R, jj⟩ ⟨p, c⟩ =
        G.chart γ m R p / ((∏ S : V, Fintype.card (Φ S) ^ G.mult R p S : ℕ) : ℝ)) :
    (∀ γ' : (replicateGraph G Φ).ProdFun,
      (replicateGraph G Φ).IsPositiveCharge γ' →
      ∀ m' : (replicateGraph G Φ).ProdFun,
        (replicateGraph G Φ).IsShareVector m' →
        (VisitKL.treeDivergence (replicateGraph G Φ) ⟨s, j⟩
            ((replicateGraph G Φ).chart γ' m') Q = 0 ↔
          (replicateGraph G Φ).chart γ' m' = Q) ∧
        ((replicateGraph G Φ).chart γ' m' = Q ↔
          m' = (replicateGraph G Φ).chartInv γ' Q)) ∧
    ∃ k : (replicateGraph G Φ).ProdFun,
      handOn ((eraseCoarsening G Φ).shareRules
          ((eraseCoarsening G Φ).pullProdFun γ) γ m) .keep = some k ∧
      VisitKL.treeDivergence (replicateGraph G Φ) ⟨s, j⟩
          ((replicateGraph G Φ).chart ((eraseCoarsening G Φ).pullProdFun γ) k) Q = 0 := by
  obtain ⟨⟨hQp, hQpos, _⟩, hinv, _⟩ :=
    ReplicatingMeasure.replicate_measure_chart G s Φ γ m hadm hm Q hQ
  refine ⟨fun γ' hγ' m' hm' => ⟨?_, ?_⟩, (eraseCoarsening G Φ).tiedShareLift m,
    handOn_keep_some _ (Coarsening.shareRules_keep _ _ _ _), ?_⟩
  · obtain ⟨hA, hApos, hAsub⟩ := chart_mem
      (productive_replicate G Φ hadm.productive) hγ' hm'
    exact treeDivergence_eq_zero_iff (replicate_isPreconditioned G s Φ j hadm.preconditioned)
      hA hApos hAsub hQp hQpos
  · refine ⟨(hinv γ' hγ').2.2 m' hm', fun h => ?_⟩
    rw [h]
    exact (hinv γ' hγ').2.1
  · have hchart : (replicateGraph G Φ).chart ((eraseCoarsening G Φ).pullProdFun γ)
        ((eraseCoarsening G Φ).tiedShareLift m) = Q := by
      funext x e
      obtain ⟨R, jj⟩ := x
      obtain ⟨p, c⟩ := e
      exact (chart_replicate G Φ γ m R jj p c).trans (hQ R jj p c).symm
    rw [hchart]
    exact VisitKL.treeDivergence_self _ _ _

end DivergenceRigidity

end PricedGrammars

end HandedOnDivergence
