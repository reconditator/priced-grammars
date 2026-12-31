/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Moments.Variance
public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Estimation.ShareScore
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.Collision.ProgenyTail
import PricedGrammars.DerivationLaw.Moments.AccumulatedRewardMoments
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Pooling matters: a grammar on which the average of per-tree ratios has a wrong limit

On the one-rule skeleton `A → ε | ⟨A⟩⟨A⟩` at the unit charge and the shares `m_true = (0.56, 1.44)`,
the solved charge is `Γ̄_true = 5/2` and the output is `(7/10, 3/10)`. Averaging the per-tree
subtree charge ratio over independent draws does not estimate `Γ̄_true`: the per-tree ratio is at
most the tree's own accumulated charge, whose mean is `Γ̄_true`, and strictly smaller on the
three-node derivation, so the average converges almost surely to a limit different from `Γ̄_true`
(only `L ≠ Γ̄_true` is stated, not `L < Γ̄_true`). The estimate that pools numerator and denominator
over the corpus before dividing is consistent (`Skeleton.pooled_strong_consistency`, which is
another module's).

## Main results

* `Skeleton.Corpus.unweighted_single_pooledCharge` — the pooled subtree charge of a
  one-derivation corpus is its fringe total over its number of visits.
* `Skeleton.Corpus.unweighted_single_pooledCharge_le` — it is at most the derivation's
  accumulated charge.
* `PooledWitness.truthShares`, `PooledWitness.chargedLfp_truthShares`,
  `PooledWitness.chart_truthShares` — the data of the example.
* `PooledWitness.leafTree`, `PooledWitness.cherryTree` and their statistics.
* `PooledWitness.perTree_ratio_average` — the almost-sure limit of the per-tree average differs
  from `Γ̄_true`.

## Modeling decisions

* **The skeleton is the one-rule branching skeleton** at the unit charge.
* **The limit is not computed.** Only `L ≠ Γ̄_true` is proved, through the
  strict pathwise bound on one derivation of positive probability.

## Scope

One skeleton, one charge, one share vector: a witness that the average of per-tree ratios is not
the pooled estimator, not a general bias formula.

## Tags

witness
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The pooled subtree charge of a one-derivation corpus** is the ratio of the fringe total of
the accumulated charge to the number of visits, on a grammar. -/
theorem Corpus.unweighted_single_pooledCharge {s : V} (w : G.Derivation s)
    (γ : G.ProdFun) (S : V) :
    (Corpus.unweighted ![w]).pooledCharge γ S =
      (derivFringeTotal (G.accumulatedCharge γ) S w).toReal / (derivVisits G w S).toReal := by
  rw [Corpus.pooledCharge_apply, Corpus.subtreeCharge_apply, Corpus.ruleCount_apply]
  simp only [Corpus.count_apply]
  change (∑ i : Fin 1, 1 * (derivFringeTotal (G.accumulatedCharge γ) S (![w] i)).toReal) /
    ∑ p : G.Production S, ∑ i : Fin 1, 1 * (derivProductionCount G p (![w] i)).toReal = _
  simp only [Fin.sum_univ_one, one_mul, Matrix.cons_val_zero]
  rw [← ENNReal.toReal_sum fun p _ => CountFlow.derivProductionCount_ne_top G p w,
    CountFlow.sum_derivProductionCount_eq_derivVisits G w]

/-- **The pooled subtree charge of a one-derivation corpus is at most its accumulated charge**, at
the root of the derivation, on a grammar. -/
theorem Corpus.unweighted_single_pooledCharge_le {s : V} (w : G.Derivation s)
    (γ : G.ProdFun) :
    (Corpus.unweighted ![w]).pooledCharge γ s ≤ (G.accumulatedCharge γ s w).toReal := by
  rw [Corpus.unweighted_single_pooledCharge]
  have hA : G.accumulatedCharge γ s w ≠ ⊤ := by
    rw [accumulatedCharge_apply, AccumulatedRewardMoments.derivTotalStat_eq_derivAccum]
    exact derivAccum_ne_top (fun _ _ => ENNReal.ofReal_ne_top) w
  have hv1 : 1 ≤ derivVisits G w s := by
    rw [CountFlow.derivVisits_eq_single_add_productionCount, if_pos rfl]
    exact le_self_add
  have hvt := CountFlow.derivVisits_ne_top G w s
  have hvpos : 0 < (derivVisits G w s).toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le one_pos hv1)) hvt
  have hle : derivFringeTotal (G.accumulatedCharge γ) s w ≤
      derivVisits G w s * G.accumulatedCharge γ s w := by
    rw [accumulatedCharge_eq_derivAccum]
    exact derivFringeTotal_le_visits_mul_derivAccum (chargeStat γ) (fun _ _ => le_rfl) s w
  have hle' := ENNReal.toReal_mono (ENNReal.mul_ne_top hvt hA) hle
  rw [ENNReal.toReal_mul] at hle'
  rw [div_le_iff₀ hvpos]
  linarith [mul_comm (derivVisits G w s).toReal (G.accumulatedCharge γ s w).toReal]

end Skeleton

namespace PooledWitness

open Skeleton BranchingDivergence DerivationLaw

/-- **The truth shares** `m_true = (0.56, 1.44)` on the one-rule skeleton `A → ⟨A⟩⟨A⟩ | ε`: share
`1.44` at the branching production `true`, `0.56` at the terminating production `false`. -/
noncomputable def truthShares : treeSkeleton.ProdFun :=
  fun _ p => cond (show Bool from p) (1.44 : ℝ) 0.56

/-- The truth shares form a share vector of the one-rule skeleton. -/
theorem isShareVector_truthShares : treeSkeleton.IsShareVector truthShares := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · cases p <;> norm_num [truthShares]
  · cases R
    rw [treeSkeleton_n]
    change ∑ p : Bool, cond p (1.44 : ℝ) 0.56 = ((2 : ℕ) : ℝ)
    rw [Fintype.sum_bool]
    norm_num

/-- The one-rule skeleton is admissible at the unit charge from its rule. -/
theorem isAdmissibleGrammar_unitCharge :
    treeSkeleton.IsAdmissibleGrammar () treeSkeleton.unitCharge where
  preconditioned R := by cases R; exact CountFlow.UsedReaches.refl
  productive R := by
    cases R
    exact IsProductive.step (R := ()) false fun S h =>
      absurd (show treeSkeleton.mult () false S = 0 from rfl) h
  activeCharge _ _ _ := one_pos

/-- The charged operator of the one-rule skeleton at the unit charge and the truth shares takes the
state `x` to `2/(0.56 + 1.44·(1 + 2x)⁻¹)`. -/
theorem chargedPhiAtShares_truthShares (x : ℝ) :
    treeSkeleton.chargedPhiAtShares treeSkeleton.unitCharge truthShares (fun _ => x) ()
      = 2 / (0.56 + 1.44 * (1 + 2 * x)⁻¹) := by
  change ((treeSkeleton.n () : ℝ) /
    ∑ p : Bool, truthShares () p *
      (treeSkeleton.prodCharge treeSkeleton.unitCharge (fun _ => x) (R := ()) p)⁻¹) = _
  rw [treeSkeleton_n, Fintype.sum_bool]
  simp only [truthShares, prodCharge_eq, cond_true, cond_false, if_true]
  norm_num
  ring

/-- **The solved charge at the truth shares is `5/2`**, on the one-rule skeleton at the unit charge.
-/
theorem chargedLfp_truthShares :
    treeSkeleton.chargedLfp treeSkeleton.unitCharge truthShares = fun _ => 5 / 2 := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
      _ => one_pos)
    isShareVector_truthShares.1 ⟨fun _ => by norm_num, fun R => ?_⟩
  cases R
  change treeSkeleton.chargedPhiAtShares treeSkeleton.unitCharge truthShares (fun _ =>
      5 / 2) () = 5 / 2
  rw [chargedPhiAtShares_truthShares]
  norm_num

/-- **The chart at the truth shares**: on the one-rule skeleton at the unit charge the output is
`7/10` at the terminating production and `3/10` at the branching one. -/
theorem chart_truthShares :
    treeSkeleton.chart treeSkeleton.unitCharge truthShares () false = 7 / 10 ∧
      treeSkeleton.chart treeSkeleton.unitCharge truthShares () true = 3 / 10 := by
  rw [chart_eq, chargedLfp_truthShares]
  constructor
  · change truthShares () false * (5 / 2) / ((treeSkeleton.n () : ℝ) *
      treeSkeleton.prodCharge treeSkeleton.unitCharge (fun _ => (5 / 2 : ℝ)) (R := ()) false) = _
    rw [prodCharge_eq, treeSkeleton_n]
    norm_num [truthShares]
  · change truthShares () true * (5 / 2) / ((treeSkeleton.n () : ℝ) *
      treeSkeleton.prodCharge treeSkeleton.unitCharge (fun _ => (5 / 2 : ℝ)) (R := ()) true) = _
    rw [prodCharge_eq, treeSkeleton_n]
    norm_num [truthShares]

/-- A sum over the offspring of the branching production of the one-rule skeleton has two terms. -/
theorem sum_offspring_true {M : Type*} [AddCommMonoid M]
    (f : (Σ U : Unit, Fin (treeSkeleton.mult () true U)) → M) :
    ∑ c, f c = f ⟨(), ⟨0, by decide⟩⟩ + f ⟨(), ⟨1, by decide⟩⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_unique]
  exact Fin.sum_univ_two (fun i : Fin 2 => f ⟨(), i⟩)

/-- The one-node derivation `A → ε` of the one-rule skeleton. -/
def leafTree : treeSkeleton.Derivation () :=
  .node (R := ()) false fun _ i => (Nat.not_lt_zero _ (show (i : ℕ) < 0 from i.isLt)).elim

/-- The three-node derivation `A → ⟨A⟩⟨A⟩` of the one-rule skeleton, with two terminating children.
-/
def cherryTree : treeSkeleton.Derivation () :=
  .node (R := ()) true fun U _ => match U with | () => leafTree

/-- The accumulated unit charge of the one-node derivation of the one-rule skeleton is `1`. -/
theorem accumulatedCharge_leafTree :
    treeSkeleton.accumulatedCharge treeSkeleton.unitCharge () leafTree = 1 := by
  rw [accumulatedCharge_eq_derivAccum]
  simp [leafTree, derivAccum, chargeStat, unitCharge,
    (show ∀ f : (Σ U : Unit, Fin (treeSkeleton.mult () false U)) → ℝ≥0∞, ∑ c, f c = 0 from
      fun _ => rfl)]

/-- The accumulated unit charge of the three-node derivation of the one-rule skeleton is `3`. -/
theorem accumulatedCharge_cherryTree :
    treeSkeleton.accumulatedCharge treeSkeleton.unitCharge () cherryTree = 3 := by
  rw [accumulatedCharge_eq_derivAccum]
  simp [cherryTree, leafTree, derivAccum, chargeStat, unitCharge,
    (show ∀ f : (Σ U : Unit, Fin (treeSkeleton.mult () false U)) → ℝ≥0∞, ∑ c, f c = 0 from
      fun _ => rfl)]
  norm_num

/-- The pooled subtree charge of the one-derivation corpus of the three-node derivation of the
one-rule skeleton is `5/3` at the unit charge (subtree charges `3, 1, 1` over three visits). -/
theorem pooledCharge_cherryTree :
    (Corpus.unweighted ![cherryTree]).pooledCharge treeSkeleton.unitCharge () = 5 / 3 := by
  rw [Corpus.unweighted_single_pooledCharge]
  have hl : derivVisits treeSkeleton leafTree () = 1 := by
    rw [leafTree]
    erw [CountFlow.derivVisits_node]
    rw [(show ∀ f : (Σ U : Unit, Fin (treeSkeleton.mult () false U)) → ℝ≥0∞, ∑ c, f c = 0 from
      fun _ => rfl), if_pos rfl, add_zero]
  have hv : derivVisits treeSkeleton cherryTree () = 3 := by
    rw [cherryTree]
    erw [CountFlow.derivVisits_node]
    rw [sum_offspring_true, if_pos rfl]
    change 1 + (derivVisits treeSkeleton leafTree () + derivVisits treeSkeleton leafTree ()) = 3
    rw [hl]
    norm_num
  have hf : derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) ()
      cherryTree = 5 := by
    have hl : derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) ()
        leafTree = 1 := by
      rw [leafTree]
      erw [derivFringeTotal_node]
      rw [(show ∀ f : (Σ U : Unit, Fin (treeSkeleton.mult () false U)) → ℝ≥0∞, ∑ c, f c = 0 from
      fun _ => rfl), if_pos rfl, add_zero, ← leafTree, accumulatedCharge_leafTree]
    rw [cherryTree]
    erw [derivFringeTotal_node]
    rw [sum_offspring_true, if_pos rfl, ← cherryTree, accumulatedCharge_cherryTree]
    change 3 + (derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) ()
      leafTree + derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) ()
      leafTree) = 5
    rw [hl]
    norm_num
  rw [hv, hf]
  norm_num

/-- **Pooling matters.** On the one-rule skeleton `A → ε | ⟨A⟩⟨A⟩` at the unit charge and the truth
shares `m_true = (0.56, 1.44)`: the solved charge is `Γ̄_true = 5/2` and the output is
`(7/10, 3/10)`; yet, for independent draws from the law at `m_true`, the average over the first `n`
draws of the per-tree pooled subtree charge converges almost surely to a limit `L` different from
`Γ̄_true` (by way of: the per-tree ratio is at most the tree's own accumulated charge, whose mean
is `Γ̄_true`, and strictly below it on the three-node derivation; `L < Γ̄_true` is not stated). -/
theorem perTree_ratio_average {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → treeSkeleton.Derivation ())
    (hdata : treeSkeleton.IsDataSample P τ
      (treeSkeleton.shareLaw false treeSkeleton.unitCharge truthShares ())) :
    treeSkeleton.chargedLfp treeSkeleton.unitCharge truthShares () = 5 / 2 ∧
    treeSkeleton.chart treeSkeleton.unitCharge truthShares () false = 7 / 10 ∧
    treeSkeleton.chart treeSkeleton.unitCharge truthShares () true = 3 / 10 ∧
    ∃ L : ℝ, L ≠ 5 / 2 ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
          (Corpus.unweighted ![τ i ω]).pooledCharge treeSkeleton.unitCharge ()) / n)
        atTop (𝓝 L) := by
  refine ⟨congrFun chargedLfp_truthShares (), chart_truthShares.1, chart_truthShares.2, ?_⟩
  have hadm := isAdmissibleGrammar_unitCharge
  have hm := isShareVector_truthShares
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm false hm
  have hL := isSubcritical_lawOf_drawnChart hadm false hm
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm false hm hdata
  set μ := derivPMF (ResidualLedger.lawOf treeSkeleton
    (treeSkeleton.drawnChart false treeSkeleton.unitCharge truthShares)) hL () with hμ
  set χ : treeSkeleton.Derivation () → ℝ≥0∞ := fun w =>
    ENNReal.ofReal ((Corpus.unweighted ![w]).pooledCharge treeSkeleton.unitCharge ()) with hχ
  set A : treeSkeleton.Derivation () → ℝ≥0∞ :=
    fun w => treeSkeleton.accumulatedCharge treeSkeleton.unitCharge () w with hA
  have hAtop : ∀ w, A w ≠ ⊤ := fun w => by
    rw [hA, accumulatedCharge_eq_derivAccum]
    exact derivAccum_ne_top (fun _ _ => ENNReal.ofReal_ne_top) w
  have hχA : ∀ w, χ w ≤ A w := fun w =>
    (ENNReal.ofReal_le_iff_le_toReal (hAtop w)).mpr
      (Corpus.unweighted_single_pooledCharge_le w _)
  have hEA : PMF.expect μ A = ENNReal.ofReal (5 / 2) := by
    have h1 := treeSkeleton.lintegral_accumulatedCharge_eq_expectedCharge
      (γ := treeSkeleton.unitCharge) (fun _ _ => zero_le_one) hQ hsub ()
    rw [hμ, ← PMF.lintegral_toMeasure,
      ← treeSkeleton.derivationMeasure_eq_toMeasure_derivPMF hQ hsub, hA, h1]
    change ENNReal.ofReal (treeSkeleton.expectedCharge treeSkeleton.unitCharge
      (treeSkeleton.chart treeSkeleton.unitCharge truthShares) ()) = _
    rw [treeSkeleton.expectedCharge_chart hadm.productive
        hadm.charge_pos hm,
      chargedLfp_truthShares]
  have hμc : μ cherryTree ≠ 0 := by
    rw [hμ, derivPMF_apply]
    exact DerivationLaw.forall_weight_ne_zero_of_pos _ _ hpos (fun R => hQ.2 R) cherryTree
  have hχc : χ cherryTree < A cherryTree := by
    change ENNReal.ofReal ((Corpus.unweighted ![cherryTree]).pooledCharge
      treeSkeleton.unitCharge ()) < treeSkeleton.accumulatedCharge treeSkeleton.unitCharge ()
        cherryTree
    rw [pooledCharge_cherryTree, accumulatedCharge_cherryTree]
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (by norm_num)]
    norm_num
  have hlt : PMF.expect μ χ < PMF.expect μ A := by
    rw [PMF.expect_def, PMF.expect_def]
    refine ENNReal.tsum_lt_tsum (i := cherryTree) ?_ (fun w => mul_le_mul_right (hχA w) _)
      (ENNReal.mul_lt_mul_right hμc (PMF.apply_ne_top μ _) hχc)
    refine ne_top_of_le_ne_top (b := ∑' w, μ w * A w) ?_
      (ENNReal.tsum_le_tsum fun w => mul_le_mul_right (hχA w) _)
    rw [← PMF.expect_def, hEA]
    exact ENNReal.ofReal_ne_top
  have hfin : PMF.expect μ χ ≠ ⊤ := ne_top_of_lt (hlt.trans_le (le_of_eq hEA) |>.trans
    ENNReal.ofReal_lt_top)
  refine ⟨(PMF.expect μ χ).toReal, ?_, ?_⟩
  · have h := (ENNReal.toReal_lt_toReal hfin (by rw [hEA]; exact ENNReal.ofReal_ne_top)).mpr hlt
    rw [hEA, ENNReal.toReal_ofReal (by norm_num)] at h
    exact h.ne
  · filter_upwards [tendsto_derivStat_ae μ τ hlaw hind χ hfin] with ω hω
    refine hω.congr fun n => ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal
      (Corpus.pooledCharge_nonneg _ _ _)

end PooledWitness

end PricedGrammars
