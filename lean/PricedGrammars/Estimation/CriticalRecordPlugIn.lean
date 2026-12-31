/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PricedSkeletonRounds
public import PricedGrammars.Pricing.MaximalCriticalComponent
import PricedGrammars.DerivationLaw.Visitation.ProductionCoverage
import PricedGrammars.Estimation.FinishedRecords
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.RuleCountStrongLaw
import PricedGrammars.Estimation.ShareAtCountsClosed
import PricedGrammars.Estimation.SizeTargetFit
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CriticalTiltWall
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.LocalReadOffLimits
import PricedGrammars.Pricing.ReducibleWallHull
import PricedGrammars.Pricing.ShareBox
import PricedGrammars.Pricing.WallDirections
import PricedGrammars.Sweep.CutSkeletonLaw

/-!
# The plug-in estimate along the records of a law given finishing

Let `Q` be a proper, strictly positive law on an admissible grammar. Its start finishes with
positive probability `q_s`; let the records be independent draws of `Q`'s derivation law given
that the derivation finishes: each derivation `τ` from `s` has mass `Q(τ)/q_s`. Its rows given
finishing, `Q_fin = extinctionDualRows Q`, are proper and strictly positive, and may be critical
(a cyclic component of block radius one), in which case no share vector prices them
(`Skeleton.drawnChart_ne_of_componentRadius_eq_one`). This module follows the plug-in estimate
of the first `n` records, on either arm, as `n → ∞`.

## Main results

* `Skeleton.plugIn_finished_records_limits` — with a share vector as base shares, almost surely: the
  re-priced output of the plug-in (the count ratios) converges row by row to `Q_fin`; at a rule from
  which no cyclic component of block radius one under `Q_fin` is reachable, the plug-in converges to
  the chart's read-off of `Q_fin` there; at a rule for which exactly one such component `C` is
  maximal, it converges to the wall share `n_R·Q_fin(p|R)·(Σ_S c_p(S)·y(S))/y(R)` in every wall
  direction `y`; at the rules of such a component it converges to the size-biased share vector
  `m^sb_C(Q_fin)`; and every cluster point of the plug-in is a closed share vector.

## Modeling decisions

* The records' law is `Skeleton.finishedRecordLaw`, the sum of the point masses `Q(τ)/q_s`; the data
  model is `Skeleton.IsDataSample`; the plug-in of the first `n` records at an outcome `ω` is
  `Skeleton.plugInAlong`, unweighted, on the cut arm the plug-in of the cut skeleton.
* Components, reachability and block radii are those of the skeleton chosen by the cut flag. "No
  critical component reachable" is the negation of `Skeleton.ReachesCritical`; "exactly one maximal
  critical component" is `Skeleton.IsUniqueMaximalCritical`; a wall direction is
  `Skeleton.IsWallDirection` and the wall share `Skeleton.wallShare`.
* The read-off of `Q_fin` where no critical component is reachable is
  `(G.cutIf cut).chartInv γ Q_fin`, its Neumann series summed coordinate by coordinate.
* The route: the per-rule strong law `Skeleton.ae_tendsto_ofSeq_count_div_ruleCount` (no finite
  mean needed) gives the count ratios; eventually they are strictly positive, so the plug-in is a
  share vector read off its output, which is proper and subcritical; the limits along any approach
  by such rows are those of `Pricing/LocalReadOffLimits.lean` and
  `Pricing/ReducibleWallHull.lean`. The spectral radius of `Q_fin` is at most one because it is a
  limit of these outputs. Nothing here forms or edits a row; the outputs are measured.

## Scope

* At a rule for which two or more critical components are maximal, only the closed-share property
  of the cluster points is proved. Convergence can fail there: on one grammar with two such
  components the plug-in shares at the start rule almost surely have no limit
  (`PricedGrammars.PlugInOscillationWitness.ae_not_tendsto_plugIn_finished_records`).
* Neither `q_s < 1` nor the presence of a critical component is assumed: when `Q_fin` is
  subcritical every rule falls under the second clause.
* No rate of convergence is given; the corpus is unweighted.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The plug-in along the records of a law given finishing.** At an admissible grammar, on either
arm, for a proper strictly positive law `Q` and a share vector `m⁰` as base, along independent
records of `Q` given finishing, almost surely: the re-priced output of the plug-in converges row by
row to `Q_fin`, the rows of `Q` given finishing (`extinctionDualRows Q`); the plug-in converges to
the read-off of `Q_fin` at every rule from which no critical component of `Q_fin` is reachable, to
the wall share at every rule with exactly one maximal critical component (in every wall direction),
and to the size-biased share vector `m^sb_C(Q_fin)` at the rules of a critical component `C`; and
its cluster points are closed share vectors. -/
theorem plugIn_finished_records_limits {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τ : ℕ → Ω → G.Derivation s)
    (hdata : G.IsDataSample P τ (finishedRecordLaw G Q s)) :
    ∀ᵐ ω ∂P,
      -- the re-priced output of the estimate tends to `Q_fin`
      (∀ R (p : G.Production R),
        Tendsto (fun n => (G.cutIf cut).repricedOutput γ (plugInAlong cut G γ m0 τ ω n) R p) atTop
          (𝓝 (G.extinctionDualRows Q R p))) ∧
      -- at a rule that reaches no critical component: the read-off of `Q_fin`
      (∀ R, ¬ ReachesCritical (G.cutIf cut) (G.extinctionDualRows Q) R → ∀ p : G.Production R,
        Tendsto (fun n => plugInAlong cut G γ m0 τ ω n R p) atTop
          (𝓝 ((G.cutIf cut).chartInv γ (G.extinctionDualRows Q) R p))) ∧
      -- at a rule with exactly one maximal critical component: the wall share
      (∀ R C, IsUniqueMaximalCritical (G.cutIf cut) (G.extinctionDualRows Q) R C →
        ∀ y : V → ℝ, IsWallDirection (G.cutIf cut) (G.extinctionDualRows Q) C R y →
        ∀ p : G.Production R, Tendsto (fun n => plugInAlong cut G γ m0 τ ω n R p) atTop
          (𝓝 (wallShare (G.cutIf cut) (G.extinctionDualRows Q) y R p))) ∧
      -- at the rules of a critical component: the size-biased shares
      (∀ C, IsCriticalComponent (G.cutIf cut) (G.extinctionDualRows Q) C → ∀ R ∈ C,
        ∀ p : G.Production R, Tendsto (fun n => plugInAlong cut G γ m0 τ ω n R p) atTop
          (𝓝 ((G.cutIf cut).sizeBiasedShares (G.extinctionDualRows Q) C R p))) ∧
      -- every limit point is a closed share vector
      ∀ mbar : G.ProdFun, MapClusterPt mbar atTop (plugInAlong cut G γ m0 τ ω) →
        G.IsClosedShare mbar := by
  set Qf := G.extinctionDualRows Q with hQf
  obtain ⟨hQfp, hQfpos, -, hmass, -⟩ :=
    finished_records (s := s) hadm.productive hQ hQpos
  have hnn : ∀ R (p : G.Production R), 0 ≤ Qf R p := hQfp.1
  -- every rule is used by a derivation from the start of positive probability
  have hvis : ∀ R, ∃ σ : G.Derivation s, 0 < σ.prob Qf ∧ ∃ p, 0 < σ.useCount ⟨R, p⟩ := by
    intro R
    obtain ⟨hWp, hWpos, hWsub⟩ := drawnChart_safe hadm false hm0
    obtain ⟨p⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R))
    have hm := derivationMeasure_mem_uses_pos hWp hWpos hWsub (q := ⟨R, p⟩)
      (hadm.preconditioned R)
    obtain ⟨σ, hσ⟩ := nonempty_of_measure_ne_zero hm.ne'
    refine ⟨σ, RootConditioning.prob_pos hQfpos σ, p, ?_⟩
    rw [Derivation.useCount]
    convert Multiset.count_pos.2 hσ
  have hSL := ae_tendsto_ofSeq_count_div_ruleCount hQfp hmass hdata
  filter_upwards [hSL] with ω hω
  set c : ℕ → G.Corpus s := fun n =>
    Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n with hc
  set est : ℕ → G.ProdFun := fun n =>
    bif cut then (c n).cutPlugInEstimate γ m0 else (c n).plugInEstimate γ m0 with hest
  set Pn : ℕ → G.ProdFun := fun n => (G.cutIf cut).repricedOutput γ (est n) with hPn
  have hlim : ∀ R p, Tendsto (fun n => Pn n R p) atTop (𝓝 (Qf R p)) := by
    intro R p
    obtain ⟨hN, hr⟩ := hω R (hvis R)
    refine (hr p).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    exact (Corpus.repricedOutput_plugIn G s γ hadm cut m0 hm0 (c n) R hn p).symm
  have hposev : ∀ᶠ n in atTop, ∀ R (p : G.Production R), 0 < Pn n R p := by
    simp only [eventually_all]
    exact fun R p => (hlim R p).eventually (lt_mem_nhds (hQfpos R p))
  have hread : ∀ᶠ n in atTop, est n = (G.cutIf cut).chartInv γ (Pn n) := by
    filter_upwards [hposev] with n hn
    obtain ⟨hsv, hdc⟩ := Corpus.plugIn_isShareVector_of_pos G s γ hadm cut hm0 (c n) hn
    have hdc' : (G.cutIf cut).chart γ (est n) = Pn n := (drawnChart_eq G cut γ _).symm.trans hdc
    exact ((ChargedChartBijection.chartInv_chart
      (cutIf_productive G cut hadm.productive) hadm.charge_pos hsv).symm.trans
        (congrArg ((G.cutIf cut).chartInv γ) hdc'))
  have hsafe : ∀ n, (G.cutIf cut).IsProperLaw (Pn n) ∧ (G.cutIf cut).IsSubcriticalLaw (Pn n) :=
    fun n => by
      obtain ⟨h1, -, h3⟩ := Corpus.repricedOutput_plugIn_safe G s γ hadm cut hm0 (c n)
      exact ⟨h1, isSubcriticalLaw_cutIf G cut h1.1 h3⟩
  have hρ : (G.meanMatrix Qf).realRadius ≤ 1 := by
    refine ((mem_closure_safe_iff_and_supercritical_nhds hadm).1 Qf hQfp hQfpos).1 ?_
    refine mem_closure_of_tendsto
      (tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => hlim R p) ?_
    filter_upwards [hposev] with n hn
    obtain ⟨h1, -, h3⟩ := Corpus.repricedOutput_plugIn_safe G s γ hadm cut hm0 (c n)
    exact ⟨h1, hn, h3⟩
  have hle : ∀ T, ((G.cutIf cut).meanMatrix Qf).componentRadius
      (Condensation.component (G.cutIf cut) T) ≤ 1 := fun T =>
    (Matrix.componentRadius_le_realRadius ((G.cutIf cut).meanMatrix_nonneg hnn) _).trans
      (by rw [realRadius_meanMatrix_cutIf cut hnn]; exact hρ)
  have hconv : ∀ R (p : G.Production R) (L : ℝ),
      Tendsto (fun n => (G.cutIf cut).chartInv γ (Pn n) R p) atTop (𝓝 L) →
      Tendsto (fun n => est n R p) atTop (𝓝 L) := fun R p L h =>
    h.congr' (hread.mono fun n hn => (congrFun (congrFun hn R) p).symm)
  refine ⟨hlim, fun R hR p => ?_, fun R C hC y hy p => ?_, fun C hC R hRC p => ?_,
    fun mbar hmbar => ?_⟩
  · refine hconv R p _ (tendsto_chartInv_of_componentRadius_lt_one (G := G.cutIf cut)
      hadm.charge_pos (fun T _ q => hQfpos T q) (fun T hT => ?_)
      (fun T _ q => hlim T q) p)
    have hRT := mem_downClosure_iff_reflTransGen.1 hT
    by_cases hac : Condensation.IsAcyclicComponent (G.cutIf cut) T
    · rw [componentRadius_component_eq_zero_of_isAcyclicComponent (G := G.cutIf cut) hnn hac]
      exact one_pos
    · refine lt_of_le_of_ne (hle T) fun h1 => not_reachesCritical_iff.1 hR _
        ⟨(Condensation.mem_cycComponents _ _).2 ⟨T, hac, rfl⟩, h1⟩
        ⟨T, (Condensation.mem_component_iff _ _ _).2 (Or.inl rfl), hRT⟩
  · have hsub := componentRadius_lt_one_of_unique_maximal (G := G.cutIf cut) hnn hC.2
      (fun T _ => hle T)
    exact hconv R p _ (tendsto_chartInv_wallShare (G := G.cutIf cut)
      hadm.charge_pos hC.1.1.1 hC.1.2.1 (fun T _ q => hQfpos T q) hC.1.1.2 hsub
      (fun T _ q => hlim T q) (Eventually.of_forall hsafe) hy p)
  · exact hconv R p _ (tendsto_chartInv_sizeBiasedShares_of_mem (G := G.cutIf cut)
      hadm.charge_pos hC.1 (fun T _ q => hQfpos T q) hC.2
      (fun T _ q => hlim T q) (Eventually.of_forall hsafe) hRC p)
  · exact (G.isClosed_setOf_isClosedShare).mem_of_mapClusterPt hmbar
      (Eventually.of_forall fun n =>
        (Corpus.plugIn_isClosedShare_supportMask (c n) cut hadm.charge_pos hm0).1)

end Skeleton

end PricedGrammars
