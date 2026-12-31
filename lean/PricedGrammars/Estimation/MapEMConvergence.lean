/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PricedSkeletonRounds
import PricedGrammars.Classical.InformationTheory.Gibbs
import PricedGrammars.Classical.Topology.ClusterPoint
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.AnchoredCountSystem
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Estimation.MapEMRounds
import PricedGrammars.Estimation.PlugInEfficiency
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.ShareEMConvergence
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Estimation.ShareEstimatorNormality
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Estimation.ShareScoreIdentity
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.MaskGatePricing

/-!
# Convergence of the MAP rounds in shares

At an admissible grammar `G` with start `s` and charge `γ`, on either arm, with base shares `m⁰` a
share vector, a prior strength `N^pr > 0` and observation data with weights summing to one, this
module studies the MAP rounds `m, m⁺, m⁺⁺, …` (the count-system shares of the posterior expected
counts plus the prior pseudo-counts, `PricedGrammars.Estimation.MapEMRounds`) and the
augmented fit `e^{LL^pr}` in the local share coordinates. When the derivations of the observations
have a bounded number of applying nodes, the posterior counts are bounded, the rows of every round
are bounded below, the rounds stay in one compact set of share vectors, every limit point is a
share vector fixed by the round and stationary for the augmented fit, and a limit point isolated
among the fixed share vectors is the limit.

## Main results

* `Skeleton.exists_nodeCount_le_of_finite` — finite observations have a largest derivation
  size.
* `Skeleton.ruleMass_expectedCountsUnder_posteriorMix_le` — a bound `B` on the sizes of the
  observed derivations bounds the rule masses of the posterior expected counts.
* `Skeleton.le_drawnChart_mapRound` — under such a bound `B`, the drawn rows of a MAP round from a
  fed point are at least `N^pr t^0_s(p)/(N^pr v⁰_s(R) + B)`.
* `Skeleton.continuousWithinAt_countSystemShares_of_pos` — the count-system shares are
  continuous at strictly positive counts conserving flow from `s`.
* `Skeleton.exists_isCompact_mapIterate_mem`, `Skeleton.isShareVector_of_mapClusterPt_mapIterate` —
  under a bound on the sizes of the observed derivations, one compact set of share vectors holds
  every iterate after the start, uniformly over fed starts, and every limit point is a share vector.
* `Skeleton.mapRound_eq_self_iff` — a share vector is fixed by the MAP round exactly when the
  augmented counts times the solved charges through the productions are proportional to it
  within every rule.
* `Skeleton.integral_score_posteriorMix_eq_sum` — the coordinate `b` of the posterior expected score
  at a share vector `m` is `Σ_R Σ_p N_m(p)·J(p, b)/P_m(p|R)`, `N_m` the posterior expected counts
  and `J` the chart differential.
* `Skeleton.hasFDerivAt_augFit_coordShares_of_mapRound_eq` — a share vector fixed by the MAP
  round is a stationary point of the augmented fit in the local share coordinates.
* `Skeleton.mapRound_eq_of_mapClusterPt`, `Skeleton.continuousWithinAt_mapRound`,
  `Skeleton.mapIterate_limit_of_finite` — with finite observations: a limit point exists and
  is a share vector; every limit point is fixed and stationary and the augmented fit along the
  rounds tends to its value there; a limit point isolated among the fixed share vectors is the
  limit of the rounds.

## Modeling decisions

* **Bounded sizes.** The size of a derivation is its number of applying nodes
  (`DerivationLaw.nodeCount`). The bounds are stated for every upper bound `B` on the sizes of the
  observed derivations; finite observations give one (`exists_nodeCount_le_of_finite`).
* **The compact set** is the image, under the count-system shares, of the compact set of counts
  `M + N^pr·t^0_s` with `M ≥ 0` conserving flow from `s` with rule masses at most `B`; these counts
  are strictly positive and flow, so the count-system shares are continuous there and are share
  vectors.
* **Limit points** are cluster points (`MapClusterPt` along `atTop`) in the product topology on
  share families; the space is first countable, so a cluster point is the limit of a subsequence.
* **Fixed limit points.** The gains of the augmented fit tend to zero along the rounds and dominate
  `Σ_R Σ_p N^pr_m(p)·(ln(N^pr_m(p)/N^pr_m(R)) − ln P_m(p|R))`, continuous at a limit point in the
  local coordinates; the Gibbs equality case makes the drawn rows there the augmented count ratios,
  and the drawn rows determine the share vector.
* **Stationarity** is Fisher's identity in shares with the prior term carried: near a share vector
  the augmented fit is `exp` of `Σ_i ω_i ln P(O_i) + Σ_p N^pr t^0_s(p)·ln P(p|R)`, whose derivative
  at a fixed point collapses to rule masses times column sums of the chart differential.
* **Convergence at an isolated limit point** is an escape argument through a compact annulus of the
  compact set, using the continuity of the round at share vectors.
* **Names.** `mapIterate_limit_of_finite` reads the round, its iterates, the augmented fit and the
  fed set through `mapRoundAt`, `mapIterateAt`, `augFitAt` and `IsFedAt` of
  `PricedGrammars.Estimation.PricedSkeletonRounds`; the other statements write them out.
* Nothing here forms or edits a probability row: the laws are pricing outputs of share vectors and
  every round installs the count-system shares of counts.

## Scope

* The limit-point results need a bound on the sizes of the observed derivations (finite
  observations); without it the compact set is not provided and nothing is claimed.
* Convergence of the shares is proved only at a limit point isolated among the fixed share vectors;
  when the fixed points near a limit point form a continuum nothing is claimed. No rate is stated.
* Only the first-order condition is proved at a fixed point: no claim that it is a local maximum.
* The fixed-point characterisation and stationarity hold at every share vector and do not use the
  bound on sizes.
* The grammar is admissible at its charge, the base shares are a share vector and the strength is
  positive. Both arms are covered.
-/

@[expose] public section

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

omit [DecidableEq V] in
/-- **Finite observations have a largest derivation size**: when every observation is a finite
set of derivations, some `B` bounds the number of applying nodes of every derivation of every
observation. -/
theorem exists_nodeCount_le_of_finite (d : G.ObservationData s)
    (hfin : ∀ i, (d.obs i).carrier.Finite) :
    ∃ B : ℕ, ∀ i, ∀ τ ∈ (d.obs i).carrier, DerivationLaw.nodeCount τ ≤ B := by
  choose b hb using fun i => ((hfin i).image fun τ => DerivationLaw.nodeCount τ).bddAbove
  exact ⟨∑ i, b i, fun i τ hτ => (hb i ⟨τ, hτ, rfl⟩).trans
    (Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i))⟩

/-- **Posterior expected counts are bounded by the largest observed size.** For any law `P` on
derivations whose posterior mixture is a probability law, and a bound `B` on the number of applying
nodes of every derivation of every observation, the posterior expected counts have rule mass at
most `B` at every rule. -/
theorem ruleMass_expectedCountsUnder_posteriorMix_le (d : G.ObservationData s)
    (P : Measure (G.Derivation s)) (hq : IsProbabilityMeasure (d.posteriorMix P)) {B : ℝ}
    (hB : ∀ i, ∀ τ ∈ (d.obs i).carrier, (DerivationLaw.nodeCount τ : ℝ) ≤ B) (R : V) :
    G.ruleMass (G.expectedCountsUnder (d.posteriorMix P)) R ≤ B := by
  set q := d.posteriorMix P with hqdef
  obtain ⟨i0⟩ : Nonempty (Fin d.size) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := d.weight_sum
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨τ0, hτ0⟩ := (d.obs i0).nonempty
  have hB0 : 0 ≤ B := (Nat.cast_nonneg _).trans (hB i0 τ0 hτ0)
  set f : G.Production R → G.Derivation s → ℝ≥0∞ :=
    fun p τ => DerivationLaw.derivProductionCount G p τ with hf
  have hpt : ∀ i, ∀ τ ∈ (d.obs i).carrier, ∑ p, f p τ ≤ ENNReal.ofReal B := by
    intro i τ hτ
    have hs : ∑ a : Σ T : V, G.Production T, τ.useCount a = DerivationLaw.nodeCount τ := by
      exact_mod_cast sum_useCount_eq_nodeCount τ
    have hnat : ∑ p : G.Production R, τ.useCount ⟨R, p⟩ ≤ DerivationLaw.nodeCount τ := by
      rw [← hs, Fintype.sum_sigma]
      exact Finset.single_le_sum (f := fun T => ∑ q : G.Production T, τ.useCount ⟨T, q⟩)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ R)
    simp only [hf, ← VisitationNeumann.useCount_cast]
    rw [← Nat.cast_sum]
    calc ((∑ p : G.Production R, τ.useCount ⟨R, p⟩ : ℕ) : ℝ≥0∞)
        ≤ (DerivationLaw.nodeCount τ : ℝ≥0∞) := Nat.cast_le.2 hnat
      _ = ENNReal.ofReal (DerivationLaw.nodeCount τ : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hB i τ hτ)
  have hae : ∀ᵐ τ ∂q, ∑ p, f p τ ≤ ENNReal.ofReal B := by
    refine ae_iff_of_countable.2 fun τ hτ => ?_
    rw [hqdef, ObservationData.posteriorMix_eq, Measure.coe_finsetSum, Finset.sum_apply] at hτ
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
    rw [Measure.smul_apply, smul_eq_mul] at hi
    have hc := right_ne_zero_of_mul hi
    rw [cond_apply MeasurableSet.of_discrete P] at hc
    have hτi : P ((d.obs i).carrier ∩ {τ}) ≠ 0 := right_ne_zero_of_mul hc
    have hτO : τ ∈ (d.obs i).carrier := by
      by_contra h
      rw [Set.inter_singleton_eq_empty.2 h, measure_empty] at hτi
      exact hτi rfl
    exact hpt i τ hτO
  have hle : ∫⁻ τ, ∑ p, f p τ ∂q ≤ ENNReal.ofReal B :=
    (lintegral_mono_ae hae).trans (by rw [lintegral_const, measure_univ, mul_one])
  have hne : ∀ p, ∫⁻ τ, f p τ ∂q ≠ ⊤ := fun p =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((lintegral_mono fun τ =>
      Finset.single_le_sum (f := fun p => f p τ) (fun _ _ => bot_le) (Finset.mem_univ p)).trans
        hle)
  calc G.ruleMass (G.expectedCountsUnder q) R = ∑ p, (∫⁻ τ, f p τ ∂q).toReal := by
        simp only [ruleMass_apply, expectedCountsUnder_apply, hf]
    _ = (∑ p, ∫⁻ τ, f p τ ∂q).toReal := (ENNReal.toReal_sum fun p _ => hne p).symm
    _ = (∫⁻ τ, ∑ p, f p τ ∂q).toReal := by
        rw [lintegral_finsetSum' _ fun p _ => Measurable.of_discrete.aemeasurable]
    _ ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = B := ENNReal.toReal_ofReal hB0

/-- **A count vector conserving flow from `s` plus the prior pseudo-counts.** At an admissible
grammar, on either arm, with base shares a share vector and a strength `N^pr > 0`: for counts `M`
conserving flow on `G` with root mass `𝟙_s`, the sum `M + N^pr·t^0_s` is strictly positive and
conserves flow with root mass `(1 + N^pr)·𝟙_s`. -/
theorem add_priorCounts_pos_conservesFlow (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr) {M : G.ProdFun}
    (hM : G.ConservesFlow M (Pi.single s 1)) :
    (∀ R (p : G.Production R), 0 < (M + G.priorCounts cut γ m0 s Npr) R p) ∧
      G.ConservesFlow (M + G.priorCounts cut γ m0 s Npr) (Pi.single s (1 + Npr)) := by
  have hP := (conservesFlow_drawnUses hadm cut hm0).const_mul hNpr.le
  have hroot : (Pi.single s 1 : V → ℝ) + Npr • Pi.single s 1 = Pi.single s (1 + Npr) := by
    funext T
    by_cases h : T = s
    · subst h; simp
    · simp [h]
  refine ⟨fun R p => add_pos_of_nonneg_of_pos (hM.count_nonneg R p)
    (priorCounts_pos hadm cut hm0 hNpr R p), ?_⟩
  have := hM.add hP
  rwa [hroot] at this

/-- **The count-system shares are continuous at strictly positive flowing counts.** At an
admissible grammar, on either arm: at strictly positive counts `N` conserving flow on `G` with root
mass `c·𝟙_s` (`c > 0`), the count-system shares of the priced skeleton are continuous within the
nonnegative count vectors. -/
theorem continuousWithinAt_countSystemShares_of_pos (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) {N : G.ProdFun} (hN : ∀ R (p : G.Production R), 0 < N R p)
    {c : ℝ} (hc : 0 < c) (hflow : G.ConservesFlow N (Pi.single s c)) :
    ContinuousWithinAt (fun N' : G.ProdFun => (G.cutIf cut).countSystemShares γ m0 N')
      {N' | ∀ R (p : G.Production R), 0 ≤ N' R p} N := by
  set H := G.cutIf cut with hH
  have hanch := isAnchored_single_of_pos hadm hN hc
  have hρ := H.spectralRadius_countMatrix_lt_one_of_anchored (conservesFlow_cutIf hflow cut)
    (isAnchored_cutIf hflow hanch cut)
  have hmass : ∀ R, 0 < H.ruleMass N R := by
    intro R
    obtain ⟨q⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R))
    exact lt_of_lt_of_le (hN R q)
      (Finset.single_le_sum (f := fun q => N R q) (fun q _ => (hN R q).le) (Finset.mem_univ q))
  have hN0 : ∀ R (p : H.Production R), 0 ≤ N R p := fun R p => (hN R p).le
  have hx : 0 ≤ H.countSystemSolution γ N :=
    H.countSystemSolution_nonneg hN0 fun R p => (hadm.charge_pos R p).le
  have hcont := continuousWithinAt_countSystemShares (H := H) γ m0
    (N0 := fun a => N a.1 a.2) (fun a => hN0 a.1 a.2) hmass hρ
    (fun R => (H.sum_mul_prodChargeFun_pos hadm.charge_pos hx hN0 (hmass R)).ne')
  have he : Continuous fun (N' : G.ProdFun) (a : Σ R : V, H.Production R) => N' a.1 a.2 :=
    continuous_pi fun a => (continuous_apply a.2).comp (continuous_apply a.1)
  refine hcont.comp he.continuousWithinAt fun N' hN' => ?_
  intro a
  exact (show ∀ R (p : G.Production R), 0 ≤ N' R p from hN') a.1 a.2

/-- **The MAP round's rows are bounded below.** At an admissible grammar, on either arm, with base
shares a share vector, a strength `N^pr > 0` and observation data whose derivations all have at most
`B` applying nodes: at every fed `m` the drawn rows of the MAP round are at least
`N^pr t^0_s(p) / (N^pr v⁰_s(R) + B)`, with `t^0_s`, `v⁰_s` the expected uses and tree-law visitation
of the base. -/
theorem le_drawnChart_mapRound (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun}
    (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr) (d : G.ObservationData s) {B : ℝ}
    (hB : ∀ i, ∀ τ ∈ (d.obs i).carrier, (DerivationLaw.nodeCount τ : ℝ) ≤ B)
    {m : G.ProdFun} (hm : (if cut then G.IsCutFed γ d m else G.IsFed γ d m)) (R : V) (p :
        G.Production R) :
    Npr * G.drawnUses cut γ m0 s R p / (Npr * G.drawnTreeLawVisitation cut γ m0 s R + B) ≤
      G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder
          (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
              G.priorCounts cut γ m0 s Npr)) R p := by
  obtain ⟨hprob, hfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm cut
    d hm
  obtain ⟨hpos, hflow, -⟩ := augmentedCounts_flow hadm cut hm0 hNpr _ hfin
  obtain ⟨-, hchart, -⟩ := augmentedCounts_round hadm cut hm0 hNpr _ hfin
  have hNf := conservesFlow_expectedCountsUnder _ hfin
  have hle := ruleMass_expectedCountsUnder_posteriorMix_le d _ hprob hB R
  rw [hchart R p]
  have hmass : 0 < G.ruleMass (G.expectedCountsUnder (d.posteriorMix (cond cut
      (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr) R :=
          by
    obtain ⟨q⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R))
    exact lt_of_lt_of_le (hpos R q) (Finset.single_le_sum (f := fun q => (G.expectedCountsUnder
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
            G.priorCounts cut γ m0 s Npr) R q)
      (fun q _ => (hpos R q).le) (Finset.mem_univ q))
  have hsplit : G.ruleMass (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ
      m s) (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr) R = G.ruleMass
          (G.expectedCountsUnder (d.posteriorMix
      (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s)))) R +
      Npr * G.drawnTreeLawVisitation cut γ m0 s R := by
    rw [← ruleMass_drawnUses hadm cut hm0]
    simp only [ruleMass_apply, Pi.add_apply, priorCounts_apply, Finset.sum_add_distrib,
      Finset.mul_sum]
  refine div_le_div₀ (hpos R p).le ?_ hmass (by rw [hsplit]; linarith)
  simp only [Pi.add_apply, priorCounts_apply]
  linarith [hNf.count_nonneg R p]

/-- **The MAP rounds stay in one compact set of share vectors.** At an admissible grammar, on either
arm, with base shares a share vector, a strength `N^pr > 0` and observation data whose derivations
all have at most `B` applying nodes: some compact set of share vectors holds every MAP iterate after
the start, from every fed start. -/
theorem exists_isCompact_mapIterate_mem (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr)
    (d : G.ObservationData s) {B : ℝ}
    (hB : ∀ i, ∀ τ ∈ (d.obs i).carrier, (DerivationLaw.nodeCount τ : ℝ) ≤ B) :
    ∃ K : Set G.ProdFun, IsCompact K ∧ (∀ m' ∈ K, G.IsShareVector m') ∧
      ∀ m : G.ProdFun, (if cut then G.IsCutFed γ d m else G.IsFed γ d m) → ∀ k : ℕ, (fun m' =>
          ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder (d.posteriorMix (cond cut
              (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s
                  Npr)))^[k + 1] m ∈ K := by
  set Mset : Set G.ProdFun := {M | (∀ R (p : G.Production R), 0 ≤ M R p) ∧
    (∀ R, G.ruleMass M R = (Pi.single s (1 : ℝ) : V → ℝ) R + G.countInflow M R) ∧
    ∀ R, G.ruleMass M R ≤ B} with hMset
  have hev : ∀ R (p : G.Production R), Continuous fun N : G.ProdFun => N R p := fun R p =>
    (continuous_apply p).comp (continuous_apply R)
  have hMclosed : IsClosed Mset := by
    have h1 : IsClosed {M : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ M R p} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun R => isClosed_iInter fun p => isClosed_le continuous_const (hev R p)
    have h2 : IsClosed {M : G.ProdFun |
        ∀ R, G.ruleMass M R = (Pi.single s (1 : ℝ) : V → ℝ) R + G.countInflow M R} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun R => isClosed_eq ?_ ?_
      · simp only [ruleMass_apply]
        exact continuous_finsetSum _ fun p _ => hev R p
      · simp only [countInflow_apply]
        exact continuous_const.add (continuous_finsetSum _ fun T _ =>
          continuous_finsetSum _ fun q _ => (hev T q).mul continuous_const)
    have h3 : IsClosed {M : G.ProdFun | ∀ R, G.ruleMass M R ≤ B} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun R => isClosed_le ?_ continuous_const
      simp only [ruleMass_apply]
      exact continuous_finsetSum _ fun p _ => hev R p
    exact h1.inter (h2.inter h3)
  have hMsub : Mset ⊆ Set.univ.pi fun R => Set.univ.pi fun (_ : G.Production R) => Set.Icc 0 B := by
    rintro M ⟨h0, -, hle⟩ R - p -
    exact ⟨h0 R p, (Finset.single_le_sum (f := fun q => M R q) (fun q _ => h0 R q)
      (Finset.mem_univ p)).trans (hle R)⟩
  have hMc : IsCompact Mset := (isCompact_univ_pi fun R => isCompact_univ_pi fun p =>
    isCompact_Icc).of_isClosed_subset hMclosed hMsub
  set Cset := (fun M => M + G.priorCounts cut γ m0 s Npr) '' Mset with hCset
  have hCc : IsCompact Cset := hMc.image (continuous_id.add continuous_const)
  have hCprop : ∀ N ∈ Cset, (∀ R (p : G.Production R), 0 < N R p) ∧
      G.ConservesFlow N (Pi.single s (1 + Npr)) := by
    rintro _ ⟨M, ⟨h0, hbal, -⟩, rfl⟩
    have hM : G.ConservesFlow M (Pi.single s 1) := ⟨h0, fun R => by
      by_cases h : R = s
      · subst h; simp
      · simp [h], hbal⟩
    exact add_priorCounts_pos_conservesFlow hadm cut hm0 hNpr hM
  have hcont : ContinuousOn (fun N : G.ProdFun => (G.cutIf cut).countSystemShares γ m0 N) Cset :=
    fun N hN => (continuousWithinAt_countSystemShares_of_pos hadm cut m0 (hCprop N hN).1
      (by linarith) (hCprop N hN).2).mono fun N' hN' R p => ((hCprop N' hN').1 R p).le
  refine ⟨_, hCc.image_of_continuousOn hcont, ?_, fun m hm k => ?_⟩
  · rintro _ ⟨N, hN, rfl⟩
    exact isShareVector_countSystemShares hadm cut hm0 (hCprop N hN).1
  · have hfed := (mapRound_iterate_safe hadm cut hm0 hNpr d hm k).2.2
    have hfed' : (if cut then G.IsCutFed γ d ((fun m' => ((G.cutIf cut).countSystemShares γ m0
        (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m' s)
            (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s Npr)))^[k] m) else G.IsFed γ d
                ((fun m' => ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder
                    (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m'
                        s))) + G.priorCounts cut γ m0 s Npr)))^[k] m)) := by
      cases k with
      | zero => exact hm
      | succ k => exact (mapRound_iterate_safe hadm cut hm0 hNpr d hm k).2.2
    refine ⟨_ + G.priorCounts cut γ m0 s Npr, ⟨G.expectedCountsUnder (d.posteriorMix (cond cut
      (G.cutRepricedMeasure γ ((fun m' => ((G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m' s)
              (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s Npr)))^[k] m) s)
                  (G.repricedMeasure γ ((fun m' => ((G.cutIf cut).countSystemShares γ m0
                      (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m'
                          s) (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s Npr)))^[k] m)
                              s))), ?_, rfl⟩,
      (Function.iterate_succ_apply' (fun m' => ((G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m' s)
              (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s Npr))) k m).symm⟩
    obtain ⟨hprob, hfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm cut
      d hfed'
    have hNf := conservesFlow_expectedCountsUnder _ hfin
    exact ⟨hNf.count_nonneg, hNf.balance, ruleMass_expectedCountsUnder_posteriorMix_le d _ hprob hB⟩

omit [DecidableEq V] in
/-- A cluster point of a sequence lying in a closed set from its second term on lies in that set. -/
theorem mem_of_mapClusterPt_of_succ_mem {K : Set G.ProdFun} (hK : IsClosed K)
    {u : ℕ → G.ProdFun} (hu : ∀ k, u (k + 1) ∈ K) {mbar : G.ProdFun}
    (h : MapClusterPt mbar atTop u) : mbar ∈ K := by
  obtain ⟨ψ, hψ, hψT⟩ := h.tendsto_subseq
  refine hK.mem_of_tendsto hψT ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have h3 : j ≤ ψ j := hψ.id_le j
  have h1 : ψ j = (ψ j - 1) + 1 := by omega
  change u (ψ j) ∈ K
  rw [h1]
  exact hu _

/-- **The fixed points of the MAP round.** At an admissible grammar, on either arm, with base
shares a share vector, a strength `N^pr > 0` and any observation data: a share vector `m` is fixed
by the MAP round exactly when, within every rule, the augmented counts times the solved charges
through the productions at the solved charges of `m` are proportional to `m`. -/
theorem mapRound_eq_self_iff (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun}
    (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr) (d : G.ObservationData s)
    {m : G.ProdFun} (hm : G.IsShareVector m) :
    ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder (d.posteriorMix (cond cut
        (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr)) =
            m ↔ ∀ R, ∃ k : ℝ, ∀ p : G.Production R,
      (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s)
          (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr) R p * (G.cutIf
              cut).prodChargeFun γ
        ((G.cutIf cut).repricedChargedLfp γ m) R p = k * m R p := by
  set H := G.cutIf cut with hHdef
  have hfed := G.isFed_arm_of_isShareVector hadm cut d hm
  obtain ⟨hprob, hfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm cut
    d hfed
  obtain ⟨hpos, hflow, -⟩ := augmentedCounts_flow hadm cut hm0 hNpr _ hfin
  set A := (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s)
      (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr) with hA
  have hc : 0 < 1 + Npr := by linarith
  have hci : 0 < (1 + Npr)⁻¹ := inv_pos.2 hc
  set N' : G.ProdFun := fun R p => (1 + Npr)⁻¹ * A R p with hN'
  have hroot : (1 + Npr)⁻¹ • (Pi.single s (1 + Npr) : V → ℝ) = Pi.single s 1 := by
    funext T
    by_cases h : T = s
    · subst h; simp [hc.ne']
    · simp [h]
  have hflow' : G.ConservesFlow N' (Pi.single s 1) := by
    have := hflow.const_mul hci.le
    rwa [hroot] at this
  have hpos' : ∀ R (p : G.Production R), 0 < N' R p := fun R p => mul_pos hci (hpos R p)
  have hanch' : G.IsAnchored N' (Pi.single s 1) := isAnchored_single_of_pos hadm hpos' one_pos
  have hN0 : ∀ R (p : H.Production R), 0 ≤ N' R p := fun R p => (hpos' R p).le
  have hmass : ∀ R, 0 < H.ruleMass N' R := by
    intro R
    obtain ⟨q⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R))
    exact lt_of_lt_of_le (hpos' R q)
      (Finset.single_le_sum (f := fun q => N' R q) (fun q _ => (hpos' R q).le) (Finset.mem_univ q))
  have hclosed : ∀ R (p : H.Production R) S, 0 < N' R p → H.mult R p S ≠ 0 →
      0 < H.ruleMass N' S := fun _ _ S _ _ => hmass S
  have e : H.countSystemShares γ m0 N' = H.countSystemShares γ m0 A :=
    H.countSystemShares_const_mul γ m0 A hci
  have hgm : H.IsGatedClosedShare m :=
    IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hm.1 hm.2
  have hΓ : H.repricedChargedLfp γ m = H.chargedLfp γ m := H.repricedChargedLfp_eq γ m
  constructor
  · intro hfix R
    have hsol := (countSystemShares_of_anchored hadm cut hm0 hflow' hanch').2.2.2
    obtain ⟨k, hk⟩ := H.exists_mul_prodChargeFun_eq_countSystemShares
      (γ := γ) (m0 := m0) hadm.charge_pos hN0 hclosed (Γ := H.repricedChargedLfp γ m)
      (fun S hS => by rw [hΓ, ← hfix, ← e]; exact hsol S hS) (hmass R)
    refine ⟨(1 + Npr) * k, fun p => ?_⟩
    have h1 := hk p
    rw [e, hfix] at h1
    have h2 : A R p = (1 + Npr) * N' R p := by
      simp only [hN']
      field_simp
    rw [h2, mul_assoc, h1]
    ring
  · intro hprop
    have hWnn : ∀ S, 0 ≤ H.repricedChargedLfp γ m S := by
      intro S
      have h := (H.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ
        hadm.charge_pos m ⟨hgm.nonneg, hgm.share⟩ hgm.productive).1 S
      rwa [hΓ]
    have hsum := summable_countMatrix_pow_of_anchored hflow' hanch' cut
    refine e.symm.trans (H.eq_countSystemShares_of_proportional
      hadm.charge_pos hN0 hclosed hsum hgm (fun R _ => ?_) (fun R hR => absurd (hmass R) hR)).symm
    obtain ⟨k, hk⟩ := hprop R
    refine H.exists_eq_mul_of_mul_prodChargeFun_eq hadm.charge_pos hN0 hWnn (hmass R)
      (k := (1 + Npr)⁻¹ * k) fun p => ?_
    simp only [hN']
    rw [mul_assoc, hk p]
    ring

/-- **The posterior expected score in shares.** At an admissible grammar, on either arm, at a share
vector `m` and for any observation data: every coordinate `b` of the score at `m` integrates, under
the posterior mixture of the law at `m`, to `Σ_R Σ_p N_m(p)·J(p, b)/P_m(p|R)`, with `N_m` the
posterior expected counts and `J` the chart differential in the local share coordinates. -/
theorem integral_score_posteriorMix_eq_sum (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (d : G.ObservationData s) {m : G.ProdFun} (hm : G.IsShareVector m) (b : G.CoordIdx) :
    ∫ τ, G.score cut γ m τ b ∂d.posteriorMix (G.shareLaw cut γ m s) =
      ∑ R, ∑ p : G.Production R, G.expectedCountsUnder (d.posteriorMix (G.shareLaw cut γ m s)) R p *
        (G.chartCoordJacobian cut γ m ⟨R, p⟩ b / G.drawnChart cut γ m R p) := by
  classical
  have hprob := isProbabilityMeasure_shareLaw hadm cut hm s
  set P := G.shareLaw cut γ m s with hP
  set q := d.posteriorMix P with hq
  set N := G.expectedCountsUnder q
  have hscore : ∀ τ : G.Derivation s, G.score cut γ m τ b =
      ∑ a : (Σ R : V, G.Production R),
        (τ.useCount a : ℝ) * (G.chartCoordJacobian cut γ m a b / G.drawnChart cut γ m a.1 a.2) := by
    intro τ
    rw [score_eq_pathStat hadm cut hm, pathStat_eq_sum_useCount]
  have hint : ∀ a : (Σ R : V, G.Production R), Integrable (fun τ => (τ.useCount a : ℝ)) P :=
    fun a => integrable_useCount_of_hasFiniteMeanSize
      (lintegral_nodeCount_shareLaw_ne_top hadm cut hm) a.1 a.2
  have hintq : ∀ a : (Σ R : V, G.Production R), Integrable (fun τ => (τ.useCount a : ℝ)) q :=
    fun a => d.integrable_posteriorMix (hint a)
  have hNint : ∀ a : (Σ R : V, G.Production R), ∫ τ, (τ.useCount a : ℝ) ∂q = N a.1 a.2 :=
    fun a => integral_useCount_eq_expectedCountsUnder q a.1 a.2
  rw [integral_congr_ae (Eventually.of_forall hscore), integral_finsetSum _
    (fun a _ => (hintq a).mul_const _)]
  simp_rw [integral_mul_const, hNint]
  rw [Fintype.sum_sigma]

/-- **A fixed point of the MAP round is a stationary point of the augmented fit.** At an admissible
grammar, on either arm, with base shares a share vector, a strength `N^pr > 0` and any observation
data: at a share vector `m` fixed by the MAP round, the augmented fit
`e^{LL^pr} = L·Π_R Π_p P(p|R)^{N^pr t^0_s(p)}`, `L` the observed likelihood, read in the local share
coordinates has derivative zero at the coordinates of `m` (by Fisher's identity in shares with the
prior term carried). -/
theorem hasFDerivAt_augFit_coordShares_of_mapRound_eq (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr)
    (d : G.ObservationData s) {m : G.ProdFun} (hm : G.IsShareVector m) (hfix : ((G.cutIf
        cut).countSystemShares γ m0 (G.expectedCountsUnder (d.posteriorMix (cond cut
            (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s
                Npr)) = m) :
    HasFDerivAt (fun ϑ => (cond cut (G.cutEmLikelihood γ d (G.coordShares ϑ)) (G.emLikelihood γ d
        (G.coordShares ϑ)) * ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ
            (G.coordShares ϑ) R p ^ G.priorCounts cut γ m0 s Npr R p))
      (0 : (G.CoordIdx → ℝ) →L[ℝ] ℝ) (G.simplexCoords m) := by
  classical
  have hprob := isProbabilityMeasure_shareLaw hadm cut hm s
  have hfed := G.isFed_arm_of_isShareVector hadm cut d hm
  obtain ⟨hqprob, hqfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm
    cut d hfed
  obtain ⟨hApos, -⟩ := augmentedCounts_flow hadm cut hm0 hNpr _ hqfin
  obtain ⟨-, hchart, -⟩ := augmentedCounts_round hadm cut hm0 hNpr _ hqfin
  rw [hfix] at hchart
  have hlaw := G.arm_repricedMeasure_eq_shareLaw cut γ m s
  set ϑ0 := G.simplexCoords m with hϑ0
  set c := G.priorCounts cut γ m0 s Npr with hc
  set A := (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s)
      (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr) with hA
  obtain ⟨hFd, hFf⟩ := hasFDerivAt_log_observationLikelihood_coordShares hadm cut d hm
  obtain ⟨hCd, hCf⟩ := hasFDerivAt_sum_mul_log_drawnChart_coordShares hadm cut hm c
  have hh := hFd.hasFDerivAt.add hCd.hasFDerivAt
  set D := fderiv ℝ (fun ϑ => Real.log
      (d.observationLikelihood (G.shareLaw cut γ (G.coordShares ϑ) s))) ϑ0 +
    fderiv ℝ (fun ϑ => ∑ R, ∑ p : G.Production R,
      c R p * Real.log (G.drawnChart cut γ (G.coordShares ϑ) R p)) ϑ0 with hDdef
  -- the derivative vanishes
  have hkey : ∀ b, D (Pi.single b 1) = 0 := by
    intro b
    rw [hDdef, FunLike.coe_add, Pi.add_apply, hFf b, hCf b,
      integral_score_posteriorMix_eq_sum hadm cut d hm b, ← hlaw, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun R _ => ?_
    rw [← Finset.sum_add_distrib]
    have hmass : 0 < G.ruleMass A R := by
      obtain ⟨q⟩ : Nonempty (G.Production R) :=
        Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R))
      exact lt_of_lt_of_le (hApos R q) (Finset.single_le_sum (f := fun q => A R q)
        (fun q _ => (hApos R q).le) (Finset.mem_univ q))
    calc ∑ p : G.Production R, (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p *
            (G.chartCoordJacobian cut γ m ⟨R, p⟩ b / G.drawnChart cut γ m R p) +
          c R p * (G.chartCoordJacobian cut γ m ⟨R, p⟩ b / G.drawnChart cut γ m R p))
        = ∑ p : G.Production R, G.ruleMass A R * G.chartCoordJacobian cut γ m ⟨R, p⟩ b := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← add_mul, hchart R p]
          have hAp := hApos R p
          change 0 < A R p at hAp
          change A R p * _ = _
          field_simp
      _ = 0 := by rw [← Finset.mul_sum, sum_chartCoordJacobian hadm cut hm R b, mul_zero]
  have hD0 : D = 0 := by
    refine ContinuousLinearMap.ext fun δ => ?_
    rw [clm_apply_eq_sum_single _ δ, zero_apply]
    exact Finset.sum_eq_zero fun b _ => by rw [hkey b, smul_zero]
  have hexp := hh.exp
  rw [hD0, smul_zero] at hexp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_isShareVector_coordShares hm] with ϑ hϑ
  have := isProbabilityMeasure_shareLaw hadm cut hϑ s
  have hg : (G.cutIf cut).IsGatedClosedShare (G.coordShares ϑ) :=
    IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hϑ.1 hϑ.2
  have hout : (G.cutIf cut).repricedOutput γ (G.coordShares ϑ) =
      G.drawnChart cut γ (G.coordShares ϑ) :=
    (Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hg).1.symm
  have hQϑ : ∀ R (p : G.Production R), 0 < G.drawnChart cut γ (G.coordShares ϑ) R p :=
    (drawnChart_safe hadm cut hϑ).2.1
  have hL : cond cut (G.cutEmLikelihood γ d (G.coordShares ϑ))
      (G.emLikelihood γ d (G.coordShares ϑ)) =
      d.observationLikelihood (G.shareLaw cut γ (G.coordShares ϑ) s) :=
    arm_emLikelihood_eq_observationLikelihood_shareLaw cut γ d _
  have hpos : 0 < d.observationLikelihood (G.shareLaw cut γ (G.coordShares ϑ) s) :=
    observationLikelihood_pos d fun i => shareLaw_obs_pos_of_isShareVector hadm cut d hϑ i
  rw [Pi.add_apply, hout, hL, Real.exp_add, Real.exp_log hpos, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun R _ => ?_
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Real.rpow_def_of_pos (hQϑ R p), mul_comm]

/-- **Limit points of the MAP rounds are share vectors.** At an admissible grammar, on either arm,
with base shares a share vector, a strength `N^pr > 0` and observation data whose derivations all
have at most `B` applying nodes: every cluster point of the MAP rounds from a fed start is a share
vector. -/
theorem isShareVector_of_mapClusterPt_mapIterate (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr)
    (d : G.ObservationData s) {B : ℝ}
    (hB : ∀ i, ∀ τ ∈ (d.obs i).carrier, (DerivationLaw.nodeCount τ : ℝ) ≤ B)
    {m : G.ProdFun} (hm : (if cut then G.IsCutFed γ d m else G.IsFed γ d m)) {mbar : G.ProdFun}
    (hlim : MapClusterPt mbar atTop (fun k : ℕ => (fun m' => ((G.cutIf cut).countSystemShares γ m0
        (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m' s)
            (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s Npr)))^[k] m)) :
                G.IsShareVector mbar := by
  obtain ⟨K, hK, hKs, hKm⟩ := exists_isCompact_mapIterate_mem hadm cut hm0 hNpr d hB
  exact hKs _ (mem_of_mapClusterPt_of_succ_mem hK.isClosed (fun k => hKm m hm k) hlim)

/-- **Every limit point of the MAP rounds is fixed.** At an admissible grammar, on either arm, with
base shares a share vector, a strength `N^pr > 0` and observation data whose derivations all have
at most `B` applying nodes: every cluster point of the MAP rounds from a fed start is fixed by the
MAP round (the gains of the augmented fit tend to zero, and the Gibbs equality case makes the rows
there the augmented count ratios). -/
theorem mapRound_eq_of_mapClusterPt (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr)
    (d : G.ObservationData s) {B : ℝ}
    (hB : ∀ i, ∀ τ ∈ (d.obs i).carrier, (DerivationLaw.nodeCount τ : ℝ) ≤ B)
    {m : G.ProdFun} (hm : (if cut then G.IsCutFed γ d m else G.IsFed γ d m)) {mbar : G.ProdFun}
    (hlim : MapClusterPt mbar atTop (fun k : ℕ => (fun m' => ((G.cutIf cut).countSystemShares γ m0
        (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m' s)
            (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s Npr)))^[k] m)) : ((G.cutIf
                cut).countSystemShares γ m0 (G.expectedCountsUnder (d.posteriorMix (cond cut
                    (G.cutRepricedMeasure γ mbar s) (G.repricedMeasure γ mbar s))) + G.priorCounts
                        cut γ m0 s Npr)) = mbar := by
  classical
  have hmbar := isShareVector_of_mapClusterPt_mapIterate hadm cut hm0 hNpr d hB hm hlim
  set step : G.ProdFun → G.ProdFun := (fun m' => ((G.cutIf cut).countSystemShares γ m0
      (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m' s)
          (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s Npr))) with hstep
  set u : ℕ → G.ProdFun := fun k => step^[k] m with hu
  have hu1 : ∀ k, u (k + 1) = step (u k) := fun k => Function.iterate_succ_apply' _ k m
  have hus : ∀ k, G.IsShareVector (u (k + 1)) := fun k =>
    (mapRound_iterate_safe hadm cut hm0 hNpr d hm k).1
  have hfedu : ∀ k, (if cut then G.IsCutFed γ d (u k) else G.IsFed γ d (u k)) := by
    intro k
    cases k with
    | zero => exact hm
    | succ k => exact (mapRound_iterate_safe hadm cut hm0 hNpr d hm k).2.2
  set augF : G.ProdFun → ℝ := fun x => (cond cut (G.cutEmLikelihood γ d x) (G.emLikelihood γ d x) *
      ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ x R p ^ G.priorCounts cut γ m0 s
          Npr R p) with haugF
  set E : G.ProdFun → G.ProdFun := fun x => (G.expectedCountsUnder (d.posteriorMix (cond cut
      (G.cutRepricedMeasure γ x s) (G.repricedMeasure γ x s))) + G.priorCounts cut γ m0 s Npr) with
          hE
  have hQshare : ∀ x, G.IsShareVector x → (G.cutIf cut).repricedOutput γ x = G.drawnChart cut γ x :=
    fun x hx => (Corpus.drawnChart_eq_repricedOutput G s γ hadm cut
      (IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hx.1 hx.2)).1.symm
  have hQpos : ∀ x, G.IsShareVector x → ∀ R (p : G.Production R),
      0 < (G.cutIf cut).repricedOutput γ x R p := fun x hx R p => by
    rw [hQshare x hx]; exact (drawnChart_safe hadm cut hx).2.1 R p
  -- the gap at the share-vector iterates
  have hgap : ∀ k, 0 < augF (u (k + 1)) ∧ ∑ R, ∑ p : G.Production R, E (u (k + 1)) R p *
      (Real.log (E (u (k + 1)) R p / G.ruleMass (E (u (k + 1))) R) -
        Real.log ((G.cutIf cut).repricedOutput γ (u (k + 1)) R p)) ≤
      Real.log (augF (u (k + 2))) - Real.log (augF (u (k + 1))) := by
    intro k
    obtain ⟨h0, -, h2⟩ := sum_mul_log_sub_le_log_augFit_sub hadm cut hm0 hNpr d (hfedu (k + 1))
      (hQpos _ (hus k))
    refine ⟨h0, ?_⟩
    rw [hu1 (k + 1)]
    exact h2
  -- the fit converges to a positive limit
  obtain ⟨hmono, ℓ, hℓ⟩ := monotone_augFit_mapIterate hadm cut hm0 hNpr d hm
  change Monotone fun k => augF (u k) at hmono
  change Tendsto (fun k => augF (u k)) atTop (nhds ℓ) at hℓ
  have hℓpos : 0 < ℓ := (hgap 0).1.trans_le (hmono.ge_of_tendsto hℓ 1)
  have hdiff := hℓ.log_succ_sub_log hℓpos.ne'
  -- the gap in local coordinates around the limit point
  set Nt : (G.CoordIdx → ℝ) → G.ProdFun := fun ϑ =>
    G.expectedCountsUnder (d.posteriorMix (G.shareLaw cut γ (G.coordShares ϑ) s)) with hNtdef
  set Qt : (G.CoordIdx → ℝ) → G.ProdFun :=
    fun ϑ => G.drawnChart cut γ (G.coordShares ϑ) with hQtdef
  set Dt : (G.CoordIdx → ℝ) → ℝ := fun ϑ => ∑ R, ∑ p : G.Production R, (Nt ϑ + G.priorCounts cut γ
      m0 s Npr) R p *
    (Real.log ((Nt ϑ + G.priorCounts cut γ m0 s Npr) R p / G.ruleMass (Nt ϑ + G.priorCounts cut γ
        m0 s Npr) R) - Real.log (Qt ϑ R p)) with hDtdef
  have hcs : ∀ x, G.IsShareVector x → E x = Nt (G.simplexCoords x) + G.priorCounts cut γ m0 s Npr ∧
      (G.cutIf cut).repricedOutput γ x = Qt (G.simplexCoords x) := by
    intro x hx
    have hlaw := G.arm_repricedMeasure_eq_shareLaw cut γ x s
    refine ⟨?_, ?_⟩
    · simp only [hE, hNtdef, coordShares_simplexCoords hx.2, hlaw]
    · rw [hQshare x hx]
      simp only [hQtdef, coordShares_simplexCoords hx.2]
      rfl
  obtain ⟨hprobb, hfinb⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm
    cut d (G.isFed_arm_of_isShareVector hadm cut d hmbar)
  obtain ⟨hEpos, -⟩ := augmentedCounts_flow hadm cut hm0 hNpr _ hfinb
  obtain ⟨hsvb, hchartb, -⟩ := augmentedCounts_round hadm cut hm0 hNpr _ hfinb
  change ∀ R (p : G.Production R), 0 < E mbar R p at hEpos
  have hmassb : ∀ R, 0 < G.ruleMass (E mbar) R := by
    intro R
    obtain ⟨q⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (G.n_ne_zero R))
    exact lt_of_lt_of_le (hEpos R q) (Finset.single_le_sum (f := fun q => E mbar R q)
      (fun q _ => (hEpos R q).le) (Finset.mem_univ q))
  obtain ⟨hE0, hQ0⟩ := hcs mbar hmbar
  have hNtc : ∀ R (p : G.Production R), ContinuousAt (fun ϑ => (Nt ϑ + G.priorCounts cut γ m0 s
      Npr) R p)
      (G.simplexCoords mbar) := fun R p =>
    (continuousAt_expectedCountsUnder_posteriorMix_shareLaw hadm cut hmbar d R p).add
      continuousAt_const
  have hQtc : ∀ R (p : G.Production R), ContinuousAt (fun ϑ => Qt ϑ R p)
      (G.simplexCoords mbar) := by
    intro R p
    have h := (contDiffAt_drawnChart_coordShares hadm cut hmbar).continuousAt
    exact (continuous_apply p).continuousAt.comp ((continuous_apply R).continuousAt.comp h)
  have hDc : ContinuousAt Dt (G.simplexCoords mbar) := by
    refine tendsto_finsetSum _ fun R _ => ?_
    have hS0 : ∑ q, (Nt (G.simplexCoords mbar) + G.priorCounts cut γ m0 s Npr) R q ≠ 0 := by
      rw [← ruleMass_apply, ← hE0]; exact (hmassb R).ne'
    simp only [ruleMass_apply]
    exact Real.continuousAt_sum_mul_log_div_sum_sub_log
      (N := fun p ϑ => (Nt ϑ + G.priorCounts cut γ m0 s Npr) R p)
      (Q := fun p ϑ => Qt ϑ R p) (hNtc R) (hQtc R) hS0
      fun p => by rw [← hQ0]; exact (hQpos mbar hmbar R p).ne'
  -- along a subsequence tending to the limit point
  obtain ⟨ψ, hψ, hψT⟩ := hlim.tendsto_subseq
  have hψ1 : ∀ j, 1 ≤ j → ψ j = (ψ j - 1) + 1 := fun j hj => by
    have h3 : j ≤ ψ j := hψ.id_le j
    omega
  have hsc : Tendsto (fun j => G.simplexCoords (u (ψ j))) atTop (nhds (G.simplexCoords mbar)) :=
    (differentiable_simplexCoords.continuous.tendsto mbar).comp hψT
  have hDlim : Tendsto (fun j => Dt (G.simplexCoords (u (ψ j)))) atTop
      (nhds (Dt (G.simplexCoords mbar))) := hDc.tendsto.comp hsc
  have hbound : ∀ᶠ j in atTop, Dt (G.simplexCoords (u (ψ j))) ≤
      Real.log (augF (u (ψ j + 1))) - Real.log (augF (u (ψ j)))  := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hk := hψ1 j hj
    obtain ⟨h1, h2⟩ := hcs (u (ψ j)) (by rw [hk]; exact hus _)
    have hg := (hgap (ψ j - 1)).2
    rw [← hk, show ψ j - 1 + 2 = ψ j + 1 by omega] at hg
    simp only [hDtdef, ← h1, ← h2]
    exact hg
  have hDbar : Dt (G.simplexCoords mbar) ≤ 0 :=
    le_of_tendsto_of_tendsto hDlim (hdiff.comp hψ.tendsto_atTop) hbound
  -- the Gibbs equality case on every rule
  have hDbar' : ∑ R, ∑ p : G.Production R, E mbar R p *
      (Real.log (E mbar R p / G.ruleMass (E mbar) R) - Real.log (G.drawnChart cut γ mbar R p))
        ≤ 0 := by
    simp only [hDtdef, ← hE0, hQtdef, coordShares_simplexCoords hmbar.2] at hDbar
    exact hDbar
  have heq : G.drawnChart cut γ mbar = G.drawnChart cut γ (step mbar) := by
    funext R p
    rw [Real.eq_div_sum_of_sum_sum_mul_log_div_sum_sub_log_nonpos
      (q := G.drawnChart cut γ mbar) (N := E mbar) (drawnChart_safe hadm cut hmbar).2.1
      (drawnChart_safe hadm cut hmbar).1.2 (fun R p => (hEpos R p).le) hDbar' (hmassb R) p]
    exact (hchartb R p).symm
  exact ((bijOn_drawnChart hadm cut).injOn hmbar hsvb heq).symm

/-- **The MAP round is continuous at a share vector**, within the share vectors, at an admissible
grammar, on either arm, with base shares a share vector, a strength `N^pr > 0` and any observation
data. -/
theorem continuousWithinAt_mapRound (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr)
    (d : G.ObservationData s) {mbar : G.ProdFun} (hmbar : G.IsShareVector mbar) :
    ContinuousWithinAt (fun m' => ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
            G.priorCounts cut γ m0 s Npr))) {m' | G.IsShareVector m'} mbar := by
  set Nt : (G.CoordIdx → ℝ) → G.ProdFun := fun ϑ =>
    G.expectedCountsUnder (d.posteriorMix (G.shareLaw cut γ (G.coordShares ϑ) s)) with hNtdef
  set g : G.ProdFun → G.ProdFun :=
    fun x => Nt (G.simplexCoords x) + G.priorCounts cut γ m0 s Npr with hg
  have hgE : ∀ x, G.IsShareVector x → g x = (G.expectedCountsUnder (d.posteriorMix (cond cut
      (G.cutRepricedMeasure γ x s) (G.repricedMeasure γ x s))) + G.priorCounts cut γ m0 s Npr) := by
    intro x hx
    have hlaw := G.arm_repricedMeasure_eq_shareLaw cut γ x s
    simp only [hg, hNtdef, coordShares_simplexCoords hx.2, hlaw]
  have hgc : ContinuousAt g mbar := by
    refine continuousAt_pi.2 fun R => continuousAt_pi.2 fun p => ?_
    exact (ContinuousAt.comp (g := fun ϑ => Nt ϑ R p)
      (continuousAt_expectedCountsUnder_posteriorMix_shareLaw hadm cut hmbar d R p)
      differentiable_simplexCoords.continuous.continuousAt).add continuousAt_const
  obtain ⟨hprob, hfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm
    cut d (G.isFed_arm_of_isShareVector hadm cut d hmbar)
  obtain ⟨hpos, hflow, -⟩ := augmentedCounts_flow hadm cut hm0 hNpr _ hfin
  rw [← hgE mbar hmbar] at hpos hflow
  have hcs := continuousWithinAt_countSystemShares_of_pos hadm cut m0 hpos (by linarith) hflow
  have hcomp := hcs.comp hgc.continuousWithinAt (s := {m' | G.IsShareVector m'}) fun x _ R p =>
    add_nonneg ENNReal.toReal_nonneg (priorCounts_pos hadm cut hm0 hNpr R p).le
  refine hcomp.congr (fun y hy => ?_) ?_
  · change _ = (G.cutIf cut).countSystemShares γ m0 (g y)
    rw [hgE y hy]
  · change _ = (G.cutIf cut).countSystemShares γ m0 (g mbar)
    rw [hgE mbar hmbar]

/-- **The MAP rounds have a limit point inside, and every limit point is fixed and stationary.** At
an admissible grammar, on either arm, with base shares a share vector, a strength `N^pr > 0` and
observation data whose observations are finite sets of derivations, from every fed start: the MAP
rounds have a limit point and it is a share vector; every limit point is fixed by the MAP round, is
a stationary point of the augmented fit in the local share coordinates, and the augmented fit along
the rounds tends to its value there; and a limit point having a neighbourhood with no other fixed
share vector is the limit of the rounds. -/
theorem mapIterate_limit_of_finite (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr)
    (d : G.ObservationData s) (hfin : ∀ i, (d.obs i).carrier.Finite) {m : G.ProdFun}
    (hm : IsFedAt cut G γ d m) :
    -- the rounds have a limit point, and it is a share vector
    (∃ mbar : G.ProdFun, G.IsShareVector mbar ∧
      MapClusterPt mbar atTop (mapIterateAt cut G γ m0 Npr d m)) ∧
    -- every limit point is fixed by the round, stationary for the fit, and has the limit fit
    (∀ mbar : G.ProdFun, MapClusterPt mbar atTop (mapIterateAt cut G γ m0 Npr d m) →
      mapRoundAt cut G γ m0 Npr d mbar = mbar ∧
        HasFDerivAt (fun ϑ => augFitAt cut G γ m0 Npr d (G.coordShares ϑ))
          (0 : (G.CoordIdx → ℝ) →L[ℝ] ℝ) (G.simplexCoords mbar) ∧
        Tendsto (fun k => augFitAt cut G γ m0 Npr d (mapIterateAt cut G γ m0 Npr d m k)) atTop
          (𝓝 (augFitAt cut G γ m0 Npr d mbar))) ∧
    -- a limit point isolated among the fixed share vectors is the limit
    ∀ mbar : G.ProdFun, MapClusterPt mbar atTop (mapIterateAt cut G γ m0 Npr d m) →
      (∃ U ∈ 𝓝 mbar, ∀ m' ∈ U, G.IsShareVector m' →
        mapRoundAt cut G γ m0 Npr d m' = m' → m' = mbar) →
      Tendsto (mapIterateAt cut G γ m0 Npr d m) atTop (𝓝 mbar) := by
  obtain ⟨Bn, hBn⟩ := exists_nodeCount_le_of_finite d hfin
  have hB : ∀ i, ∀ τ ∈ (d.obs i).carrier, (DerivationLaw.nodeCount τ : ℝ) ≤ Bn := fun i τ hτ =>
    Nat.cast_le.2 (hBn i τ hτ)
  obtain ⟨K, hK, hKs, hKm⟩ := exists_isCompact_mapIterate_mem hadm cut hm0 hNpr d hB
  set step : G.ProdFun → G.ProdFun := (fun m' => ((G.cutIf cut).countSystemShares γ m0
      (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m' s)
          (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s Npr))) with hstep
  set u : ℕ → G.ProdFun := fun k => step^[k] m with hu
  have hu1 : ∀ k, u (k + 1) = step (u k) := fun k => Function.iterate_succ_apply' _ k m
  set augF : G.ProdFun → ℝ := fun x => (cond cut (G.cutEmLikelihood γ d x) (G.emLikelihood γ d x) *
      ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ x R p ^ G.priorCounts cut γ m0 s
          Npr R p) with haugF
  have hfix : ∀ mbar, MapClusterPt mbar atTop u → step mbar = mbar := fun mbar h =>
    mapRound_eq_of_mapClusterPt hadm cut hm0 hNpr d hB hm h
  have hsv : ∀ mbar, MapClusterPt mbar atTop u → G.IsShareVector mbar := fun mbar h =>
    isShareVector_of_mapClusterPt_mapIterate hadm cut hm0 hNpr d hB hm h
  have hsucc : ∀ k, u (k + 1) ∈ K := fun k => hKm m hm k
  -- existence
  have hex : ∃ mbar : G.ProdFun, G.IsShareVector mbar ∧ MapClusterPt mbar atTop u := by
    have hfr : ∃ᶠ k in atTop, u k ∈ K := by
      refine ((eventually_ge_atTop 1).mono fun k hk => ?_).frequently
      rw [show k = (k - 1) + 1 by omega]
      exact hsucc _
    obtain ⟨mbar, hmK, hcl⟩ := hK.exists_mapClusterPt_of_frequently hfr
    exact ⟨mbar, hKs _ hmK, hcl⟩
  -- fixed, stationary, fit limit
  have hlimit : ∀ mbar, MapClusterPt mbar atTop u → step mbar = mbar ∧
      HasFDerivAt (fun ϑ => augF (G.coordShares ϑ)) (0 : (G.CoordIdx → ℝ) →L[ℝ] ℝ)
        (G.simplexCoords mbar) ∧ Tendsto (fun k => augF (u k)) atTop (nhds (augF mbar)) := by
    intro mbar h
    have hmbar := hsv mbar h
    have hf := hfix mbar h
    have hD := hasFDerivAt_augFit_coordShares_of_mapRound_eq hadm cut hm0 hNpr d hmbar hf
    refine ⟨hf, hD, ?_⟩
    obtain ⟨-, ℓ, hℓ⟩ := monotone_augFit_mapIterate hadm cut hm0 hNpr d hm
    change Tendsto (fun k => augF (u k)) atTop (nhds ℓ) at hℓ
    obtain ⟨ψ, hψ, hψT⟩ := h.tendsto_subseq
    have hsc : Tendsto (fun j => G.simplexCoords (u (ψ j))) atTop
        (nhds (G.simplexCoords mbar)) :=
      (differentiable_simplexCoords.continuous.tendsto mbar).comp hψT
    have h1 : Tendsto (fun j => augF (u (ψ j))) atTop (nhds (augF mbar)) := by
      have h2 := hD.continuousAt.tendsto.comp hsc
      rw [Function.comp_def, coordShares_simplexCoords hmbar.2] at h2
      refine h2.congr fun j => ?_
      have hfedj : (if cut then G.IsCutFed γ d (u (ψ j)) else G.IsFed γ d (u (ψ j))) := by
        cases hj : ψ j with
        | zero => exact hm
        | succ k => exact (mapRound_iterate_safe hadm cut hm0 hNpr d hm k).2.2
      have hsh : G.IsShareNormalized (u (ψ j)) :=
        ((G.isFed_arm_iff cut γ d (u (ψ j))).1 hfedj).1.share
      change augF (G.coordShares (G.simplexCoords (u (ψ j)))) = augF (u (ψ j))
      rw [coordShares_simplexCoords hsh]
    have heq := tendsto_nhds_unique (hℓ.comp hψ.tendsto_atTop) h1
    rwa [heq] at hℓ
  -- the isolated case
  have hiso : ∀ mbar, MapClusterPt mbar atTop u →
      (∃ V' ∈ nhds mbar, ∀ m' ∈ V', G.IsShareVector m' → step m' = m' → m' = mbar) →
      Tendsto u atTop (nhds mbar) := by
    intro mbar hlim ⟨U', hU', hUfix⟩
    have hmbar := hsv mbar hlim
    refine tendsto_iterate_of_isolated_mapClusterPt (Eventually.of_forall hu1) hK
      ((eventually_ge_atTop 1).mono fun k hk => ?_) hlim (hfix mbar hlim)
      ((continuousWithinAt_mapRound hadm cut hm0 hNpr d hmbar).mono hKs) hU'
      fun y hy hyK hyu => hUfix y hy (hKs y hyK) (hfix y hyu)
    rw [show k = (k - 1) + 1 by omega]
    exact hsucc _
  exact ⟨hex, hlimit, hiso⟩

end Skeleton

end PricedGrammars
