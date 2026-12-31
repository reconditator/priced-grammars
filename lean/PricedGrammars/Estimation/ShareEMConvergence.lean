/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.GatedShare
import PricedGrammars.Classical.InformationTheory.Gibbs
import PricedGrammars.Classical.Topology.ClusterPoint
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Estimation.PlugInEfficiency
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.ShareAtCountsClosed
import PricedGrammars.Estimation.ShareEMFit
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Estimation.ShareScoreIdentity
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ShareBox

/-!
# Convergence of expectation-maximisation in shares: stationary fixed points, limit points,
  convergence

At an admissible grammar `G` with start `s` and charge `γ`, on either arm (the full skeleton or the
cut skeleton, `G.cutIf cut`), with base shares `m⁰` a share vector and any observation data
`O_1, …, O_N` with provenance weights `ω_i`, this module studies the rounds `m, m⁺, m⁺⁺, …` of
expectation-maximisation in shares from a fed start, and the fit
`e^{ℓ(m)} = Π_i P_m(O_i)^{ω_i}` read in the local share coordinates. It proves, in order:

* **Fixed points are stationary.** A share vector (strictly positive, normalised per rule) fixed
  by the round is a stationary point of the fit. The route is Fisher's identity in shares: the
  derivative of `ℓ` along a coordinate is the expected score under the posterior mixture
  `P^post_m = Σ_i ω_i·P_m(· | O_i)`; the score is a sum over productions of use counts times
  entries of the chart differential over the drawn rows; at a fixed point the drawn row of every
  counted rule is its posterior count ratio, so the expected score collapses to rule masses times
  column sums of the chart differential, which vanish.
* **Strictly positive limit points are fixed and stationary.** Across one round from a fed `m`,
  the gain in `ℓ` is at least `D(m) = Σ_R Σ_p N_m(p)·(ln(N_m(p)/N_m(R)) − ln Q_m(p))`, where `N_m`
  are the posterior expected counts and `Q_m` the pricing output at `m`. The fit is nondecreasing,
  at most one and positive along the iterates, so these gains tend to zero; along a subsequence
  tending to a strictly positive limit point this gives `D ≤ 0` there, and the Gibbs equality case
  for counts (`Real.sum_mul_log_div_sum_sub_nonneg_and_eq`) makes the drawn row of every counted
  rule its posterior count ratio, the fixed-point condition. This route avoids continuity of the
  round.
* **Limit points exist, the fit converges, and isolated limit points are limits.** The rounds
  always have a limit point among the closed share vectors; at a strictly positive limit point the
  fit converges to its value there; and a strictly positive limit point that is isolated among the
  strictly positive fixed points of the round (in particular, any strictly positive limit point
  when the round has finitely many strictly positive fixed points) is the limit of the rounds.

## Main results

### Stationarity at a fixed point

* `Skeleton.integral_score_posteriorMix_eq_zero` — at an admissible grammar, on either arm,
  base shares a share vector: at a share vector `m` fixed by the EM step, every coordinate of the
  score at `m` integrates to zero under the posterior mixture of the law at `m`.
* `Skeleton.hasFDerivAt_emLikelihood_coordShares_of_emStep_eq` — under the same
  hypotheses, the fit `ϑ ↦ L(coordShares ϑ)` (`emLikelihood`, or `cutEmLikelihood` on the cut
  arm) has derivative `0` at `simplexCoords m`.

* `Skeleton.hasFDerivAt_log_observationLikelihood_coordShares` — at a share vector of an
  admissible grammar, on either arm, the log of the observed likelihood of the share law is
  differentiable in the local share coordinates, with derivative along each coordinate the integral
  of the score under the posterior mixture.
* `Skeleton.hasFDerivAt_sum_mul_log_drawnChart_coordShares` — at a share vector of an
  admissible grammar, on either arm, the count log-likelihood of any real count vector is
  differentiable in the local share coordinates.

### Limit points

* `Skeleton.exists_mem_obs_useCount_pos_of_expectedCountsUnder_pos` — a production with
  positive expected count under the posterior mixture of any law is used by some derivation of
  some observation.
* `Skeleton.sum_mul_log_sub_le_log_observationLikelihood_sub` — for proper subcritical rows
  `Q`, `Q'` with `Q'` the count ratios of the posterior expected counts `N` of the law of `Q`, every
  observation of positive mass: `Σ_p N(p)·(ln Q'(p) − ln Q(p)) ≤ ℓ(Q') − ℓ(Q)`.
* `Skeleton.continuousAt_expectedCountsUnder_posteriorMix_shareLaw` — at a share vector of
  an admissible grammar, on either arm, the posterior expected count of every production under the
  law at the shares of local coordinates is continuous at the coordinates of the share vector.
* `Skeleton.emStep_eq_and_hasFDerivAt_of_mapClusterPt` — at an admissible grammar, on either
  arm, base shares a share vector: for a fed start and a share vector `m^lim` that is a cluster
  point of the iterates (`MapClusterPt` along `atTop`), the EM step fixes `m^lim` and the fit in
  local coordinates has derivative `0` at `simplexCoords m^lim`.

### Convergence

* `Skeleton.continuousWithinAt_countSystemShares_of_support` — the count-system shares are
  continuous at an anchored conserving count vector along nonnegative count vectors whose counted
  productions reference counted rules and that count no new rule.
* `Skeleton.continuousWithinAt_emStep` — the round is continuous, within the share vectors,
  at every strictly positive share vector.
* `Skeleton.exists_isClosedShare_mapClusterPt_emIterate` — from a fed start the rounds have
  a cluster point that is a closed share vector.
* `Skeleton.tendsto_emLikelihood_emIterate_of_mapClusterPt` — at a strictly positive cluster
  point the fit along the rounds tends to the fit there.
* `Skeleton.tendsto_emIterate_of_mapClusterPt_of_isolated` — a strictly positive cluster
  point with a neighbourhood holding no other strictly positive fixed point of the round is the
  limit of the rounds.
* `Skeleton.tendsto_emIterate_of_mapClusterPt_of_finite` — when the round has finitely many
  strictly positive fixed points, the rounds converge to every strictly positive cluster point.

## Modeling decisions

* **Objects.** The round, the iterates, the fit and the fed set are `emStep`, `emIterate`,
  `emLikelihood`, `IsFed` and their cut versions, selected by a flag `cut` through `cond` / `if`
  (read with `bif`), as in `arm_emLikelihood_le_emStep`; the proofs read them on the priced
  skeleton `G.cutIf cut` (the law at `m` is `rowsMeasure` of the re-priced output), and read
  the round as the count-system shares, on the priced skeleton, of the posterior expected counts.
  The integrals under the posterior mixture are those of `ShareEM`, and the law at `m` on the priced
  skeleton of either arm is read as the share law of `ShareScore` through `ShareEMRounds`.
* **Topology.** Production functions carry the product topology (the sup metric over the finitely
  many productions); a limit point is `MapClusterPt` along `atTop`; the space is first countable,
  so a cluster point is the limit of a subsequence. "Strictly positive" is `IsShareVector`. The
  closed share vectors form a compact set (`Skeleton.isCompact_setOf_isClosedShare`), where
  the cluster points live.
* **Local coordinates** are the chart `simplexCoords` with inverse `coordShares` (the pivot of each
  rule carries `n_R` minus the other coordinates). Near the coordinates of a share vector the
  shares of the coordinates are share vectors (`eventually_isShareVector_coordShares`), where the
  law on the priced skeleton is `shareLaw` of the drawn rows `drawnChart`; the fit is
  differentiated, and continuity of the counts proved, through that local agreement, and
  transported to the iterates, which are closed share vectors.
* **Each observation mass** `P_ϑ(O_i)` is the expectation of the indicator of `O_i` under
  `shareLaw`, differentiated by the score identity `hasFDerivAt_integral_coordShares`; it is
  positive at a share vector because a share vector is fed (`isFed_arm_of_isShareVector`).
* **The fixed point** is read through the maximisation step: its drawn row on every rule with
  positive posterior mass is the posterior count ratio (`repricedOutput_mStep`); on rules with zero
  posterior mass every posterior count is zero and the rule contributes nothing. A rule not
  counted at a limit point is counted at no fed share vector, so the iterates carry the base
  shares there.
* **Continuity of the round.** At a strictly positive share vector the rules of zero posterior
  count are the same for every share vector nearby, and the round carries the base shares there.
  On the other rules the count-system shares read only the counted rules
  (`Skeleton.countSystemShares_eq_ite_splice`), so the counts of the uncounted rules may be
  replaced by the base's expected uses; the spliced counts are nonnegative with positive mass at
  every rule and a count matrix of spectral radius below one, where the count-system shares are
  continuous.
* **Convergence.** The isolated case is an escape argument needing no bound on the step length:
  rounds that left a small ball around the limit point infinitely often would land infinitely
  often in a compact annulus of closed share vectors near it, whose cluster point would be a
  second strictly positive fixed point.
* **Conventions.** Logarithms are `Real.log` (so `0·ln 0` terms vanish); expected counts are the
  `toReal` of lower integrals; masses are read by `toReal`.
* Nothing here forms or edits a probability row: the laws are the pricing outputs of share
  vectors, the posterior mixture conditions a measured law on the external observations, and the
  round installs the count-system shares of the posterior expected counts.

## Scope

* The limit point given by `exists_isClosedShare_mapClusterPt_emIterate` is a closed share vector
  only: neither its strict positivity nor a productive support is claimed.
* The stationarity, fit and convergence results are stated at strictly positive fixed points and
  limit points only; at a closed fixed point or limit point on a face (a share zero somewhere) the
  shares of nearby coordinates are not share vectors, and the face is not treated here. A closed
  fixed point is stationary within its own face
  (`Skeleton.hasFDerivWithinAt_emLikelihood_face_of_emStep_eq`, in `ShareEMFaceStationarity`).
* Only the first-order condition is proved: no claim that a fixed point is a local maximum of the
  fit, or that stationary points are fixed points.
* Convergence is proved only when the strictly positive fixed points near the limit point are
  isolated from it. When they form a continuum near it, convergence of the shares is not claimed.
  No rate of convergence is stated.
* The grammar is admissible at its charge, the base shares are a share vector and the start is fed
  (continuity of the round asks neither); the observation data are arbitrary. Both arms are
  covered.
-/

@[expose] public section
section FixedPointStationarity

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

variable [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **At a strictly positive fixed point the posterior expected score vanishes.** At an admissible
grammar, on either arm, with base shares a share vector, if a share vector `m` is fixed by the EM
step then every coordinate of the score at `m` integrates to zero under the posterior mixture of
the law at `m`. -/
theorem integral_score_posteriorMix_eq_zero (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (d : G.ObservationData s) {m : G.ProdFun}
    (hm : G.IsShareVector m)
    (hfix : (bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) = m) (b : G.CoordIdx) :
    ∫ τ, G.score cut γ m τ b ∂d.posteriorMix (G.shareLaw cut γ m s) = 0 := by
  classical
  have hlaw := G.arm_repricedMeasure_eq_shareLaw cut γ m s
  obtain ⟨hqprob, hqfin⟩ := G.posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed hadm
    cut d (G.isFed_arm_of_isShareVector hadm cut d hm)
  have hrow := G.repricedOutput_mStep s γ hadm cut hm0 _ hqfin
  have hfix' : ((bif cut then G.cutMStep γ m0 (d.posteriorMix
      (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s)) else G.mStep γ m0
      (d.posteriorMix (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s)) :
        (G.cutIf cut).ProdFun)) = m := by
    cases cut
    · rw [cond_false] at hfix ⊢
      refine (cond_false _ _).trans ?_
      unfold emStep at hfix
      exact hfix
    · rw [cond_true] at hfix ⊢
      refine (cond_true _ _).trans ?_
      unfold cutEmStep at hfix
      exact hfix
  rw [hfix', hlaw] at hrow
  have hg : (G.cutIf cut).IsGatedClosedShare m :=
    IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hm.1 hm.2
  rw [← (Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hg).1] at hrow
  have hprob := isProbabilityMeasure_shareLaw hadm cut hm s
  have hQpos := (drawnChart_safe (s := s) hadm cut hm).2.1
  set P := G.shareLaw cut γ m s with hP
  set q := d.posteriorMix P with hq
  set N := G.expectedCountsUnder q
  set Q := G.drawnChart cut γ m with hQ
  -- the score as a sum over productions
  have hscore : ∀ τ : G.Derivation s, G.score cut γ m τ b =
      ∑ a : (Σ R : V, G.Production R),
        (τ.useCount a : ℝ) * (G.chartCoordJacobian cut γ m a b / Q a.1 a.2) := by
    intro τ
    rw [score_eq_pathStat hadm cut hm, pathStat_eq_sum_useCount]
  -- integrability of the use counts under the law at `m`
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
  refine Finset.sum_eq_zero fun R _ => ?_
  by_cases hR : 0 < G.ruleMass N R
  · have hcol := sum_chartCoordJacobian hadm cut hm R b
    calc ∑ p : G.Production R, N R p * (G.chartCoordJacobian cut γ m ⟨R, p⟩ b / Q R p)
        = ∑ p : G.Production R, G.ruleMass N R * G.chartCoordJacobian cut γ m ⟨R, p⟩ b := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have h1 := hrow R hR p
          have h2 : 0 < Q R p := hQpos R p
          rw [h1] at h2 ⊢
          have h3 : N R p ≠ 0 := by
            intro h
            rw [h, zero_div] at h2
            exact lt_irrefl _ h2
          field_simp
      _ = 0 := by rw [← Finset.mul_sum, hcol, mul_zero]
  · have hnn : ∀ p : G.Production R, 0 ≤ N R p := fun p => ENNReal.toReal_nonneg
    have hz : ∀ p : G.Production R, N R p = 0 := by
      have h0 : G.ruleMass N R = 0 :=
        le_antisymm (not_lt.1 hR) (Finset.sum_nonneg fun p _ => hnn p)
      intro p
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hnn p)).1 h0 p (Finset.mem_univ _)
    simp [hz]

/-- **Every observation has positive mass under the law at a share vector**, at an admissible
grammar, on either arm. -/
theorem shareLaw_obs_pos_of_isShareVector (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (d : G.ObservationData s) {m : G.ProdFun} (hm : G.IsShareVector m) (i : Fin d.size) :
    0 < G.shareLaw cut γ m s (d.obs i).carrier := by
  rw [← G.arm_repricedMeasure_eq_shareLaw cut γ m s]
  have hfed := G.isFed_arm_of_isShareVector hadm cut d hm
  cases cut
  · exact (show G.IsFed γ d m from hfed).obs_pos i
  · exact (show G.IsCutFed γ d m from hfed).obs_pos i

/-- **The fit on either arm is the observed likelihood of the share law**, at every shares `m`. -/
theorem arm_emLikelihood_eq_observationLikelihood_shareLaw (cut : Bool) (γ : G.ProdFun)
    (d : G.ObservationData s) (m : G.ProdFun) :
    (bif cut then G.cutEmLikelihood γ d m else G.emLikelihood γ d m) =
      d.observationLikelihood (G.shareLaw cut γ m s) := by
  rw [← G.arm_repricedMeasure_eq_shareLaw cut γ m s]
  cases cut
  · exact emLikelihood_eq _ _ _ _
  · exact cutEmLikelihood_eq _ _ _ _

/-- **The log of the observed likelihood is differentiable in the local share coordinates** at a
share vector `m` of an admissible grammar, on either arm, and its derivative along a coordinate
`b` is the integral of the score at `m` along `b` under the posterior mixture of the law at `m`. -/
theorem hasFDerivAt_log_observationLikelihood_coordShares (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (d : G.ObservationData s) {m : G.ProdFun} (hm : G.IsShareVector m) :
    DifferentiableAt ℝ (fun ϑ => Real.log
        (d.observationLikelihood (G.shareLaw cut γ (G.coordShares ϑ) s))) (G.simplexCoords m) ∧
      ∀ b, fderiv ℝ (fun ϑ => Real.log
          (d.observationLikelihood (G.shareLaw cut γ (G.coordShares ϑ) s)))
          (G.simplexCoords m) (Pi.single b 1) =
        ∫ τ, G.score cut γ m τ b ∂d.posteriorMix (G.shareLaw cut γ m s) := by
  classical
  have hprob := isProbabilityMeasure_shareLaw hadm cut hm s
  set P := G.shareLaw cut γ m s with hP
  set ϑ0 := G.simplexCoords m with hϑ0
  have hm' : G.coordShares ϑ0 = m := coordShares_simplexCoords hm.2
  -- the mass of each observation, as a function of the coordinates
  set f : Fin d.size → (G.CoordIdx → ℝ) → ℝ := fun i ϑ =>
    ∫ τ, (d.obs i).carrier.indicator 1 τ ∂G.shareLaw cut γ (G.coordShares ϑ) s with hf
  have hfd : ∀ i, DifferentiableAt ℝ (f i) ϑ0 ∧ ∀ b, fderiv ℝ (f i) ϑ0 (Pi.single b 1) =
      ∫ τ, (d.obs i).carrier.indicator 1 τ * G.score cut γ m τ b ∂P := fun i =>
    hasFDerivAt_integral_coordShares hadm cut hm (c := 1) (k := 0) fun τ => by
      by_cases h : τ ∈ (d.obs i).carrier <;> simp [h]
  have hfm : ∀ ϑ i, f i ϑ = (G.shareLaw cut γ (G.coordShares ϑ) s (d.obs i).carrier).toReal := by
    intro ϑ i
    simp only [hf]
    rw [integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _), measureReal_def]
  have hfpos : ∀ ϑ, G.IsShareVector (G.coordShares ϑ) → ∀ i, 0 < f i ϑ := by
    intro ϑ hϑ i
    have := isProbabilityMeasure_shareLaw hadm cut hϑ s
    rw [hfm]
    exact ENNReal.toReal_pos (shareLaw_obs_pos_of_isShareVector hadm cut d hϑ i).ne'
      (measure_ne_top _ _)
  have hf0 : ∀ i, f i ϑ0 = (P (d.obs i).carrier).toReal := fun i => by rw [hfm, hm']
  have hpos0 : ∀ i, 0 < f i ϑ0 := fun i => hfpos ϑ0 (by rw [hm']; exact hm) i
  have hF : HasFDerivAt (fun ϑ => ∑ i, d.weight i * Real.log (f i ϑ))
      (∑ i, d.weight i • ((f i ϑ0)⁻¹ • fderiv ℝ (f i) ϑ0)) ϑ0 :=
    HasFDerivAt.fun_sum fun i _ =>
      ((hfd i).1.hasFDerivAt.log (hpos0 i).ne').const_mul (d.weight i)
  have h := hF.congr_of_eventuallyEq (f₁ := fun ϑ => Real.log
      (d.observationLikelihood (G.shareLaw cut γ (G.coordShares ϑ) s))) (by
    filter_upwards [eventually_isShareVector_coordShares hm] with ϑ hϑ
    rw [ObservationData.observationLikelihood_eq]
    simp_rw [← hfm ϑ]
    rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hfpos ϑ hϑ i) _).ne']
    exact Finset.sum_congr rfl fun i _ => by rw [Real.log_rpow (hfpos ϑ hϑ i)])
  refine ⟨h.differentiableAt, fun b => ?_⟩
  have hscoreP : Integrable (fun τ => G.score cut γ m τ b) P :=
    (memLp_score hadm cut hm b).integrable one_le_two
  rw [h.fderiv, ObservationData.integral_posteriorMix d hscoreP, FunLike.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, (hfd i).2 b, hf0 i]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  by_cases hτ : τ ∈ (d.obs i).carrier <;> simp [hτ]

/-- **A count log-likelihood is differentiable in the local share coordinates** at a share vector
`m` of an admissible grammar, on either arm: for every real vector `N` on the productions,
`ϑ ↦ Σ_R Σ_p N(p)·ln P(p|R)`, the rows drawn at the shares of the coordinates `ϑ`, is
differentiable at the coordinates of `m`, with derivative `Σ_R Σ_p N(p)·J(p, b)/P_m(p|R)` along the
coordinate `b`, `J` the chart differential. -/
theorem hasFDerivAt_sum_mul_log_drawnChart_coordShares (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) (N : G.ProdFun) :
    DifferentiableAt ℝ (fun ϑ => ∑ R, ∑ p : G.Production R,
        N R p * Real.log (G.drawnChart cut γ (G.coordShares ϑ) R p)) (G.simplexCoords m) ∧
      ∀ b, fderiv ℝ (fun ϑ => ∑ R, ∑ p : G.Production R,
          N R p * Real.log (G.drawnChart cut γ (G.coordShares ϑ) R p))
          (G.simplexCoords m) (Pi.single b 1) =
        ∑ R, ∑ p : G.Production R,
          N R p * (G.chartCoordJacobian cut γ m ⟨R, p⟩ b / G.drawnChart cut γ m R p) := by
  classical
  have hm' : G.coordShares (G.simplexCoords m) = m := coordShares_simplexCoords hm.2
  set ϑ0 := G.simplexCoords m with hϑ0
  set Qt : (G.CoordIdx → ℝ) → G.ProdFun := fun ϑ => G.drawnChart cut γ (G.coordShares ϑ) with hQt
  have hQd : HasFDerivAt Qt (fderiv ℝ Qt ϑ0) ϑ0 :=
    (differentiableAt_drawnChart_coordShares hadm cut hm).hasFDerivAt
  have hQ0 : ∀ R (p : G.Production R), Qt ϑ0 R p = G.drawnChart cut γ m R p := fun R p => by
    simp only [hQt, hm']
  have h : HasFDerivAt (fun ϑ => ∑ R, ∑ p : G.Production R, N R p * Real.log (Qt ϑ R p))
      (∑ R, ∑ p : G.Production R, N R p • ((Qt ϑ0 R p)⁻¹ •
        (ContinuousLinearMap.proj (R := ℝ) p).comp
          ((ContinuousLinearMap.proj (R := ℝ) R).comp (fderiv ℝ Qt ϑ0)))) ϑ0 := by
    refine HasFDerivAt.fun_sum fun R _ => HasFDerivAt.fun_sum fun p _ =>
      ((hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hQd R) p).log ?_).const_mul (N R p)
    rw [hQ0]
    exact ((drawnChart_safe hadm cut hm).2.1 R p).ne'
  refine ⟨h.differentiableAt, fun b => ?_⟩
  rw [h.fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, chartCoordJacobian_apply, hQ0]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, hQt, hϑ0]
  ring

/-- **A strictly positive fixed point of the EM step is a stationary point of the fit.** At an
admissible grammar, on either arm, with base shares a share vector, if a share vector `m` is fixed
by the EM step then the observed likelihood `Π_i P(O_i)^{ω_i}` read in the local share coordinates
has derivative zero at the coordinates of `m`. -/
theorem hasFDerivAt_emLikelihood_coordShares_of_emStep_eq (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (d : G.ObservationData s)
    {m : G.ProdFun} (hm : G.IsShareVector m)
    (hfix : (bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) = m) :
    HasFDerivAt (fun ϑ => bif cut then G.cutEmLikelihood γ d (G.coordShares ϑ)
        else G.emLikelihood γ d (G.coordShares ϑ))
      (0 : (G.CoordIdx → ℝ) →L[ℝ] ℝ) (G.simplexCoords m) := by
  classical
  obtain ⟨hd, hfd⟩ := hasFDerivAt_log_observationLikelihood_coordShares hadm cut d hm
  have hzero : fderiv ℝ (fun ϑ => Real.log
      (d.observationLikelihood (G.shareLaw cut γ (G.coordShares ϑ) s)))
      (G.simplexCoords m) = 0 := by
    refine ContinuousLinearMap.ext fun δ => ?_
    rw [clm_apply_eq_sum_single _ δ, zero_apply]
    exact Finset.sum_eq_zero fun b _ => by
      rw [hfd b, integral_score_posteriorMix_eq_zero hadm cut hm0 d hm hfix b, smul_zero]
  have hlog := hd.hasFDerivAt
  rw [hzero] at hlog
  have hexp := hlog.exp
  rw [smul_zero] at hexp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_isShareVector_coordShares hm] with ϑ hϑ
  have := isProbabilityMeasure_shareLaw hadm cut hϑ s
  rw [arm_emLikelihood_eq_observationLikelihood_shareLaw,
    Real.exp_log (observationLikelihood_pos d fun i =>
      shareLaw_obs_pos_of_isShareVector hadm cut d hϑ i)]

end Skeleton

end PricedGrammars

end FixedPointStationarity

section LimitPoints

open scoped BigOperators ENNReal Topology

open MeasureTheory ProbabilityTheory Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

variable [DecidableEq V] {G : Skeleton V} {s : V}

/-- **A production counted by a posterior mixture is used inside an observation**: if the
posterior mixture of any law `P` gives a production a positive expected count, some derivation
of some observation uses that production. -/
theorem exists_mem_obs_useCount_pos_of_expectedCountsUnder_pos (d : G.ObservationData s)
    (P : Measure (G.Derivation s)) {T : V} {p : G.Production T}
    (h : 0 < G.expectedCountsUnder (d.posteriorMix P) T p) :
    ∃ i, ∃ τ ∈ (d.obs i).carrier, 0 < τ.useCount ⟨T, p⟩ := by
  by_contra hne
  push Not at hne
  refine h.ne' ?_
  rw [expectedCountsUnder_apply, ObservationData.posteriorMix_eq, lintegral_finsetSum_measure]
  refine (ENNReal.toReal_eq_zero_iff _).2 (Or.inl (Finset.sum_eq_zero fun i _ => ?_))
  rw [lintegral_smul_measure, ProbabilityTheory.cond, lintegral_smul_measure]
  have hz : ∫⁻ τ, DerivationLaw.derivProductionCount G p τ
      ∂P.restrict (d.obs i).carrier = 0 := by
    refine (lintegral_congr_ae (ae_restrict_of_forall_mem MeasurableSet.of_discrete
      fun τ hτ => ?_)).trans lintegral_zero
    rw [← VisitationNeumann.useCount_cast, Nat.le_zero.mp (hne i τ hτ)]
    simp
  rw [hz, smul_zero, smul_zero]

/-- **The quantitative ascent of the fit.** Let `Q`, `Q'` be proper subcritical row assignments
with derivation laws `P`, `P'` from `s`, every observation of positive `P`-mass, and `Q'` equal to
the count ratios `N(p)/N(R)` of the posterior expected counts `N` of `P` on every counted rule.
Then the gain in log observed likelihood from `P` to `P'` is at least
`Σ_p N(p)·(ln Q'(p) − ln Q(p))`. -/
theorem sum_mul_log_sub_le_log_observationLikelihood_sub {Q Q' : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (hQ' : G.IsProperLaw Q')
    (hsub' : G.IsSubcriticalLaw Q') (d : G.ObservationData s)
    (hpos : ∀ i, 0 < G.derivationMeasure Q hQ s (d.obs i).carrier)
    (hratio : ∀ R, 0 < G.ruleMass (G.expectedCountsUnder
        (d.posteriorMix (G.derivationMeasure Q hQ s))) R → ∀ p : G.Production R,
      Q' R p = G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure Q hQ s)) R p /
        G.ruleMass (G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure Q hQ s))) R) :
    ∑ T, ∑ p : G.Production T, G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure Q hQ s)) T
        p *
        (Real.log (Q' T p) - Real.log (Q T p)) ≤
      Real.log (d.observationLikelihood (G.derivationMeasure Q' hQ' s)) -
        Real.log (d.observationLikelihood (G.derivationMeasure Q hQ s)) := by
  refine sum_mul_log_sub_le_log_observationLikelihood_sub_of_pos hQ hsub hQ' hsub' d hpos
    (fun T p h => ?_)
  have hm : 0 < G.ruleMass (G.expectedCountsUnder
      (d.posteriorMix (G.derivationMeasure Q hQ s))) T :=
    lt_of_lt_of_le h (Finset.single_le_sum
      (fun q _ => by rw [PricedGrammars.Skeleton.expectedCountsUnder]; positivity)
        (Finset.mem_univ p))
  rw [hratio T hm p]; exact div_pos h hm

/-- **The posterior expected counts are continuous in the local share coordinates** at a share
vector of an admissible grammar, on either arm: for any observation data and any production, the
expected count under the posterior mixture of the law at the shares of local coordinates `ϑ` is
continuous at the coordinates of the share vector. -/
theorem continuousAt_expectedCountsUnder_posteriorMix_shareLaw {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    (d : G.ObservationData s) (T : V) (p : G.Production T) :
    ContinuousAt (fun ϑ => G.expectedCountsUnder
      (d.posteriorMix (G.shareLaw cut γ (G.coordShares ϑ) s)) T p) (G.simplexCoords m) := by
  classical
  set A : Fin d.size → (G.CoordIdx → ℝ) → ℝ := fun i ϑ =>
    ∫ τ, (d.obs i).carrier.indicator 1 τ ∂G.shareLaw cut γ (G.coordShares ϑ) s with hAdef
  set B : Fin d.size → (G.CoordIdx → ℝ) → ℝ := fun i ϑ =>
    ∫ τ, (d.obs i).carrier.indicator (fun τ => (τ.useCount ⟨T, p⟩ : ℝ)) τ
      ∂G.shareLaw cut γ (G.coordShares ϑ) s with hBdef
  have hA : ∀ i, ContinuousAt (A i) (G.simplexCoords m) := fun i =>
    (hasFDerivAt_integral_coordShares hadm cut hm (c := 1) (k := 0) fun τ => by
      by_cases h : τ ∈ (d.obs i).carrier <;> simp [h]).1.continuousAt
  have hB : ∀ i, ContinuousAt (B i) (G.simplexCoords m) := fun i =>
    (hasFDerivAt_integral_coordShares hadm cut hm (c := 1) (k := 1) fun τ => by
      by_cases h : τ ∈ (d.obs i).carrier
      · have hle : (τ.useCount ⟨T, p⟩ : ℝ) ≤ DerivationLaw.nodeCount τ := by
          rw [← sum_useCount_eq_nodeCount]
          exact Finset.single_le_sum (f := fun a : Σ T : V, G.Production T => (τ.useCount a : ℝ))
            (fun a _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨T, p⟩ : Σ T : V, G.Production T))
        rw [Set.indicator_of_mem h, abs_of_nonneg (Nat.cast_nonneg _), pow_one, one_mul]
        linarith
      · rw [Set.indicator_of_notMem h, abs_zero]
        positivity).1.continuousAt
  have hm' : G.coordShares (G.simplexCoords m) = m := coordShares_simplexCoords hm.2
  have hApos : ∀ i, 0 < A i (G.simplexCoords m) := by
    intro i
    have hprob := isProbabilityMeasure_shareLaw hadm cut hm s
    simp only [hAdef, hm']
    rw [integral_indicator_one MeasurableSet.of_discrete, measureReal_def]
    exact ENNReal.toReal_pos (shareLaw_obs_pos_of_isShareVector hadm cut d hm i).ne'
      (measure_ne_top _ _)
  have hF : ContinuousAt (fun ϑ => ∑ i, d.weight i * ((A i ϑ)⁻¹ * B i ϑ))
      (G.simplexCoords m) :=
    tendsto_finsetSum _ fun i _ =>
      continuousAt_const.mul (((hA i).inv₀ (hApos i).ne').mul (hB i))
  refine hF.congr ?_
  filter_upwards [eventually_isShareVector_coordShares hm] with ϑ hϑ
  have hprob := isProbabilityMeasure_shareLaw hadm cut hϑ s
  set P := G.shareLaw cut γ (G.coordShares ϑ) s with hP
  have hint : Integrable (fun τ => (τ.useCount ⟨T, p⟩ : ℝ)) P :=
    integrable_useCount_of_hasFiniteMeanSize
      (lintegral_nodeCount_shareLaw_ne_top hadm cut hϑ) T p
  have hE : G.expectedCountsUnder (d.posteriorMix P) T p =
      ∫ τ, (τ.useCount ⟨T, p⟩ : ℝ) ∂d.posteriorMix P :=
    (integral_useCount_eq_expectedCountsUnder _ T p).symm
  rw [hE, ObservationData.integral_posteriorMix d hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hAdef, hBdef]
  rw [integral_indicator_one MeasurableSet.of_discrete, measureReal_def]

/-- **A production counted by some posterior mixture is counted at every share vector**: at an
admissible grammar, on either arm, if the posterior mixture of any law gives a production a positive
expected count, so does the posterior mixture of the law at a share vector `m`. -/
theorem expectedCountsUnder_posteriorMix_pos_of_isShareVector {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (d : G.ObservationData s) {m : G.ProdFun}
    (hm : G.IsShareVector m) {P : Measure (G.Derivation s)} {T : V} {p : G.Production T}
    (h : 0 < G.expectedCountsUnder (d.posteriorMix P) T p) :
    0 < G.expectedCountsUnder
      (d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s)) T p := by
  obtain ⟨i, τ, hτ, hp⟩ := exists_mem_obs_useCount_pos_of_expectedCountsUnder_pos d P h
  have hg : (G.cutIf cut).IsGatedClosedShare m :=
    IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hm.1 hm.2
  obtain ⟨hQ, hsub, hpos, hlaw⟩ :=
    G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure (s := s) hadm cut hg
  obtain ⟨-, hfin⟩ := G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d
    hg (G.rowsMeasure_repricedOutput_pos_of_isShareVector hadm cut d hm)
  have := isProbabilityMeasure_derivationMeasure hQ hsub s
  have : IsFiniteMeasure (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s) := by
    rw [hlaw]; infer_instance
  have hτpos : 0 < G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s {τ} := by
    rw [hlaw, RootConditioning.derivationMeasure_singleton G hQ hsub]
    exact ENNReal.ofReal_pos.2
      (Derivation.prob_pos_of_useCount fun T p _ => hpos T p (hm.1 T p))
  exact expectedCountsUnder_pos hfin (posteriorMix_singleton_pos d _ hτ hτpos) hp

/-- **The ascent of the fit across a round at a fed point.** At an admissible grammar, on either
arm, with base shares a share vector: at a gated closed share vector `m` of the priced skeleton
under whose law every observation has positive mass, the gain in log observed likelihood from `m`
to the count-system shares of the posterior expected counts `N` of its law is at least
`Σ_R Σ_p N(p)·(ln(N(p)/N(R)) − ln P_m(p|R))`. -/
theorem sum_mul_log_sub_le_log_observationLikelihood_countSystemShares_sub {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun} (hg : (G.cutIf cut).IsGatedClosedShare m)
    (hobs : ∀ i, 0 < G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s (d.obs i).carrier) :
    let N := G.expectedCountsUnder
      (d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s))
    ∑ T, ∑ p : G.Production T, N T p *
        (Real.log (N T p / G.ruleMass N T) -
          Real.log ((G.cutIf cut).repricedOutput γ m T p)) ≤
      Real.log (d.observationLikelihood (G.rowsMeasure
          ((G.cutIf cut).repricedOutput γ ((G.cutIf cut).countSystemShares γ m0 N)) s)) -
        Real.log (d.observationLikelihood
          (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s)) := by
  intro N
  obtain ⟨hprob, hfin⟩ :=
    G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d hg hobs
  have hg' := G.isGatedClosedShare_countSystemShares_expectedCountsUnder s γ hadm cut hm0 _ hfin
  have hratio := G.repricedOutput_countSystemShares_expectedCountsUnder s γ hadm cut hm0 _ hfin
  obtain ⟨hQ, hsub, -, hlaw⟩ :=
    G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure (s := s) hadm cut hg
  obtain ⟨hQ', hsub', -, hlaw'⟩ :=
    G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure (s := s) hadm cut hg'
  have hN : N = G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure _ hQ s)) := by
    rw [← hlaw]
  have hN0 : ∀ T (p : G.Production T), 0 ≤ N T p := fun _ _ => ENNReal.toReal_nonneg
  have key := sum_mul_log_sub_le_log_observationLikelihood_sub hQ hsub hQ' hsub' d
    (fun i => hlaw ▸ hobs i) (fun R hR p => by rw [← hN] at hR ⊢; exact hratio R hR p)
  rw [← hN] at key
  refine le_trans (le_of_eq ?_) (key.trans_eq ?_)
  · refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun p _ => ?_
    by_cases hT : 0 < G.ruleMass N T
    · rw [hratio T hT p]
    · have h0 : N T p = 0 := by
        have hz : G.ruleMass N T = 0 :=
          le_antisymm (not_lt.1 hT) (Finset.sum_nonneg fun q _ => hN0 T q)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hN0 T q)).1 hz p (Finset.mem_univ _)
      rw [h0, zero_mul, zero_mul]
  · exact (congrArg₂ (· - ·)
      (congrArg (fun μ => Real.log (d.observationLikelihood μ)) hlaw')
      (congrArg (fun μ => Real.log (d.observationLikelihood μ)) hlaw)).symm

/-- **The log increments of a sequence with a nonzero limit tend to zero.** -/
theorem _root_.Filter.Tendsto.log_succ_sub_log {f : ℕ → ℝ} {ℓ : ℝ} (hf : Tendsto f atTop (𝓝 ℓ))
    (hℓ : ℓ ≠ 0) : Tendsto (fun k => Real.log (f (k + 1)) - Real.log (f k)) atTop (𝓝 0) := by
  have h := ((hf.log hℓ).comp (tendsto_add_atTop_nat 1)).sub (hf.log hℓ)
  rwa [sub_self] at h

/-- **Every strictly positive limit point of the rounds is a fixed point, hence stationary.** At an
admissible grammar, on either arm, with base shares a share vector and any observation data: for
every fed start `m` and every share vector `m^lim` that is a cluster point of the iterates
`m, m⁺, m⁺⁺, …`, the EM step fixes `m^lim`, and the observed likelihood `L`, read in the local share
coordinates as `ϑ ↦ L(coordShares ϑ)`, has derivative zero at `simplexCoords m^lim`. -/
theorem emStep_eq_and_hasFDerivAt_of_mapClusterPt {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hfed : if cut then G.IsCutFed γ d m else G.IsFed γ d m) {mbar : G.ProdFun}
    (hmbar : G.IsShareVector mbar)
    (hlim : MapClusterPt mbar atTop
      (fun k : ℕ => cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k))) :
    cond cut (G.cutEmStep γ m0 d mbar) (G.emStep γ m0 d mbar) = mbar ∧
      HasFDerivAt (fun ϑ => bif cut then G.cutEmLikelihood γ d (G.coordShares ϑ)
          else G.emLikelihood γ d (G.coordShares ϑ))
        (0 : (G.CoordIdx → ℝ) →L[ℝ] ℝ) (G.simplexCoords mbar) := by
  classical
  set H := G.cutIf cut with hHdef
  set law : G.ProdFun → Measure (G.Derivation s) :=
    fun m' => G.rowsMeasure (H.repricedOutput γ m') s with hlawdef
  set Nf : G.ProdFun → G.ProdFun :=
    fun m' => G.expectedCountsUnder (d.posteriorMix (law m')) with hNfdef
  set step : G.ProdFun → G.ProdFun := fun m' => H.countSystemShares γ m0 (Nf m') with hstepdef
  set fit : G.ProdFun → ℝ := fun m' => d.observationLikelihood (law m') with hfitdef
  set u : ℕ → G.ProdFun := fun k => step^[k] m with hudef
  have hu_succ : ∀ k, u (k + 1) = step (u k) := fun k => Function.iterate_succ_apply' _ k m
  have hstepEq : cond cut (G.cutEmStep γ m0 d mbar) (G.emStep γ m0 d mbar) = step mbar := by
    cases cut <;> rfl
  have hiterEq : (fun k : ℕ => cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k)) =
      u := by
    funext k
    cases cut <;> rfl
  rw [hiterEq] at hlim
  -- fed points, read on the priced skeleton
  have hfed' : H.IsGatedClosedShare m ∧ ∀ i, 0 < law m (d.obs i).carrier :=
    (G.isFed_arm_iff cut γ d m).1 hfed
  have hFedStep : ∀ m', H.IsGatedClosedShare m' → (∀ i, 0 < law m' (d.obs i).carrier) →
      H.IsGatedClosedShare (step m') ∧ ∀ i, 0 < law (step m') (d.obs i).carrier := by
    intro m' hg hobs
    obtain ⟨hprob, hfin⟩ :=
      G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d hg hobs
    have hg' := G.isGatedClosedShare_countSystemShares_expectedCountsUnder s γ hadm cut hm0 _ hfin
    have hw := G.exists_mem_countSystemShares_posteriorMix_pos hadm cut hm0 d hg hobs
    refine ⟨hg', fun i => ?_⟩
    obtain ⟨τ, hτ, hp⟩ := hw i
    exact G.rowsMeasure_pos_of_support hadm cut hg' hτ hp
  have hu : ∀ k, H.IsGatedClosedShare (u k) ∧ ∀ i, 0 < law (u k) (d.obs i).carrier := by
    intro k
    induction k with
    | zero => exact hfed'
    | succ k ih => rw [hu_succ]; exact hFedStep _ ih.1 ih.2
  have hN0 : ∀ m' T (p : G.Production T), 0 ≤ Nf m' T p := fun _ _ _ => ENNReal.toReal_nonneg
  -- the fit along the iterates
  have hfitpos : ∀ m', H.IsGatedClosedShare m' → (∀ i, 0 < law m' (d.obs i).carrier) →
      0 < fit m' := by
    intro m' hg hobs
    obtain ⟨hQ, hsub, -, hP⟩ :=
      G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure (s := s) hadm cut hg
    have := isProbabilityMeasure_derivationMeasure hQ hsub s
    have : IsProbabilityMeasure (law m') := by simp only [hlawdef]; rw [hP]; infer_instance
    exact observationLikelihood_pos d hobs
  have hround : ∀ k, fit (u k) ≤ fit (u (k + 1)) ∧ fit (u k) ≤ 1 := fun k => by
    rw [hu_succ]
    exact G.observationLikelihood_round_le s γ hadm cut m0 hm0 d (hu k).1 (hu k).2
  have hmono : Monotone fun k => fit (u k) := monotone_nat_of_le_succ fun k => (hround k).1
  have hbdd : BddAbove (Set.range fun k => fit (u k)) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (hround k).2⟩
  have hℓpos : 0 < ⨆ k, fit (u k) :=
    (hfitpos _ (hu 0).1 (hu 0).2).trans_le (le_ciSup hbdd 0)
  have hdiff := (tendsto_atTop_ciSup hmono hbdd).log_succ_sub_log hℓpos.ne'
  -- the limit point: its law, its counts, and the counts it supports
  have hmbarG : H.IsGatedClosedShare mbar :=
    IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hmbar.1 hmbar.2
  have hFedbar : ∀ i, 0 < law mbar (d.obs i).carrier :=
    G.rowsMeasure_repricedOutput_pos_of_isShareVector hadm cut d hmbar
  obtain ⟨hQb, -, hQbsupp, -⟩ :=
    G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure (s := s) hadm cut hmbarG
  have hdr := Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hmbarG
  have hQbpos : ∀ T (p : G.Production T), 0 < H.repricedOutput γ mbar T p := fun T p =>
    hQbsupp T p (hmbar.1 T p)
  obtain ⟨hqbprob, hqbfin⟩ :=
    G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d hmbarG hFedbar
  set Nbar := Nf mbar with hNbardef
  have hzeroRule : ∀ R, ¬ 0 < G.ruleMass Nbar R → ∀ m' (p : G.Production R), Nf m' R p = 0 := by
    intro R hR m' p
    by_contra hne
    have hpos : 0 < Nbar R p := expectedCountsUnder_posteriorMix_pos_of_isShareVector hadm cut d
      hmbar (lt_of_le_of_ne (hN0 _ _ _) (Ne.symm hne))
    exact hR (lt_of_lt_of_le hpos (Finset.single_le_sum (fun q _ => hN0 _ R q)
      (Finset.mem_univ p)))
  have hstepZero : ∀ R, ¬ 0 < G.ruleMass Nbar R → ∀ m' (p : G.Production R), step m' R p = m0 R p
      := by
    intro R hR m' p
    have h0 : ¬ 0 < G.ruleMass (Nf m') R := by
      rw [show G.ruleMass (Nf m') R = 0 from Finset.sum_eq_zero fun q _ => hzeroRule R hR m' q]
      exact lt_irrefl 0
    exact H.shareAtCounts_of_not_pos γ m0 _ _ h0 p
  -- a convergent subsequence
  obtain ⟨ψ, hψ, hψT⟩ := hlim.tendsto_subseq
  have hcoord : ∀ R (p : G.Production R), Tendsto (fun j => u (ψ j) R p) atTop (𝓝 (mbar R p)) :=
    fun R p => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hψT R) p
  have hm0bar : ∀ R, ¬ 0 < G.ruleMass Nbar R → ∀ p : G.Production R, mbar R p = m0 R p := by
    intro R hR p
    refine tendsto_nhds_unique (hcoord R p) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with j hj
    have h1 : ψ j = (ψ j - 1) + 1 := by have h3 : j ≤ ψ j := hψ.id_le j; omega
    have h2 : u (ψ j) = step (u (ψ j - 1)) := by rw [← hu_succ, ← h1]
    rw [h2, hstepZero R hR]
  -- local coordinates around the limit point
  have hlawShare : ∀ m', G.IsShareVector m' → law m' = G.shareLaw cut γ m' s := by
    intro m' hm'
    have h := G.arm_repricedMeasure_eq_shareLaw cut γ m' s
    cases cut <;> exact h
  have hQshare : ∀ m', G.IsShareVector m' → H.repricedOutput γ m' = G.drawnChart cut γ m' :=
    fun m' hm' => (Corpus.drawnChart_eq_repricedOutput G s γ hadm cut
      (IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hm'.1
        hm'.2)).1.symm
  set Qbar := H.repricedOutput γ mbar with hQbardef
  set Nt : (G.CoordIdx → ℝ) → G.ProdFun := fun ϑ =>
    G.expectedCountsUnder (d.posteriorMix (G.shareLaw cut γ (G.coordShares ϑ) s)) with hNtdef
  set Qt : (G.CoordIdx → ℝ) → G.ProdFun :=
    fun ϑ => G.drawnChart cut γ (G.coordShares ϑ) with hQtdef
  set term : G.ProdFun → G.ProdFun → V → ℝ := fun N Q R =>
    ∑ p : G.Production R, N R p * (Real.log (N R p / G.ruleMass N R) - Real.log (Q R p)) with
        htermdef
  set D : G.ProdFun → G.ProdFun → ℝ := fun N Q =>
    ∑ R, if 0 < G.ruleMass Nbar R then term N Q R else 0 with hDdef
  have hcs : ∀ m', G.IsShareVector m' →
      Nf m' = Nt (G.simplexCoords m') ∧ H.repricedOutput γ m' = Qt (G.simplexCoords m') := by
    intro m' hm'
    simp only [hNtdef, hQtdef, coordShares_simplexCoords hm'.2]
    refine ⟨?_, hQshare m' hm'⟩
    change G.expectedCountsUnder (d.posteriorMix (law m')) = _
    rw [hlawShare m' hm']
  have hNtc : ∀ R (p : G.Production R), ContinuousAt (fun ϑ => Nt ϑ R p) (G.simplexCoords mbar) :=
    fun R p => continuousAt_expectedCountsUnder_posteriorMix_shareLaw hadm cut hmbar d R p
  have hQtc : ∀ R (p : G.Production R), ContinuousAt (fun ϑ => Qt ϑ R p) (G.simplexCoords mbar)
      := by
    intro R p
    have h := (contDiffAt_drawnChart_coordShares hadm cut hmbar).continuousAt
    exact (continuous_apply p).continuousAt.comp ((continuous_apply R).continuousAt.comp h)
  obtain ⟨hNt0, hQt0⟩ := hcs mbar hmbar
  have hDc : ContinuousAt (fun ϑ => D (Nt ϑ) (Qt ϑ)) (G.simplexCoords mbar) := by
    simp only [hDdef, htermdef]
    refine tendsto_finsetSum _ fun R _ => ?_
    by_cases hR : 0 < G.ruleMass Nbar R
    · have hS0 : ∑ q, Nt (G.simplexCoords mbar) R q ≠ 0 := by
        rw [← ruleMass_apply, ← hNt0]; exact hR.ne'
      simp only [if_pos hR]
      simp only [ruleMass_apply]
      exact Real.continuousAt_sum_mul_log_div_sum_sub_log (N := fun p ϑ => Nt ϑ R p)
        (Q := fun p ϑ => Qt ϑ R p) (hNtc R) (hQtc R) hS0
        fun p => by rw [← hQt0]; exact (hQbpos R p).ne'
    · simp only [if_neg hR]
      exact tendsto_const_nhds
  -- the gap read through the counted rules of the limit point
  have hDu : ∀ k, D (Nf (u k)) (H.repricedOutput γ (u k)) ≤
      Real.log (fit (u (k + 1))) - Real.log (fit (u k)) := by
    intro k
    rw [hu_succ]
    refine le_trans (le_of_eq ?_)
      (sum_mul_log_sub_le_log_observationLikelihood_countSystemShares_sub
        hadm cut hm0 d (hu k).1 (hu k).2)
    simp only [hDdef, htermdef]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hR : 0 < G.ruleMass Nbar R
    · rw [if_pos hR]
    · rw [if_neg hR]
      exact (Finset.sum_eq_zero fun p _ => mul_eq_zero_of_left (hzeroRule R hR (u k) p) _).symm
  have hsc : Tendsto (fun j => G.simplexCoords (u (ψ j))) atTop (𝓝 (G.simplexCoords mbar)) :=
    (differentiable_simplexCoords.continuous.tendsto mbar).comp hψT
  have hpos_ev : ∀ᶠ j in atTop, ∀ R (p : G.Production R), 0 < u (ψ j) R p :=
    eventually_all.2 fun R => eventually_all.2 fun p =>
      (hcoord R p).eventually (lt_mem_nhds (hmbar.1 R p))
  have hlimD : Tendsto (fun j => D (Nf (u (ψ j))) (H.repricedOutput γ (u (ψ j)))) atTop
      (𝓝 (D Nbar Qbar)) := by
    have e1 : D Nbar Qbar = D (Nt (G.simplexCoords mbar)) (Qt (G.simplexCoords mbar)) := by
      rw [← hNt0, ← hQt0]
    rw [e1]
    refine (hDc.tendsto.comp hsc).congr' ?_
    filter_upwards [hpos_ev] with j hj
    obtain ⟨h1, h2⟩ := hcs (u (ψ j)) ⟨hj, (hu (ψ j)).1.share⟩
    change D (Nt _) (Qt _) = _
    rw [h1, h2]
  have hDbar : D Nbar Qbar ≤ 0 :=
    le_of_tendsto_of_tendsto' hlimD (hdiff.comp hψ.tendsto_atTop) fun j => hDu (ψ j)
  -- the Gibbs equality case on every counted rule of the limit point
  have hratioBar : ∀ R, 0 < G.ruleMass Nbar R → ∀ p, Qbar R p = Nbar R p / G.ruleMass Nbar R := by
    intro R hR p
    refine Real.eq_div_sum_of_sum_sum_mul_log_div_sum_sub_log_nonpos (q := Qbar) (N := Nbar)
      hQbpos hQb.2 (hN0 mbar) ((Finset.sum_congr rfl fun R _ => ?_).trans_le hDbar) hR p
    by_cases h : 0 < G.ruleMass Nbar R
    · rw [if_pos h]; rfl
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun p _ => mul_eq_zero_of_left (hzeroRule R h mbar p) _
  -- the limit point is fixed
  have hfixCond : step mbar = mbar := by
    have := hqbprob
    refine (G.countSystemShares_expectedCountsUnder_eq_iff s γ hadm cut m0 hm0 _ hqbfin
      hmbarG).2 ⟨fun R hR => ?_, fun R hR p => hm0bar R hR p⟩
    set Γ := H.chargedLfp γ mbar with hΓ
    have hΓr : H.repricedChargedLfp γ mbar = Γ := H.repricedChargedLfp_eq γ mbar
    refine ⟨G.ruleMass Nbar R * Γ R / G.n R, fun p => ?_⟩
    rw [hΓr]
    have hQv : Qbar R p = mbar R p * Γ R / ((G.n R : ℝ) * H.prodCharge γ Γ p) := by
      rw [hQbardef, show H.repricedOutput γ mbar = G.drawnChart cut γ mbar from hdr.1.symm]
      rfl
    have hden : (G.n R : ℝ) * H.prodCharge γ Γ p ≠ 0 := by
      intro h0
      have h := hQbpos R p
      change 0 < Qbar R p at h
      rw [hQv, h0, div_zero] at h
      exact lt_irrefl 0 h
    have hn : (G.n R : ℝ) ≠ 0 := left_ne_zero_of_mul hden
    have h1 := hratioBar R hR p
    rw [hQv, div_eq_div_iff hden hR.ne'] at h1
    change Nbar R p * H.prodCharge γ Γ p = G.ruleMass Nbar R * Γ R / G.n R * mbar R p
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination -h1
  have hfix : cond cut (G.cutEmStep γ m0 d mbar) (G.emStep γ m0 d mbar) = mbar :=
    hstepEq.trans hfixCond
  exact ⟨hfix, hasFDerivAt_emLikelihood_coordShares_of_emStep_eq hadm cut hm0 d hmbar hfix⟩

end Skeleton

end PricedGrammars

end LimitPoints

section RoundConvergence

open scoped BigOperators ENNReal Topology

open MeasureTheory ProbabilityTheory Filter

namespace PricedGrammars

namespace Skeleton

section Rounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **The count-system shares are continuous along counts with no new rule.** At an admissible
grammar, on either arm, for any base shares `m⁰`, let `N⁰` be a count vector that conserves
flow from `s` and is anchored there. The count-system shares of the priced skeleton at base `m⁰` are
continuous at `N⁰` within the nonnegative count vectors `N` whose counted productions reference only
counted rules and which count no rule that `N⁰` does not count. -/
theorem continuousWithinAt_countSystemShares_of_support {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun}
    {N0 : G.ProdFun} (hN0 : G.ConservesFlow N0 (Pi.single s 1))
    (hanch : G.IsAnchored N0 (Pi.single s 1)) :
    ContinuousWithinAt (fun N : G.ProdFun => (G.cutIf cut).countSystemShares γ m0 N)
      {N | (∀ R (p : G.Production R), 0 ≤ N R p) ∧
        (∀ R (p : (G.cutIf cut).Production R) S, 0 < N R p → (G.cutIf cut).mult R p S ≠ 0 →
          0 < (G.cutIf cut).ruleMass N S) ∧
        ∀ R, 0 < (G.cutIf cut).ruleMass N R → 0 < (G.cutIf cut).ruleMass N0 R} N0 := by
  have : Nonempty V := ⟨s⟩
  set H := G.cutIf cut with hHdef
  set S : Set G.ProdFun := {N | (∀ R (p : G.Production R), 0 ≤ N R p) ∧
    (∀ R (p : H.Production R) T, 0 < N R p → H.mult R p T ≠ 0 → 0 < H.ruleMass N T) ∧
    ∀ R, 0 < H.ruleMass N R → 0 < H.ruleMass N0 R} with hSdef
  -- the splice partner
  have he : G.IsShareVector G.equalShares := G.isShareVector_equalShares
  set U := G.drawnUses cut γ G.equalShares s with hUdef
  have hU : ∀ R (p : G.Production R), 0 < U R p := drawnUses_pos hadm cut he
  have hUmass : ∀ R, 0 < H.ruleMass U R := by
    intro R
    have : Nonempty (G.Production R) := Fintype.card_pos_iff.1 (G.n_pos R)
    obtain ⟨p⟩ := this
    exact lt_of_lt_of_le (hU R p)
      (Finset.single_le_sum (f := fun q => U R q) (fun q _ => (hU R q).le) (Finset.mem_univ p))
  set A : V → Prop := fun R => 0 < H.ruleMass N0 R with hAdef
  set g : G.ProdFun → (Σ R : V, H.Production R) → ℝ :=
    fun N a => if A a.1 then N a.1 a.2 else U a.1 a.2 with hgdef
  have hgc : Continuous g := by
    refine continuous_pi fun a => ?_
    by_cases ha : A a.1
    · simp only [hgdef, if_pos ha]
      exact (continuous_apply a.2).comp (continuous_apply a.1)
    · simp only [hgdef, if_neg ha]
      exact continuous_const
  have hgnn : ∀ N ∈ S, 0 ≤ g N := fun N hN a => by
    simp only [hgdef]
    split_ifs
    · exact hN.1 a.1 a.2
    · exact (hU a.1 a.2).le
  have hN0nn : ∀ R (p : G.Production R), 0 ≤ N0 R p := hN0.count_nonneg
  have hflow0 : ∀ R (p : H.Production R) T, 0 < N0 R p → H.mult R p T ≠ 0 →
      0 < H.ruleMass N0 T := fun R p T hp hm =>
    ruleMass_pos_of_conservesFlow (conservesFlow_cutIf hN0 cut) hp hm
  have hN0S : N0 ∈ S := ⟨hN0nn, hflow0, fun _ h => h⟩
  have hg0 : (fun R p => g N0 ⟨R, p⟩) =
      fun R p => if 0 < H.ruleMass N0 R then N0 R p else U R p := rfl
  have hmass : ∀ R, 0 < H.ruleMass (fun R p => g N0 ⟨R, p⟩) R := by
    intro R
    rw [hg0]
    change 0 < ∑ p, (if 0 < H.ruleMass N0 R then N0 R p else U R p)
    by_cases hR : 0 < H.ruleMass N0 R
    · simp only [if_pos hR]
      exact hR
    · simp only [if_neg hR]
      exact hUmass R
  have hρ : spectralRadius ℂ ((H.countMatrix fun R p => g N0 ⟨R, p⟩).map Complex.ofReal) < 1 := by
    rw [hg0]
    exact H.spectralRadius_countMatrix_splice_lt_one (N₁ := N0) (N₂ := U)
      hN0nn (fun R p => (hU R p).le)
      (summable_countMatrix_pow_of_anchored hN0 hanch cut)
      (summable_countMatrix_pow_of_anchored (conservesFlow_drawnUses hadm cut he)
        (isAnchored_drawnUses hadm cut he) cut)
      hflow0
  have hgnn' : ∀ R (p : H.Production R), 0 ≤ g N0 ⟨R, p⟩ := fun R p => hgnn N0 hN0S ⟨R, p⟩
  have hxnn : 0 ≤ H.countSystemSolution γ (fun R p => g N0 ⟨R, p⟩) :=
    H.countSystemSolution_nonneg hgnn' fun R p => (hadm.charge_pos R p).le
  have hcont := continuousWithinAt_countSystemShares (H := H) γ m0 (N0 := g N0)
    (hgnn N0 hN0S) hmass hρ
    (fun R => (H.sum_mul_prodChargeFun_pos hadm.charge_pos hxnn hgnn' (hmass R)).ne')
  have hcomp : ContinuousWithinAt (fun N => H.countSystemShares γ m0 fun R p => g N ⟨R, p⟩) S N0 :=
    hcont.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hgc.continuousWithinAt, eventually_nhdsWithin_of_forall hgnn⟩)
  set Φ : G.ProdFun → G.ProdFun := fun N R p =>
    if A R then H.countSystemShares γ m0 (fun R p => g N ⟨R, p⟩) R p else m0 R p with hΦdef
  have hΦc : ContinuousWithinAt Φ S N0 := by
    refine continuousWithinAt_pi.2 fun R => continuousWithinAt_pi.2 fun p => ?_
    by_cases hR : A R
    · simp only [hΦdef, if_pos hR]
      exact (continuous_apply p).continuousAt.comp_continuousWithinAt
        ((continuous_apply R).continuousAt.comp_continuousWithinAt hcomp)
    · simp only [hΦdef, if_neg hR]
      exact continuousWithinAt_const
  -- the shares agree with `Φ` near `N⁰`
  have hagree : ∀ N ∈ S, (∀ R, A R → 0 < H.ruleMass N R) →
      H.countSystemShares γ m0 N = Φ N := by
    intro N hN hpos
    have hiff : ∀ R, 0 < H.ruleMass N R ↔ A R := fun R => ⟨hN.2.2 R, hpos R⟩
    rw [countSystemShares_eq_ite_splice (H := H) γ m0 N U hN.1 hN.2.1]
    funext R p
    by_cases hR : A R
    · rw [if_pos ((hiff R).2 hR)]
      simp only [hΦdef, if_pos hR]
      congr 2
      funext T q
      by_cases hT : A T
      · rw [if_pos ((hiff T).2 hT)]
        simp only [hgdef, if_pos hT]
      · rw [if_neg (fun h => hT ((hiff T).1 h))]
        simp only [hgdef, if_neg hT]
    · rw [if_neg (fun h => hR ((hiff R).1 h))]
      simp only [hΦdef, if_neg hR]
  have hposev : ∀ᶠ N in 𝓝 N0, ∀ R, A R → 0 < H.ruleMass N R := by
    refine eventually_all.2 fun R => ?_
    by_cases hR : A R
    · have hc : Continuous fun N : G.ProdFun => H.ruleMass N R := by
        change Continuous fun N : G.ProdFun => ∑ q : G.Production R, N R q
        exact continuous_finsetSum _ fun q _ => (continuous_apply q).comp (continuous_apply R)
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 0 < H.ruleMass N0 R from hR))]
        with N hN _ using hN
    · exact Eventually.of_forall fun _ h => absurd h hR
  refine hΦc.congr_of_eventuallyEq ?_ (hagree N0 hN0S fun R hR => hR)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hposev] with N hN hp
  exact hagree N hN hp

/-- **The round is continuous at a strictly positive share vector**, within the share vectors, at
an admissible grammar, on either arm, with any observation data. -/
theorem continuousWithinAt_emStep {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (d : G.ObservationData s)
    {mbar : G.ProdFun} (hmbar : G.IsShareVector mbar) :
    ContinuousWithinAt (fun m' => cond cut (G.cutEmStep γ m0 d m') (G.emStep γ m0 d m'))
      {m' | G.IsShareVector m'} mbar := by
  classical
  set H := G.cutIf cut with hHdef
  set law : G.ProdFun → Measure (G.Derivation s) :=
    fun m' => G.rowsMeasure (H.repricedOutput γ m') s with hlawdef
  set Nf : G.ProdFun → G.ProdFun :=
    fun m' => G.expectedCountsUnder (d.posteriorMix (law m')) with hNfdef
  have hstepEq : (fun m' => cond cut (G.cutEmStep γ m0 d m') (G.emStep γ m0 d m')) =
      fun m' => H.countSystemShares γ m0 (Nf m') := by
    funext m'
    cases cut <;> rfl
  rw [hstepEq]
  have hfin : ∀ m' : G.ProdFun, G.IsShareVector m' →
      IsProbabilityMeasure (d.posteriorMix (law m')) ∧
        G.HasFiniteMeanSize (d.posteriorMix (law m')) := fun m' hm' =>
    G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d
      (IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hm'.1 hm'.2)
      (G.rowsMeasure_repricedOutput_pos_of_isShareVector hadm cut d hm')
  have hN0 : ∀ m' R (p : G.Production R), 0 ≤ Nf m' R p := fun _ _ _ => ENNReal.toReal_nonneg
  -- counted productions reference counted rules
  have hflow : ∀ m', G.IsShareVector m' → ∀ R (p : H.Production R) S, 0 < Nf m' R p →
      H.mult R p S ≠ 0 → 0 < H.ruleMass (Nf m') S := by
    intro m' hm' R p S hp hm
    obtain ⟨hprob, hfin'⟩ := hfin m' hm'
    exact ruleMass_pos_of_conservesFlow
      (conservesFlow_cutIf (conservesFlow_expectedCountsUnder _ hfin') cut) hp hm
  -- no share vector counts a rule that `mbar` does not count
  have hsupp : ∀ m' R, 0 < H.ruleMass (Nf m') R → 0 < H.ruleMass (Nf mbar) R := by
    intro m' R h
    obtain ⟨p, -, hp⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ => (0 : ℝ)) (g := fun p => Nf m' R p)
      (by simp only [Finset.sum_const_zero]; exact h)
    exact lt_of_lt_of_le
      (expectedCountsUnder_posteriorMix_pos_of_isShareVector hadm cut d hmbar hp)
      (Finset.single_le_sum (f := fun q => Nf mbar R q) (fun q _ => hN0 mbar R q)
        (Finset.mem_univ p))
  -- the counts are continuous through the local coordinates
  have hcs : ∀ m', G.IsShareVector m' → Nf m' = G.expectedCountsUnder
      (d.posteriorMix (G.shareLaw cut γ (G.coordShares (G.simplexCoords m')) s)) := by
    intro m' hm'
    have h := G.arm_repricedMeasure_eq_shareLaw cut γ m' s
    have hlaw : law m' = G.shareLaw cut γ m' s := by cases cut <;> exact h
    simp only [hNfdef, hlaw, coordShares_simplexCoords hm'.2]
  have hNc : ContinuousWithinAt Nf {m' | G.IsShareVector m'} mbar := by
    have hc : ContinuousAt (fun m' => G.expectedCountsUnder
        (d.posteriorMix (G.shareLaw cut γ (G.coordShares (G.simplexCoords m')) s))) mbar :=
      continuousAt_pi.2 fun R => continuousAt_pi.2 fun p =>
        ContinuousAt.comp (g := fun ϑ => G.expectedCountsUnder
            (d.posteriorMix (G.shareLaw cut γ (G.coordShares ϑ) s)) R p)
          (continuousAt_expectedCountsUnder_posteriorMix_shareLaw hadm cut hmbar d R p)
          differentiable_simplexCoords.continuous.continuousAt
    exact hc.continuousWithinAt.congr hcs (hcs mbar hmbar)
  obtain ⟨hprob, hfinb⟩ := hfin mbar hmbar
  exact ContinuousWithinAt.comp (g := fun N => H.countSystemShares γ m0 N) (f := Nf)
    (continuousWithinAt_countSystemShares_of_support hadm cut
      (conservesFlow_expectedCountsUnder _ hfinb) (isAnchored_expectedCountsUnder _ hfinb))
    hNc fun m' hm' => ⟨hN0 m', hflow m' hm', hsupp m'⟩

/-- **A limit point among the closed share vectors exists.** At an admissible grammar, on either
arm, with base shares a share vector and any observation data, the rounds from a fed start have a
cluster point that is a closed share vector. -/
theorem exists_isClosedShare_mapClusterPt_emIterate {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hfed : if cut then G.IsCutFed γ d m else G.IsFed γ d m) :
    ∃ mbar : G.ProdFun, G.IsClosedShare mbar ∧
      MapClusterPt mbar atTop
        (fun k : ℕ => cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k)) :=
  (isCompact_setOf_isClosedShare G).exists_mapClusterPt_of_frequently
    (Frequently.of_forall fun k =>
      let h := G.isGatedClosedShare_arm_emIterate hadm cut hm0 d hfed k
      ⟨h.nonneg, h.share⟩)

/-- **The fit's limit at a strictly positive limit point is the fit there.** At an admissible
grammar, on either arm, with base shares a share vector and any observation data: along the
rounds from a fed start, the fit tends to its value at every strictly positive cluster point. -/
theorem tendsto_emLikelihood_emIterate_of_mapClusterPt {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hfed : if cut then G.IsCutFed γ d m else G.IsFed γ d m) {mbar : G.ProdFun}
    (hmbar : G.IsShareVector mbar)
    (hlim : MapClusterPt mbar atTop
      (fun k : ℕ => cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k))) :
    Tendsto (fun k : ℕ => bif cut then
        G.cutEmLikelihood γ d (cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k))
      else G.emLikelihood γ d (cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k)))
      atTop (𝓝 (bif cut then G.cutEmLikelihood γ d mbar else G.emLikelihood γ d mbar)) := by
  set u : ℕ → G.ProdFun :=
    fun k => cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k) with hudef
  set L : G.ProdFun → ℝ :=
    fun m' => bif cut then G.cutEmLikelihood γ d m' else G.emLikelihood γ d m' with hLdef
  have hshare : ∀ k, G.IsShareNormalized (u k) := fun k =>
    (G.isGatedClosedShare_arm_emIterate hadm cut hm0 d hfed k).share
  obtain ⟨-, hD⟩ := emStep_eq_and_hasFDerivAt_of_mapClusterPt hadm cut hm0 d hfed hmbar hlim
  obtain ⟨ℓ, hℓ⟩ := G.exists_tendsto_arm_emLikelihood_emIterate s γ hadm cut m0 hm0 d hfed
  change Tendsto (fun k => L (u k)) atTop (𝓝 ℓ) at hℓ
  obtain ⟨ψ, hψ, hψT⟩ := hlim.tendsto_subseq
  have hsc : Tendsto (fun j => G.simplexCoords (u (ψ j))) atTop (𝓝 (G.simplexCoords mbar)) :=
    (differentiable_simplexCoords.continuous.tendsto mbar).comp hψT
  have h1 : Tendsto (fun j => L (u (ψ j))) atTop (𝓝 (L mbar)) := by
    have h := hD.continuousAt.tendsto.comp hsc
    rw [coordShares_simplexCoords hmbar.2] at h
    refine h.congr fun j => ?_
    change L (G.coordShares (G.simplexCoords (u (ψ j)))) = L (u (ψ j))
    rw [coordShares_simplexCoords (hshare (ψ j))]
  have heq := tendsto_nhds_unique (hℓ.comp hψ.tendsto_atTop) h1
  change Tendsto (fun k => L (u k)) atTop (𝓝 (L mbar))
  rwa [heq] at hℓ

/-- **An isolated strictly positive limit point is the limit.** At an admissible grammar, on
either arm, with base shares a share vector and any observation data: if a strictly positive
cluster point of the rounds from a fed start has a neighbourhood in which it is the only strictly
positive share vector fixed by the round, the rounds converge to it (by an escape argument from a
small ball around it). -/
theorem tendsto_emIterate_of_mapClusterPt_of_isolated {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hfed : if cut then G.IsCutFed γ d m else G.IsFed γ d m) {mbar : G.ProdFun}
    (hmbar : G.IsShareVector mbar)
    (hlim : MapClusterPt mbar atTop
      (fun k : ℕ => cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k)))
    (hiso : ∃ U ∈ 𝓝 mbar, ∀ m' ∈ U, G.IsShareVector m' →
      cond cut (G.cutEmStep γ m0 d m') (G.emStep γ m0 d m') = m' → m' = mbar) :
    Tendsto (fun k : ℕ => cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k)) atTop
      (𝓝 mbar) := by
  set u : ℕ → G.ProdFun :=
    fun k => cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k) with hudef
  set step : G.ProdFun → G.ProdFun :=
    fun m' => cond cut (G.cutEmStep γ m0 d m') (G.emStep γ m0 d m') with hstepdef
  have hsucc : ∀ k, u (k + 1) = step (u k) := by
    intro k
    cases cut
    · exact G.emIterate_succ γ m0 d m k
    · exact G.cutEmIterate_succ γ m0 d m k
  have hclosed : ∀ k, G.IsClosedShare (u k) := fun k =>
    let h := G.isGatedClosedShare_arm_emIterate hadm cut hm0 d hfed k
    ⟨h.nonneg, h.share⟩
  have hfix : step mbar = mbar :=
    (emStep_eq_and_hasFDerivAt_of_mapClusterPt hadm cut hm0 d hfed hmbar hlim).1
  have hcont := continuousWithinAt_emStep hadm cut (m0 := m0) d hmbar
  obtain ⟨U, hU, hUfix⟩ := hiso
  have hW : {m' : G.ProdFun | ∀ R (p : G.Production R), 0 < m' R p} ∈ 𝓝 mbar := by
    have ho : IsOpen {m' : G.ProdFun | ∀ R (p : G.Production R), 0 < m' R p} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun R => isOpen_iInter_of_finite fun p =>
        isOpen_lt continuous_const ((continuous_apply p).comp (continuous_apply R))
    exact ho.mem_nhds hmbar.1
  refine tendsto_iterate_of_isolated_mapClusterPt (Eventually.of_forall hsucc)
    (isCompact_setOf_isClosedShare G) (Eventually.of_forall hclosed) hlim hfix
    (hcont.mono_of_mem_nhdsWithin ?_) (inter_mem hU hW) fun y hy hyc hyu => ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hW] with m' h1 h2
    exact ⟨h2, h1.2⟩
  · have hyS : G.IsShareVector y := ⟨hy.2, hyc.2⟩
    exact hUfix y hy.1 hyS
      (emStep_eq_and_hasFDerivAt_of_mapClusterPt hadm cut hm0 d hfed hyS hyu).1

/-- **Finitely many strictly positive fixed points.** At an admissible grammar, on either arm,
with base shares a share vector and any observation data: when the round has finitely many
strictly positive fixed points, the rounds from a fed start converge to every strictly positive
cluster point they have. -/
theorem tendsto_emIterate_of_mapClusterPt_of_finite {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hfed : if cut then G.IsCutFed γ d m else G.IsFed γ d m)
    (hfin : {m' : G.ProdFun | G.IsShareVector m' ∧
      cond cut (G.cutEmStep γ m0 d m') (G.emStep γ m0 d m') = m'}.Finite)
    {mbar : G.ProdFun} (hmbar : G.IsShareVector mbar)
    (hlim : MapClusterPt mbar atTop
      (fun k : ℕ => cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k))) :
    Tendsto (fun k : ℕ => cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k)) atTop
      (𝓝 mbar) :=
  tendsto_emIterate_of_mapClusterPt_of_isolated hadm cut hm0 d hfed hmbar hlim
    ⟨_, (hfin.sdiff (t := {mbar})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl,
      fun _ hm' hs hf => by_contra fun hne => hm' ⟨⟨hs, hf⟩, hne⟩⟩

end Rounds

end Skeleton

end PricedGrammars

end RoundConvergence
