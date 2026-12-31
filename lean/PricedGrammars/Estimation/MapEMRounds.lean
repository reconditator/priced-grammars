/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Pricing.GatedShare
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.PriorMapEstimate
import PricedGrammars.Estimation.ShareEMCandidateAscent
import PricedGrammars.Estimation.ShareEMFit
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Estimation.ShareEstimatorNormality
import PricedGrammars.Estimation.SolvedChargeTargets
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The MAP round of expectation-maximisation in shares

At an admissible grammar `G` with start `s` and charge `γ`, on either arm (the full skeleton or the
cut skeleton, `G.cutIf cut`), with base shares `m⁰` a share vector, a prior strength `N^pr > 0`
and any observation data `O_1, …, O_N` with provenance weights summing to one, this module studies
the MAP round in shares: at a fed `m`, the posterior expected counts `N_m` (the expected counts of
the posterior mixture of the law at `m`) are augmented by the prior pseudo-counts `N^pr·t^0_s` (the
strength times the expected uses of the base), and the round installs the count-system shares of
the priced skeleton at these augmented counts `N^pr_m = N_m + N^pr·t^0_s`.

## Main results

* `Skeleton.isShareVector_countSystemShares_and_drawnChart_of_pos` — at strictly positive
  counts conserving flow with root mass `c·𝟙_s`, `c > 0`, the count-system shares are a share
  vector whose drawn rows are the count ratios `N(p)/N(R)`.
* `Skeleton.augmentedCounts_flow`, `Skeleton.augmentedCounts_round` — for every
  probability law `q` with finite mean size, `N_q + N^pr·t^0_s` is strictly positive, conserves
  flow with root mass `(1 + N^pr)·𝟙_s` and is anchored (on `G` and on the priced skeleton); its
  count-system shares are a share vector with drawn rows the augmented count ratios, equal to the
  base's drawn rows at every rule with `N_q(R) = 0`.
* `Skeleton.mapRound_iterate_safe`, `Skeleton.mapRound_spec` — from a fed start every
  MAP iterate after the start is a share vector whose from-zero solves are a fixed point,
  whose drawn rows are proper, strictly positive and subcritical, and which is fed.
* `Skeleton.sum_mul_log_sub_le_log_augFit_sub` — at a fed `m` with positive re-priced
  output, the log gain of the augmented fit across a round is at least
  `Σ_R Σ_p N^pr_m(p)·(ln(N^pr_m(p)/N^pr_m(R)) − ln P_m(p|R))`.
* `Skeleton.augFit_le_mapRound`, `Skeleton.augFit_le_one`,
  `Skeleton.monotone_augFit_mapIterate` — the augmented fit never falls across a round, is at
  most one at a fed point, and is nondecreasing and convergent along the rounds.
* `Skeleton.mapQ_le_mapRound_and_eq` — among the gated closed share vectors of the priced
  skeleton, the MAP round is the unique maximiser of `Π_R Π_p P_{m'}(p|R)^{N^pr_m(p)}`.

## Modeling decisions

* **Objects are written out.** The posterior expected counts are `expectedCountsUnder` of the
  posterior mixture of the law at `m` (`repricedMeasure`, or `cutRepricedMeasure` on the cut arm,
  selected by `cond cut`), the prior pseudo-counts are `priorCounts` (the strength times
  `drawnUses` of the base), the MAP round is `countSystemShares` of the priced skeleton at their
  sum, and the fed set is `IsFed` / `IsCutFed` selected by `if cut`. No new object is defined.
* **The augmented fit** `e^{LL^pr}` is the observed fit (`emLikelihood` or `cutEmLikelihood`) times
  `Π_R Π_p P_m(p|R)^{N^pr t^0_s(p)}`, with `P_m` the re-priced output of the priced skeleton; a
  vanishing entry makes the product zero (`LL^pr = −∞`). The augmented expected complete-data fit
  is read through its exponential `Π_R Π_p P_{m'}(p|R)^{N^pr_m(p)}`. Powers are real powers.
* **Root mass.** The weights of the observation data sum to one, so the posterior counts carry root
  mass `𝟙_s` and the augmented counts `(1 + N^pr)·𝟙_s`; on the cut arm the root mass is read by
  the cut root mass.
* **Counts, not rows.** Every round installs shares: the augmented counts are read into shares by
  the count-system shares, and the drawn rows are whatever the from-zero solve at those shares
  prints. Nothing here forms or edits a probability row.

## Scope

* The start of the rounds may lie on a face (a fed closed share vector); the share-vector
  conclusions are for the iterates after the start.
* The ascent is one-sided: no rate, and no equality case for the augmented fit itself is stated
  here (the uniqueness clause concerns the expected complete-data fit).
* Limit points, stationarity and convergence of the shares are not treated here; they are in
  `PricedGrammars.Estimation.MapEMConvergence`.
* The grammar is admissible at its charge, the base shares are a share vector and the strength is
  positive; the observation data are arbitrary. Both arms are covered.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **The count-system shares of strictly positive flowing counts.** At an admissible grammar, on
either arm, with base shares a share vector: for strictly positive counts `N` conserving flow on
`G` with root mass `c·𝟙_s` (`c > 0`), the count-system shares of the priced skeleton are a share
vector whose drawn rows are the count ratios `N(p)/N(R)` at every rule. -/
theorem isShareVector_countSystemShares_and_drawnChart_of_pos (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {N : G.ProdFun}
    (hN : ∀ R (p : G.Production R), 0 < N R p) {c : ℝ} (hc : 0 < c)
    (hflow : G.ConservesFlow N (Pi.single s c)) :
    G.IsShareVector ((G.cutIf cut).countSystemShares γ m0 N) ∧
      ∀ R (p : G.Production R),
        G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0 N) R p =
          N R p / G.ruleMass N R := by
  refine ⟨isShareVector_countSystemShares hadm cut hm0 hN, fun R p => ?_⟩
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  set N' : G.ProdFun := fun R p => c⁻¹ * N R p with hN'
  have hroot : c⁻¹ • (Pi.single s c : V → ℝ) = Pi.single s 1 := by
    funext T
    by_cases h : T = s
    · subst h; simp [hc.ne']
    · simp [h]
  have hflow' : G.ConservesFlow N' (Pi.single s 1) := by
    have := hflow.const_mul hci.le
    rwa [hroot] at this
  have hpos' : ∀ R (p : G.Production R), 0 < N' R p := fun R p => mul_pos hci (hN R p)
  have hanch : G.IsAnchored N' (Pi.single s 1) := isAnchored_single_of_pos hadm hpos' one_pos
  have hmass : ∀ R, 0 < G.ruleMass N R := by
    intro R
    obtain ⟨q⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.1 (G.n_pos R)
    exact lt_of_lt_of_le (hN R q)
      (Finset.single_le_sum (f := fun q => N R q) (fun q _ => (hN R q).le) (Finset.mem_univ q))
  have hmass' : G.ruleMass N' R = c⁻¹ * G.ruleMass N R := by
    simp only [ruleMass_apply, hN', Finset.mul_sum]
  have h := (countSystemShares_of_anchored hadm cut hm0 hflow' hanch).2.2.1 R
    (by rw [hmass']; exact mul_pos hci (hmass R)) p
  have e : (G.cutIf cut).countSystemShares γ m0 N' = (G.cutIf cut).countSystemShares γ m0 N :=
    (G.cutIf cut).countSystemShares_const_mul γ m0 N hci
  rw [← e, h, hmass', hN']
  field_simp

/-- **Posterior counts plus prior pseudo-counts flow.** At an admissible grammar, on either arm,
with base shares a share vector and a strength `N^pr > 0`: for every probability law `q` on
derivations from `s` with finite mean size, the augmented counts `N_q + N^pr·t^0_s`, `N_q` the
expected counts of `q`, are strictly positive, conserve flow on `G` with root mass `(1 + N^pr)·𝟙_s`
and are anchored there, and the same holds on the priced skeleton with the root mass read by the cut
root mass on the cut arm. -/
theorem augmentedCounts_flow (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun}
    (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr) (q : Measure (G.Derivation s))
    [IsProbabilityMeasure q] (hq : G.HasFiniteMeanSize q) :
    (∀ R (p : G.Production R), 0 < (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr) R p) ∧
      G.ConservesFlow (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr)
        (Pi.single s (1 + Npr)) ∧
      G.IsAnchored (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr)
        (Pi.single s (1 + Npr)) ∧
      (G.cutIf cut).ConservesFlow (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr)
        (cond cut (G.cutRootMass (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr)
          (Pi.single s (1 + Npr))) (Pi.single s (1 + Npr))) ∧
      (G.cutIf cut).IsAnchored (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr)
        (cond cut (G.cutRootMass (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr)
          (Pi.single s (1 + Npr))) (Pi.single s (1 + Npr))) := by
  have hNf := conservesFlow_expectedCountsUnder q hq
  have hNfa := isAnchored_expectedCountsUnder q hq
  have hP := (conservesFlow_drawnUses hadm cut hm0).const_mul hNpr.le
  have hPa := (isAnchored_drawnUses hadm cut hm0).const_mul hNpr
  have hroot : (Pi.single s 1 : V → ℝ) + Npr • Pi.single s 1 = Pi.single s (1 + Npr) := by
    funext T
    by_cases h : T = s
    · subst h; simp
    · simp [h]
  have hflow : G.ConservesFlow (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr)
      (Pi.single s (1 + Npr)) := by
    have := hNf.add hP
    rwa [hroot] at this
  have hanch : G.IsAnchored (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr)
      (Pi.single s (1 + Npr)) := by
    have := IsAnchored.add hNf hNfa hP hPa
    rwa [hroot] at this
  refine ⟨fun R p => ?_, hflow, hanch, conservesFlow_cutIf hflow cut,
    isAnchored_cutIf hflow hanch cut⟩
  exact add_pos_of_nonneg_of_pos (hNf.count_nonneg R p) (priorCounts_pos hadm cut hm0 hNpr R p)

/-- **The MAP round of a law.** At an admissible grammar, on either arm, with base shares a share
vector and a strength `N^pr > 0`: for every probability law `q` on derivations from `s` with
finite mean size, the count-system shares of the augmented counts `N_q + N^pr·t^0_s` are a share
vector whose drawn rows are the augmented count ratios at every rule, and at a rule with
`N_q(R) = 0` they are the drawn rows of the base. -/
theorem augmentedCounts_round (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun}
    (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr) (q : Measure (G.Derivation s))
    [IsProbabilityMeasure q] (hq : G.HasFiniteMeanSize q) :
    G.IsShareVector ((G.cutIf cut).countSystemShares γ m0
        (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr)) ∧
      (∀ R (p : G.Production R), G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr)) R p =
        (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr) R p /
          G.ruleMass (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr) R) ∧
      ∀ R, ¬ 0 < G.ruleMass (G.expectedCountsUnder q) R → ∀ p : G.Production R,
        G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr)) R p =
        G.drawnChart cut γ m0 R p := by
  obtain ⟨hpos, hflow, -⟩ := augmentedCounts_flow hadm cut hm0 hNpr q hq
  obtain ⟨hsv, hchart⟩ := isShareVector_countSystemShares_and_drawnChart_of_pos hadm cut hm0 hpos
    (by linarith) hflow
  refine ⟨hsv, hchart, fun R hR p => ?_⟩
  have hNf := conservesFlow_expectedCountsUnder q hq
  have hz : ∀ p' : G.Production R, G.expectedCountsUnder q R p' = 0 := by
    have h0 : G.ruleMass (G.expectedCountsUnder q) R = 0 :=
      le_antisymm (not_lt.1 hR) (Finset.sum_nonneg fun p _ => hNf.count_nonneg R p)
    intro p'
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hNf.count_nonneg R p)).1 h0 p'
      (Finset.mem_univ _)
  have hU : G.drawnUses cut γ m0 s R p =
      G.ruleMass (G.drawnUses cut γ m0 s) R * G.drawnChart cut γ m0 R p := by
    rw [ruleMass_drawnUses hadm cut hm0, drawnUses_apply]
  have hUm : 0 < G.ruleMass (G.drawnUses cut γ m0 s) R := by
    rw [ruleMass_drawnUses hadm cut hm0]
    obtain ⟨q'⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.1 (G.n_pos R)
    have h1 := drawnUses_pos hadm cut hm0 R q'
    rw [drawnUses_apply] at h1
    exact pos_of_mul_pos_left h1 ((drawnChart_safe hadm cut hm0).2.1 R q').le
  rw [hchart R p]
  have hmass : G.ruleMass (G.expectedCountsUnder q + G.priorCounts cut γ m0 s Npr) R =
      Npr * G.ruleMass (G.drawnUses cut γ m0 s) R := by
    simp only [ruleMass_apply, Pi.add_apply, hz, zero_add, priorCounts_apply, Finset.mul_sum]
  rw [hmass, Pi.add_apply, Pi.add_apply, hz, zero_add, priorCounts_apply, hU]
  field_simp

/-- **Every MAP round from a fed start is a share vector that prices safely and is fed.** At an
admissible grammar, on either arm, with base shares a share vector, a strength `N^pr > 0` and any
observation data: every iterate after the start of the MAP round `m ↦ 𝔪[N_m + N^pr·t^0_s]` (the
count-system shares of the posterior expected counts at `m` plus the prior pseudo-counts) from a
fed `m` is a share vector, its from-zero solves are a fixed point, its drawn rows are
proper, strictly positive and subcritical, and it is fed. -/
theorem mapRound_iterate_safe (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun}
    (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr) (d : G.ObservationData s)
    {m : G.ProdFun} (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) (k : ℕ) :
    G.IsShareVector ((fun m' => (G.cutIf cut).countSystemShares γ m0
        (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
        G.priorCounts cut γ m0 s Npr))^[k + 1] m) ∧
      ((G.cutIf cut).IsNonnegFixedPoint γ ((fun m' => (G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
          G.priorCounts cut γ m0 s Npr))^[k + 1] m)
        ((G.cutIf cut).chargedLfp γ ((fun m' => (G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
          G.priorCounts cut γ m0 s Npr))^[k + 1] m)) ∧
        G.IsProperLaw (G.drawnChart cut γ ((fun m' => (G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
          G.priorCounts cut γ m0 s Npr))^[k + 1] m)) ∧
        G.IsPositiveLaw (G.drawnChart cut γ ((fun m' => (G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
          G.priorCounts cut γ m0 s Npr))^[k + 1] m)) ∧
        G.IsSubcriticalLaw (G.drawnChart cut γ ((fun m' => (G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
          G.priorCounts cut γ m0 s Npr))^[k + 1] m))) ∧
      (if cut then G.IsCutFed γ d ((fun m' => (G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
          G.priorCounts cut γ m0 s Npr))^[k + 1] m)
        else G.IsFed γ d ((fun m' => (G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
          G.priorCounts cut γ m0 s Npr))^[k + 1] m)) := by
  set step : G.ProdFun → G.ProdFun := fun m' => (G.cutIf cut).countSystemShares γ m0
    (G.expectedCountsUnder (d.posteriorMix
      (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
    G.priorCounts cut γ m0 s Npr) with hstep
  have hsv : ∀ m', (if cut then G.IsCutFed γ d m' else G.IsFed γ d m') →
      G.IsShareVector (step m') := by
    intro m' hm'
    obtain ⟨hprob, hfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm cut
      d hm'
    exact (augmentedCounts_round hadm cut hm0 hNpr _ hfin).1
  have hfed : ∀ j, if cut then G.IsCutFed γ d (step^[j] m) else G.IsFed γ d (step^[j] m) := by
    intro j
    induction j with
    | zero => exact hm
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact G.isFed_arm_of_isShareVector hadm cut d (hsv _ ih)
  have h1 : G.IsShareVector (step^[k + 1] m) := by
    rw [Function.iterate_succ_apply']
    exact hsv _ (hfed k)
  exact ⟨h1, ⟨cutIf_isNonnegFixedPoint_of_chargedLfp_eq G s hadm cut h1 rfl,
    drawnChart_safe hadm cut h1⟩, hfed (k + 1)⟩

/-- **The MAP round in shares.** At an admissible grammar, on either arm, with base shares a share
vector, a strength `N^pr > 0` and any observation data, at every fed `m` with posterior expected
counts `N_m`: the augmented counts `N^pr_m = N_m + N^pr·t^0_s` are strictly positive, conserve
flow with root mass `(1 + N^pr)·𝟙_s` and are anchored (on `G`, and on the priced skeleton with the
root mass read by the cut root mass on the cut arm); the MAP round, their count-system shares, is
a share vector whose drawn rows are `N^pr_m(p)/N^pr_m(R)` at every rule and the base's drawn rows
at every rule with `N_m(R) = 0`; and every iterate after the start is a share vector that prices
safely and is fed. -/
theorem mapRound_spec (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun}
    (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr) (d : G.ObservationData s) :
    ∀ m : G.ProdFun, (if cut then G.IsCutFed γ d m else G.IsFed γ d m) →
      (∀ R (p : G.Production R), 0 < (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr) R p) ∧
      G.ConservesFlow (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr) (Pi.single s (1 + Npr)) ∧
      G.IsAnchored (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr) (Pi.single s (1 + Npr)) ∧
      (G.cutIf cut).ConservesFlow (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr)
        (cond cut (G.cutRootMass (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr) (Pi.single s (1 + Npr))) (Pi.single s (1 + Npr))) ∧
      (G.cutIf cut).IsAnchored (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr)
        (cond cut (G.cutRootMass (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr) (Pi.single s (1 + Npr))) (Pi.single s (1 + Npr))) ∧
      G.IsShareVector ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr)) ∧
      (∀ R (p : G.Production R), G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr)) R p =
        (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr) R p /
        G.ruleMass (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr) R) ∧
      (∀ R, ¬ 0 < G.ruleMass (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s)))) R →
        ∀ p : G.Production R, G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr)) R p = G.drawnChart cut γ m0 R p) ∧
      ∀ k : ℕ, G.IsShareVector ((fun m' => (G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
          G.priorCounts cut γ m0 s Npr))^[k + 1] m) ∧
        ((G.cutIf cut).IsNonnegFixedPoint γ ((fun m' => (G.cutIf cut).countSystemShares γ
            m0 (G.expectedCountsUnder (d.posteriorMix
              (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
            G.priorCounts cut γ m0 s Npr))^[k + 1] m)
          ((G.cutIf cut).chargedLfp γ ((fun m' => (G.cutIf cut).countSystemShares γ m0
            (G.expectedCountsUnder (d.posteriorMix
              (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
            G.priorCounts cut γ m0 s Npr))^[k + 1] m)) ∧
          G.IsProperLaw (G.drawnChart cut γ ((fun m' => (G.cutIf cut).countSystemShares γ m0
            (G.expectedCountsUnder (d.posteriorMix
              (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
            G.priorCounts cut γ m0 s Npr))^[k + 1] m)) ∧
          G.IsPositiveLaw (G.drawnChart cut γ ((fun m' => (G.cutIf cut).countSystemShares γ m0
            (G.expectedCountsUnder (d.posteriorMix
              (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
            G.priorCounts cut γ m0 s Npr))^[k + 1] m)) ∧
          G.IsSubcriticalLaw (G.drawnChart cut γ ((fun m' => (G.cutIf cut).countSystemShares γ m0
            (G.expectedCountsUnder (d.posteriorMix
              (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
            G.priorCounts cut γ m0 s Npr))^[k + 1] m))) ∧
        (if cut then G.IsCutFed γ d ((fun m' => (G.cutIf cut).countSystemShares γ m0
            (G.expectedCountsUnder (d.posteriorMix
              (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
            G.priorCounts cut γ m0 s Npr))^[k + 1] m)
          else G.IsFed γ d ((fun m' => (G.cutIf cut).countSystemShares γ m0
            (G.expectedCountsUnder (d.posteriorMix
              (cond cut (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) +
            G.priorCounts cut γ m0 s Npr))^[k + 1] m)) := by
  intro m hm
  obtain ⟨hprob, hfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm cut
    d hm
  obtain ⟨h1, h2, h3, h4, h5⟩ := augmentedCounts_flow hadm cut hm0 hNpr _ hfin
  obtain ⟨h6, h7, h8⟩ := augmentedCounts_round hadm cut hm0 hNpr _ hfin
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, mapRound_iterate_safe hadm cut hm0 hNpr d hm⟩

/-! ### The augmented fit -/

/-- **The quantitative ascent of the augmented fit across a MAP round.** At an admissible grammar,
on either arm, with base shares a share vector, a strength `N^pr > 0` and any observation data: at a
fed `m` whose re-priced output is positive everywhere, the augmented fit
`e^{LL^pr} = L·Π_R Π_p P_m(p|R)^{N^pr t^0_s(p)}`, `L` the observed likelihood and `P_m` the
re-priced output, is positive at `m` and at the MAP round `m⁺`, and its log gain is at least
`Σ_R Σ_p N^pr_m(p)·(ln(N^pr_m(p)/N^pr_m(R)) − ln P_m(p|R))`, with `N^pr_m` the augmented counts. -/
theorem sum_mul_log_sub_le_log_augFit_sub (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr)
    (d : G.ObservationData s) {m : G.ProdFun} (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m)
    (hQ : ∀ R (p : G.Production R), 0 < (G.cutIf cut).repricedOutput γ m R p) :
    0 < cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m) *
        ∏ R, ∏ p : G.Production R,
          (G.cutIf cut).repricedOutput γ m R p ^ G.priorCounts cut γ m0 s Npr R p ∧
      0 < cond cut (G.cutEmLikelihood γ d ((G.cutIf cut).countSystemShares γ m0
          (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr)))
          (G.emLikelihood γ d ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder
              (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr))) *
        ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ
          ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr)) R p ^ G.priorCounts cut γ m0 s Npr R p ∧
      ∑ R, ∑ p : G.Production R, (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr) R p *
          (Real.log ((G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr) R p / G.ruleMass (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr) R) - Real.log ((G.cutIf cut).repricedOutput γ m R p))
        ≤ Real.log (cond cut (G.cutEmLikelihood γ d ((G.cutIf cut).countSystemShares γ m0
            (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr)))
            (G.emLikelihood γ d ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder
                (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr))) *
          ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ
            ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder (d.posteriorMix
          (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
          G.priorCounts cut γ m0 s Npr)) R p ^ G.priorCounts cut γ m0 s Npr R p) -
          Real.log (cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m) *
            ∏ R, ∏ p : G.Production R,
              (G.cutIf cut).repricedOutput γ m R p ^ G.priorCounts cut γ m0 s Npr R p) := by
  obtain ⟨hprob, hfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm cut
    d hm
  set Nf := G.expectedCountsUnder (d.posteriorMix
    (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) with hNf
  set c := G.priorCounts cut γ m0 s Npr with hc
  set E := Nf + c with hE
  set mp := (G.cutIf cut).countSystemShares γ m0 E with hmp
  obtain ⟨hpos, -⟩ := augmentedCounts_flow hadm cut hm0 hNpr _ hfin
  obtain ⟨hsv, hchart, -⟩ := augmentedCounts_round hadm cut hm0 hNpr _ hfin
  have hg : (G.cutIf cut).IsGatedClosedShare mp :=
    IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hsv.1 hsv.2
  have hmass : ∀ R, 0 < G.ruleMass E R := by
    intro R
    obtain ⟨q⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.1 (G.n_pos R)
    exact lt_of_lt_of_le (hpos R q)
      (Finset.single_le_sum (f := fun q => E R q) (fun q _ => (hpos R q).le) (Finset.mem_univ q))
  have hQp : ∀ R (p : G.Production R), (G.cutIf cut).repricedOutput γ mp R p =
      E R p / G.ruleMass E R := fun R p => by
    rw [← (Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hg).1]
    exact hchart R p
  have hQppos : ∀ R (p : G.Production R), 0 < (G.cutIf cut).repricedOutput γ mp R p :=
    fun R p => by rw [hQp]; exact div_pos (hpos R p) (hmass R)
  obtain ⟨hL, hL', hJ⟩ := sum_mul_log_sub_le_log_arm_emLikelihood_sub hadm cut d hm hg
    (fun T p _ => hQppos T p)
  have hF : ∀ m' : G.ProdFun, (∀ R (p : G.Production R),
      0 < (G.cutIf cut).repricedOutput γ m' R p) →
      0 < ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m' R p ^ c R p ∧
      Real.log (∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m' R p ^ c R p) =
        ∑ R, ∑ p : G.Production R, c R p * Real.log ((G.cutIf cut).repricedOutput γ m' R p) := by
    intro m' h'
    refine ⟨Finset.prod_pos fun R _ => Finset.prod_pos fun p _ => Real.rpow_pos_of_pos (h' R p) _,
      ?_⟩
    rw [Real.log_prod fun R _ => (Finset.prod_pos fun p _ =>
      Real.rpow_pos_of_pos (h' R p) _).ne']
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Real.log_prod fun p _ => (Real.rpow_pos_of_pos (h' R p) _).ne']
    exact Finset.sum_congr rfl fun p _ => by rw [Real.log_rpow (h' R p)]
  obtain ⟨hF0, hlog0⟩ := hF m hQ
  obtain ⟨hF1, hlog1⟩ := hF mp hQppos
  refine ⟨mul_pos hL hF0, mul_pos hL' hF1, ?_⟩
  rw [Real.log_mul hL.ne' hF0.ne', Real.log_mul hL'.ne' hF1.ne', hlog0, hlog1]
  have key : ∑ R, ∑ p : G.Production R, E R p *
      (Real.log (E R p / G.ruleMass E R) - Real.log ((G.cutIf cut).repricedOutput γ m R p)) =
      ∑ R, ∑ p : G.Production R, Nf R p * (Real.log ((G.cutIf cut).repricedOutput γ mp R p) -
        Real.log ((G.cutIf cut).repricedOutput γ m R p)) +
      (∑ R, ∑ p : G.Production R, c R p * Real.log ((G.cutIf cut).repricedOutput γ mp R p) -
        ∑ R, ∑ p : G.Production R, c R p * Real.log ((G.cutIf cut).repricedOutput γ m R p)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hQp]
    simp only [hE, Pi.add_apply]
    ring
  rw [key]
  linarith

/-- **The augmented fit never falls across a MAP round.** At an admissible grammar, on either arm,
with base shares a share vector, a strength `N^pr > 0` and any observation data: at every fed `m`
the augmented fit `e^{LL^pr}` (the fit times `Π_R Π_p P_m(p|R)^{N^pr t^0_s(p)}`, zero when an
output entry vanishes) at the MAP round is at least its value at `m`. -/
theorem augFit_le_mapRound (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun}
    (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr) (d : G.ObservationData s)
    {m : G.ProdFun} (hm : (if cut then G.IsCutFed γ d m else G.IsFed γ d m)) :
    (cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m) * ∏ R, ∏ p : G.Production R,
        (G.cutIf cut).repricedOutput γ m R p ^ G.priorCounts cut γ m0 s Npr R p) ≤ (cond cut
            (G.cutEmLikelihood γ d ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder
                (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s)))
                    + G.priorCounts cut γ m0 s Npr))) (G.emLikelihood γ d ((G.cutIf
                        cut).countSystemShares γ m0 (G.expectedCountsUnder (d.posteriorMix (cond
                            cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
                                G.priorCounts cut γ m0 s Npr))) * ∏ R, ∏ p : G.Production R,
                                    (G.cutIf cut).repricedOutput γ ((G.cutIf cut).countSystemShares
                                        γ m0 (G.expectedCountsUnder (d.posteriorMix (cond cut
                                            (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m
                                                s))) + G.priorCounts cut γ m0 s Npr)) R p ^
                                                    G.priorCounts cut γ m0 s Npr R p) := by
  obtain ⟨hprob, hfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm cut
    d hm
  obtain ⟨hpos, -⟩ := augmentedCounts_flow hadm cut hm0 hNpr _ hfin
  obtain ⟨hsv, -, -⟩ := augmentedCounts_round hadm cut hm0 hNpr _ hfin
  obtain ⟨hg, -⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  obtain ⟨hQ, -, -, -⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hg
  have hc : ∀ R (p : G.Production R), 0 ≤ G.priorCounts cut γ m0 s Npr R p :=
    fun R p => (priorCounts_pos hadm cut hm0 hNpr R p).le
  by_cases hQpos : ∀ R (p : G.Production R), 0 < (G.cutIf cut).repricedOutput γ m R p
  · obtain ⟨h0, h1, hgap⟩ := sum_mul_log_sub_le_log_augFit_sub hadm cut hm0 hNpr d hm hQpos
    have hgibbs := sum_mul_log_sub_nonneg (Q' := fun R p => (G.expectedCountsUnder (d.posteriorMix
        (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0
            s Npr) R p / G.ruleMass (G.expectedCountsUnder (d.posteriorMix (cond cut
                (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s
                    Npr) R)
      hQ (fun R p => (hpos R p).le) (fun R p _ => hQpos R p) (fun R _ p => rfl)
    exact (Real.log_le_log_iff h0 h1).1 (by linarith)
  · push Not at hQpos
    obtain ⟨R, p, hRp⟩ := hQpos
    have hz : (G.cutIf cut).repricedOutput γ m R p = 0 := le_antisymm hRp (hQ.1 R p)
    have hF : ∏ R, ∏ p : G.Production R,
        (G.cutIf cut).repricedOutput γ m R p ^ G.priorCounts cut γ m0 s Npr R p = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ R) (Finset.prod_eq_zero (Finset.mem_univ p)
        (by rw [hz]; exact Real.zero_rpow (priorCounts_pos hadm cut hm0 hNpr R p).ne'))
    rw [hF, mul_zero]
    have hg' : (G.cutIf cut).IsGatedClosedShare ((G.cutIf cut).countSystemShares γ m0
        (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s)
            (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr)) :=
      IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hsv.1 hsv.2
    obtain ⟨hQ', -, -, -⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hg'
    exact mul_nonneg (arm_emLikelihood_nonneg cut d _)
      (prod_rpow_mem_Icc_of_isProperLaw hQ' hc).1

/-- **The MAP round maximises the augmented expected complete-data fit, uniquely.** At an
admissible grammar, on either arm, with base shares a share vector, a strength `N^pr > 0` and any
observation data, at every fed `m` with augmented counts `N^pr_m`: over the gated closed share
vectors `m'` of the priced skeleton, `Π_R Π_p P_{m'}(p|R)^{N^pr_m(p)}` is largest at the MAP round,
and a candidate attaining that value is the MAP round. -/
theorem mapQ_le_mapRound_and_eq (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr)
    (d : G.ObservationData s) {m : G.ProdFun} (hm : (if cut then G.IsCutFed γ d m else G.IsFed γ d
        m)) {m' : G.ProdFun}
    (hm' : (G.cutIf cut).IsGatedClosedShare m') :
    (∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m' R p ^ (G.expectedCountsUnder
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
            G.priorCounts cut γ m0 s Npr) R p) ≤ (∏ R, ∏ p : G.Production R, (G.cutIf
                cut).repricedOutput γ ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder
                    (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m
                        s))) + G.priorCounts cut γ m0 s Npr)) R p ^ (G.expectedCountsUnder
                            (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s)
                                (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr) R p) ∧
      ((∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m' R p ^ (G.expectedCountsUnder
          (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
              G.priorCounts cut γ m0 s Npr) R p) = (∏ R, ∏ p : G.Production R, (G.cutIf
                  cut).repricedOutput γ ((G.cutIf cut).countSystemShares γ m0
                      (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s)
                          (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr)) R p ^
                              (G.expectedCountsUnder (d.posteriorMix (cond cut
                                  (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
                                      G.priorCounts cut γ m0 s Npr) R p) → m' = ((G.cutIf
                                          cut).countSystemShares γ m0 (G.expectedCountsUnder
                                              (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m
                                                  s) (G.repricedMeasure γ m s))) + G.priorCounts
                                                      cut γ m0 s Npr))) := by
  obtain ⟨hprob, hfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm cut
    d hm
  obtain ⟨hpos, -⟩ := augmentedCounts_flow hadm cut hm0 hNpr _ hfin
  obtain ⟨hsv, hchart, -⟩ := augmentedCounts_round hadm cut hm0 hNpr _ hfin
  have hg : (G.cutIf cut).IsGatedClosedShare ((G.cutIf cut).countSystemShares γ m0
      (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s)
          (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr)) :=
    IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hsv.1 hsv.2
  have hQp : (G.cutIf cut).repricedOutput γ ((G.cutIf cut).countSystemShares γ m0
      (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s)
          (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr)) = fun R p =>
              (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s)
                  (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr) R p / G.ruleMass
                      (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s)
                          (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr) R := by
    rw [← (Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hg).1]
    funext R p
    exact hchart R p
  obtain ⟨hQ', -, -, -⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hm'
  rw [hQp]
  refine ⟨prod_rpow_le_prod_countRatio_rpow hQ' fun R p => (hpos R p).le, fun h => ?_⟩
  have heq := eq_countRatio_of_prod_rpow_eq hQ' hpos h
  have hmass : ∀ R, 0 < G.ruleMass (G.expectedCountsUnder (d.posteriorMix (cond cut
      (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) + G.priorCounts cut γ m0 s Npr) R :=
          by
    intro R
    obtain ⟨q⟩ : Nonempty (G.Production R) :=
      Fintype.card_pos_iff.1 (G.n_pos R)
    exact lt_of_lt_of_le (hpos R q) (Finset.single_le_sum (f := fun q => (G.expectedCountsUnder
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) +
            G.priorCounts cut γ m0 s Npr) R q)
      (fun q _ => (hpos R q).le) (Finset.mem_univ q))
  have hm'pos : G.IsShareVector m' := by
    refine ⟨fun R p => pos_of_repricedOutput_ne_zero (G.cutIf cut) γ m' hm'.nonneg ?_,
      hm'.share⟩
    rw [heq]
    exact (div_pos (hpos R p) (hmass R)).ne'
  refine (bijOn_drawnChart hadm cut).injOn hm'pos hsv ?_
  rw [(Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hm').1, heq, ← hQp,
    (Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hg).1]

/-- **The augmented fit is at most one** at every fed `m`, at an admissible grammar, on either
arm, with base shares a share vector and a strength `N^pr > 0`. -/
theorem augFit_le_one (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun}
    (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr) (d : G.ObservationData s)
    {m : G.ProdFun} (hm : (if cut then G.IsCutFed γ d m else G.IsFed γ d m)) :
    (cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m) * ∏ R, ∏ p : G.Production R,
        (G.cutIf cut).repricedOutput γ m R p ^ G.priorCounts cut γ m0 s Npr R p) ≤ 1 := by
  obtain ⟨hg, -⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  obtain ⟨hQ, -, -, -⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hg
  obtain ⟨h0, h1⟩ := prod_rpow_mem_Icc_of_isProperLaw hQ
    fun R p => (priorCounts_pos hadm cut hm0 hNpr R p).le
  exact mul_le_one₀ (G.arm_emLikelihood_le_one s γ hadm cut d hm) h0 h1

/-- **The augmented fit along the MAP rounds is nondecreasing and converges**, from every fed
start, at an admissible grammar, on either arm, with base shares a share vector and a strength
`N^pr > 0`. -/
theorem monotone_augFit_mapIterate (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {Npr : ℝ} (hNpr : 0 < Npr)
    (d : G.ObservationData s) {m : G.ProdFun} (hm : (if cut then G.IsCutFed γ d m else G.IsFed γ d
        m)) :
    Monotone (fun k : ℕ => (cond cut (G.cutEmLikelihood γ d ((fun m' => ((G.cutIf
        cut).countSystemShares γ m0 (G.expectedCountsUnder (d.posteriorMix (cond cut
            (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s
                Npr)))^[k] m)) (G.emLikelihood γ d ((fun m' => ((G.cutIf cut).countSystemShares γ
                    m0 (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m'
                        s) (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s Npr)))^[k] m)) *
                            ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ ((fun m' =>
                                ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder
                                    (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m' s)
                                        (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s
                                            Npr)))^[k] m) R p ^ G.priorCounts cut γ m0 s Npr R p)) ∧
      ∃ ℓ : ℝ, Tendsto (fun k : ℕ => (cond cut (G.cutEmLikelihood γ d ((fun m' => ((G.cutIf
          cut).countSystemShares γ m0 (G.expectedCountsUnder (d.posteriorMix (cond cut
              (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s
                  Npr)))^[k] m)) (G.emLikelihood γ d ((fun m' => ((G.cutIf cut).countSystemShares γ
                      m0 (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ
                          m' s) (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s Npr)))^[k]
                              m)) * ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ ((fun
                                  m' => ((G.cutIf cut).countSystemShares γ m0
                                      (G.expectedCountsUnder (d.posteriorMix (cond cut
                                          (G.cutRepricedMeasure γ m' s) (G.repricedMeasure γ m'
                                              s))) + G.priorCounts cut γ m0 s Npr)))^[k] m) R p ^
                                                  G.priorCounts cut γ m0 s Npr R p)) atTop (nhds ℓ)
                                                      := by
  set step : G.ProdFun → G.ProdFun := (fun m' => ((G.cutIf cut).countSystemShares γ m0
      (G.expectedCountsUnder (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m' s)
          (G.repricedMeasure γ m' s))) + G.priorCounts cut γ m0 s Npr))) with hstep
  have hfed : ∀ k, (if cut then G.IsCutFed γ d (step^[k] m) else G.IsFed γ d (step^[k] m)) := by
    intro k
    cases k with
    | zero => exact hm
    | succ k => exact (mapRound_iterate_safe hadm cut hm0 hNpr d hm k).2.2
  have hmono : Monotone (fun k : ℕ => (cond cut (G.cutEmLikelihood γ d (step^[k] m))
      (G.emLikelihood γ d (step^[k] m)) * ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ
          (step^[k] m) R p ^ G.priorCounts cut γ m0 s Npr R p)) := by
    refine monotone_nat_of_le_succ fun k => ?_
    simp only [Function.iterate_succ_apply']
    exact augFit_le_mapRound hadm cut hm0 hNpr d (hfed k)
  refine ⟨hmono, _, tendsto_atTop_ciSup hmono ⟨1, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  exact augFit_le_one hadm cut hm0 hNpr d (hfed k)

end Skeleton

end PricedGrammars
