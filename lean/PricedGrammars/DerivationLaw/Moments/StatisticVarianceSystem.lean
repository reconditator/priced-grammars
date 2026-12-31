/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Probability.Moments.Variance
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Moments.Covariance
public import PricedGrammars.Estimation.ShareTuning
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.Moments.AccumulatedRewardMoments
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The variance and the covariance of a signed statistic of a derivation

A *statistic* attaches a real number to every production; a derivation earns it once per
application, and its total is a random variable under the derivation law of a row assignment.
The mean of that total already solves an affine system driven by the per-rule average of the
statistic. This file settles the second order: at every proper row assignment whose mean matrix
is subcritical, and for statistics of EITHER SIGN, the covariance of two totals solves the
affine system `C = d_C + M·C` with the covariance source, and is therefore the resolvent
`(I − M)⁻¹·d_C`; the variance is the diagonal case, and read from a start it is the tree-law
visitation vector paired with the variance source.

The second-moment layer of the moment theory is `[0,∞]`-valued, so it speaks only of nonnegative
rewards. The passage to a signed statistic is made here by BILINEARITY: a statistic splits as a
difference of two nonnegative statistics, the total splits with it, and both the covariance and
the covariance source are bilinear in that split.

## Main results

* `Skeleton.covariance_pathStat_eq_derivCov` — for nonnegative statistics the covariance of
  the two totals against the derivation law is the covariance the moment layer computes.
* `Skeleton.covSource_sub_sub` — the covariance source is bilinear in the pair
  (statistic, mean vector).
* `Skeleton.covariance_pathStat_system` — **the covariance system at either sign**:
  `C = d_C + M·C`.
* `Skeleton.covariance_pathStat_eq_inv_one_sub_mulVec`,
  `Skeleton.variance_pathStat_eq_inv_one_sub_mulVec` — the resolvent forms
  `C = (I − M)⁻¹·d_C` and `σ² = (I − M)⁻¹·d_V`.
* `Skeleton.variance_pathStat_eq_sum_treeLawVisitation` — the variance from a start is the
  tree-law visitation vector of that start paired with the variance source.
* `Skeleton.variance_pathStat_eq_integral_sq` — the variance of a statistic is the integral of
  its squared deviation from `Skeleton.statMean`; any proper rows.
* `Skeleton.integrable_abs_sub_pathStat_pow_three` — the third absolute central moment of a
  statistic is finite; proper subcritical rows.
* `Skeleton.statistic_moment_system` — the whole second-order reading at a proper
  subcritical assignment, with the mean system and the invertibility of `I − M`.
* `Skeleton.PricedGrammar.statistic_moment_system`,
  `Skeleton.CutPricing.drawn_statistic_moment_system` — the same at the rows a pricing
  outputs and at the rows a cut pricing draws on the ambient skeleton.

## Modeling decisions

* **Either sign, by bilinearity.** A statistic is split into the two nonnegative statistics
  `max f 0` and `max (-f) 0`. The total is linear in the statistic, the mean vector is linear in
  it, and the conditional mean is linear in the pair; the covariance and the covariance source
  are then bilinear, so the four nonnegative instances of the system assemble into the signed
  one. No positivity is assumed anywhere in the conclusions.
* **Uniqueness carries the closed form.** The system is closed by the Neumann solver's
  uniqueness, so the resolvent form needs entrywise summability of the powers of the mean matrix
  and nothing else; invertibility of `I − M` is a consequence, and is stated as part of the
  bundle so that `(I − M)⁻¹` is never read at a junk value.
* **Rows are read, never edited.** Every statement is at a row assignment the caller supplies,
  with properness and a spectral bound on its own mean matrix as the only hypotheses; no row is
  reweighted, tilted, mixed, floored or renormalised.
* **The variance is the diagonal covariance.** `d_V` is `d_C` at a repeated argument and the
  variance is the covariance of the total with itself, so the variance clauses are corollaries
  rather than a parallel development.

## Scope

* Only the first two moments are computed; of the third, only the finiteness of the absolute
  central moment is stated. Higher cumulants of a signed statistic are not reached here, and the
  bilinear split that carries the second order does not carry the third.
* The statistic is additive over the applications of a derivation. Nothing is claimed for a
  functional of a derivation that is not such a total.
* Subcriticality of the mean matrix is an input everywhere; at a critical or supercritical
  assignment the derivation law is the junk value of its construction and no clause is asserted.
* Productivity of the skeleton is never used.

## Tags

branching process, derivation, statistic, variance, covariance, affine system, Neumann series,
resolvent, tree-law visitation
-/
@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The covariance of two totals of nonnegative statistics -/

/-- **The covariance of two totals is the covariance the moment layer computes.** At a proper
subcritical row assignment and nonnegative statistics, the covariance of the two totals against
the derivation law is the derivation covariance of the two rewards. -/
theorem covariance_pathStat_eq_derivCov {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {g g' : G.ProdFun}
    (hg : ∀ (T : V) (p : G.Production T), 0 ≤ g T p) (hg' : ∀ (T : V) (p : G.Production T), 0 ≤ g' T
        p)
    (R : V) :
    covariance (fun τ : G.Derivation R => τ.pathStat g)
        (fun τ : G.Derivation R => τ.pathStat g') (G.derivationMeasure Q hQ R)
      = DerivationLaw.derivCov (G.rowsLaw Q hQ) (DerivationLaw.chargeStat g)
          (DerivationLaw.chargeStat g') R := by
  classical
  have hL : DerivationLaw.IsSubcritical (G.rowsLaw Q hQ) := isSubcritical_rowsLaw hQ hsub
  have hmu : G.derivationMeasure Q hQ R
      = (DerivationLaw.derivPMF (G.rowsLaw Q hQ) hL R).toMeasure :=
    G.derivationMeasure_of_isSubcritical Q hQ R hL
  have : IsProbabilityMeasure (G.derivationMeasure Q hQ R) :=
    isProbabilityMeasure_derivationMeasure hQ hsub R
  have hadm : ∀ (h : G.ProdFun), (∀ (T : V) (p : G.Production T), 0 ≤ h T p) →
      (fun τ : G.Derivation R => τ.pathStat h)
        = fun τ : G.Derivation R =>
            (DerivationLaw.derivAccum (DerivationLaw.chargeStat h) τ).toReal :=
    fun h hh => funext fun τ => by
      rw [ChargeStatistic.derivAccum_chargeStat_eq hh τ,
        ENNReal.toReal_ofReal (ChargeStatistic.pathStat_nonneg hh τ)]
  have hfin1 : PMF.expect (DerivationLaw.derivPMF (G.rowsLaw Q hQ) hL R)
      (fun w => DerivationLaw.derivAccum (DerivationLaw.chargeStat g) w) ≠ ⊤ := by
    rw [AccumulatedRewardMoments.expect_derivAccum (L := G.rowsLaw Q hQ) _ R]
    exact firstMoment_chargeStat_ne_top hQ hsub g R
  have hfin1' : PMF.expect
      (DerivationLaw.derivPMF (G.rowsLaw Q hQ) hL R)
      (fun w => DerivationLaw.derivAccum (DerivationLaw.chargeStat g') w) ≠ ⊤ := by
    rw [AccumulatedRewardMoments.expect_derivAccum (L := G.rowsLaw Q hQ) _ R]
    exact firstMoment_chargeStat_ne_top hQ hsub g' R
  have hfinp : PMF.expect (DerivationLaw.derivPMF (G.rowsLaw Q hQ) hL R)
      (fun w => DerivationLaw.derivAccum (DerivationLaw.chargeStat g) w
        * DerivationLaw.derivAccum (DerivationLaw.chargeStat g') w) ≠ ⊤ := by
    rw [AccumulatedRewardMoments.expect_derivAccum_mul (L := G.rowsLaw Q hQ) _ _ R]
    exact crossMoment_chargeStat_ne_top hQ hsub g g' R
  have hmul : ((fun τ : G.Derivation R => τ.pathStat g)
        * fun τ : G.Derivation R => τ.pathStat g')
      = fun τ : G.Derivation R =>
          (DerivationLaw.derivAccum (DerivationLaw.chargeStat g) τ
            * DerivationLaw.derivAccum (DerivationLaw.chargeStat g') τ).toReal :=
    funext fun τ => by
      rw [Pi.mul_apply, ENNReal.toReal_mul, ← congrFun (hadm g hg) τ, ← congrFun (hadm g' hg') τ]
  have hI1 : ∫ τ, (fun τ' : G.Derivation R => τ'.pathStat g) τ ∂G.derivationMeasure Q hQ R
      = DerivationLaw.firstMomentReal (G.rowsLaw Q hQ)
          (DerivationLaw.chargeStat g) R := by
    rw [hadm g hg, hmu, PMF.integral_toReal _ _ hfin1,
      AccumulatedRewardMoments.expect_derivAccum (L := G.rowsLaw Q hQ) _ R]
    rfl
  have hI1' : ∫ τ, (fun τ' : G.Derivation R => τ'.pathStat g') τ ∂G.derivationMeasure Q hQ R
      = DerivationLaw.firstMomentReal (G.rowsLaw Q hQ)
          (DerivationLaw.chargeStat g') R := by
    rw [hadm g' hg', hmu, PMF.integral_toReal _ _ hfin1',
      AccumulatedRewardMoments.expect_derivAccum (L := G.rowsLaw Q hQ) _ R]
    rfl
  have hIp : ∫ τ, ((fun τ' : G.Derivation R => τ'.pathStat g)
        * fun τ' : G.Derivation R => τ'.pathStat g') τ ∂G.derivationMeasure Q hQ R
      = (DerivationLaw.crossMoment (G.rowsLaw Q hQ) (DerivationLaw.chargeStat g)
          (DerivationLaw.chargeStat g') R).toReal := by
    rw [hmul, hmu, PMF.integral_toReal _ _ hfinp,
      AccumulatedRewardMoments.expect_derivAccum_mul (L := G.rowsLaw Q hQ) _ _ R]
  rw [covariance_eq_sub (memLp_two_pathStat hQ hsub g R) (memLp_two_pathStat hQ hsub g' R),
    DerivationLaw.derivCov, hIp, hI1, hI1']

/-- **The covariance system at nonnegative statistics.** Here `Q` is proper and subcritical. -/
theorem covariance_pathStat_system_of_nonneg {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {g g' : G.ProdFun}
    (hg : ∀ (T : V) (p : G.Production T), 0 ≤ g T p) (hg' : ∀ (T : V) (p : G.Production T), 0 ≤ g' T
        p) :
    (fun R => covariance (fun τ : G.Derivation R => τ.pathStat g)
        (fun τ : G.Derivation R => τ.pathStat g') (G.derivationMeasure Q hQ R))
      = G.covSource Q g g' (G.statMean Q hQ g) (G.statMean Q hQ g')
        + G.meanMatrix Q *ᵥ fun R => covariance (fun τ : G.Derivation R => τ.pathStat g)
            (fun τ : G.Derivation R => τ.pathStat g') (G.derivationMeasure Q hQ R) := by
  classical
  have hL : DerivationLaw.IsSubcritical (G.rowsLaw Q hQ) := isSubcritical_rowsLaw hQ hsub
  funext R
  have hrec := DerivationLaw.derivCov_eq_covSource_add_sum (G.rowsLaw Q hQ)
    (DerivationLaw.chargeStat g) (DerivationLaw.chargeStat g')
    (fun _ _ => ENNReal.ofReal_ne_top) (fun _ _ => ENNReal.ofReal_ne_top)
    (fun T => firstMoment_chargeStat_ne_top hQ hsub g T)
    (fun T => firstMoment_chargeStat_ne_top hQ hsub g' T)
    (fun T => crossMoment_chargeStat_ne_top hQ hsub g g' T) hL R
  rw [statReal_chargeStat hg, statReal_chargeStat hg',
    firstMomentReal_chargeStat_eq_statMean hQ hsub hg,
    firstMomentReal_chargeStat_eq_statMean hQ hsub hg',
    meanMatrix_prodProb_rowsLaw hQ, prodProb_rowsLaw hQ] at hrec
  rw [Pi.add_apply, Matrix.mulVec, dotProduct,
    covariance_pathStat_eq_derivCov hQ hsub hg hg' R, hrec]
  exact congrArg (G.covSource Q g g' (G.statMean Q hQ g) (G.statMean Q hQ g') R + ·)
    (Finset.sum_congr rfl fun T _ => congrArg (G.meanMatrix Q R T * ·)
      (covariance_pathStat_eq_derivCov hQ hsub hg hg' T).symm)

/-! ### Bilinearity of the covariance source -/

omit [DecidableEq V] in
/-- The conditional mean is linear in the pair (statistic, mean vector). -/
lemma prodCharge_sub (a b : G.ProdFun) (φa φb : V → ℝ) {R : V} (p : G.Production R) :
    G.prodCharge (fun T q => a T q - b T q) (φa - φb) p = G.prodCharge a φa p - G.prodCharge b φb p
        := by
  simp only [prodCharge, Pi.sub_apply, mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

omit [DecidableEq V] in
/-- **The covariance source is bilinear.** Splitting each statistic as a difference of two
statistics, with its mean vector split the same way, splits the covariance source into four. -/
theorem covSource_sub_sub (Q : G.ProdFun) (a b a' b' : G.ProdFun) (φa φb φa' φb' : V → ℝ)
    (R : V) :
    G.covSource Q (fun T q => a T q - b T q) (fun T q => a' T q - b' T q)
        (φa - φb) (φa' - φb') R
      = G.covSource Q a a' φa φa' R - G.covSource Q a b' φa φb' R
        - G.covSource Q b a' φb φa' R + G.covSource Q b b' φb φb' R := by
  classical
  simp only [covSource, prodCharge_sub]
  have e1 : ∑ p : G.Production R, Q R p * ((G.prodCharge a φa p - G.prodCharge b φb p)
        * (G.prodCharge a' φa' p - G.prodCharge b' φb' p))
      = (∑ p : G.Production R, Q R p * (G.prodCharge a φa p * G.prodCharge a' φa' p))
        - (∑ p : G.Production R, Q R p * (G.prodCharge a φa p * G.prodCharge b' φb' p))
        - (∑ p : G.Production R, Q R p * (G.prodCharge b φb p * G.prodCharge a' φa' p))
        + ∑ p : G.Production R, Q R p * (G.prodCharge b φb p * G.prodCharge b' φb' p) := by
    calc ∑ p : G.Production R, Q R p * ((G.prodCharge a φa p - G.prodCharge b φb p)
            * (G.prodCharge a' φa' p - G.prodCharge b' φb' p))
        = ∑ p : G.Production R, ((Q R p * (G.prodCharge a φa p * G.prodCharge a' φa' p)
              - Q R p * (G.prodCharge a φa p * G.prodCharge b' φb' p)
              - Q R p * (G.prodCharge b φb p * G.prodCharge a' φa' p))
            + Q R p * (G.prodCharge b φb p * G.prodCharge b' φb' p)) :=
          Finset.sum_congr rfl fun p _ => by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have e2 : ∑ p : G.Production R, Q R p * (G.prodCharge a φa p - G.prodCharge b φb p)
      = (∑ p : G.Production R, Q R p * G.prodCharge a φa p)
        - ∑ p : G.Production R, Q R p * G.prodCharge b φb p := by
    calc ∑ p : G.Production R, Q R p * (G.prodCharge a φa p - G.prodCharge b φb p)
        = ∑ p : G.Production R, (Q R p * G.prodCharge a φa p - Q R p * G.prodCharge b φb p) :=
          Finset.sum_congr rfl fun p _ => by ring
      _ = _ := by rw [Finset.sum_sub_distrib]
  have e3 : ∑ p : G.Production R, Q R p * (G.prodCharge a' φa' p - G.prodCharge b' φb' p)
      = (∑ p : G.Production R, Q R p * G.prodCharge a' φa' p)
        - ∑ p : G.Production R, Q R p * G.prodCharge b' φb' p := by
    calc ∑ p : G.Production R, Q R p * (G.prodCharge a' φa' p - G.prodCharge b' φb' p)
        = ∑ p : G.Production R, (Q R p * G.prodCharge a' φa' p - Q R p * G.prodCharge b' φb' p) :=
          Finset.sum_congr rfl fun p _ => by ring
      _ = _ := by rw [Finset.sum_sub_distrib]
  rw [e1, e2, e3]
  ring

omit [DecidableEq V] in
/-- The variance source is the covariance source at a repeated argument. -/
lemma varSource_eq_covSource (Q r : G.ProdFun) (φ : V → ℝ) :
    G.varSource Q r φ = G.covSource Q r r φ φ := by
  funext R
  simp only [varSource, covSource, sq]

/-! ### The covariance system at a statistic of either sign -/

/-- **The covariance system.** At a proper row assignment with a subcritical mean matrix, and for
statistics of either sign, the covariance of the two totals solves `C = d_C + M·C`. -/
theorem covariance_pathStat_system {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f f' : G.ProdFun) :
    (fun R => covariance (fun τ : G.Derivation R => τ.pathStat f)
        (fun τ : G.Derivation R => τ.pathStat f') (G.derivationMeasure Q hQ R))
      = G.covSource Q f f' (G.statMean Q hQ f) (G.statMean Q hQ f')
        + G.meanMatrix Q *ᵥ fun R => covariance (fun τ : G.Derivation R => τ.pathStat f)
            (fun τ : G.Derivation R => τ.pathStat f') (G.derivationMeasure Q hQ R) := by
  classical
  set a : G.ProdFun := fun T p => max (f T p) 0 with ha
  set b : G.ProdFun := fun T p => max (-(f T p)) 0 with hb
  set a' : G.ProdFun := fun T p => max (f' T p) 0 with ha'
  set b' : G.ProdFun := fun T p => max (-(f' T p)) 0 with hb'
  have hanon : ∀ (T : V) (p : G.Production T), 0 ≤ a T p := fun T p => le_max_right _ _
  have hbnon : ∀ (T : V) (p : G.Production T), 0 ≤ b T p := fun T p => le_max_right _ _
  have han' : ∀ (T : V) (p : G.Production T), 0 ≤ a' T p := fun T p => le_max_right _ _
  have hbn' : ∀ (T : V) (p : G.Production T), 0 ≤ b' T p := fun T p => le_max_right _ _
  have hfab : f = fun T p => a T p - b T p :=
    funext fun T => funext fun p => (max_zero_sub_max_neg_zero_eq_self (f T p)).symm
  have hfab' : f' = fun T p => a' T p - b' T p :=
    funext fun T => funext fun p => (max_zero_sub_max_neg_zero_eq_self (f' T p)).symm
  -- the total splits
  have hsplit : ∀ R : V, (fun τ : G.Derivation R => τ.pathStat f)
      = fun τ : G.Derivation R => τ.pathStat a - τ.pathStat b := fun R =>
    funext fun τ => by rw [hfab, pathStat_sub]
  have hsplit' : ∀ R : V, (fun τ : G.Derivation R => τ.pathStat f')
      = fun τ : G.Derivation R => τ.pathStat a' - τ.pathStat b' := fun R =>
    funext fun τ => by rw [hfab', pathStat_sub]
  -- the mean vector splits
  have hmean : G.statMean Q hQ f = G.statMean Q hQ a - G.statMean Q hQ b := by
    funext R
    rw [Pi.sub_apply, G.statMean_eq Q hQ f R, G.statMean_eq Q hQ a R, G.statMean_eq Q hQ b R,
      ← MeasureTheory.integral_sub (G.integrable_pathStat_of_isSubcriticalLaw hQ hsub a R)
        (G.integrable_pathStat_of_isSubcriticalLaw hQ hsub b R)]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun τ => congrFun (hsplit R) τ)
  have hmean' : G.statMean Q hQ f' = G.statMean Q hQ a' - G.statMean Q hQ b' := by
    funext R
    rw [Pi.sub_apply, G.statMean_eq Q hQ f' R, G.statMean_eq Q hQ a' R, G.statMean_eq Q hQ b' R,
      ← MeasureTheory.integral_sub (G.integrable_pathStat_of_isSubcriticalLaw hQ hsub a' R)
        (G.integrable_pathStat_of_isSubcriticalLaw hQ hsub b' R)]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun τ => congrFun (hsplit' R) τ)
  -- the covariance splits
  have hcov : ∀ R : V, covariance (fun τ : G.Derivation R => τ.pathStat f)
        (fun τ : G.Derivation R => τ.pathStat f') (G.derivationMeasure Q hQ R)
      = covariance (fun τ : G.Derivation R => τ.pathStat a)
          (fun τ : G.Derivation R => τ.pathStat a') (G.derivationMeasure Q hQ R)
        - covariance (fun τ : G.Derivation R => τ.pathStat a)
          (fun τ : G.Derivation R => τ.pathStat b') (G.derivationMeasure Q hQ R)
        - covariance (fun τ : G.Derivation R => τ.pathStat b)
          (fun τ : G.Derivation R => τ.pathStat a') (G.derivationMeasure Q hQ R)
        + covariance (fun τ : G.Derivation R => τ.pathStat b)
          (fun τ : G.Derivation R => τ.pathStat b') (G.derivationMeasure Q hQ R) := by
    intro R
    have : IsProbabilityMeasure (G.derivationMeasure Q hQ R) :=
      isProbabilityMeasure_derivationMeasure hQ hsub R
    rw [hsplit R, hsplit' R]
    exact covariance_fun_sub_fun_sub (memLp_two_pathStat hQ hsub a R)
      (memLp_two_pathStat hQ hsub b R) (memLp_two_pathStat hQ hsub a' R)
      (memLp_two_pathStat hQ hsub b' R)
  -- the source splits
  have hsrc : G.covSource Q f f' (G.statMean Q hQ f) (G.statMean Q hQ f')
      = G.covSource Q a a' (G.statMean Q hQ a) (G.statMean Q hQ a')
        - G.covSource Q a b' (G.statMean Q hQ a) (G.statMean Q hQ b')
        - G.covSource Q b a' (G.statMean Q hQ b) (G.statMean Q hQ a')
        + G.covSource Q b b' (G.statMean Q hQ b) (G.statMean Q hQ b') := by
    funext R
    rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, hmean, hmean']
    conv_lhs => rw [hfab, hfab']
    exact covSource_sub_sub Q a b a' b' (G.statMean Q hQ a) (G.statMean Q hQ b)
      (G.statMean Q hQ a') (G.statMean Q hQ b') R
  have haa' := covariance_pathStat_system_of_nonneg hQ hsub hanon han'
  have hab' := covariance_pathStat_system_of_nonneg hQ hsub hanon hbn'
  have hba' := covariance_pathStat_system_of_nonneg hQ hsub hbnon han'
  have hbb' := covariance_pathStat_system_of_nonneg hQ hsub hbnon hbn'
  have key : (fun R => covariance (fun τ : G.Derivation R => τ.pathStat f)
        (fun τ : G.Derivation R => τ.pathStat f') (G.derivationMeasure Q hQ R))
      = ((fun R => covariance (fun τ : G.Derivation R => τ.pathStat a)
            (fun τ : G.Derivation R => τ.pathStat a') (G.derivationMeasure Q hQ R))
          - (fun R => covariance (fun τ : G.Derivation R => τ.pathStat a)
            (fun τ : G.Derivation R => τ.pathStat b') (G.derivationMeasure Q hQ R))
          - (fun R => covariance (fun τ : G.Derivation R => τ.pathStat b)
            (fun τ : G.Derivation R => τ.pathStat a') (G.derivationMeasure Q hQ R))
          + fun R => covariance (fun τ : G.Derivation R => τ.pathStat b)
            (fun τ : G.Derivation R => τ.pathStat b') (G.derivationMeasure Q hQ R)) :=
    funext fun R => by rw [hcov R]; rfl
  calc (fun R => covariance (fun τ : G.Derivation R => τ.pathStat f)
          (fun τ : G.Derivation R => τ.pathStat f') (G.derivationMeasure Q hQ R))
      = ((fun R => covariance (fun τ : G.Derivation R => τ.pathStat a)
            (fun τ : G.Derivation R => τ.pathStat a') (G.derivationMeasure Q hQ R))
          - (fun R => covariance (fun τ : G.Derivation R => τ.pathStat a)
            (fun τ : G.Derivation R => τ.pathStat b') (G.derivationMeasure Q hQ R))
          - (fun R => covariance (fun τ : G.Derivation R => τ.pathStat b)
            (fun τ : G.Derivation R => τ.pathStat a') (G.derivationMeasure Q hQ R))
          + fun R => covariance (fun τ : G.Derivation R => τ.pathStat b)
            (fun τ : G.Derivation R => τ.pathStat b') (G.derivationMeasure Q hQ R)) := key
    _ = (G.covSource Q a a' (G.statMean Q hQ a) (G.statMean Q hQ a')
            + G.meanMatrix Q *ᵥ fun R => covariance
              (fun τ : G.Derivation R => τ.pathStat a)
              (fun τ : G.Derivation R => τ.pathStat a') (G.derivationMeasure Q hQ R))
          - (G.covSource Q a b' (G.statMean Q hQ a) (G.statMean Q hQ b')
            + G.meanMatrix Q *ᵥ fun R => covariance
              (fun τ : G.Derivation R => τ.pathStat a)
              (fun τ : G.Derivation R => τ.pathStat b') (G.derivationMeasure Q hQ R))
          - (G.covSource Q b a' (G.statMean Q hQ b) (G.statMean Q hQ a')
            + G.meanMatrix Q *ᵥ fun R => covariance
              (fun τ : G.Derivation R => τ.pathStat b)
              (fun τ : G.Derivation R => τ.pathStat a') (G.derivationMeasure Q hQ R))
          + (G.covSource Q b b' (G.statMean Q hQ b) (G.statMean Q hQ b')
            + G.meanMatrix Q *ᵥ fun R => covariance
              (fun τ : G.Derivation R => τ.pathStat b)
              (fun τ : G.Derivation R => τ.pathStat b') (G.derivationMeasure Q hQ R)) := by
        conv_lhs => rw [haa', hab', hba', hbb']
    _ = (G.covSource Q a a' (G.statMean Q hQ a) (G.statMean Q hQ a')
            - G.covSource Q a b' (G.statMean Q hQ a) (G.statMean Q hQ b')
            - G.covSource Q b a' (G.statMean Q hQ b) (G.statMean Q hQ a')
            + G.covSource Q b b' (G.statMean Q hQ b) (G.statMean Q hQ b'))
          + G.meanMatrix Q *ᵥ
            ((fun R => covariance (fun τ : G.Derivation R => τ.pathStat a)
              (fun τ : G.Derivation R => τ.pathStat a') (G.derivationMeasure Q hQ R))
            - (fun R => covariance (fun τ : G.Derivation R => τ.pathStat a)
              (fun τ : G.Derivation R => τ.pathStat b') (G.derivationMeasure Q hQ R))
            - (fun R => covariance (fun τ : G.Derivation R => τ.pathStat b)
              (fun τ : G.Derivation R => τ.pathStat a') (G.derivationMeasure Q hQ R))
            + fun R => covariance (fun τ : G.Derivation R => τ.pathStat b)
              (fun τ : G.Derivation R => τ.pathStat b') (G.derivationMeasure Q hQ R)) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sub]
        abel
    _ = _ := by rw [hsrc, key]

/-! ### The resolvent form -/

/-- **The covariance is the resolvent of the covariance source.** Here `Q` is proper and
subcritical. -/
theorem covariance_pathStat_eq_inv_one_sub_mulVec {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f f' : G.ProdFun) :
    (fun R => covariance (fun τ : G.Derivation R => τ.pathStat f)
        (fun τ : G.Derivation R => τ.pathStat f') (G.derivationMeasure Q hQ R))
      = (1 - G.meanMatrix Q)⁻¹ *ᵥ
        G.covSource Q f f' (G.statMean Q hQ f) (G.statMean Q hQ f') := by
  have hsum : ∀ i j, Summable fun k => ((G.meanMatrix Q) ^ k) i j := fun i j =>
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j
  rw [Matrix.inv_one_sub_mulVec_eq_neumannSolve hsum]
  exact G.eq_covVector hsum (covariance_pathStat_system hQ hsub f f')

/-- **The variance is the resolvent of the variance source.** Here `Q` is proper and subcritical. -/
theorem variance_pathStat_eq_inv_one_sub_mulVec {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) :
    (fun R => variance (fun τ : G.Derivation R => τ.pathStat f) (G.derivationMeasure Q hQ R))
      = (1 - G.meanMatrix Q)⁻¹ *ᵥ G.varSource Q f (G.statMean Q hQ f) := by
  rw [varSource_eq_covSource, ← covariance_pathStat_eq_inv_one_sub_mulVec hQ hsub f f]
  funext R
  exact (covariance_self Measurable.of_discrete.aemeasurable).symm

/-- **The variance from a start is the tree-law visitation paired with the variance source.** Here
`Q` is proper and subcritical. -/
theorem variance_pathStat_eq_sum_treeLawVisitation {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) (s : V) :
    variance (fun τ : G.Derivation s => τ.pathStat f) (G.derivationMeasure Q hQ s)
      = ∑ R, (G.meanMatrix Q)ᵀ.neumannSolve (Pi.single s 1) R
          * G.varSource Q f (G.statMean Q hQ f) R := by
  have hsum : ∀ i j, Summable fun k => ((G.meanMatrix Q) ^ k) i j := fun i j =>
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j
  have h := congrFun (variance_pathStat_eq_inv_one_sub_mulVec hQ hsub f) s
  rw [h, Matrix.inv_one_sub_mulVec_eq_neumannSolve hsum,
    Matrix.neumannSolve_eq_sum_visitation _ hsum s]
  exact Finset.sum_congr rfl fun R _ => by
    rw [Matrix.neumannSolve_transpose_single_apply]

/-! ### The second-order reading, in one statement -/

/-- **The moments of a statistic of a derivation, in one statement.** At a proper row assignment
with a subcritical mean matrix, for any two statistics of either sign: (a) every natural power of
the total is integrable; (b) the mean of the total is the unique solution of `φ = f̄ + M·φ`;
(c) `I − M` is invertible; (d) the variance of the total is `(I − M)⁻¹·d_V`; (e) the covariance of
the two totals is `(I − M)⁻¹·d_C`; (f) read from a start, the variance is the tree-law visitation
vector of that start paired with the variance source. -/
theorem statistic_moment_system {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f f' : G.ProdFun) :
    (∀ (R : V) (j : ℕ),
      Integrable (fun τ : G.Derivation R => τ.pathStat f ^ j) (G.derivationMeasure Q hQ R)) ∧
    (G.statMean Q hQ f
        = (fun R => G.pricedAvg Q R (f R)) + G.meanMatrix Q *ᵥ G.statMean Q hQ f ∧
      ∀ x : V → ℝ, x = (fun R => G.pricedAvg Q R (f R)) + G.meanMatrix Q *ᵥ x →
        x = G.statMean Q hQ f) ∧
    IsUnit (1 - G.meanMatrix Q) ∧
    (fun R => variance (fun τ : G.Derivation R => τ.pathStat f) (G.derivationMeasure Q hQ R))
      = (1 - G.meanMatrix Q)⁻¹ *ᵥ G.varSource Q f (G.statMean Q hQ f) ∧
    (fun R => covariance (fun τ : G.Derivation R => τ.pathStat f)
        (fun τ : G.Derivation R => τ.pathStat f') (G.derivationMeasure Q hQ R))
      = (1 - G.meanMatrix Q)⁻¹ *ᵥ
        G.covSource Q f f' (G.statMean Q hQ f) (G.statMean Q hQ f') ∧
    ∀ s : V, variance (fun τ : G.Derivation s => τ.pathStat f) (G.derivationMeasure Q hQ s)
      = ∑ R, (G.meanMatrix Q)ᵀ.neumannSolve (Pi.single s 1) R
          * G.varSource Q f (G.statMean Q hQ f) R := by
  have hsum : ∀ i j, Summable fun k => ((G.meanMatrix Q) ^ k) i j := fun i j =>
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j
  have hstat : G.statMean Q hQ f = G.meanVector Q f :=
    funext fun R => G.statMean_eq_meanVector_of_isSubcriticalLaw hQ hsub f R
  refine ⟨fun R j => G.integrable_pow_pathStat Q hQ hsub f R j, ⟨?_, ?_⟩,
    G.isUnit_one_sub_meanMatrix hsub,
    variance_pathStat_eq_inv_one_sub_mulVec hQ hsub f,
    covariance_pathStat_eq_inv_one_sub_mulVec hQ hsub f f',
    variance_pathStat_eq_sum_treeLawVisitation hQ hsub f⟩
  · rw [hstat]
    exact G.meanVector_eq hsum
  · intro x hx
    rw [hstat]
    exact G.eq_meanVector hsum hx

/-- The third absolute central moment of a statistic of a derivation is finite, at proper
subcritical rows. -/
theorem integrable_abs_sub_pathStat_pow_three {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) (s : V) (c : ℝ) :
    Integrable (fun τ : G.Derivation s => |τ.pathStat f - c| ^ 3)
      (G.derivationMeasure Q hQ s) := by
  have : IsFiniteMeasure (G.derivationMeasure Q hQ s) := by
    unfold derivationMeasure
    split_ifs <;> infer_instance
  have hp := (statistic_moment_system hQ hsub f f).1 s 3
  have hm : MemLp (fun τ : G.Derivation s => τ.pathStat f) 3 (G.derivationMeasure Q hQ s) := by
    refine (integrable_norm_rpow_iff (measurable_of_countable _).aestronglyMeasurable
      (by norm_num) (by norm_num)).1 ?_
    simpa [Real.norm_eq_abs] using hp.norm
  simpa [Real.norm_eq_abs] using (hm.sub (memLp_const c)).integrable_norm_pow (by norm_num)

/-- The variance of a statistic of a derivation is the integral of its squared deviation from
its mean, at any proper rows. -/
theorem variance_pathStat_eq_integral_sq {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (f : G.ProdFun)
    (s : V) :
    variance (fun τ : G.Derivation s => τ.pathStat f) (G.derivationMeasure Q hQ s) =
      ∫ τ, (τ.pathStat f - G.statMean Q hQ f s) ^ 2 ∂(G.derivationMeasure Q hQ s) := by
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable]
  rfl

/-! ### The rows a pricing outputs, and the rows a cut pricing draws -/

namespace PricedGrammar

/-- **The moments of a statistic at a priced grammar.** On a skeleton, at every priced grammar and
for any two statistics of either sign: every moment of the total is finite; the mean of the total is
the unique solution of `φ = f̄ + M·φ`; `I − M` is invertible; the variance and the covariance are
the resolvent images of the variance and covariance sources; and the variance from a start is the
tree-law visitation of that start paired with the variance source. -/
theorem statistic_moment_system (P : G.PricedGrammar) (f f' : G.ProdFun) :
    (∀ (R : V) (j : ℕ),
      Integrable (fun τ : G.Derivation R => τ.pathStat f ^ j) (P.derivationMeasure R)) ∧
    (P.statMean f = (fun R => G.pricedAvg P.output R (f R)) + P.meanMat *ᵥ P.statMean f ∧
      ∀ x : V → ℝ, x = (fun R => G.pricedAvg P.output R (f R)) + P.meanMat *ᵥ x →
        x = P.statMean f) ∧
    IsUnit (1 - P.meanMat) ∧
    (fun R => variance (fun τ : G.Derivation R => τ.pathStat f) (P.derivationMeasure R)) =
      (1 - P.meanMat)⁻¹ *ᵥ G.varSource P.output f (P.statMean f) ∧
    (fun R => covariance (fun τ : G.Derivation R => τ.pathStat f)
        (fun τ : G.Derivation R => τ.pathStat f') (P.derivationMeasure R)) =
      (1 - P.meanMat)⁻¹ *ᵥ G.covSource P.output f f' (P.statMean f) (P.statMean f') ∧
    ∀ s : V, variance (fun τ : G.Derivation s => τ.pathStat f) (P.derivationMeasure s) =
      ∑ R, G.meanTreeLawVisitation P.charge P.shares s R * G.varSource P.output f (P.statMean f) R
          := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    Skeleton.statistic_moment_system (Q := P.output) P.output_isProperLaw
      (P.isSubcriticalLaw_output) f f'
  refine ⟨h1, h2, h3, h4, h5, fun s => ?_⟩
  have hv : G.meanTreeLawVisitation P.charge P.shares s
      = (G.meanMatrix P.output)ᵀ.neumannSolve (Pi.single s 1) :=
    Skeleton.meanTreeLawVisitation_eq_neumannSolve G P s
  rw [hv]
  exact h6 s

end PricedGrammar

namespace CutPricing

/-- **The moments of a statistic at the rows a cut pricing draws.** On a skeleton, the same
second-order reading holds for the rows a cut pricing draws on the ambient skeleton, with the mean
matrix of those rows and every reference of the ambient skeleton. -/
theorem drawn_statistic_moment_system (cp : G.CutPricing)
    (f f' : G.ProdFun) :
    (∀ (R : V) (j : ℕ), Integrable (fun τ : G.Derivation R => τ.pathStat f ^ j)
      (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R)) ∧
    (G.statMean cp.drawnRows cp.output_isProperLaw f =
        (fun R => G.pricedAvg cp.drawnRows R (f R)) +
          cp.drawnMean *ᵥ G.statMean cp.drawnRows cp.output_isProperLaw f ∧
      ∀ x : V → ℝ, x = (fun R => G.pricedAvg cp.drawnRows R (f R)) + cp.drawnMean *ᵥ x →
        x = G.statMean cp.drawnRows cp.output_isProperLaw f) ∧
    IsUnit (1 - cp.drawnMean) ∧
    (fun R => variance (fun τ : G.Derivation R => τ.pathStat f)
        (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R)) =
      (1 - cp.drawnMean)⁻¹ *ᵥ
        G.varSource cp.drawnRows f (G.statMean cp.drawnRows cp.output_isProperLaw f) ∧
    (fun R => covariance (fun τ : G.Derivation R => τ.pathStat f)
        (fun τ : G.Derivation R => τ.pathStat f')
        (G.derivationMeasure cp.drawnRows cp.output_isProperLaw R)) =
      (1 - cp.drawnMean)⁻¹ *ᵥ G.covSource cp.drawnRows f f'
        (G.statMean cp.drawnRows cp.output_isProperLaw f)
        (G.statMean cp.drawnRows cp.output_isProperLaw f') ∧
    ∀ s : V, variance (fun τ : G.Derivation s => τ.pathStat f)
        (G.derivationMeasure cp.drawnRows cp.output_isProperLaw s) =
      ∑ R, cp.drawnMeanᵀ.neumannSolve (Pi.single s 1) R *
        G.varSource cp.drawnRows f (G.statMean cp.drawnRows cp.output_isProperLaw f) R :=
  Skeleton.statistic_moment_system (Q := cp.drawnRows) cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) f f'

end CutPricing

end Skeleton

end PricedGrammars
