/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.Variance
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
public import PricedGrammars.DerivationLaw.Moments.VarianceReal
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
import PricedGrammars.DerivationLaw.Moments.AccumulatedRewardMoments
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.ProgenyMoments
import PricedGrammars.DerivationLaw.Moments.RowVariance
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The accumulated charge of a derivation at a priced grammar

A priced grammar prices its productions, and the rows it produces make the derivations from a rule
a probability law. The statistic of a derivation carried by the charge — the charge summed over the
productions the derivation applies — is then a random variable, and this file identifies its first
two moments in pricing coordinates.

That the mean is the solved charge of the rule is read from `PricedAccumulatedCharge`.
Consequently the conditional mean of the statistic given the first production is the solved charge
through the production, and the per-rule variance and covariance sources of the moment systems
become the row covariances of the solved charge through the production against another function of
the productions — which the row identities read as a share gap. The variance itself solves the
system `σ² = d_V + M·σ²`.

## Main results

* `Skeleton.PricedGrammar.condStat_charge_eq_prodSolvedCharge` — the conditional mean
  statistic of the charge is the solved charge through the production.
* `Skeleton.PricedGrammar.varSource_charge_eq_shareMoment`,
  `Skeleton.PricedGrammar.varSource_charge_nonneg`,
  `Skeleton.PricedGrammar.varSource_charge_eq_zero_iff` — the variance source in
  solved-charge form, its sign, and its vanishing exactly at a rule whose solved charges through
  the productions agree.
* `Skeleton.PricedGrammar.covSource_charge_eq_shareGap` — the covariance source against a
  second statistic is the solved charge times the share gap of that statistic's conditional mean.
* `Skeleton.PricedGrammar.variance_pathStat_charge_system` — the variance of the accumulated
  charge solves `σ² = d_V + M·σ²`.
* `Skeleton.PricedGrammar.exists_mgf_law_ne_top` — the side condition the moment system
  carries, discharged at every priced grammar on a skeleton.

## Modeling decisions

* **The charge and the shares are arbitrary.** Nothing here reads a cost family or equal shares:
  the charge is any function positive on every production and the shares any share vector, so every
  statement is at the general charge and at every share vector.
* **Everything is in pricing coordinates.** The law over derivations is the one the pricing outputs;
  no probability row is reweighted, floored or smoothed, and the statements measure the law through
  solved charges, share averages and share gaps.
* **Two readings of the same reward.** The accumulated charge is defined twice, once
  in `ℝ≥0∞` (where sums converge unconditionally) and once as a signed real statistic of a
  derivation. That identification is imported from `PricedAccumulatedCharge`, and is what lets
  the `ℝ≥0∞` moment systems be read as statements about the real statistic.

## Scope

Productivity is not used. Only the first two moments are treated: nothing here concerns higher
cumulants, the Neumann closed form of the variance, or any law other than the one the pricing
outputs.

## Tags

priced grammar, accumulated charge, derivation law, variance source, covariance source, solved
charge
-/
@[expose] public section

open scoped BigOperators ENNReal
open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The moments of the accumulated charge -/

section Moments

/-- **A finite exponential moment of the derivation law.** On a skeleton the output
rows of a priced grammar are subcritical, so the total progeny of a derivation has a finite
exponential moment at some factor above one. -/
theorem PricedGrammar.exists_mgf_law_ne_top (P : G.PricedGrammar) :
    ∃ z : ℝ, 1 < z ∧ ∀ T : V, DerivationLaw.mgf P.law (ENNReal.ofReal z) T ≠ ⊤ := by
  classical
  obtain ⟨z, hz, hmgf⟩ := TiltSupersolution.exists_mgf_ne_top_gt_one_assign P.output
    P.output_isProperLaw.1 (fun R => P.output_isProperLaw.2 R)
    (P.isSubcriticalLaw_output)
  have hlaw : P.law = ResidualLedger.lawOf G P.output :=
    SizeMoment.rowsLaw_eq_lawOf P.output P.output_isProperLaw
  exact ⟨z, hz, fun T => by rw [hlaw]; exact hmgf T⟩

end Moments


/-! ### The variance and covariance sources at a priced grammar -/

section Sources

variable [DecidableEq V]

/-- **`y^γ = Γ̄(·)`.** The conditional mean statistic of the charge is the solved charge through
the production: the mean accumulated charge of a derivation started below a production is the
solved charge through the production. -/
theorem PricedGrammar.condStat_charge_eq_prodSolvedCharge (P : G.PricedGrammar) :
    P.condStat P.charge = P.prodSolvedCharge := by
  have h : G.statMean P.output P.output_isProperLaw P.charge = P.solvedCharge :=
    P.statMean_charge_eq_solvedCharge
  funext R p
  change G.prodCharge P.charge (G.statMean P.output P.output_isProperLaw P.charge) p
    = G.prodCharge P.charge P.solvedCharge p
  rw [h]

/-- The variance source of the accumulated charge is the row covariance of the solved charge
through the production with itself. -/
lemma PricedGrammar.varSource_charge_eq_pricedCov (P : G.PricedGrammar) (R : V) :
    G.varSource P.output P.charge (P.statMean P.charge) R
      = G.pricedCov P.output R (P.prodSolvedCharge R) (P.prodSolvedCharge R) := by
  rw [P.statMean_charge_eq_solvedCharge]
  exact G.varSource_eq_pricedCov P.output R P.charge P.solvedCharge

/-- **The variance source in solved-charge form**: `d_V(R) = Γ̄(R)·(mom^m(R) − Γ̄(R))`, the
solved charge times the gap between the share average of the solved charges through the
productions and the solved charge itself. -/
theorem PricedGrammar.varSource_charge_eq_shareMoment (P : G.PricedGrammar)
    (R : V) :
    G.varSource P.output P.charge (P.statMean P.charge) R
      = P.solvedCharge R * (G.shareMoment P.charge P.shares P.solvedCharge R 1
          - P.solvedCharge R) := by
  have hmom : G.shareMoment P.charge P.shares P.solvedCharge R 1
      = G.shareAvg P.shares R (P.prodSolvedCharge R) :=
    congrArg (G.shareAvg P.shares R) (funext fun p => Real.rpow_one _)
  have hone : G.pricedAvg P.output R (P.prodSolvedCharge R) = P.solvedCharge R :=
    P.isChargedCoherent_output.expect_prodCharge R
  rw [P.varSource_charge_eq_pricedCov R, P.pricedCov_prodSolvedCharge_eq_shareGap R,
      hmom,
    shareGap, ← P.output_eq, hone]

/-- **The variance source of the accumulated charge at a priced grammar is nonnegative.** -/
theorem PricedGrammar.varSource_charge_nonneg (P : G.PricedGrammar) (R : V) :
    0 ≤ G.varSource P.output P.charge (P.statMean P.charge) R :=
  G.varSource_nonneg (fun p => (P.output_pos R p).le)
    (P.output_isProperLaw.2 R)

/-- **The variance source of the accumulated charge at a priced grammar vanishes exactly at a rule
whose solved charges through the productions agree.** -/
theorem PricedGrammar.varSource_charge_eq_zero_iff (P : G.PricedGrammar)
    (R : V) :
    G.varSource P.output P.charge (P.statMean P.charge) R = 0
      ↔ ∀ p q : G.Production R, P.prodSolvedCharge R p = P.prodSolvedCharge R q := by
  rw [P.varSource_charge_eq_pricedCov R]
  exact G.pricedCov_self_eq_zero_iff_of_pos P.output R (P.prodSolvedCharge R)
    (fun p => P.output_pos R p) (P.output_isProperLaw.2 R)

/-- **The covariance source of the accumulated charge at a priced grammar against a second
statistic** `f'`: `d_C(R) = Γ̄(R)·Gap^m_R(y^{f'})`, with `y^{f'}` the conditional mean statistic of
`f'`. -/
theorem PricedGrammar.covSource_charge_eq_shareGap (P : G.PricedGrammar)
    (f' : G.ProdFun) (R : V) :
    G.covSource P.output P.charge f' (P.statMean P.charge) (P.statMean f') R
      = P.solvedCharge R * G.shareGap P.charge P.shares P.solvedCharge R (P.condStat f' R) := by
  have hcov : G.covSource P.output P.charge f' (P.statMean P.charge) (P.statMean f') R
      = G.pricedCov P.output R (P.prodSolvedCharge R) (P.condStat f' R) := by
    rw [P.statMean_charge_eq_solvedCharge]
    exact G.covSource_eq_pricedCov P.output R P.charge f' P.solvedCharge (P.statMean f')
  rw [hcov]
  exact P.pricedCov_prodSolvedCharge_eq_shareGap R (P.condStat f' R)

end Sources

/-! ### The variance of the accumulated charge -/

section Variance

variable [DecidableEq V]

/-- **The variance of the accumulated charge is the derivation variance of the charge reward.** -/
theorem PricedGrammar.variance_pathStat_eq_derivVar (P : G.PricedGrammar)
    (R : V) :
    ProbabilityTheory.variance (fun τ : G.Derivation R => τ.pathStat P.charge)
        (P.derivationMeasure R)
      = DerivationLaw.derivVar P.law (DerivationLaw.chargeStat P.charge) R := by
  classical
  have hsub : DerivationLaw.IsSubcritical P.law := P.isSubcritical_law
  have hmu : P.derivationMeasure R = (DerivationLaw.derivPMF P.law hsub R).toMeasure :=
    P.derivationMeasure_eq_derivPMF R
  obtain ⟨z, hz, hmgf⟩ := P.exists_mgf_law_ne_top
  set q := DerivationLaw.derivPMF P.law hsub R with hqdef
  set r := DerivationLaw.chargeStat P.charge with hrdef
  have hrtop : ∀ (T : V) (p : G.Production T), r T p ≠ ⊤ := fun _ _ => ENNReal.ofReal_ne_top
  have h1 : PMF.expect q
      (fun w => DerivationLaw.derivAccum r w) ≠ ⊤ := by
    have h := ProgenyMoments.expect_pow_derivAccum_ne_top P.law hsub hz hmgf hrtop 1 R
    simpa using h
  have h2 : PMF.expect q
      (fun w => DerivationLaw.derivAccum r w ^ 2) ≠ ⊤ :=
    ProgenyMoments.expect_pow_derivAccum_ne_top P.law hsub hz hmgf hrtop 2 R
  have hXacc : (fun τ : G.Derivation R => τ.pathStat P.charge)
      = fun τ : G.Derivation R => (DerivationLaw.derivAccum r τ).toReal :=
    funext fun τ => by
      rw [ChargeStatistic.derivAccum_chargeStat_eq (fun T qq => (P.charge_pos T qq).le) τ,
        ENNReal.toReal_ofReal (P.pathStat_charge_nonneg τ)]
  have hXsq : ((fun τ : G.Derivation R => τ.pathStat P.charge) ^ 2)
      = fun τ : G.Derivation R => (DerivationLaw.derivAccum r τ ^ 2).toReal :=
    funext fun τ => by
      rw [ENNReal.toReal_pow]
      exact congrArg (· ^ 2) (congrFun hXacc τ)
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun τ : G.Derivation R => τ.pathStat P.charge) (P.derivationMeasure R) :=
    Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
  have hint : MeasureTheory.Integrable
      (fun τ : G.Derivation R => τ.pathStat P.charge ^ 2) (P.derivationMeasure R) := by
    rw [hmu]
    exact (PMF.integrable_toReal q
      (fun w => DerivationLaw.derivAccum r w ^ 2) h2).congr
        (Filter.Eventually.of_forall fun τ => (congrFun hXsq τ).symm)
  have hmem : MeasureTheory.MemLp (fun τ : G.Derivation R => τ.pathStat P.charge) 2
      (P.derivationMeasure R) :=
    (MeasureTheory.memLp_two_iff_integrable_sq hmeas).2 hint
  have : MeasureTheory.IsProbabilityMeasure (P.derivationMeasure R) := by
    rw [hmu]; infer_instance
  have hI2 : ∫ τ, ((fun τ' : G.Derivation R => τ'.pathStat P.charge) ^ 2) τ
        ∂P.derivationMeasure R
      = (DerivationLaw.secondMoment P.law r R).toReal := by
    rw [hXsq, hmu, PMF.integral_toReal q _ h2,
      ChargeStatistic.expect_sq_derivAccum P.law hsub r R]
  have hI1 : ∫ τ, (fun τ' : G.Derivation R => τ'.pathStat P.charge) τ ∂P.derivationMeasure R
      = DerivationLaw.firstMomentReal P.law r R := by
    rw [hXacc, hmu, PMF.integral_toReal q _ h1,
      AccumulatedRewardMoments.expect_derivAccum (L := P.law) r R]
    rfl
  rw [ProbabilityTheory.variance_eq_sub hmem, DerivationLaw.derivVar, hI2, hI1]


/-- **The variance system of the accumulated charge.** The variance of the accumulated charge over
derivations solves `σ² = d_V + M·σ²`: the per-rule variance source of the output rows plus the
mean-matrix transport of the variance of the subderivations. -/
theorem PricedGrammar.variance_pathStat_charge_system (P : G.PricedGrammar) :
    (fun R => ProbabilityTheory.variance (fun τ : G.Derivation R => τ.pathStat P.charge)
        (P.derivationMeasure R))
      = G.varSource P.output P.charge (P.statMean P.charge)
        + P.meanMat *ᵥ fun R => ProbabilityTheory.variance
            (fun τ : G.Derivation R => τ.pathStat P.charge) (P.derivationMeasure R) := by
  classical
  have hsub : DerivationLaw.IsSubcritical P.law := P.isSubcritical_law
  obtain ⟨z, hz, hmgf⟩ := P.exists_mgf_law_ne_top
  set r := DerivationLaw.chargeStat P.charge with hrdef
  have hrtop : ∀ (T : V) (p : G.Production T), r T p ≠ ⊤ := fun _ _ => ENNReal.ofReal_ne_top
  have hm1 : ∀ T : V, DerivationLaw.firstMoment P.law r T ≠ ⊤ := fun T => by
    rw [P.firstMoment_chargeStat T]; exact ENNReal.ofReal_ne_top
  have hm2 : ∀ T : V, DerivationLaw.secondMoment P.law r T ≠ ⊤ := fun T => by
    rw [← ChargeStatistic.expect_sq_derivAccum P.law hsub r T]
    exact ProgenyMoments.expect_pow_derivAccum_ne_top P.law hsub hz hmgf hrtop 2 T
  have hedge : DerivationLaw.prodProb P.law = P.output :=
    funext fun T => funext fun p => P.prodProb_law T p
  funext R
  have hrec := DerivationLaw.derivVar_eq_varSource_add_sum P.law r hrtop hm1 hm2 hsub R
  rw [P.statReal_chargeStat, P.firstMomentReal_chargeStat,
    P.meanMatrix_prodProb_law, hedge] at hrec
  rw [Pi.add_apply, P.statMean_charge_eq_solvedCharge, Matrix.mulVec, dotProduct,
    P.variance_pathStat_eq_derivVar R, hrec]
  exact congrArg (G.varSource P.output P.charge P.solvedCharge R + ·)
    (Finset.sum_congr rfl fun T _ =>
      congrArg (P.meanMat R T * ·) (P.variance_pathStat_eq_derivVar T).symm)

end Variance

end Skeleton

end PricedGrammars




