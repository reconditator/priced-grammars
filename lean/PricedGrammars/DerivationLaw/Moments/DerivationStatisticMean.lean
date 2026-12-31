/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.DerivationLaw.BranchingProcess.ScoreRaySubcritical
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.Moments.StatisticMeanSystem
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The mean of a signed statistic under a subcritical derivation law, and entropy, accumulated charge
  and size read as such means

A real, possibly signed, function of the productions is summed along a derivation
(`Derivation.pathStat`). At proper rows `Q` whose mean matrix `M_Q = meanMatrix Q` has
spectral radius below one, this module identifies the Bochner integral of that total against the
derivation measure — `statMean` — with the Neumann solve of `M_Q` at the per-rule average of the
statistic, and shows that the total is integrable and that the Neumann series converges to the
mean:

```text
𝔼[X^f_R] = Σ_{k ≥ 0} (M_Q^k · f̄)(R),     f̄(S) = Σ_p Q(p|S)·f(S, p).
```

The bridge to the moment layer is two identifications — the total read off the multiset of
applications of a derivation is the total read by structural recursion, and the offspring law of
the rows of a proper assignment is the law the moment layer builds from that assignment — both
read from `SizeExponentialMoment`.

Three numbers computed by one linear solve or one sum over derivations are then read as means
under the derivation law `derivationMeasure Q hQp s`, which puts mass `P(τ)` on each complete
derivation `τ` from `s`:

* **the entropy** `H(s) = Σ_τ −P(τ) ln P(τ)` (`derivationEntropy`) is the mean code length
  `E[−ln P(τ)]` (`Derivation.codeLength`), and the code length is integrable;
* **the cross expected charge** `expectedCharge f Q s` (the Neumann solve `Σ_k M_Q^k·d^f_Q`) is
  the mean accumulated charge `E[Γ_f(τ)]` (`Derivation.pathStat f`), at every signed production
  function `f`;
* **the cross expected charge at the unit charge** is the mean number of nodes `E|τ|`
  (`DerivationLaw.nodeCount`), which is integrable.

## Main results

The mean of a signed statistic (proper rows, subcritical mean matrix):

* `Skeleton.derivationMeasure_eq_toMeasure_derivPMF` — the derivation measure is the
  derivation law of the offspring law of the rows.
* `Skeleton.integrable_pathStat_of_isSubcriticalLaw` — the total of any signed statistic
  is integrable under the derivation measure.
* `Skeleton.statMean_eq_meanVector_of_isSubcriticalLaw` — the mean of a statistic is the
  mean vector of the assignment at that statistic, hence solves and is the unique solution of
  `φ = f̄ + M_Q·φ`.
* `Skeleton.statMean_eq_derivationLawStatMean` — the mean of a statistic is
  `DerivationLaw.statMean`, the difference of the expected totals of its two parts, at the law of
  the rows.
* `Skeleton.hasSum_pow_mulVec_pricedAvg_of_isSubcriticalLaw` — the Neumann series
  `Σ_k M_Q^k·f̄` converges to the mean of the statistic at every rule.
* `Skeleton.firstMomentReal_chargeStat_eq_statMean` — the same mean read on the moment
  layer: the real first moment of the reward of a nonnegative statistic is its mean vector.

Entropy, accumulated charge and size as means (same hypotheses):

* `Skeleton.expectedCharge_eq_integral_pathStat` — the cross expected charge is the mean
  accumulated charge.
* `Skeleton.codeLength_ae_eq_pathStat_codeStat` — almost surely the code length is the
  accumulated code-length statistic `−ln Q(p|R)`.
* `Skeleton.integrable_codeLength_of_isSubcriticalLaw`,
  `Skeleton.derivationEntropy_eq_integral_codeLength` — the code length is integrable and the
  entropy is the mean code length.
* `Skeleton.derivation_mean_readings` — the three readings together; its last clause is the
  expected size, read off the accumulated-charge reading at the unit charge.
* `Skeleton.CutPricing.integrable_pathStat_drawnRows`,
  `Skeleton.CutPricing.hasSum_pow_mulVec_pricedAvg_drawnRows` — under the drawn rows of a cut
  pricing every path statistic is integrable, and its mean is the Neumann series of the drawn mean
  matrix applied to the row averages.

## Modeling decisions

* **Rows, not pricings; the law is data.** Every statement is at proper rows `Q` with a subcritical
  mean matrix (`IsSubcriticalLaw`), whatever produced them: a priced grammar's output, the drawn
  rows of a cut pricing, or an external law. No row is formed, reweighted, mixed or normalised;
  every object is the derivation measure of `Q` or a pricing-coordinate object built from `Q`
  (`meanMatrix`, `statRowMean`, `meanVector`).
* **Either sign.** A statistic may take negative values; finiteness is integrability of the
  total, which the moment layer supplies from subcriticality alone.
* **The per-rule average.** `f̄(S)` is `pricedAvg Q S (f S)`, definitionally `statRowMean Q f S`;
  the two spellings are used interchangeably.
* **The bridge is imported, not restated.** The two identifications that cross from the rows to
  the moment layer are those of `SizeExponentialMoment`; they are plumbing between two readings of
  the same object, not results about a grammar, and are used as they stand.
* **Zeros allowed.** Rows may vanish on some productions. A derivation applying such a production
  has probability zero, so it carries no mass, and the code length and the accumulated code-length
  statistic (whose `ln 0 = 0` junk value differs from the code length there) agree almost surely.
* **Bochner integrals.** Means are `∫ … ∂derivationMeasure Q hQp s`; the entropy's `tsum` is the
  integral because the law lives on a countable set of derivations with point masses `P(τ)`.

## Scope

Everything here is at proper rows with `ρ(M_Q) < 1`; off subcriticality the derivation measure is
the zero measure and nothing is claimed. Only first moments are read: no variance, no higher
moment or cumulant, no visitation, no bound on any of the means, and no statement about the ratio
of two of them is proved here.

## Tags

derivation law, signed statistic, expected total, Neumann series, mean vector, subcritical,
entropy, code length, accumulated charge, expected size
-/

@[expose] public section
section SignedStatisticMean

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The derivation measure is the derivation law of the rows.** Under `ρ(M_Q) < 1` the derivation
measure of a proper assignment from `R` is the derivation law of the offspring law the moment
layer builds from `Q`. -/
theorem derivationMeasure_eq_toMeasure_derivPMF {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (R : V) :
    G.derivationMeasure Q hQ R =
      (DerivationLaw.derivPMF (ResidualLedger.lawOf G Q)
        (ScoreRay.isSubcritical_lawOf hQ.1 hQ.2 hsub) R).toMeasure := by
  rw [G.derivationMeasure_of_isSubcritical Q hQ R
    (DerivationLaw.isSubcritical_ofAssignment hQ.1 hQ.2 hsub)]
  congr 1
  exact PMF.ext fun w => by
    simp only [DerivationLaw.derivPMF_apply, SizeMoment.rowsLaw_eq_lawOf Q hQ]

/-- **The total of a signed statistic is integrable.** Under `ρ(M_Q) < 1` the total of any real
production function along a derivation has a finite expectation under the derivation measure. Here
`Q` is proper. -/
theorem integrable_pathStat_of_isSubcriticalLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) (R : V) :
    Integrable (fun τ : G.Derivation R => τ.pathStat f) (G.derivationMeasure Q hQ R) := by
  rw [derivationMeasure_eq_toMeasure_derivPMF hQ hsub R]
  have h := DerivationLaw.integrable_pow_derivStat_of_assign Q hQ.1 hQ.2 hsub
    f 1 R
  simp only [pow_one] at h
  exact h.congr (Filter.Eventually.of_forall fun τ =>
    (SizeMoment.pathStat_eq_derivStat f τ).symm)

/-- **The mean of a statistic is the mean vector of the assignment.** Under `ρ(M_Q) < 1` the
expectation of the total of a signed statistic over a random derivation is the Neumann solve of
`M_Q` at the per-rule average of the statistic. Here `Q` is proper. -/
theorem statMean_eq_meanVector_of_isSubcriticalLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) (R : V) :
    G.statMean Q hQ f R = G.meanVector Q f R := by
  rw [G.statMean_eq Q hQ f R, derivationMeasure_eq_toMeasure_derivPMF hQ hsub R,
    integral_congr_ae (Filter.Eventually.of_forall fun τ =>
      SizeMoment.pathStat_eq_derivStat f τ)]
  exact DerivationLaw.integral_derivStat_eq_meanVector_of_assign Q hQ.1 hQ.2 hsub
    f R

/-- **The two expected totals of a statistic agree at a proper subcritical law**: the integral of
the total over the derivation measure is the difference of the expected totals of the statistic's
positive and negative parts, `DerivationLaw.statMean` at the law of the rows. -/
theorem statMean_eq_derivationLawStatMean {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) :
    G.statMean Q hQ f = DerivationLaw.statMean (G.rowsLaw Q hQ) f := by
  have hsum : ∀ i j,
      Summable fun k => ((G.meanMatrix (DerivationLaw.prodProb (G.rowsLaw Q hQ))) ^ k) i j := by
    rw [meanMatrix_prodProb_rowsLaw hQ]
    exact Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub
  rw [DerivationLaw.statMean_eq_meanVector _ f (firstMoment_chargeStat_ne_top hQ hsub f)
    (firstMoment_chargeStat_ne_top hQ hsub _) (isSubcritical_rowsLaw hQ hsub) hsum,
    prodProb_rowsLaw hQ]
  exact funext (statMean_eq_meanVector_of_isSubcriticalLaw hQ hsub f)

/-- **The Neumann series of the statistic converges to its mean.** Under `ρ(M_Q) < 1` the series
`Σ_k M_Q^k·f̄` converges at every rule to the expected total of the statistic. Here `Q` is proper.
-/
theorem hasSum_pow_mulVec_pricedAvg_of_isSubcriticalLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) (R : V) :
    HasSum (fun k : ℕ => ((G.meanMatrix Q ^ k) *ᵥ fun S => G.pricedAvg Q S (f S)) R)
      (G.statMean Q hQ f R) := by
  rw [statMean_eq_meanVector_of_isSubcriticalLaw hQ hsub f R]
  exact Matrix.hasSum_neumannSolve hsub (G.statRowMean Q f) R

/-- **The mean of the total of a nonnegative statistic is its mean vector.** Here `Q` is proper and
subcritical. -/
lemma firstMomentReal_chargeStat_eq_statMean {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {g : G.ProdFun}
    (hg : ∀ (T : V) (p : G.Production T), 0 ≤ g T p) :
    DerivationLaw.firstMomentReal (G.rowsLaw Q hQ) (DerivationLaw.chargeStat g)
      = G.statMean Q hQ g := by
  have hsum : ∀ i j, Summable fun k => ((G.meanMatrix Q) ^ k) i j := fun i j =>
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j
  have hsum' : ∀ i j,
      Summable fun k => ((G.meanMatrix (DerivationLaw.prodProb (G.rowsLaw Q hQ))) ^ k) i j :=
    by rw [meanMatrix_prodProb_rowsLaw hQ]; exact hsum
  have h := DerivationLaw.firstMomentReal_eq_meanVector (G.rowsLaw Q hQ)
    (DerivationLaw.chargeStat g) (fun _ _ => ENNReal.ofReal_ne_top)
    (fun T => firstMoment_chargeStat_ne_top hQ hsub g T) (isSubcritical_rowsLaw hQ hsub) hsum'
  rw [h, prodProb_rowsLaw hQ, statReal_chargeStat hg]
  exact funext fun R => (G.statMean_eq_meanVector_of_isSubcriticalLaw hQ hsub g R).symm

end Skeleton

open Matrix PricedGrammars.Skeleton in
/-- **The mean accumulated charge under a priced output is the output's expected charge
`Γ̄^B_Q`**: on a skeleton, for every production function `B`, the mean of the
accumulated `B`-charge of a derivation drawn from the output of a priced grammar is `Γ̄^B_Q`, `Q`
the output. -/
theorem CrossAgreement.statMean_eq_expectedCharge {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar)
    (B : G.ProdFun) (R : V) : P.statMean B R = G.expectedCharge B P.output R := by
  rw [PricedGrammar.statMean_eq]
  exact statMean_eq_meanVector_of_isSubcriticalLaw _ (P.isSubcriticalLaw_output)
    B R

/-- **The cross expected charge is the mean accumulated charge**: `Γ̄^f_Q(s) = 𝔼[Γ_f(τ)]` at every
signed production function `f`, under the derivation law of subcritical rows. -/
theorem Skeleton.expectedCharge_eq_integral_pathStat {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) (s : V) :
        G.expectedCharge f Q
    s = ∫ (τ : G.Derivation s), PricedGrammars.Skeleton.Derivation.pathStat f τ
    ∂G.derivationMeasure Q hQp s :=
  (statMean_eq_meanVector_of_isSubcriticalLaw hQp hsub f s).symm.trans (G.statMean_eq Q hQp f s)

end PricedGrammars

end SignedStatisticMean

section MeanReadings

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

variable [DecidableEq V] {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)

include hsub in
/-- **Almost surely the code length is the accumulated code-length statistic** `−ln Q(p|R)`: the two
differ only on derivations of probability zero. Here `Q` is proper and subcritical. -/
theorem codeLength_ae_eq_pathStat_codeStat (s : V) :
    (fun τ : G.Derivation s => τ.codeLength Q) =ᵐ[G.derivationMeasure Q hQp s]
      fun τ => τ.pathStat (G.codeStat Q) := by
  rw [Filter.EventuallyEq, ae_iff_of_countable]
  intro τ hτ
  rw [RootConditioning.derivationMeasure_singleton G hQp hsub τ] at hτ
  have hne : τ.prob Q ≠ 0 := fun h0 => hτ (by rw [h0, ENNReal.ofReal_zero])
  exact (pathStat_codeStat Q τ (Derivation.row_ne_zero_of_prob_ne_zero hne)).symm

include hsub in
/-- **The code length is integrable** under the derivation law of proper subcritical rows. -/
theorem integrable_codeLength_of_isSubcriticalLaw (s : V) :
    Integrable (fun τ : G.Derivation s => τ.codeLength Q) (G.derivationMeasure Q hQp s) :=
  (integrable_pathStat_of_isSubcriticalLaw hQp hsub (G.codeStat Q) s).congr
    (codeLength_ae_eq_pathStat_codeStat hQp hsub s).symm

include hsub in
/-- **The entropy is the mean code length**: `H(s) = E[−ln P(τ)]` under the derivation law of
subcritical rows. -/
theorem derivationEntropy_eq_integral_codeLength (s : V) :
    G.derivationEntropy Q s = ∫ τ, τ.codeLength Q ∂G.derivationMeasure Q hQp s := by
  rw [integral_countable (integrable_codeLength_of_isSubcriticalLaw hQp hsub s),
    derivationEntropy_eq]
  refine tsum_congr fun τ => ?_
  rw [measureReal_def, RootConditioning.derivationMeasure_singleton G hQp hsub τ,
    ENNReal.toReal_ofReal (Derivation.prob_nonneg hQp.1 τ), Derivation.codeLength_eq,
    Real.negMulLog, smul_eq_mul]
  ring

include hsub in
/-- **Entropy, accumulated charge and size as means.** At proper rows with a subcritical mean
matrix, from every start: the code length is integrable and its mean is the entropy; for every
signed production function the accumulated charge is integrable and its mean is the cross expected
charge; the node count is integrable and its mean is the cross expected charge at the unit
charge. -/
theorem derivation_mean_readings (s : V) :
    (Integrable (fun τ : G.Derivation s => τ.codeLength Q) (G.derivationMeasure Q hQp s) ∧
      G.derivationEntropy Q s = ∫ τ, τ.codeLength Q ∂G.derivationMeasure Q hQp s) ∧
    (∀ f : G.ProdFun,
      Integrable (fun τ : G.Derivation s => τ.pathStat f) (G.derivationMeasure Q hQp s) ∧
      G.expectedCharge f Q s = ∫ τ, τ.pathStat f ∂G.derivationMeasure Q hQp s) ∧
    (Integrable (fun τ : G.Derivation s => (DerivationLaw.nodeCount τ : ℝ))
        (G.derivationMeasure Q hQp s) ∧
      G.expectedCharge G.unitCharge Q s =
        ∫ τ, (DerivationLaw.nodeCount τ : ℝ) ∂G.derivationMeasure Q hQp s) :=
  ⟨⟨integrable_codeLength_of_isSubcriticalLaw hQp hsub s,
      derivationEntropy_eq_integral_codeLength hQp hsub s⟩,
    fun f => ⟨integrable_pathStat_of_isSubcriticalLaw hQp hsub f s,
      expectedCharge_eq_integral_pathStat hQp hsub f s⟩,
    ⟨(integrable_pathStat_of_isSubcriticalLaw hQp hsub G.unitCharge s).congr
        (Filter.Eventually.of_forall fun τ => Derivation.pathStat_unitCharge τ),
      (expectedCharge_eq_integral_pathStat hQp hsub G.unitCharge s).trans
        (integral_congr_ae
          (Filter.Eventually.of_forall fun τ => Derivation.pathStat_unitCharge τ))⟩⟩

open Matrix PricedGrammars.BatchCollision in
/-- Every path statistic is integrable under the drawn rows of a cut pricing on a skeleton. -/
theorem CutPricing.integrable_pathStat_drawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (cp : G.CutPricing)
    (f : G.ProdFun) (R : V) : MeasureTheory.Integrable (fun τ
        ↦ PricedGrammars.Skeleton.Derivation.pathStat
    f τ) (G.derivationMeasure cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) R) :=
  G.integrable_pathStat_of_isSubcriticalLaw cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) f R

open Matrix PricedGrammars.BatchCollision in
/-- On a skeleton the mean of a path statistic under the drawn rows of a cut pricing
is the Neumann series of the drawn mean matrix applied to the row averages. -/
theorem CutPricing.hasSum_pow_mulVec_pricedAvg_drawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (cp : G.CutPricing)
    (f : G.ProdFun) (R : V) : HasSum (fun k ↦ (cp.drawnMean ^ k).mulVec (fun S ↦ G.pricedAvg
    cp.drawnRows S (f S)) R) (G.statMean cp.drawnRows
    (PricedGrammars.Skeleton.PricedGrammar.output_isProperLaw cp) f R) :=
  G.hasSum_pow_mulVec_pricedAvg_of_isSubcriticalLaw cp.output_isProperLaw
    (CutPricing.isSubcriticalLaw_drawnRows cp) f R

end Skeleton

end PricedGrammars

end MeanReadings
