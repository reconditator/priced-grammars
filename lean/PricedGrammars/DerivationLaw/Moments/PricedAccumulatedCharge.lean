/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedCoherence
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Moments.VarianceReal
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.Moments.AccumulatedRewardMoments
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Moments.ProductionVarianceBound

/-!
# The fixed point of a priced grammar is the expected charge of its derivations

A priced grammar carries a positive charge `γ`, a share vector `m` and a nonnegative fixed point
`Γ̄` of the charged operator; its output rows are `P(p|R) = m_p·Γ̄(R)/(n_R·Γ̄(p))`, with solved
charges through the productions `Γ̄(p) = γ(p) + Σ_S c_p(S)·Γ̄(S)`, mean matrix `M` and charge per
node `d`. This module proves, at every charge and every share vector on a skeleton, that the
derivation drawn from any rule under the output terminates almost surely, that the solved charge
`Γ̄(R)` is the expected charge accumulated along it, and that `Γ̄` is the unique real solution of `y
= d + M·y`.

For a general assignment `P`, `Skeleton.expectedCharge γ P` is the expected `γ`-charge of the random
derivation drawn from `P`: the Neumann solve of the mean matrix `M_P`
against the charge per node `d_γ(P)` (its algebra is in
`PricedGrammars.DerivationLaw.Moments.ChargeCensus`). Any vector charged-coherent with `P`
is that expected charge
once `ρ(M_P) < 1`.

## Main results

Charged coherence and the expected charge:
* `Skeleton.IsChargedCoherent.eq_expectedCharge` — a vector `x` that is charged-coherent
  with
  an assignment `P` is the expected charge `expectedCharge γ P`, as soon as `ρ(M_P)
  < 1`.
* `Skeleton.PricedGrammar.isChargedCoherent_output` — the output and the fixed point
  are charged-coherent (the output average of the solved charges through the productions is
  the solved charge at the rule).
* `Skeleton.PricedGrammar.solvedCharge_eq_chargePerNode_add_meanMat_mulVec` —
  `Γ̄ = d + M·Γ̄`.
* `Skeleton.PricedGrammar.isSubcriticalLaw_output` — the output rows are subcritical,
  `ρ(M) < 1`, on any skeleton.

Termination and the accumulated charge (on a skeleton):
* `Skeleton.PricedGrammar.leastCharge_le_chargePerNode` — `γ_min ≤ d(R)`.
* `Skeleton.PricedGrammar.solvedCharge_eq_expectedCharge` — `Γ̄` is the
  expected charge
  `Skeleton.expectedCharge` of the output.
* `Skeleton.PricedGrammar.isSubcritical_law`,
  `Skeleton.PricedGrammar.derivationMeasure_eq_derivPMF`,
  `Skeleton.PricedGrammar.derivationMeasure_univ` — the law of the output rows is
  subcritical, its derivation measure is the derivation law, of total mass one.
* `Skeleton.PricedGrammar.lintegral_accumulatedCharge` — the expected
  charge from `R` is `Γ̄(R)`.
* `Skeleton.PricedGrammar.affine_iff_eq_solvedCharge` — a real vector solves
  `y = d + M·y` iff it is `Γ̄`.
* `Skeleton.PricedGrammar.hasSum_pow_mulVec_chargePerNode` — the Neumann series
  `Σ_k M^k·d` converges in `V → ℝ` to `Γ̄`.
* `Skeleton.PricedGrammar.terminates_and_solvedCharge_eq_expectedAccumulatedCharge` — the
  three conclusions together.

External laws:
* `Skeleton.derivationMeasure_univ_of_isSubcriticalLaw` — at proper rows `Q` with `ρ(M_Q) < 1` the
  derivation measure from every rule has mass one.
* `Skeleton.tsum_derivationMeasure_nodeCount_eq_one` — at proper rows `P` with
  `ρ(M_P) < 1`, the masses the derivation law from `R` gives the sizes `n = 0, 1, 2, …` sum to one.
* `Skeleton.lintegral_accumulatedCharge_eq_expectedCharge` — at proper rows `Q` with `ρ(M_Q) < 1`,
  at a nonnegative function `γ` in place of the charge, the expected charge from `R` is `Γ̄^γ_Q(R)`.

The row ladder and the statistic readings:
* `Skeleton.PricedGrammar.pricedAvg_prodSolvedCharge_mul`,
  `Skeleton.PricedGrammar.pricedCov_prodSolvedCharge_eq_shareGap` — the row ladder `⟨Γ̄(·)·g⟩_R =
  Γ̄(R)·ū^m_R(g)` at a priced grammar, where the solved charges through the productions are positive
  for free, and its covariance form `Cov_R(Γ̄(·), g) = Γ̄(R)·Gap^m_R(g)` at a rule.
* `Skeleton.ChargeStatistic.derivAccum_chargeStat_eq`,
  `Skeleton.PricedGrammar.accumulatedCharge_eq`, `Skeleton.PricedGrammar.pathStat_charge_nonneg`,
  `Skeleton.PricedGrammar.statReal_chargeStat`,
  `Skeleton.PricedGrammar.derivAccum_chargeStat_eq_accumulatedCharge` — the `ℝ≥0∞` accumulated
  charge and the real total of the charge along a derivation are the same object, read through
  `ENNReal.ofReal`.
* `Skeleton.PricedGrammar.statMean_charge_eq_solvedCharge`,
  `Skeleton.PricedGrammar.firstMoment_chargeStat`,
  `Skeleton.PricedGrammar.firstMomentReal_chargeStat` — the same identity read as
  a mean of the real statistic, and as the first moment of the reward in `ℝ≥0∞` and in `ℝ`.
* `Skeleton.PricedGrammar.eq_solvedCharge_of_affine` — at a priced grammar on a
  skeleton the solved charges solve their affine system uniquely.
* `Skeleton.lintegral_accumulatedCharge_eq_expectedCharge_of_isPositiveCharge` — the
  expected charges `Γ̄^γ_Q` of a proper subcritical law at a positive charge as
  integrals of the accumulated charge of a derivation.

## Modeling decisions

* **The law is an output.** The only law of a priced grammar used is `PricedGrammar.law`, the rows
  of the pricing output at `(γ, m, Γ̄)`; no row is formed, reweighted or normalised here. The
  coherence statement reads an assignment supplied by the caller.
* **No new name for the vector.** The solution of `Γ̄ = d_γ(P) + M_P·Γ̄` already has a name,
  `expectedCharge`, defined as the Neumann solve; a second definition (for instance through
  `(I − M_P)^{-1}`) would only duplicate it.
* **The spectral gauge** is `spectralRadius ℂ ((meanMatrix P).map ofReal) < 1`.
* **Subcriticality from the affine identity.** `M·Γ̄ = Γ̄ − d < Γ̄` with `Γ̄ > 0` gives `ρ(M) < 1`
  by the one-step Collatz–Wielandt certificate
  `Matrix.spectralRadius_lt_one_of_pow_mulVec_lt`; no productivity or reachability hypothesis
  enters. On an empty rule type the spectrum of the (trivial) mean matrix is empty.
* **Expectations in `ℝ≥0∞`.** The expected charge is the lower integral of
  `accumulatedCharge` against the derivation measure, identified with `PMF.expect` of the derivation
  law.

## Scope

Coherence, `Γ̄ = d + M·Γ̄` and the subcriticality of the output
(`Skeleton.PricedGrammar.isSubcriticalLaw_output`) hold on any skeleton. Nothing here bounds
`ρ(M)` quantitatively, bounds the output from below, or measures visits, applications or
entropy of the law, beyond the fact that the masses of the sizes sum to one. The coherence
statement uses only the affine identity that coherence implies, not its probability and sign
conditions. No reading at a tilted assignment is stated: it would need the subcriticality of the
tilted mean matrix. No bridge to the step-charge instance is stated here.

## Tags

priced grammar, termination, expected charge, charged coherence,
subcritical, affine system
-/

@[expose] public section
section WalkChargeCoherence

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A charged-coherent vector is the expected charge.** Under
`ρ(M_P) < 1`, a vector `Γ` charged-coherent with `P` solves the census system
and therefore equals `expectedCharge γ P`. -/
theorem IsChargedCoherent.eq_expectedCharge {γ P : ∀ R, G.Production R → ℝ} {Γ : V → ℝ}
    (h : G.IsChargedCoherent γ P Γ)
    (hρ : spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal) < 1) :
    Γ = G.expectedCharge γ P :=
  G.eq_expectedCharge_of_affine hρ h.affine

end Skeleton

end PricedGrammars

end WalkChargeCoherence

section AccumulatedCharge

open scoped BigOperators ENNReal

open MeasureTheory Matrix

namespace PricedGrammars

namespace Skeleton

/-! ### The accumulated reward of a nonnegative statistic, read in `ℝ` -/

section Bridge

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The accumulated charge is the charge statistic.** The accumulated charge of a
derivation, which lives in `ℝ≥0∞`, is the real charge statistic of that derivation read through
`ENNReal.ofReal`, at every nonnegative function in place of the charge. -/
lemma ChargeStatistic.derivAccum_chargeStat_eq {γ : G.ProdFun}
    (hγ : ∀ (T : V) (q : G.Production T), 0 ≤ γ T q) {R : V} (τ : G.Derivation R) :
    DerivationLaw.derivAccum (DerivationLaw.chargeStat γ) τ
      = ENNReal.ofReal (τ.pathStat γ) := by
  induction τ with
  | @node R' p ch ih =>
    have hnode : DerivationLaw.derivAccum (DerivationLaw.chargeStat γ)
          (.node p ch : G.Derivation R')
        = DerivationLaw.chargeStat γ R' p
          + ∑ c : Σ U : V, Fin (G.mult R' p U),
              DerivationLaw.derivAccum (DerivationLaw.chargeStat γ) (ch c.1 c.2) := rfl
    rw [hnode, Skeleton.Derivation.pathStat_node,
      ENNReal.ofReal_add (hγ R' p)
        (Finset.sum_nonneg fun c _ => ChargeStatistic.pathStat_nonneg hγ _),
      ENNReal.ofReal_sum_of_nonneg fun c _ => ChargeStatistic.pathStat_nonneg hγ _]
    exact congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal (γ R' p) + x)
      (Finset.sum_congr rfl fun c _ => ih c.1 c.2)

end Bridge

namespace PricedGrammar

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The output of a priced grammar is charged-coherent with its fixed point.** The output rows are
a proper law, the solved charge is nonnegative, and the output average
of the solved charges through the productions at every rule is the solved
charge at the rule: `Σ_p P(p|R)·Γ̄(p) = Γ̄(R)`. -/
theorem isChargedCoherent_output (P : G.PricedGrammar) :
    G.IsChargedCoherent P.charge P.output P.solvedCharge where
  prob_nonneg := P.output_isProperLaw.1
  normalized := P.output_isProperLaw.2
  state_nonneg := P.solvedCharge_nonneg
  expect_prodCharge := fun R => by
    have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    change ∑ p : G.Production R, G.chargedPAtShares P.charge P.shares P.solvedCharge p *
      G.prodCharge P.charge P.solvedCharge p = P.solvedCharge R
    rw [sum_chargedPAtShares_mul_prodCharge fun p => (P.prodCharge_charge_solvedCharge_pos p).ne',
      P.isShareVector.2 R, div_self hn, one_mul]

/-- **The fixed point solves the affine system of its output**: `Γ̄ = d + M·Γ̄`. -/
theorem solvedCharge_eq_chargePerNode_add_meanMat_mulVec (P : G.PricedGrammar) :
    P.solvedCharge = P.chargePerNode + P.meanMat *ᵥ P.solvedCharge :=
  P.isChargedCoherent_output.affine

/-- **The charge per node is at least the least charge**: `γ_min ≤ d(R) = Σ_p P(p|R)·γ(p)` at every
rule. -/
theorem leastCharge_le_chargePerNode [Nonempty ((R : V) × G.Production R)]
    (P : G.PricedGrammar) (R : V) :
    G.leastCharge P.charge ≤ P.chargePerNode R :=
  G.le_pricedAvg P.output R (P.charge R) (P.output_isProperLaw.1 R)
    (P.output_isProperLaw.2 R) fun p => leastCharge_le P.charge R p

/-! ### The ladder and the gap at a priced grammar -/

section Ladder

variable (P : G.PricedGrammar) (R : V)

/-- **The ladder at a priced grammar**: `⟨Γ̄(·)·g⟩_R = Γ̄(R)·ū^m_R(g)`. The solved charges
through the productions of a priced grammar are positive, so no side condition survives. -/
theorem pricedAvg_prodSolvedCharge_mul (g : G.Production R → ℝ) :
    G.pricedAvg P.output R (fun p => P.prodSolvedCharge R p * g p)
      = P.solvedCharge R * G.shareAvg P.shares R g :=
  pricedAvg_pricingOutput_prodChargeFun_mul (fun p =>
      (P.prodCharge_charge_solvedCharge_pos p).ne') g

/-- **The gap identity at a priced grammar**: the covariance of the solved charge through the
production against any function of the productions is that function's share gap, scaled by the
solved charge at the rule,
`Cov_R(Γ̄(·), g) = Γ̄(R)·Gap^m_R(g)`. -/
theorem pricedCov_prodSolvedCharge_eq_shareGap (g : G.Production R → ℝ) :
    G.pricedCov P.output R (P.prodSolvedCharge R) g
      = P.solvedCharge R * G.shareGap P.charge P.shares P.solvedCharge R g := by
  have hone : G.pricedAvg P.output R (P.prodSolvedCharge R) = P.solvedCharge R :=
    P.isChargedCoherent_output.expect_prodCharge R
  rw [pricedCov, P.pricedAvg_prodSolvedCharge_mul R g, hone, shareGap, ← P.output_eq, mul_sub]

end Ladder

/-! ### The accumulated charge of a derivation, as a real statistic -/

/-- The accumulated charge of a derivation of a priced grammar, as a real statistic. -/
lemma accumulatedCharge_eq (P : G.PricedGrammar) {R : V} (τ : G.Derivation R) :
    G.accumulatedCharge P.charge R τ = ENNReal.ofReal (τ.pathStat P.charge) := by
  rw [accumulatedCharge_apply, AccumulatedRewardMoments.derivTotalStat_eq_derivAccum,
    ChargeStatistic.derivAccum_chargeStat_eq fun T q => (P.charge_pos T q).le]

/-- The charge statistic of a derivation of a priced grammar is nonnegative. -/
lemma pathStat_charge_nonneg (P : G.PricedGrammar) {R : V}
    (τ : G.Derivation R) : 0 ≤ τ.pathStat P.charge :=
  ChargeStatistic.pathStat_nonneg (fun T q => (P.charge_pos T q).le) τ

/-- The real reward of the charge is the charge: a positive charge is unchanged by the round trip
through `ℝ≥0∞`. -/
lemma statReal_chargeStat (P : G.PricedGrammar) :
    DerivationLaw.statReal (DerivationLaw.chargeStat P.charge) = P.charge := by
  funext T q
  exact ENNReal.toReal_ofReal (P.charge_pos T q).le

/-- The accumulated charge of a derivation, as a derivation reward. -/
lemma derivAccum_chargeStat_eq_accumulatedCharge (P : G.PricedGrammar) (R : V) :
    (fun τ : G.Derivation R =>
        DerivationLaw.derivAccum (DerivationLaw.chargeStat P.charge) τ)
      = G.accumulatedCharge P.charge R :=
  funext fun τ => by
    rw [ChargeStatistic.derivAccum_chargeStat_eq (fun T q => (P.charge_pos T q).le) τ,
      P.accumulatedCharge_eq τ]

/-- **The output of a priced grammar is subcritical**: the fixed-point identity
`Γ̄ = d + M·Γ̄` with `d > 0` and `Γ̄ > 0` gives a strictly subinvariant positive vector. -/
theorem isSubcriticalLaw_output [DecidableEq V] (P : G.PricedGrammar) :
    G.IsSubcriticalLaw P.output := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact G.isSubcriticalLaw_of_isEmpty _
  set M := G.meanMatrix P.output with hMdef
  have hM0 : ∀ i j, 0 ≤ M i j := G.meanMatrix_nonneg P.output_isProperLaw.1
  have hWpos : ∀ R, 0 < P.solvedCharge R := fun R => by
    rw [← P.chargedPhiAtShares_solvedCharge R]
    exact chargedPhiAtShares_pos P.isShareVector.1 fun p =>
        P.prodCharge_charge_solvedCharge_pos p
  have hdpos : ∀ R, 0 < P.chargePerNode R := fun R => by
    have hne : Nonempty (G.Production R) := Fintype.card_pos_iff.1 (G.n_pos R)
    have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
    refine Finset.sum_pos (fun p _ => mul_pos ?_ (P.charge_pos R p)) Finset.univ_nonempty
    exact div_pos (mul_pos (P.isShareVector.1 R p) (hWpos R))
      (mul_pos hn (P.prodCharge_charge_solvedCharge_pos p))
  have haff : ∀ R, P.solvedCharge R = P.chargePerNode R + M.mulVec P.solvedCharge R := fun R =>
    congrFun P.solvedCharge_eq_chargePerNode_add_meanMat_mulVec R
  refine Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (d := P.solvedCharge) (K := 1) hM0
    hWpos one_pos fun R => ?_
  rw [pow_one]
  have h1 := hdpos R
  have h2 := haff R
  linarith

variable [DecidableEq V]

/-- **The fixed point is the expected charge of the output**, as the
`expectedCharge`: `Γ̄ = Σ_k M^k·d`. -/
theorem solvedCharge_eq_expectedCharge (P : G.PricedGrammar) :
    P.solvedCharge = G.expectedCharge P.charge P.output :=
  P.isChargedCoherent_output.eq_expectedCharge (P.isSubcriticalLaw_output)

/-- The law of the output rows of a priced grammar is subcritical. -/
theorem isSubcritical_law (P : G.PricedGrammar) :
    DerivationLaw.IsSubcritical P.law :=
  DerivationLaw.isSubcritical_ofAssignment P.output_isProperLaw.1
    P.output_isProperLaw.2 (P.isSubcriticalLaw_output)

/-- The derivation measure of a priced grammar is the derivation law of its output rows. -/
theorem derivationMeasure_eq_derivPMF (P : G.PricedGrammar) (s : V) :
    P.derivationMeasure s =
      (DerivationLaw.derivPMF P.law (P.isSubcritical_law) s).toMeasure :=
  G.derivationMeasure_of_isSubcritical P.output P.output_isProperLaw s _

/-- **Termination almost surely**: the derivation measure of a priced grammar from any rule has
total mass one. -/
theorem derivationMeasure_univ (P : G.PricedGrammar) (s : V) :
    P.derivationMeasure s Set.univ = 1 := by
  rw [P.derivationMeasure_eq_derivPMF s]
  exact measure_univ

/-- **The fixed point is the expected charge**: the lower integral of the accumulated
charge against the derivation measure from `R` is `Γ̄(R)`. -/
theorem lintegral_accumulatedCharge (P : G.PricedGrammar) (R : V) :
    ∫⁻ τ, G.accumulatedCharge P.charge R τ ∂(P.derivationMeasure R) =
      ENNReal.ofReal (P.solvedCharge R) := by
  rw [P.derivationMeasure_eq_derivPMF R, PMF.lintegral_toMeasure,
    congrFun (P.solvedCharge_eq_expectedCharge) R]
  exact DerivationLaw.expect_derivTotalCharge_ofAssignment (fun S p => (P.charge_pos S p).le)
    P.output_isProperLaw.1 P.output_isProperLaw.2
    (P.isSubcriticalLaw_output) R

/-- **The mean of the accumulated charge is the fixed point.** The mean charge accumulated by a
derivation under the derivation law of a priced grammar is the solved charge at the rule. -/
theorem statMean_charge_eq_solvedCharge (P : G.PricedGrammar) :
    P.statMean P.charge = P.solvedCharge := by
  funext s
  obtain ⟨q, hq⟩ : ∃ q : PMF (G.Derivation s), P.derivationMeasure s = q.toMeasure :=
    ⟨_, P.derivationMeasure_eq_derivPMF s⟩
  have hlint : ∫⁻ τ, G.accumulatedCharge P.charge s τ ∂q.toMeasure
      = ENNReal.ofReal (P.solvedCharge s) := by
    rw [← hq]; exact P.lintegral_accumulatedCharge s
  rw [PMF.lintegral_toMeasure] at hlint
  have hpt : ∀ τ : G.Derivation s,
      τ.pathStat P.charge = (G.accumulatedCharge P.charge s τ).toReal := fun τ => by
    rw [P.accumulatedCharge_eq τ, ENNReal.toReal_ofReal (P.pathStat_charge_nonneg τ)]
  change ∫ τ, τ.pathStat P.charge ∂P.derivationMeasure s = P.solvedCharge s
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), hq,
    PMF.integral_toReal q _ (by rw [hlint]; exact ENNReal.ofReal_ne_top),
    hlint, ENNReal.toReal_ofReal (P.solvedCharge_nonneg s)]

omit [DecidableEq V] in
/-- **The first moment of the accumulated charge is the fixed point.** -/
theorem firstMoment_chargeStat (P : G.PricedGrammar) (R : V) :
    DerivationLaw.firstMoment P.law (DerivationLaw.chargeStat P.charge) R
      = ENNReal.ofReal (P.solvedCharge R) := by
  classical
  have hsub : DerivationLaw.IsSubcritical P.law := P.isSubcritical_law
  have hmu : P.derivationMeasure R = (DerivationLaw.derivPMF P.law hsub R).toMeasure :=
    P.derivationMeasure_eq_derivPMF R
  have hlint := P.lintegral_accumulatedCharge R
  rw [hmu, PMF.lintegral_toMeasure] at hlint
  rw [← AccumulatedRewardMoments.expect_derivAccum (L := P.law)
    (DerivationLaw.chargeStat P.charge) R,
    P.derivAccum_chargeStat_eq_accumulatedCharge R]
  exact hlint

omit [DecidableEq V] in
/-- The real first moment of the accumulated charge is the fixed point. -/
theorem firstMomentReal_chargeStat (P : G.PricedGrammar) :
    DerivationLaw.firstMomentReal P.law (DerivationLaw.chargeStat P.charge)
      = P.solvedCharge := by
  classical
  funext R
  rw [DerivationLaw.firstMomentReal, P.firstMoment_chargeStat R,
    ENNReal.toReal_ofReal (P.solvedCharge_nonneg R)]

omit [DecidableEq V] in
/-- **Uniqueness of the affine solution**: a real vector solves `y = d + M·y` iff it is the
fixed point. -/
theorem affine_iff_eq_solvedCharge (P : G.PricedGrammar) (y : V → ℝ) :
    (∀ R, y R = P.chargePerNode R + (P.meanMat *ᵥ y) R) ↔ y = P.solvedCharge := by
  classical
  refine ⟨fun hy => ?_, fun hy R => ?_⟩
  · exact (G.eq_expectedCharge_of_affine (γ := P.charge) (Q := P.output)
      (P.isSubcriticalLaw_output) (funext hy)).trans
      (P.solvedCharge_eq_expectedCharge).symm
  · subst hy
    exact congrFun P.solvedCharge_eq_chargePerNode_add_meanMat_mulVec R

/-- **Termination, expected charge and uniqueness, together.** On a skeleton, at every charge and
share vector: the derivation measure of a priced grammar from every rule has mass one, its expected
charge is the fixed point, and the fixed point is the unique real solution of `y = d + M·y`. -/
theorem terminates_and_solvedCharge_eq_expectedAccumulatedCharge (P : G.PricedGrammar) :
    (∀ R, (P.derivationMeasure R) Set.univ = 1) ∧
    (∀ R, ∫⁻ τ, G.accumulatedCharge P.charge R τ ∂(P.derivationMeasure R) =
      ENNReal.ofReal (P.solvedCharge R)) ∧
    (∀ y : V → ℝ, (∀ R, y R = P.chargePerNode R + (P.meanMat *ᵥ y) R) ↔ y = P.solvedCharge) :=
  ⟨P.derivationMeasure_univ, P.lintegral_accumulatedCharge,
    P.affine_iff_eq_solvedCharge⟩

end PricedGrammar

/-! ### A general external law read by the chart -/

section ExternalLaw

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **Termination almost surely.** Under `ρ(M_Q) < 1` the derivation measure of a proper law
from every rule has total mass one. -/
theorem derivationMeasure_univ_of_isSubcriticalLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (h : G.IsSubcriticalLaw Q) (R : V) : G.derivationMeasure Q hQ R Set.univ = 1 := by
  rw [G.derivationMeasure_of_isSubcritical Q hQ R
    (DerivationLaw.isSubcritical_ofAssignment hQ.1 hQ.2 h)]
  exact measure_univ

/-- **The accumulated charge of a law is its expected charge.** At proper rows `Q` with
`ρ(M_Q) < 1`, at a nonnegative function in place of the charge, the lower integral of the
accumulated charge against the derivation measure from `R` is `Γ̄^γ_Q(R)`. -/
theorem lintegral_accumulatedCharge_eq_expectedCharge {γ Q : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hQ : G.IsProperLaw Q) (h : G.IsSubcriticalLaw Q)
    (R : V) :
    ∫⁻ τ, G.accumulatedCharge γ R τ ∂(G.derivationMeasure Q hQ R) =
      ENNReal.ofReal (G.expectedCharge γ Q R) := by
  rw [G.derivationMeasure_of_isSubcritical Q hQ R
    (DerivationLaw.isSubcritical_ofAssignment hQ.1 hQ.2 h),
    PMF.lintegral_toMeasure]
  exact DerivationLaw.expect_derivTotalCharge_ofAssignment hγ hQ.1 hQ.2 h R

end ExternalLaw

end Skeleton

/-! ### The Neumann series of the charge per node -/

namespace Skeleton

namespace PricedGrammar

/-- **The fixed point is the Neumann series of the charge per node.** On a skeleton, `Σ_k M^k·d`
converges in `V → ℝ` to the fixed point. -/
theorem hasSum_pow_mulVec_chargePerNode {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} (P : G.PricedGrammar) :
    HasSum (fun k : ℕ => (P.meanMat ^ k) *ᵥ P.chargePerNode) P.solvedCharge := by
  refine Pi.hasSum.2 fun R => ?_
  rw [congrFun (P.solvedCharge_eq_expectedCharge) R]
  exact Matrix.hasSum_neumannSolve (P.isSubcriticalLaw_output)
    P.chargePerNode R

end PricedGrammar

/-- **The masses of the sizes sum to one.** At proper subcritical rows, the derivation law from
`R` gives the derivations of size `n` masses that add up, over all `n`, to one. -/
theorem tsum_derivationMeasure_nodeCount_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (R : V) : ∑' (n : ℕ), (G.derivationMeasure P hPp R : Set
    (G.Derivation R) → ENNReal) {τ | PricedGrammars.DerivationLaw.nodeCount τ = n} =
    (1 : ENNReal) := by
  rw [← G.derivationMeasure_univ_of_isSubcriticalLaw hPp hPsub R, ← measure_iUnion
    (fun i j hij => Set.disjoint_left.mpr fun τ hi hj => hij (hi.symm.trans hj))
    (fun _ => MeasurableSet.of_discrete)]
  congr 1
  ext τ
  simp

/-- **Equal solved charges through the productions leave no share gap.** At a rule
of a priced grammar whose solved charges through the productions all agree, the
share gap of every function of the productions is zero. -/
theorem PricedGrammar.shareGap_eq_zero_of_prodSolvedCharge_const {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar) (R : V)
    (hw : ∀ (p q : G.Production R),
        P.prodSolvedCharge R p = P.prodSolvedCharge R q) (g : G.Production R → ℝ) : G.shareGap
    P.charge P.shares P.solvedCharge R g = (0 : ℝ) := by
  have h := P.pricedCov_prodSolvedCharge_eq_shareGap R g
  rw [G.pricedCov_eq_zero_of_forall_eq P.output R (P.output_isProperLaw.2 R) hw] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (P.solvedCharge_pos R).ne'

/-- At a priced grammar on a skeleton, the solved charges are the only solution of
their affine system. -/
theorem PricedGrammar.eq_solvedCharge_of_affine {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (P : G.PricedGrammar)
    (x : V → ℝ) (hx : x = P.chargePerNode + P.meanMat.mulVec x) : x = P.solvedCharge :=
  (P.affine_iff_eq_solvedCharge x).1 fun R => congrFun hx R

/-- At a positive charge and proper subcritical rows, the integral of the accumulated charge of a
derivation from a rule is the law's expected charge `Γ̄^γ_Q` there. -/
theorem lintegral_accumulatedCharge_eq_expectedCharge_of_isPositiveCharge {V : Type*}
    [Fintype V] [DecidableEq V] {G : PricedGrammars.Skeleton V} {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (h : G.IsSubcriticalLaw Q) (R : V) : ∫⁻ (τ :
    G.Derivation R), G.accumulatedCharge γ R τ ∂G.derivationMeasure Q hQ R = ENNReal.ofReal
    (G.expectedCharge γ Q R) :=
  G.lintegral_accumulatedCharge_eq_expectedCharge (fun S p => (hγ S p).le) hQ h R

end Skeleton

end PricedGrammars

end AccumulatedCharge
