/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.GatedShare
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.ShareEstimatorNormality
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.MaskGatePricing

/-!
# Rounds of expectation-maximisation in shares

At an admissible grammar `G` with start `s` and charge `γ` (`IsAdmissibleGrammar s γ`), on either
arm (the full skeleton or the cut skeleton, `G.cutIf cut`), with base shares `m⁰` a share
vector, this file proves what one round of expectation-maximisation in shares does: the maximisation
step of a law with finite mean size, the fed set and its invariance, the fixed points, singleton
data, the local variant, share mixtures of a round, and the round when every observation is the set
of all derivations.

## Main results

* `Skeleton.hasFiniteMeanSize_derivationMeasure` — the law of proper subcritical rows has finite
  mean size.
* `Skeleton.integrable_useCount_of_hasFiniteMeanSize`,
  `Skeleton.integral_useCount_eq_expectedCountsUnder` — the use count of a production is
  integrable under a law of finite mean size, and its integral under any measure on derivations is
  its expected count.
* `Skeleton.eq_countSystemShares_of_proportional` — on a skeleton at a positive charge, for counts
  `N ≥ 0` closed under reference whose count matrix has summable powers: a gated closed share vector
  proportional, within every counted rule, to the counts times its own production charges, and equal
  to the base shares elsewhere, is the count-system shares of `N`.
* `Skeleton.isGatedClosedShare_countSystemShares_expectedCountsUnder`,
  `Skeleton.repricedChargedLfp_countSystemShares_expectedCountsUnder`,
  `Skeleton.repricedOutput_countSystemShares_expectedCountsUnder`,
  `Skeleton.eq_countSystemShares_expectedCountsUnder_of_proportional`, and the same read
  through the maximisation step on either arm (`Skeleton.isGatedClosedShare_mStep`,
  `Skeleton.repricedChargedLfp_mStep`, `Skeleton.repricedOutput_mStep`,
  `Skeleton.eq_mStep_of_proportional`) — for a probability law `q` on derivations from `s`
  with finite mean size: the maximisation step is a gated closed share vector whose solved
  charges on the counted rules are the count-system solution and whose re-priced output
  there is the count ratio; and it is the only such proportional share vector. (Its expected
  counts conserve flow and are anchored on the priced skeleton:
  `Skeleton.anchoredFlow_instances`.)
* `Skeleton.countSystemShares_expectedCountsUnder_eq_iff` — the maximisation step of `q`
  returns a gated closed `m` exactly when the counts times the production charges at the
  solved charges of `m` are proportional to `m` within every counted rule and `m` is the
  base shares elsewhere.
* `Skeleton.posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed`,
  `Skeleton.isFed_arm_emStep`, `Skeleton.isFed_arm_of_isShareVector`,
  `Skeleton.isGatedClosedShare_arm_emIterate` — rounds stay in the fed set: at a fed share vector
  the posterior mixture is a probability law with finite mean size, the EM step maps the fed set
  into itself, every share vector is fed, and every iterate from a fed start is a gated closed
  share vector (priced by its support mask, `Skeleton.cutIf_repricedOutput_pricing`); on the
  priced skeleton, `Skeleton.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize`,
  `Skeleton.exists_mem_countSystemShares_posteriorMix_pos` and
  `Skeleton.rowsMeasure_repricedOutput_pos_of_isShareVector`.
* `Skeleton.arm_emStep_eq_self_iff`, `Skeleton.arm_emStep_equalShares_eq_iff` — the
  fixed points of the EM step, and the equal-shares case.
* `Skeleton.arm_emStep_ofCorpus_eq_plugInEstimate`,
  `Skeleton.isGatedClosedShare_arm_localMStep` — on the data of a nonempty corpus one step
  from a fed share vector is the plug-in estimate; the local maximisation step of a probability
  law with finite mean size is gated (and priced by its mask).
* `Skeleton.isGatedClosedShare_mix_arm_emStep`, `Skeleton.isFed_mix_arm_emStep`,
  `Skeleton.mix_arm_emStep_pos` — share mixtures `(1 − ϑ)m⁺ + ϑm'` of a round.
* `Skeleton.posteriorMix_arm_repricedMeasure_eq_of_univ`,
  `Skeleton.arm_emStep_eq_self_of_univ` — when every observation is the set of all
  derivations, the posterior mixture of the law at a share vector is that law and the step fixes
  the share vector.
* `Skeleton.isGatedClosedShare_and_pricing_arm_emIterate` — with base shares a share vector,
  every EM iterate from a fed start is a gated closed share vector priced by its support mask.
* `Skeleton.isGatedClosedShare_and_pricing_arm_localMStep` — with base shares a share vector,
  the local maximisation step of a probability law with finite mean size is a gated closed share
  vector priced by its support mask.
* `Skeleton.isGatedClosedShare_and_pricing_mix_arm_emStep` — with base shares a share vector,
  for a fed `m`, `ϑ ∈ [0, 1]` and a closed share vector `m'` with `ϑ < 1` or `m'` gated, the mixture
  `(1 − ϑ)m⁺ + ϑm'` of the EM step `m⁺` with `m'` is a gated closed share vector priced by its
  support mask.

## Modeling decisions

* **Arms.** The objects of `ShareEM` come in a full and a cut version; the statements read them
  through `cond cut` (and the fed set through `if cut`), exactly as the two versions are paired,
  and the proofs pass to the priced skeleton `G.cutIf cut`. `isFed_arm_iff` reads the fed
  set on either arm as a gated closed share vector of the priced skeleton under whose law every
  observation has positive mass.
* **The law at a share vector** is `rowsMeasure` of the re-priced output of the priced skeleton;
  at a gated closed share vector that output is proper, positive on the support and subcritical
  (`Skeleton.cutIf_repricedOutput_pricing`), so the law is the derivation measure of those
  rows.
* **Counts, not rows.** Every step installs shares: the expected counts are read into shares by
  the count-system shares (`countSystemShares`) or the share map at counts, and the pricing output
  is whatever the from-zero solve at those shares gives. Nothing here forms a probability row from
  counts.
* **Proportionality within a rule** is "there is a factor `k` at that rule".

## Scope

* The fit (the observed likelihood) is not treated here; that it never falls across a plain round
  is `ShareEMFit`. No statement here says that the iterates converge, or that a fixed point is a
  stationary point of the fit.
* The uniqueness and fixed-point statements concern gated closed share vectors of the priced
  skeleton; the uniqueness statements, `Skeleton.arm_emStep_ofCorpus_eq_plugInEstimate` and
  `Skeleton.arm_emStep_eq_self_of_univ` hold for any base shares, and the other statements about a
  maximisation step or a round ask the base shares to be a share vector.
* For the local variant gating and pricing by the mask are proved. This step can lower the fit:
  `LocalRoundWitness.localMStep_lowers_fit`, in `ShareEMWitnesses`.
* The statements about a maximisation step or a round hold at every admissible grammar, on both
  arms.
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

section Uniqueness

variable (H : Skeleton V)

/-- **Shares proportional to counts times production charges are the count-system shares.** Here `γ`
is a positive charge, `m` is a closed share vector with productive support, the counts `N` are
nonnegative, every rule referenced by a counted production has positive count and the powers of the
count matrix are summable. At rules without counts `m` agrees with the base shares `m0`. -/
theorem eq_countSystemShares_of_proportional {γ m0 N : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (hN : ∀ R (p : H.Production R), 0 ≤ N R p)
    (hclosed : ∀ R (p : H.Production R) S, 0 < N R p → H.mult R p S ≠ 0 → 0 < H.ruleMass N S)
    (hsum : ∀ i j, Summable fun k => (H.countMatrix N ^ k) i j)
    {m : H.ProdFun} (hm : H.IsGatedClosedShare m)
    (hprop : ∀ R, 0 < H.ruleMass N R → ∃ k : ℝ, ∀ p : H.Production R,
      m R p = k * (N R p * H.prodChargeFun γ (H.repricedChargedLfp γ m) R p))
    (hzero : ∀ R, ¬ 0 < H.ruleMass N R → ∀ p : H.Production R, m R p = m0 R p) :
    m = H.countSystemShares γ m0 N := by
  classical
  set Γ := H.repricedChargedLfp γ m with hΓdef
  have hΓs : Γ = H.chargedLfp γ m := by
    rw [hΓdef, repricedChargedLfp_eq]
  have hfix :=
      H.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ m ⟨hm.nonneg, hm.share⟩
    hm.productive
  rw [← hΓs] at hfix
  have hw : ∀ R (p : H.Production R), 0 < H.prodChargeFun γ Γ R p := fun R p =>
    ChargedSolveDynamics.prodCharge_pos hγ hfix.1 p
  -- the factor at a counted rule
  have hk : ∀ R, 0 < H.ruleMass N R → ∀ k : ℝ, (∀ p : H.Production R,
      m R p = k * (N R p * H.prodChargeFun γ Γ R p)) →
      0 < k ∧ (H.n R : ℝ) = k * ∑ p, N R p * H.prodChargeFun γ Γ R p ∧
        H.ruleMass N R * Γ R = ∑ p, N R p * H.prodChargeFun γ Γ R p := by
    intro R hR k hkR
    have hn : (H.n R : ℝ) = ∑ p, m R p := (hm.share R).symm
    have hnk : (H.n R : ℝ) = k * ∑ p, N R p * H.prodChargeFun γ Γ R p := by
      rw [hn, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => hkR p
    have hnpos : (0 : ℝ) < H.n R := Nat.cast_pos.mpr (H.n_pos R)
    have hSpos : 0 < ∑ p, N R p * H.prodChargeFun γ Γ R p := by
      obtain ⟨q, hq⟩ : ∃ q, 0 < N R q := by
        by_contra h
        push Not at h
        exact (not_lt.mpr (Finset.sum_nonpos fun q _ => h q)) hR
      exact Finset.sum_pos' (fun p _ => mul_nonneg (hN R p) (hw R p).le)
        ⟨q, Finset.mem_univ _, mul_pos hq (hw R q)⟩
    have hkpos : 0 < k := by
      rw [hnk] at hnpos; exact pos_of_mul_pos_left hnpos hSpos.le
    refine ⟨hkpos, hnk, ?_⟩
    have hphi := hfix.2 R
    rw [chargedPhiAtShares_apply] at hphi
    have hden : ∑ p, m R p * (H.prodCharge γ Γ p)⁻¹ = k * H.ruleMass N R := by
      rw [ruleMass_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hkR p]
      have := (ChargedSolveDynamics.prodCharge_pos hγ hfix.1 (R := R) p).ne'
      change k * (N R p * H.prodCharge γ Γ p) * (H.prodCharge γ Γ p)⁻¹ = _
      field_simp
    rw [hden] at hphi
    rw [← hphi, hnk]
    field_simp
  have hsol : H.IsCountSystemSolution γ N Γ := by
    intro R hR
    obtain ⟨k, hkR⟩ := hprop R hR
    exact (hk R hR k hkR).2.2
  have hΓE : ∀ R, 0 < H.ruleMass N R → Γ R = H.countSystemSolution γ N R :=
    H.eq_countSystemSolution_of_isCountSystemSolution hsum hclosed hN hsol
  have hwE : ∀ R (p : H.Production R), N R p * H.prodChargeFun γ Γ R p =
      N R p * H.prodChargeFun γ (H.countSystemSolution γ N) R p := by
    intro R p
    rcases (hN R p).lt_or_eq with hp | hp
    · congr 1
      simp only [prodChargeFun_apply]
      refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
      by_cases hmS : H.mult R p S = 0
      · simp [hmS]
      · rw [hΓE S (hclosed R p S hp hmS)]
    · rw [← hp, zero_mul, zero_mul]
  funext R p
  rw [countSystemShares_eq]
  by_cases hR : 0 < H.ruleMass N R
  · obtain ⟨k, hkR⟩ := hprop R hR
    obtain ⟨hkpos, hnk, -⟩ := hk R hR k hkR
    have e1 : ∀ q, N R q * H.prodChargeFun γ (H.countSystemSolution γ N) R q =
        N R q * H.prodChargeFun γ Γ R q := fun q => (hwE R q).symm
    rw [H.shareAtCounts_of_pos γ m0 _ N hR, rowShareAt_apply, mul_assoc, e1,
      Finset.sum_congr rfl (fun q _ => e1 q), hkR p, hnk]
    have hS : ∑ p, N R p * H.prodChargeFun γ Γ R p ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hnk
      exact (Nat.cast_ne_zero.mpr (H.n_ne_zero R)) hnk
    field_simp
  · rw [H.shareAtCounts_of_not_pos γ m0 _ N hR, hzero R hR p]

/-- At a counted rule, the counts times the production charges at any state agreeing with the
count-system solution on the counted rules are proportional to the count-system shares. Here the
charge is positive, the counts are nonnegative and every rule referenced by a counted production has
positive count. -/
theorem exists_mul_prodChargeFun_eq_countSystemShares {γ m0 N : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (hN : ∀ R (p : H.Production R), 0 ≤ N R p)
    (hclosed : ∀ R (p : H.Production R) S, 0 < N R p → H.mult R p S ≠ 0 → 0 < H.ruleMass N S)
    {Γ : V → ℝ} (hΓE : ∀ S, 0 < H.ruleMass N S → Γ S = H.countSystemSolution γ N S) {R : V}
    (hR : 0 < H.ruleMass N R) :
    ∃ k : ℝ, ∀ p : H.Production R,
      N R p * H.prodChargeFun γ Γ R p = k * H.countSystemShares γ m0 N R p := by
  set E := H.countSystemSolution γ N with hEdef
  have hE0 : 0 ≤ E := H.countSystemSolution_nonneg hN (γ := γ) fun R p => (hγ R p).le
  have hS : 0 < ∑ p, N R p * H.prodChargeFun γ E R p :=
      H.sum_mul_prodChargeFun_pos hγ hE0 hN hR
  have hn : (H.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (H.n_ne_zero R)
  refine ⟨(∑ p, N R p * H.prodChargeFun γ E R p) / H.n R, fun p => ?_⟩
  have hwp : N R p * H.prodChargeFun γ Γ R p = N R p * H.prodChargeFun γ E R p := by
    rcases (hN R p).lt_or_eq with hp | hp
    · congr 1
      simp only [prodChargeFun_apply]
      refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
      by_cases hmS : H.mult R p S = 0
      · simp [hmS]
      · rw [hΓE S (hclosed R p S hp hmS)]
    · rw [← hp, zero_mul, zero_mul]
  rw [hwp, countSystemShares_eq, H.shareAtCounts_of_pos γ m0 E N hR, rowShareAt_apply]
  field_simp

omit [DecidableEq V] in
/-- At a counted rule, a share row to which the counts times positive production charges are
proportional is itself proportional to them. Here the charge is positive, and the counts and the
state at which the production charges are read are nonnegative. -/
theorem exists_eq_mul_of_mul_prodChargeFun_eq {γ N m : H.ProdFun} (hγ : H.IsPositiveCharge γ)
    (hN : ∀ R (p : H.Production R), 0 ≤ N R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {R : V}
    (hR : 0 < H.ruleMass N R) {k : ℝ}
    (hk : ∀ p : H.Production R, N R p * H.prodChargeFun γ x R p = k * m R p) :
    ∃ k' : ℝ, ∀ p : H.Production R, m R p = k' * (N R p * H.prodChargeFun γ x R p) := by
  have hS : 0 < ∑ p, N R p * H.prodChargeFun γ x R p :=
    H.sum_mul_prodChargeFun_pos hγ (fun S => hx S) hN hR
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [hk, zero_mul, Finset.sum_const_zero] at hS
    exact lt_irrefl _ hS
  exact ⟨k⁻¹, fun p => by rw [hk p]; field_simp⟩

end Uniqueness

section MStep

variable (G : Skeleton V)

/-- **The count-system shares of the expected counts of a probability law with finite mean size are
a gated closed share vector** of the priced skeleton of either arm, at an admissible grammar with
base shares a share vector. -/
theorem isGatedClosedShare_countSystemShares_expectedCountsUnder (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (q : Measure (G.Derivation s)) [IsProbabilityMeasure q] (hq : G.HasFiniteMeanSize q) :
    (G.cutIf cut).IsGatedClosedShare
      ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder q)) :=
  (countSystemShares_of_anchored hadm cut hm0 (conservesFlow_expectedCountsUnder q hq)
    (isAnchored_expectedCountsUnder q hq)).2.1

/-- **The solved charges of the count-system shares of a law's expected counts are the count-system
solution** on the counted rules (priced skeleton of either arm, admissible grammar, base shares a
share vector, probability law with finite mean size). -/
theorem repricedChargedLfp_countSystemShares_expectedCountsUnder (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (q : Measure (G.Derivation s)) [IsProbabilityMeasure q] (hq : G.HasFiniteMeanSize q) (R : V)
    (hR : 0 < G.ruleMass (G.expectedCountsUnder q) R) :
    (G.cutIf cut).repricedChargedLfp γ
        ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder q)) R =
      (G.cutIf cut).countSystemSolution γ (G.expectedCountsUnder q) R := by
  obtain ⟨-, -, -, hsolve⟩ := countSystemShares_of_anchored hadm cut hm0
    (conservesFlow_expectedCountsUnder q hq)
    (isAnchored_expectedCountsUnder q hq)
  exact hsolve R hR

/-- **The re-priced output of the count-system shares of a law's expected counts is the count
ratio** on the counted rules (priced skeleton of either arm, admissible grammar, base shares a share
vector, probability law with finite mean size). -/
theorem repricedOutput_countSystemShares_expectedCountsUnder (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (q : Measure (G.Derivation s)) [IsProbabilityMeasure q] (hq : G.HasFiniteMeanSize q) (R : V)
    (hR : 0 < G.ruleMass (G.expectedCountsUnder q) R) (p : G.Production R) :
    (G.cutIf cut).repricedOutput γ
        ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder q)) R p =
      G.expectedCountsUnder q R p / G.ruleMass (G.expectedCountsUnder q) R := by
  obtain ⟨-, hgated, hchart, -⟩ := countSystemShares_of_anchored hadm cut hm0
    (conservesFlow_expectedCountsUnder q hq)
    (isAnchored_expectedCountsUnder q hq)
  rw [← (Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hgated).1]
  exact hchart R hR p

/-- **The count-system shares of a law's expected counts are the only proportional gated closed
share vector**: on the priced skeleton of either arm, at an admissible grammar, for a probability
law with finite mean size, a gated closed share vector proportional, within every counted rule, to
the counts times its own production charges, and equal to the base shares elsewhere, is the
count-system shares. -/
theorem eq_countSystemShares_expectedCountsUnder_of_proportional (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun)
    (q : Measure (G.Derivation s)) [IsProbabilityMeasure q] (hq : G.HasFiniteMeanSize q)
    {m : G.ProdFun} (hm : (G.cutIf cut).IsGatedClosedShare m)
    (hprop : ∀ R, 0 < G.ruleMass (G.expectedCountsUnder q) R → ∃ k : ℝ, ∀ p : G.Production R,
      m R p = k * (G.expectedCountsUnder q R p *
        (G.cutIf cut).prodChargeFun γ
          ((G.cutIf cut).repricedChargedLfp γ m) R p))
    (hzero : ∀ R, ¬ 0 < G.ruleMass (G.expectedCountsUnder q) R → ∀ p : G.Production R,
      m R p = m0 R p) :
    m = (G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder q) := by
  set N := G.expectedCountsUnder q with hNdef
  set H := G.cutIf cut with hHdef
  have hflow : G.ConservesFlow N (Pi.single s 1) :=
    conservesFlow_expectedCountsUnder q hq
  have hanc : G.IsAnchored N (Pi.single s 1) := isAnchored_expectedCountsUnder q hq
  have hN0 : ∀ R (p : H.Production R), 0 ≤ N R p := hflow.count_nonneg
  have hclosed : ∀ R (p : H.Production R) S, 0 < N R p → H.mult R p S ≠ 0 → 0 < H.ruleMass N S :=
    fun R p S hp hm => ruleMass_pos_of_conservesFlow hflow hp fun h0 =>
      hm (Nat.le_zero.mp (h0 ▸ G.cutIf_mult_le cut p S))
  exact H.eq_countSystemShares_of_proportional
    hadm.charge_pos hN0 hclosed (summable_countMatrix_pow_of_anchored hflow hanc cut) hm hprop
    hzero

/-- **The maximisation step of a probability law with finite mean size is a gated closed share
vector** of the priced skeleton of either arm, at an admissible grammar with base shares a share
vector. -/
theorem isGatedClosedShare_mStep (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (q : Measure (G.Derivation s))
    [IsProbabilityMeasure q] (hq : G.HasFiniteMeanSize q) :
    (G.cutIf cut).IsGatedClosedShare (cond cut (G.cutMStep γ m0 q) (G.mStep γ m0 q)) := by
  cases cut <;> exact G.isGatedClosedShare_countSystemShares_expectedCountsUnder s γ hadm _ hm0 q hq

/-- **The solved charges of the maximisation step are the count-system solution** on the counted
rules (either arm, admissible grammar, probability law with finite mean size). Here `m0` is a share
vector. -/
theorem repricedChargedLfp_mStep (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (q : Measure (G.Derivation s))
    [IsProbabilityMeasure q] (hq : G.HasFiniteMeanSize q) (R : V)
    (hR : 0 < G.ruleMass (G.expectedCountsUnder q) R) :
    (G.cutIf cut).repricedChargedLfp γ (cond cut (G.cutMStep γ m0 q) (G.mStep
        γ m0 q)) R =
      (G.cutIf cut).countSystemSolution γ (G.expectedCountsUnder q) R := by
  cases cut <;>
    exact G.repricedChargedLfp_countSystemShares_expectedCountsUnder s γ hadm _ hm0 q hq R hR

/-- **The re-priced output of the maximisation step is the count ratio** on the counted rules
(either arm, admissible grammar, base shares a share vector, probability law with finite mean size).
-/
theorem repricedOutput_mStep (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (q : Measure (G.Derivation s))
    [IsProbabilityMeasure q] (hq : G.HasFiniteMeanSize q) (R : V)
    (hR : 0 < G.ruleMass (G.expectedCountsUnder q) R) (p : G.Production R) :
    (G.cutIf cut).repricedOutput γ (cond cut (G.cutMStep γ m0 q) (G.mStep γ m0 q))
        R p =
      G.expectedCountsUnder q R p / G.ruleMass (G.expectedCountsUnder q) R := by
  cases cut <;>
    exact G.repricedOutput_countSystemShares_expectedCountsUnder s γ hadm _ hm0 q hq R hR p

/-- **The maximisation step is the only proportional gated closed share vector**: on either arm, at
an admissible grammar, for a probability law with finite mean size, a gated closed share vector
proportional, within every counted rule, to the counts times its own production charges, and equal
to the base shares elsewhere, is the maximisation step. -/
theorem eq_mStep_of_proportional (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) (q : Measure (G.Derivation s)) [IsProbabilityMeasure q]
    (hq : G.HasFiniteMeanSize q) {m : G.ProdFun} (hm : (G.cutIf cut).IsGatedClosedShare m)
    (hprop : ∀ R, 0 < G.ruleMass (G.expectedCountsUnder q) R → ∃ k : ℝ, ∀ p : G.Production R,
      m R p = k * (G.expectedCountsUnder q R p *
        (G.cutIf cut).prodChargeFun γ
          ((G.cutIf cut).repricedChargedLfp γ m) R p))
    (hzero : ∀ R, ¬ 0 < G.ruleMass (G.expectedCountsUnder q) R → ∀ p : G.Production R,
      m R p = m0 R p) :
    m = cond cut (G.cutMStep γ m0 q) (G.mStep γ m0 q) := by
  have h := G.eq_countSystemShares_expectedCountsUnder_of_proportional s γ hadm cut m0 q hq hm hprop
    hzero
  cases cut <;> exact h

/-- **Fixed points of the maximisation step.** On either arm, at an admissible grammar with base
shares a share vector, for a probability law `q` with finite mean size and a gated closed share
vector `m` of the priced skeleton: the count-system shares of the expected counts of `q` are `m`
exactly when, within every counted rule, the counts times the production charges at the solved
charges of `m` are proportional to `m`, and `m` is the base shares on the other rules. -/
theorem countSystemShares_expectedCountsUnder_eq_iff (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0)
    (q : Measure (G.Derivation s)) [IsProbabilityMeasure q] (hq : G.HasFiniteMeanSize q)
    {m : G.ProdFun} (hm : (G.cutIf cut).IsGatedClosedShare m) :
    (G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder q) = m ↔
      ((∀ R, 0 < G.ruleMass (G.expectedCountsUnder q) R → ∃ k : ℝ, ∀ p : G.Production R,
          G.expectedCountsUnder q R p * (G.cutIf cut).prodChargeFun γ
            ((G.cutIf cut).repricedChargedLfp γ m) R p = k * m R p) ∧
        ∀ R, ¬ 0 < G.ruleMass (G.expectedCountsUnder q) R → ∀ p : G.Production R, m R p = m0 R p)
            := by
  set N := G.expectedCountsUnder q with hNdef
  set H := G.cutIf cut with hHdef
  have hW := G.repricedChargedLfp_countSystemShares_expectedCountsUnder s γ hadm cut hm0 q hq
  have hγ : H.IsPositiveCharge γ := hadm.charge_pos
  have hflow : G.ConservesFlow N (Pi.single s 1) :=
    conservesFlow_expectedCountsUnder q hq
  have hN0 : ∀ R (p : H.Production R), 0 ≤ N R p := hflow.count_nonneg
  have hclosed : ∀ R (p : H.Production R) S, 0 < N R p → H.mult R p S ≠ 0 → 0 < H.ruleMass N S :=
    fun R p S hp hm => ruleMass_pos_of_conservesFlow hflow hp fun h0 =>
      hm (Nat.le_zero.mp (h0 ▸ G.cutIf_mult_le cut p S))
  have hWnn : ∀ m' : G.ProdFun, H.IsGatedClosedShare m' → ∀ S,
      0 ≤ H.repricedChargedLfp γ m' S := by
    intro m' hm' S
    exact (H.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ m'
      ⟨hm'.nonneg, hm'.share⟩ hm'.productive).1 S
  constructor
  · intro hM
    subst hM
    refine ⟨fun R hR => H.exists_mul_prodChargeFun_eq_countSystemShares hγ hN0 hclosed
      (fun S hS => hW S hS) hR, fun R hR p => H.shareAtCounts_of_not_pos γ m0 _ N hR p⟩
  · rintro ⟨hprop, hzero⟩
    refine (G.eq_countSystemShares_expectedCountsUnder_of_proportional s γ hadm cut m0 q hq hm
      (fun R hR => ?_) hzero).symm
    obtain ⟨k, hk⟩ := hprop R hR
    exact H.exists_eq_mul_of_mul_prodChargeFun_eq hγ hN0 (hWnn m hm) hR hk

end MStep

section UseCounts

variable {G : Skeleton V} {s : V}

/-- The law of proper subcritical rows has finite mean size. -/
theorem hasFiniteMeanSize_derivationMeasure {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) : G.HasFiniteMeanSize (G.derivationMeasure P hP s) := by
  unfold HasFiniteMeanSize
  rw [lintegral_nodeCount_eq_expectedCharge_unitCharge G hP hsub]
  exact ENNReal.ofReal_ne_top

omit [DecidableEq V] in
/-- **The use count of a production is integrable under a law of finite mean size.** -/
theorem integrable_useCount_of_hasFiniteMeanSize {ν : Measure (G.Derivation s)}
    (hν : G.HasFiniteMeanSize ν) (T : V) (p : G.Production T) :
    Integrable (fun τ => (τ.useCount ⟨T, p⟩ : ℝ)) ν := by
  classical
  exact (integrable_toReal_of_lintegral_ne_top Measurable.of_discrete.aemeasurable
    (lintegral_derivProductionCount_ne_top ν hν p)).congr
      (ae_of_all _ fun τ => by
        simp only [← VisitationNeumann.useCount_cast, ENNReal.toReal_natCast])

/-- **The integral of the use count of a production is its expected count**, under every measure on
derivations. -/
theorem integral_useCount_eq_expectedCountsUnder (ν : Measure (G.Derivation s)) (T : V)
    (p : G.Production T) :
    ∫ τ, (τ.useCount ⟨T, p⟩ : ℝ) ∂ν = G.expectedCountsUnder ν T p := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun τ => Nat.cast_nonneg _)
    Measurable.of_discrete.aestronglyMeasurable, expectedCountsUnder_apply]
  congr 1
  refine lintegral_congr fun τ => ?_
  rw [ENNReal.ofReal_natCast, VisitationNeumann.useCount_cast]

end UseCounts

section Corpus

variable {G : Skeleton V} {s : V}

omit [DecidableEq V] in
/-- Conditioning a measure on a derivation of positive finite mass gives its point mass. -/
theorem cond_singleton_eq_dirac (P : Measure (G.Derivation s)) {τ : G.Derivation s}
    (h0 : P {τ} ≠ 0) (htop : P {τ} ≠ ⊤) : P[|{τ}] = Measure.dirac τ := by
  rw [ProbabilityTheory.cond, Measure.restrict_singleton, smul_smul,
    ENNReal.inv_mul_cancel h0 htop, one_smul]

/-- **The expected counts of the data of a nonempty corpus** under a finite law charging every
derivation of the corpus are the corpus counts divided by the total weight. -/
theorem expectedCountsUnder_posteriorMix_ofCorpus (c : G.Corpus s) (hc : 0 < c.size)
    (P : Measure (G.Derivation s)) [IsFiniteMeasure P] (hP : ∀ i, P {c.tree i} ≠ 0) :
    G.expectedCountsUnder ((ObservationData.ofCorpus c hc).posteriorMix P) =
      fun R p => c.totalWeight⁻¹ * c.count R p := by
  funext R p
  have hfin : ∀ i, DerivationLaw.derivProductionCount G p (c.tree i) ≠ ⊤ := fun i => by
    rw [← VisitationNeumann.useCount_cast]; exact ENNReal.natCast_ne_top _
  rw [expectedCountsUnder_apply, ObservationData.posteriorMix_eq]
  have hd : ∀ i, P[|((ObservationData.ofCorpus c hc).obs i).carrier] =
      Measure.dirac (c.tree i) := fun i =>
    cond_singleton_eq_dirac P (hP i) (measure_ne_top P _)
  simp_rw [hd]
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac]
  change (∑ i : Fin c.size, ENNReal.ofReal (c.weight i / c.totalWeight) *
    DerivationLaw.derivProductionCount G p (c.tree i)).toReal = _
  rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i),
    Corpus.count_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_pos (c.weight_pos i) (c.totalWeight_pos hc)).le]
  ring

/-- **Count shares of an anchored flow at any nonnegative state are gated**: on either
arm, at an admissible charge with base shares a share vector, the share map at counts of a
nonnegative flow conserving flow with root mass `𝟙_s` and anchored there, read at any nonnegative
state, is a gated closed share vector of the priced skeleton. -/
theorem isGatedClosedShare_shareAtCounts_of_anchored {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    {N : G.ProdFun} (hflow : G.ConservesFlow N (Pi.single s 1))
    (hanc : G.IsAnchored N (Pi.single s 1)) {x : V → ℝ} (hx : 0 ≤ x) :
    (G.cutIf cut).IsGatedClosedShare ((G.cutIf cut).shareAtCounts γ m0 x N) := by
  set H := G.cutIf cut with hH
  have hγ : H.IsPositiveCharge γ := hadm.charge_pos
  have hHprod : H.Productive := G.cutIf_productive cut hadm.productive
  have hm0H : H.IsShareVector m0 := hm0
  have hN0 : ∀ R (p : H.Production R), 0 ≤ N R p := hflow.count_nonneg
  have hprop : ∀ R (p : H.Production R) S, 0 < N R p → H.mult R p S ≠ 0 → 0 < H.ruleMass N S :=
    fun R p S hp hm => ruleMass_pos_of_conservesFlow hflow hp fun h0 =>
      hm (Nat.le_zero.mp (h0 ▸ G.cutIf_mult_le cut p S))
  have hsum := summable_countMatrix_pow_of_anchored hflow hanc cut
  have hpos := H.shareAtCounts_pos_iff hγ hm0H hx hN0
  have hclosed := H.shareAtCounts_isClosedShare hγ (IsShareVector.isClosedShare H hm0H) hx hN0
  exact ⟨hclosed.1, hclosed.2, (H.maskProductive_iff_maskSub_productive _).1
    (maskProductive_of_summable H hHprod hN0 hprop hsum
      (fun R p hp => (H.mem_supportMask _ p).2 ((hpos R p).2 fun _ => hp))
      (fun R hR p => (H.mem_supportMask _ p).2 ((hpos R p).2 fun h => absurd h hR)))⟩

end Corpus

section Rounds

variable (G : Skeleton V)

/-- Membership in the fed set on either arm: a gated closed share vector of the priced skeleton
under whose law every observation has positive mass. -/
theorem isFed_arm_iff (cut : Bool) (γ : G.ProdFun) {s : V} (d : G.ObservationData s)
    (m : G.ProdFun) :
    (if cut then G.IsCutFed γ d m else G.IsFed γ d m) ↔
      (G.cutIf cut).IsGatedClosedShare m ∧
        ∀ i, 0 < G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s (d.obs i).carrier := by
  cases cut
  · exact ⟨fun h => ⟨⟨h.isClosedShare.1, h.isClosedShare.2, h.productive⟩, h.obs_pos⟩,
      fun h => ⟨⟨h.1.nonneg, h.1.share⟩, h.1.productive, h.2⟩⟩
  · exact ⟨fun h => ⟨⟨h.isClosedShare.1, h.isClosedShare.2, h.productive⟩, h.obs_pos⟩,
      fun h => ⟨⟨h.1.nonneg, h.1.share⟩, h.1.productive, h.2⟩⟩

/-- **The law at a gated closed share vector of the priced skeleton**, on either arm, at an
admissible grammar: its re-priced output is proper and subcritical, positive on the support, and
the law of those rows is their derivation measure. -/
theorem exists_rowsMeasure_repricedOutput_eq_derivationMeasure {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : (G.cutIf cut).IsGatedClosedShare m) :
    ∃ hQ : G.IsProperLaw ((G.cutIf cut).repricedOutput γ m),
      G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ m) ∧
      (∀ R (p : G.Production R), 0 < m R p → 0 < (G.cutIf cut).repricedOutput γ m R p) ∧
      G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s = G.derivationMeasure _ hQ s := by
  obtain ⟨-, -, hQ, hpos, hsub⟩ := cutIf_repricedOutput_pricing G cut
    hadm.charge_pos (m := m) ⟨hm.nonneg, hm.share⟩ hm.productive
  exact ⟨hQ, hsub, hpos, rowsMeasure_of_isProperLaw _ _ _ hQ⟩

/-- **The posterior mixture of a round is a probability law with finite mean size**: at an
admissible grammar, on either arm, for a gated closed share vector `m` of the priced skeleton
giving every observation positive mass. -/
theorem posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (d : G.ObservationData s) {m : G.ProdFun}
    (hm : (G.cutIf cut).IsGatedClosedShare m)
    (hobs : ∀ i, 0 < G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s (d.obs i).carrier) :
    IsProbabilityMeasure
        (d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s)) ∧
      G.HasFiniteMeanSize
        (d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s)) := by
  obtain ⟨hQ, hsub, -, hP⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hm
  rw [hP] at hobs ⊢
  have := isProbabilityMeasure_derivationMeasure hQ hsub s
  exact posteriorMix_isProbabilityMeasure_hasFiniteMeanSize d _
    (hasFiniteMeanSize_derivationMeasure hQ hsub) hobs

/-- **The count-system shares of a round keep a derivation of every observation in their
support**: at an admissible grammar, on either arm, with base shares a share vector, for a gated
closed share vector `m` of the priced skeleton giving every observation positive mass, every
observation holds a derivation whose productions all have positive count-system shares of the
expected counts of the posterior mixture. -/
theorem exists_mem_countSystemShares_posteriorMix_pos {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun} (hm : (G.cutIf cut).IsGatedClosedShare m)
    (hobs : ∀ i, 0 < G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s (d.obs i).carrier)
    (i : Fin d.size) :
    ∃ τ ∈ (d.obs i).carrier, ∀ T (p : G.Production T), 0 < τ.useCount ⟨T, p⟩ →
      0 < (G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder
        (d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s))) T p := by
  set H := G.cutIf cut with hHdef
  have hγ : H.IsPositiveCharge γ := hadm.charge_pos
  obtain ⟨hprob, hfin⟩ :=
    G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d hm hobs
  set q := d.posteriorMix (G.rowsMeasure (H.repricedOutput γ m) s) with hqdef
  have hflow : G.ConservesFlow (G.expectedCountsUnder q) (Pi.single s 1) :=
    conservesFlow_expectedCountsUnder q hfin
  obtain ⟨hQ, hsub, -, hP⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hm
  have hobs' := hobs i
  rw [hP] at hobs'
  obtain ⟨τ, hτO, hτ⟩ := exists_prob_pos_of_derivationMeasure_pos hQ hsub hobs'
  have hqτ : 0 < q {τ} := by
    rw [hqdef, hP]
    have := isProbabilityMeasure_derivationMeasure hQ hsub s
    refine posteriorMix_singleton_pos d _ hτO ?_
    rw [RootConditioning.derivationMeasure_singleton G hQ hsub, ENNReal.ofReal_pos]
    exact hτ
  refine ⟨τ, hτO, fun T p hp => ?_⟩
  have hN0 : ∀ R (p : H.Production R), 0 ≤ G.expectedCountsUnder q R p := hflow.count_nonneg
  have hx0 := H.countSystemSolution_nonneg hN0 (γ := γ) fun R p => (hγ R p).le
  exact (H.shareAtCounts_pos_iff hγ hm0 hx0 hN0 T p).2 fun _ =>
    expectedCountsUnder_pos hfin hqτ hp

/-- **Under the law at a share vector every observation has positive mass**, on either arm, at an
admissible grammar (a share vector is a gated closed share vector of the priced skeleton,
`IsGatedClosedShare.of_pos`). -/
theorem rowsMeasure_repricedOutput_pos_of_isShareVector {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (d : G.ObservationData s) {m : G.ProdFun}
    (hm : G.IsShareVector m) (i : Fin d.size) :
    0 < G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s (d.obs i).carrier := by
  have hg : (G.cutIf cut).IsGatedClosedShare m :=
    IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hm.1 hm.2
  obtain ⟨hQ, hsub, hpos, hP⟩ :=
    G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hg
  obtain ⟨τ, hτ⟩ := (d.obs i).nonempty
  rw [hP]
  exact derivationMeasure_pos_of_mem hQ hsub hτ fun T p _ => hpos T p (hm.1 T p)

/-- **An observation holding a derivation inside the support has positive mass** under the law at
a gated closed share vector of the priced skeleton, on either arm, at an admissible grammar. -/
theorem rowsMeasure_pos_of_support {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m : G.ProdFun} (hm : (G.cutIf cut).IsGatedClosedShare m)
    {O : Set (G.Derivation s)} {τ : G.Derivation s} (hτ : τ ∈ O)
    (h : ∀ T (p : G.Production T), 0 < τ.useCount ⟨T, p⟩ → 0 < m T p) :
    0 < G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s O := by
  obtain ⟨-, -, hQ, hpos, hsub⟩ := cutIf_repricedOutput_pricing G cut
    hadm.charge_pos (m := m) ⟨hm.nonneg, hm.share⟩ hm.productive
  rw [rowsMeasure_of_isProperLaw _ _ _ hQ]
  exact derivationMeasure_pos_of_mem hQ hsub hτ fun T p hp => hpos T p (h T p hp)

/-- **At a fed share vector the posterior mixture is a probability law with finite mean size**,
on either arm, at an admissible grammar. -/
theorem posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) :
    IsProbabilityMeasure
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) ∧
      G.HasFiniteMeanSize
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) := by
  obtain ⟨hg, hobs⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  have h := G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d hg hobs
  cases cut <;> exact h

/-- **The EM step maps the fed set into itself**, on either arm, at an admissible grammar with
base shares a share vector. -/
theorem isFed_arm_emStep {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) :
    if cut then G.IsCutFed γ d (cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m))
    else G.IsFed γ d (cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m)) := by
  obtain ⟨hg, hobs⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  obtain ⟨hprob, hfin⟩ :=
    G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d hg hobs
  have hgM := G.isGatedClosedShare_countSystemShares_expectedCountsUnder s γ hadm cut hm0 _ hfin
  have key : (G.cutIf cut).IsGatedClosedShare ((G.cutIf cut).countSystemShares γ m0
        (G.expectedCountsUnder
          (d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s)))) ∧
      ∀ i, 0 < G.rowsMeasure ((G.cutIf cut).repricedOutput γ
        ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder
          (d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s)))))
          s (d.obs i).carrier := by
    refine ⟨hgM, fun i => ?_⟩
    obtain ⟨τ, hτ, hp⟩ := G.exists_mem_countSystemShares_posteriorMix_pos hadm cut hm0 d hg hobs i
    exact G.rowsMeasure_pos_of_support hadm cut hgM hτ hp
  cases cut
  · exact (G.isFed_arm_iff false γ d _).2 key
  · exact (G.isFed_arm_iff true γ d _).2 key

/-- **Every share vector is fed**, on either arm, at an admissible grammar. -/
theorem isFed_arm_of_isShareVector {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (d : G.ObservationData s) {m : G.ProdFun} (hm : G.IsShareVector m) :
    if cut then G.IsCutFed γ d m else G.IsFed γ d m :=
  (G.isFed_arm_iff cut γ d m).2
    ⟨IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hm.1 hm.2,
      fun i => G.rowsMeasure_repricedOutput_pos_of_isShareVector hadm cut d hm i⟩

/-- **Every EM iterate from a fed start is fed**, on either arm, at an admissible grammar with
base shares a share vector. -/
theorem isFed_arm_emIterate {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (d : G.ObservationData s)
    {m : G.ProdFun} (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) (k : ℕ) :
    if cut then G.IsCutFed γ d (cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k))
    else G.IsFed γ d (cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k)) := by
  cases cut
  · induction k with
    | zero => exact hm
    | succ k ih => rw [cond_false, emIterate_succ]; exact G.isFed_arm_emStep hadm false hm0 d ih
  · induction k with
    | zero => exact hm
    | succ k ih => rw [cond_true, cutEmIterate_succ]; exact G.isFed_arm_emStep hadm true hm0 d ih

/-- **Every EM iterate from a fed start is a gated closed share vector** of the priced skeleton,
on either arm, at an admissible grammar with base shares a share vector (so it is priced by its
support mask, `Skeleton.cutIf_repricedOutput_pricing`). -/
theorem isGatedClosedShare_arm_emIterate {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) (k : ℕ) :
    (G.cutIf cut).IsGatedClosedShare
      (cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k)) :=
  ((G.isFed_arm_iff cut γ d _).1 (G.isFed_arm_emIterate hadm cut hm0 d hm k)).1

/-- **Fixed points of the EM step**, on either arm, at an admissible grammar with base shares a
share vector: a fed share vector is fixed exactly when, within every rule its posterior expected
counts visit, the counts times the production charges at its solved charges
are proportional to it, and it is the base shares on the other rules. -/
theorem arm_emStep_eq_self_iff (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0) (d : G.ObservationData s)
    {m : G.ProdFun} (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) :
    cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m) = m ↔
      ((∀ R, 0 < G.ruleMass (G.expectedCountsUnder
            (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))))
            R → ∃ k : ℝ, ∀ p : G.Production R,
          G.expectedCountsUnder
              (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s)))
              R p * (G.cutIf cut).prodChargeFun γ
            ((G.cutIf cut).repricedChargedLfp γ m) R p = k * m R p) ∧
        ∀ R, ¬ 0 < G.ruleMass (G.expectedCountsUnder
            (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))))
            R → ∀ p : G.Production R, m R p = m0 R p) := by
  obtain ⟨hg, hobs⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  obtain ⟨hprob, hfin⟩ :=
    G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d hg hobs
  have h := G.countSystemShares_expectedCountsUnder_eq_iff s γ hadm cut m0 hm0 _ hfin hg
  cases cut
  · exact h
  · exact h

/-- **Fixed equal shares**, on either arm, at an admissible grammar with base shares a share
vector: fed equal shares are fixed by the EM step exactly when the posterior expected counts
times the production charges are constant within every visited rule and the base shares
are equal shares on the other rules. -/
theorem arm_emStep_equalShares_eq_iff (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0) (d : G.ObservationData s)
    (hfed : if cut then G.IsCutFed γ d G.equalShares else G.IsFed γ d G.equalShares) :
    cond cut (G.cutEmStep γ m0 d G.equalShares) (G.emStep γ m0 d G.equalShares) =
        G.equalShares ↔
      ((∀ R, 0 < G.ruleMass (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ G.equalShares s)
              (G.repricedMeasure γ G.equalShares s)))) R → ∀ p q : G.Production R,
          G.expectedCountsUnder (d.posteriorMix
              (cond cut (G.cutRepricedMeasure γ G.equalShares s)
                (G.repricedMeasure γ G.equalShares s))) R p *
              (G.cutIf cut).prodChargeFun γ
                ((G.cutIf cut).repricedChargedLfp γ G.equalShares) R p =
            G.expectedCountsUnder (d.posteriorMix
                (cond cut (G.cutRepricedMeasure γ G.equalShares s)
                  (G.repricedMeasure γ G.equalShares s))) R q *
              (G.cutIf cut).prodChargeFun γ
                ((G.cutIf cut).repricedChargedLfp γ G.equalShares) R q) ∧
        ∀ R, ¬ 0 < G.ruleMass (G.expectedCountsUnder (d.posteriorMix
            (cond cut (G.cutRepricedMeasure γ G.equalShares s)
              (G.repricedMeasure γ G.equalShares s)))) R → ∀ p : G.Production R,
          G.equalShares R p = m0 R p) := by
  refine (G.arm_emStep_eq_self_iff s γ hadm cut m0 hm0 d hfed).trans
    (and_congr_left fun _ => forall_congr' fun R => imp_congr_right fun _ => ?_)
  constructor
  · rintro ⟨k, hk⟩ p q
    rw [hk p, hk q]
    rfl
  · intro h
    by_cases hne : Nonempty (G.Production R)
    · obtain ⟨p0⟩ := hne
      exact ⟨_, fun p => (h p p0).trans (mul_one _).symm⟩
    · exact ⟨0, fun p => (hne ⟨p⟩).elim⟩

/-- **On the data of a corpus one EM step is the plug-in estimate**: on either arm, at an
admissible grammar, on the data of a nonempty corpus, one EM step from every fed share vector is
the plug-in estimate. -/
theorem arm_emStep_ofCorpus_eq_plugInEstimate (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) (c : G.Corpus s)
    (hc : 0 < c.size) (m : G.ProdFun)
    (hm : if cut then G.IsCutFed γ (ObservationData.ofCorpus c hc) m
      else G.IsFed γ (ObservationData.ofCorpus c hc) m) :
    cond cut (G.cutEmStep γ m0 (ObservationData.ofCorpus c hc) m)
        (G.emStep γ m0 (ObservationData.ofCorpus c hc) m) =
      cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0) := by
  set H := G.cutIf cut with hHdef
  obtain ⟨hg, hobs⟩ := (G.isFed_arm_iff cut γ (ObservationData.ofCorpus c hc) m).1 hm
  obtain ⟨hQ, hsub, -, hP⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hg
  have : IsProbabilityMeasure (G.rowsMeasure (H.repricedOutput γ m) s) := by
    rw [hP]; exact isProbabilityMeasure_derivationMeasure hQ hsub s
  have hN := expectedCountsUnder_posteriorMix_ofCorpus c hc
    (G.rowsMeasure (H.repricedOutput γ m) s) fun i => (hobs i).ne'
  have key : H.countSystemShares γ m0 (G.expectedCountsUnder
        ((ObservationData.ofCorpus c hc).posteriorMix (G.rowsMeasure (H.repricedOutput γ m) s))) =
      H.countSystemShares γ m0 c.count :=
    (congrArg (H.countSystemShares γ m0) hN).trans
      (H.countSystemShares_const_mul γ m0 c.count (inv_pos.2 (c.totalWeight_pos hc)))
  cases cut
  · exact key
  · exact key

/-- **The local maximisation step is a gated closed share vector** of the priced skeleton (so it
is priced by its support mask, `Skeleton.cutIf_repricedOutput_pricing`): on either arm, at an
admissible grammar with base shares a share vector, for a probability law with finite mean
size. -/
theorem isGatedClosedShare_arm_localMStep (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (q : Measure (G.Derivation s)) [IsProbabilityMeasure q] (hfin : G.HasFiniteMeanSize q) :
    (G.cutIf cut).IsGatedClosedShare
      (cond cut (G.cutLocalMStep γ m0 q) (G.localMStep γ m0 q)) := by
  have hflow := conservesFlow_expectedCountsUnder q hfin
  have hanc := isAnchored_expectedCountsUnder q hfin
  have hx : 0 ≤ cond cut (G.expectedPiecePooledCharge γ q) (G.expectedPooledCharge γ q) := by
    intro S
    have hden : 0 ≤ G.ruleMass (G.expectedCountsUnder q) S :=
      Finset.sum_nonneg fun p _ => ENNReal.toReal_nonneg
    cases cut
    · exact div_nonneg ENNReal.toReal_nonneg hden
    · exact div_nonneg ENNReal.toReal_nonneg hden
  have hg := isGatedClosedShare_shareAtCounts_of_anchored hadm cut hm0 hflow hanc hx
  cases cut
  · exact hg
  · exact hg

/-- **A share mixture of a round is a gated closed share vector**: on either arm, at an admissible
grammar with base shares a share vector, for a fed `m`, `ϑ ∈ [0, 1]` and a closed share vector
`m'`, the mixture `(1 − ϑ)m⁺ + ϑm'` of the EM step `m⁺` with `m'` is a gated closed share vector of
the priced skeleton (so priced by its mask, `Skeleton.cutIf_repricedOutput_pricing`) when `ϑ <
1` or `m'` is gated. -/
theorem isGatedClosedShare_mix_arm_emStep (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) {ϑ : ℝ} (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1)
    {m' : G.ProdFun} (hm' : G.IsClosedShare m')
    (h : ϑ < 1 ∨ (G.cutIf cut).IsGatedClosedShare m') :
    (G.cutIf cut).IsGatedClosedShare
      ((1 - ϑ) • cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m) + ϑ • m') := by
  have hMg := ((G.isFed_arm_iff cut γ d _).1 (G.isFed_arm_emStep hadm cut hm0 d hm)).1
  have hm'H : (G.cutIf cut).IsClosedShare m' := hm'
  by_cases h' : ϑ < 1
  · exact ((G.cutIf cut).isGatedClosedShare_mix hMg hm'H h0 h').1
  · have : ϑ = 1 := le_antisymm h1 (not_lt.mp h')
    subst this
    have hone : (1 - 1 : ℝ) • cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m) +
        (1 : ℝ) • m' = m' := by
      funext R p
      change (1 - 1) * _ + 1 * m' R p = m' R p
      ring
    rw [hone]
    exact h.resolve_left h'

/-- **A share mixture of a round is fed** when `ϑ < 1` or `m'` is fed (on either arm, at an
admissible grammar with base shares a share vector, for a fed `m`, `ϑ ∈ [0, 1]` and a closed share
vector `m'`). -/
theorem isFed_mix_arm_emStep (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0) (d : G.ObservationData s)
    {m : G.ProdFun} (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) {ϑ : ℝ} (h0 : 0 ≤ ϑ)
    (h1 : ϑ ≤ 1) {m' : G.ProdFun} (hm' : G.IsClosedShare m')
    (h : ϑ < 1 ∨ (if cut then G.IsCutFed γ d m' else G.IsFed γ d m')) :
    if cut then G.IsCutFed γ d
        ((1 - ϑ) • cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m) + ϑ • m')
    else G.IsFed γ d
        ((1 - ϑ) • cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m) + ϑ • m') := by
  set H := G.cutIf cut with hHdef
  have hfed := G.isFed_arm_iff cut γ d
  obtain ⟨hg, hobs⟩ := (hfed m).1 hm
  obtain ⟨hprob, hfin⟩ :=
    G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d hg hobs
  set M : G.ProdFun := H.countSystemShares γ m0
    (G.expectedCountsUnder (d.posteriorMix (G.rowsMeasure (H.repricedOutput γ m) s))) with hMdef
  have hMg : H.IsGatedClosedShare M :=
    G.isGatedClosedShare_countSystemShares_expectedCountsUnder s γ hadm cut hm0 _ hfin
  have hM : cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m) = M := by
    cases cut <;> rfl
  rw [hM]
  have hm'H : H.IsClosedShare m' := hm'
  by_cases h' : ϑ < 1
  · obtain ⟨hmix, hsupp⟩ := H.isGatedClosedShare_mix hMg hm'H h0 h'
    refine (hfed _).2 ⟨hmix, fun i => ?_⟩
    obtain ⟨τ, hτ, hp⟩ := G.exists_mem_countSystemShares_posteriorMix_pos hadm cut hm0 d hg hobs i
    exact G.rowsMeasure_pos_of_support hadm cut hmix hτ fun T p hu => hsupp T p (hp T p hu)
  · have : ϑ = 1 := le_antisymm h1 (not_lt.mp h')
    subst this
    have hone : (1 - 1 : ℝ) • M + (1 : ℝ) • m' = m' := by
      funext R p
      change (1 - 1) * M R p + 1 * m' R p = m' R p
      ring
    rw [hone]
    exact h.resolve_left h'

/-- **A share mixture of a round with a strictly positive share vector is strictly positive**
(on either arm, at an admissible grammar with base shares a share vector, for a fed `m` and
`0 < ϑ ≤ 1`). -/
theorem mix_arm_emStep_pos (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0) (d : G.ObservationData s)
    {m : G.ProdFun} (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) {ϑ : ℝ}
    (h1 : ϑ ≤ 1) {m' : G.ProdFun} (hϑ : 0 < ϑ) (hpos : ∀ R (p : G.Production R), 0 < m' R p)
    (R : V) (p : G.Production R) :
    0 < ((1 - ϑ) • cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m) + ϑ • m') R p := by
  have hMg := ((G.isFed_arm_iff cut γ d _).1 (G.isFed_arm_emStep hadm cut hm0 d hm)).1
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) (hMg.nonneg R p))
    (mul_pos hϑ (hpos R p))

/-- **The law at a closed share vector is the law at `(γ, m)`** on the full skeleton: the two names
mark two readings of one measure, a law at a closed share vector (the pricing of its support) and
the derivation law of the drawn rows; every charge and every share function. -/
theorem repricedMeasure_eq_shareLaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (γ m : G.ProdFun) (s : V) :
    G.repricedMeasure γ m s = G.shareLaw false γ m s := rfl

/-- **The cut law at a closed share vector is the law at `(γ, m)` on the cut arm**, at every charge
and every share function. -/
theorem cutRepricedMeasure_eq_shareLaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (γ m : G.ProdFun) (s : V) :
    G.cutRepricedMeasure γ m s = G.shareLaw true γ m s := rfl

/-- **The law at a closed share vector, on either arm, is the law at `(γ, m)`**: the equalities
`repricedMeasure_eq_shareLaw` and `cutRepricedMeasure_eq_shareLaw` under one flag; no hypothesis on
the charge or the shares. -/
theorem arm_repricedMeasure_eq_shareLaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (cut : Bool) (γ m : G.ProdFun) (s : V) :
    (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) =
      G.shareLaw cut γ m s := by
  cases cut <;> rfl

/-- **Observing everything leaves the law unchanged**, on either arm, at an admissible grammar:
when every observation is the set of all derivations, the posterior mixture of the derivation law
`shareLaw` at a share vector is that law. -/
theorem posteriorMix_shareLaw_eq_of_univ {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (d : G.ObservationData s)
    (huniv : ∀ i, (d.obs i).carrier = Set.univ) {m : G.ProdFun} (hm : G.IsShareVector m) :
    d.posteriorMix (G.shareLaw cut γ m s) = G.shareLaw cut γ m s := by
  have hprob : IsProbabilityMeasure (G.shareLaw cut γ m s) :=
    ((anchoredFlow_instances G s γ hadm cut).2.2.1 m hm).1
  rw [ObservationData.posteriorMix_eq]
  simp_rw [huniv, cond_univ, ← Finset.sum_smul]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (d.weight_pos i).le), d.weight_sum,
    ENNReal.ofReal_one, one_smul]

/-- **Observing everything: the posterior mixture of the law at a share vector is that law**, on
either arm, at an admissible grammar, when every observation is the set of all derivations. -/
theorem posteriorMix_arm_repricedMeasure_eq_of_univ {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (d : G.ObservationData s)
    (huniv : ∀ i, (d.obs i).carrier = Set.univ) {m : G.ProdFun} (hm : G.IsShareVector m) :
    d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s)) =
      cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s) := by
  rw [G.arm_repricedMeasure_eq_shareLaw cut]
  exact G.posteriorMix_shareLaw_eq_of_univ hadm cut d huniv hm

/-- **Observing everything changes nothing**, on either arm, at an admissible grammar: when every
observation is the set of all derivations, the EM step fixes every share vector, whatever the base
shares. -/
theorem arm_emStep_eq_self_of_univ (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) (d : G.ObservationData s)
    (huniv : ∀ i, (d.obs i).carrier = Set.univ) {m : G.ProdFun} (hm : G.IsShareVector m) :
    cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m) = m := by
  set H := G.cutIf cut with hHdef
  have hg : H.IsGatedClosedShare m :=
    IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hm.1 hm.2
  obtain ⟨hdr, hQ⟩ := Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hg
  have hlaw : G.rowsMeasure (H.repricedOutput γ m) s = G.shareLaw cut γ m s := by
    rw [shareLaw_of_isProperLaw _ _ _ _ _ hQ, ← rowsMeasure_of_isProperLaw _ _ _ hQ, hdr]
  set N := G.expectedCountsUnder (G.shareLaw cut γ m s) with hNdef
  have hfin : ∀ R (p : G.Production R),
      ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s ≠ ⊤ :=
    lintegral_useCount_shareLaw_ne_top hadm cut hm
  have huses : ∀ R (p : G.Production R),
      ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s = ENNReal.ofReal (N R p) := by
    intro R p
    rw [hNdef, expectedCountsUnder_apply]
    simp_rw [← VisitationNeumann.useCount_cast]
    rw [ENNReal.ofReal_toReal (hfin R p)]
  have hN : G.IsCountTarget N := fun R p => by
    rw [hNdef, expectedCountsUnder_apply]
    simp_rw [← VisitationNeumann.useCount_cast]
    exact ENNReal.toReal_pos (lintegral_useCount_shareLaw_pos hadm cut hm R p).ne' (hfin R p)
  have heq := eq_countSystemShares_of_lintegral_useCount hadm cut m0 hN hm huses
  have key : H.countSystemShares γ m0
      (G.expectedCountsUnder (d.posteriorMix (G.rowsMeasure (H.repricedOutput γ m) s))) = m := by
    rw [hlaw, G.posteriorMix_shareLaw_eq_of_univ hadm cut d huniv hm]
    exact heq.symm
  cases cut
  · exact key
  · exact key

/-- **Every EM iterate from a fed start is gated and priced by its support mask**, on either arm,
at an admissible grammar with base shares a share vector. -/
theorem isGatedClosedShare_and_pricing_arm_emIterate {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut = Bool.true then G.IsCutFed γ d m else G.IsFed γ d m) (k : ℕ) : (G.cutIf
    cut).IsGatedClosedShare (bif cut then G.cutEmIterate γ m0 d m k else G.emIterate γ m0 d m k) ∧
    ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf
      (bif cut then G.cutEmIterate γ m0 d m k else G.emIterate γ m0 d m k)
      (G.isGatedClosedShare_arm_emIterate hadm cut hm0 d hm k).share.isKeptSet_supportMask
      )).Productive ∧
    ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf
      (bif cut then G.cutEmIterate γ m0 d m k else G.emIterate γ m0 d m k)
      (G.isGatedClosedShare_arm_emIterate hadm cut hm0 d hm k).share.isKeptSet_supportMask
      )).IsNonnegFixedPoint
    ((G.cutIf cut).maskCharge γ ((G.cutIf cut).supportOf
      (bif cut then G.cutEmIterate γ m0 d m k else G.emIterate γ m0 d m k)
      (G.isGatedClosedShare_arm_emIterate hadm cut hm0 d hm k).share.isKeptSet_supportMask))
    ((G.cutIf cut).maskSubShares ((G.cutIf cut).supportOf
      (bif cut then G.cutEmIterate γ m0 d m k else G.emIterate γ m0 d m k)
      (G.isGatedClosedShare_arm_emIterate hadm cut hm0 d hm k).share.isKeptSet_supportMask)
      ((G.cutIf cut).faceShares
        (bif cut then G.cutEmIterate γ m0 d m k else G.emIterate γ m0 d m k)
        (G.isGatedClosedShare_arm_emIterate hadm cut hm0 d hm k).share.isKeptSet_supportMask))
    ((G.cutIf cut).repricedChargedLfp γ (bif
    cut then G.cutEmIterate γ m0 d m k else G.emIterate γ m0 d m k)) ∧ G.IsProperLaw
    ((G.cutIf cut).repricedOutput γ (bif cut then G.cutEmIterate γ m0 d m k else G.emIterate
    γ m0 d m k)) ∧ (∀ (R : V) (p : G.Production R), (0 : ℝ) < (bif cut then G.cutEmIterate γ m0 d m
    k else G.emIterate γ m0 d m k) R p → (0 : ℝ) < (G.cutIf cut).repricedOutput γ (bif cut
    then G.cutEmIterate γ m0 d m k else G.emIterate γ m0 d m k) R p) ∧ G.IsSubcriticalLaw
    ((G.cutIf cut).repricedOutput γ (bif cut then G.cutEmIterate γ m0 d m k else G.emIterate
    γ m0 d m k)) :=
  ⟨G.isGatedClosedShare_arm_emIterate hadm cut hm0 d hm k,
    G.repricedOutput_pricing_of_isGatedClosedShare hadm cut
      (G.isGatedClosedShare_arm_emIterate hadm cut hm0 d hm k)⟩

/-- **The local maximisation step is gated and priced by its support mask**, on either arm, at an
admissible grammar with base shares a share vector, for a probability law with finite mean size. -/
theorem isGatedClosedShare_and_pricing_arm_localMStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (q : MeasureTheory.Measure (G.Derivation s)) [MeasureTheory.IsProbabilityMeasure q]
    (hfin : G.HasFiniteMeanSize q) : (G.cutIf cut).IsGatedClosedShare (bif cut then
        G.cutLocalMStep
    γ m0 q else G.localMStep γ m0 q) ∧
    ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf
      (bif cut then G.cutLocalMStep γ m0 q else G.localMStep γ m0 q)
      (G.isGatedClosedShare_arm_localMStep s γ hadm cut hm0 q hfin).share.isKeptSet_supportMask
      )).Productive ∧
    ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf
      (bif cut then G.cutLocalMStep γ m0 q else G.localMStep γ m0 q)
      (G.isGatedClosedShare_arm_localMStep s γ hadm cut hm0 q hfin).share.isKeptSet_supportMask
      )).IsNonnegFixedPoint
    ((G.cutIf cut).maskCharge γ ((G.cutIf cut).supportOf
      (bif cut then G.cutLocalMStep γ m0 q else G.localMStep γ m0 q)
      (G.isGatedClosedShare_arm_localMStep s γ hadm cut hm0 q hfin).share.isKeptSet_supportMask))
    ((G.cutIf cut).maskSubShares ((G.cutIf cut).supportOf
      (bif cut then G.cutLocalMStep γ m0 q else G.localMStep γ m0 q)
      (G.isGatedClosedShare_arm_localMStep s γ hadm cut hm0 q hfin).share.isKeptSet_supportMask)
      ((G.cutIf cut).faceShares
        (bif cut then G.cutLocalMStep γ m0 q else G.localMStep γ m0 q)
        (G.isGatedClosedShare_arm_localMStep s γ hadm cut hm0 q
          hfin).share.isKeptSet_supportMask))
    ((G.cutIf cut).repricedChargedLfp γ (bif cut then
        G.cutLocalMStep
    γ m0 q else G.localMStep γ m0 q)) ∧ G.IsProperLaw ((G.cutIf cut).repricedOutput γ (bif
    cut then G.cutLocalMStep γ m0 q else G.localMStep γ m0 q)) ∧ (∀ (R : V) (p : G.Production R), (0
    : ℝ) < (bif cut then G.cutLocalMStep γ m0 q else G.localMStep γ m0 q) R p → (0 : ℝ) <
    (G.cutIf cut).repricedOutput γ (bif cut then G.cutLocalMStep γ m0 q else G.localMStep γ
    m0 q) R p) ∧ G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ (bif cut then
        G.cutLocalMStep
    γ m0 q else G.localMStep γ m0 q)) :=
  ⟨G.isGatedClosedShare_arm_localMStep s γ hadm cut hm0 q hfin,
    G.repricedOutput_pricing_of_isGatedClosedShare hadm cut
      (G.isGatedClosedShare_arm_localMStep s γ hadm cut hm0 q hfin)⟩

/-- **A share mixture of a round is gated and priced by its support mask**: on either arm, at an
admissible grammar with base shares a share vector, for a fed `m`, `ϑ ∈ [0, 1]` and a closed share
vector `m'`, when `ϑ < 1` or `m'` is gated, the mixture `(1 − ϑ)m⁺ + ϑm'` of the EM step `m⁺` with
`m'`. -/
theorem isGatedClosedShare_and_pricing_mix_arm_emStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut = Bool.true then G.IsCutFed γ d m else G.IsFed γ d m) {ϑ : ℝ} (h0 : (0 : ℝ) ≤ ϑ)
    (h1 : ϑ ≤ (1 : ℝ)) {m' : G.ProdFun} (hm' : G.IsClosedShare m')
    (h : ϑ < (1 : ℝ) ∨ (G.cutIf cut).IsGatedClosedShare m') : (G.cutIf
    cut).IsGatedClosedShare ((((1 : ℝ) - ϑ) • bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d
    m) + ϑ • m') ∧
    ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf
      ((((1 : ℝ) - ϑ) • bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) + ϑ • m')
      (G.isGatedClosedShare_mix_arm_emStep s γ hadm cut m0 hm0 d hm h0 h1 hm'
        h).share.isKeptSet_supportMask)).Productive ∧
    ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf
      ((((1 : ℝ) - ϑ) • bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) + ϑ • m')
      (G.isGatedClosedShare_mix_arm_emStep s γ hadm cut m0 hm0 d hm h0 h1 hm'
        h).share.isKeptSet_supportMask)).IsNonnegFixedPoint
    ((G.cutIf cut).maskCharge γ ((G.cutIf cut).supportOf
      ((((1 : ℝ) - ϑ) • bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) + ϑ • m')
      (G.isGatedClosedShare_mix_arm_emStep s γ hadm cut m0 hm0 d hm h0 h1 hm'
        h).share.isKeptSet_supportMask))
    ((G.cutIf cut).maskSubShares ((G.cutIf cut).supportOf
      ((((1 : ℝ) - ϑ) • bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) + ϑ • m')
      (G.isGatedClosedShare_mix_arm_emStep s γ hadm cut m0 hm0 d hm h0 h1 hm'
        h).share.isKeptSet_supportMask)
      ((G.cutIf cut).faceShares
        ((((1 : ℝ) - ϑ) • bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) + ϑ • m')
        (G.isGatedClosedShare_mix_arm_emStep s γ hadm cut m0 hm0 d hm h0 h1 hm'
          h).share.isKeptSet_supportMask))
    ((G.cutIf cut).repricedChargedLfp γ
    ((((1 : ℝ) - ϑ) • bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) + ϑ • m')) ∧
    G.IsProperLaw ((G.cutIf cut).repricedOutput γ ((((1 : ℝ) - ϑ) • bif cut then G.cutEmStep
    γ m0 d m else G.emStep γ m0 d m) + ϑ • m')) ∧ (∀ (R : V) (p : G.Production R), (0 : ℝ) < ((((1 :
    ℝ) - ϑ) • bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) + ϑ • m') R p → (0 : ℝ) <
    (G.cutIf cut).repricedOutput γ ((((1 : ℝ) - ϑ) • bif cut then G.cutEmStep γ m0 d m else
        G.emStep
    γ m0 d m) + ϑ • m') R p) ∧ G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ ((((1 : ℝ)
    - ϑ) • bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) + ϑ • m')) :=
  ⟨G.isGatedClosedShare_mix_arm_emStep s γ hadm cut m0 hm0 d hm h0 h1 hm' h,
    G.repricedOutput_pricing_of_isGatedClosedShare hadm cut
      (G.isGatedClosedShare_mix_arm_emStep s γ hadm cut m0 hm0 d hm h0 h1 hm' h)⟩

end Rounds

end Skeleton

end PricedGrammars
