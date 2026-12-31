/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Pricing.GatedShare
import PricedGrammars.Classical.InformationTheory.Gibbs
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CountConditionsClosest
import PricedGrammars.Estimation.CountDivergenceProjection
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Estimation.MergeBack
import PricedGrammars.Estimation.RepricedLawCounts
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.StructureChange.RefinementForgetting

/-!
# Moment matching and the Pythagorean identity of the maximisation step

At an admissible grammar `G` with start `s` and charge `γ`, on either arm (the full skeleton or its
cut skeleton), let `μ` be a probability law on the derivations from `s` with finite mean size, and
let `P⁺` be the law at the maximisation step of `μ` (the count-system shares of the expected uses
`N_μ`, base shares `m⁰` a share vector off the rules `μ` visits). This file proves that `P⁺` has
the expected uses of `μ`, so every linear statistic of the uses has the same expectation under
both; that `KL_s(μ ‖ P⁺)` is finite and splits every divergence from `μ` to the law of a gated
closed share vector as `KL_s(μ ‖ P_m) = KL_s(μ ‖ P⁺) + KL_s(P⁺ ‖ P_m)`; that the plug-in estimate
reproduces the weighted mean accumulated statistics of its corpus and, under the data model, is
unbiased for the expected charge at every sample size; and that the count-system shares
of the averaged expected uses of finitely many fitted laws are the maximisation step at their
mixture, with the visit-weighted average rows and the averaged expected charges.

## Main results

* `Skeleton.integral_sum_mul_useCount` — under a law of finite mean size,
  `𝔼 Σ_p f(p)·N_p = Σ_p f(p)·N(p)` for every production function `f`.
* `Skeleton.arm_mStep_moments` — the law at the maximisation step has the expected uses of `μ`
  and the same expectation of every linear statistic of the uses (admissible grammar, either arm).
* `Skeleton.pos_of_discreteRelEntropy_derivationMeasure_ne_top`,
  `Skeleton.discreteRelEntropy_derivationMeasure_ne_top` — for proper subcritical rows `Y`, the
  divergence from `μ` is finite exactly when `Y` is positive on the productions `μ` uses.
* `Skeleton.expectedCountsUnder_derivationMeasure_of_countRatio` — on a grammar, proper
  subcritical rows that are the count ratios of `μ` on the rules it visits reproduce its uses.
* `Skeleton.discreteRelEntropy_derivationMeasure_eq_add_of_countRatio` — the Pythagorean identity
  at count-ratio rows against any proper subcritical rows, with equality of divergences forcing
  equal rows on the visited rules.
* `Skeleton.arm_mStep_pythagorean` — the same at the maximisation step, against the law of every
  gated closed share vector of either arm at every admissible charge.
* `Skeleton.expectedCharge_drawnChart_eq_sum_drawnUses` — the expected accumulated `f` of the
  law at a share vector is `Σ_p f(p)·t^m_s(p)`.
* `Skeleton.isProbabilityMeasure_sum_smul`, `Skeleton.hasFiniteMeanSize_sum_smul` — finite
  mixtures of laws.
* `Skeleton.countSystemShares_mixture_theory` — the average of fitted laws.
* `Skeleton.arm_plugIn_eq_arm_mStep`, `Skeleton.expectedCharge_arm_plugIn`,
  `Skeleton.arm_plugIn_meanAccumulatedCharge` — the plug-in as a maximisation step; its expected
  accumulated statistics are the corpus's weighted means; unbiasedness under the data model.

## Modeling decisions

* **Nothing is installed but shares.** The maximisation step, the plug-in and the average of fitted
  laws are share vectors computed from counts by the count system and the share map; every law
  here is the pricing output of a share vector (`Skeleton.repricedMeasure`,
  `Skeleton.cutRepricedMeasure`, `Skeleton.shareLaw`), or the measure `μ` read, or a finite mixture
  `Σ_k fr_k • P_k` of such laws, which is a measure and not the law of a grammar.
* **Divergences in `ℝ≥0∞`.** `KL_s` is `InformationTheory.discreteRelEntropy`; the identity is
  read in `[0, ∞]`, so a competitor masking a production the step uses sits at `⊤` on both sides.
* **Expected uses in `ℝ`.** `Skeleton.expectedCountsUnder` reads the lower integral of the use
  counts by `toReal`; finite mean size makes it exact.
* **Expected accumulated statistics** of rows are `Skeleton.expectedCharge`, the Neumann solve,
  at any production function; the accumulated charge of a derivation is read at positive charges.
* **Arms.** Statements on the arm flag read the library's `bif` forms of the laws, the maximisation
  steps and the plug-in estimates.

## Scope

Admissibility of the grammar is assumed in the statements on either arm, and of the competitor's
charge in the Pythagorean identity; `Skeleton.integral_sum_mul_useCount`, the statements on the rows
of a law, `Skeleton.isProbabilityMeasure_sum_smul` and `Skeleton.hasFiniteMeanSize_sum_smul` do not
assume it; the competitors are laws of gated closed share vectors (and, at the level of rows, proper
subcritical rows). The uniqueness clause fixes the rows only on the rules `μ` visits. The plug-in
statements need a nonempty corpus; the data-model statement is unbiasedness at every sample size
`n ≥ 1` with unit weights, not a rate. The average of fitted laws is stated for laws of strictly
positive share vectors at admissible charges with strictly positive proportions; the positivity of
the charge `γ'` in its last clause is not used.

## Tags

maximisation step, moment matching, Pythagorean identity, relative entropy, plug-in, mixture
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **The expected value of a linear statistic of the uses** under a law of finite mean size:
`𝔼_ν Σ_p f(p)·N_p = Σ_p f(p)·N_ν(p)`. -/
theorem integral_sum_mul_useCount (ν : Measure (G.Derivation s)) (hν : G.HasFiniteMeanSize ν)
    (f : G.ProdFun) :
    ∫ τ, (∑ a : Σ T, G.Production T, f a.1 a.2 * (τ.useCount a : ℝ)) ∂ν =
      ∑ a : Σ T, G.Production T, f a.1 a.2 * G.expectedCountsUnder ν a.1 a.2 := by
  have hint : ∀ a : Σ T, G.Production T, Integrable (fun τ => (τ.useCount a : ℝ)) ν := fun a =>
    integrable_useCount_of_hasFiniteMeanSize hν a.1 a.2
  rw [integral_finsetSum _ fun a _ => (hint a).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul]
  congr 1
  exact integral_useCount_eq_expectedCountsUnder ν a.1 a.2

/-- **The maximisation step matches the moments of the law it reads**, on either arm, at an
admissible grammar: for a probability law `μ` of finite mean size, the law at the maximisation step
has the expected uses of `μ`, hence the same expectation of every linear statistic of the uses. Here
`m0` is a share vector. -/
theorem arm_mStep_moments (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ] (hμ : G.HasFiniteMeanSize μ) :
    G.expectedCountsUnder (bif cut then
        G.cutRepricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s else
        G.repricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s) =
      G.expectedCountsUnder μ ∧
    ∀ f : G.ProdFun,
      ∫ τ, (∑ a : Σ T, G.Production T, f a.1 a.2 * (τ.useCount a : ℝ))
          ∂(bif cut then
            G.cutRepricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s else
            G.repricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s) =
        ∫ τ, (∑ a : Σ T, G.Production T, f a.1 a.2 * (τ.useCount a : ℝ)) ∂μ := by
  have hN : G.expectedCountsUnder (bif cut then
        G.cutRepricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s else
        G.repricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s) =
      G.expectedCountsUnder μ := by
    have hc : (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) =
        (G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder μ) := by
      cases cut <;> rfl
    rw [hc]
    exact expectedCountsUnder_arm_repricedMeasure_countSystemShares hadm cut hm0
      (conservesFlow_expectedCountsUnder μ hμ)
      (isAnchored_expectedCountsUnder μ hμ)
  refine ⟨hN, fun f => ?_⟩
  obtain ⟨hP, hPf⟩ := arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut
    (isGatedClosedShare_mStep G s γ hadm cut hm0 μ hμ)
  exact (integral_sum_mul_useCount _ hPf f).trans
    (hN ▸ (integral_sum_mul_useCount μ hμ f).symm)


open InformationTheory in
/-- **Finite divergence forces positive rows on the used productions**: if a probability law `μ`
of finite mean size is at finite divergence from the law of proper subcritical rows `Y`, then `Y`
is positive on every production `μ` uses in expectation. -/
theorem pos_of_discreteRelEntropy_derivationMeasure_ne_top (μ : Measure (G.Derivation s))
    [IsProbabilityMeasure μ] (hμ : G.HasFiniteMeanSize μ) {Y : G.ProdFun}
    (hY : G.IsProperLaw Y) (hYsub : G.IsSubcriticalLaw Y)
    (htop : discreteRelEntropy μ (G.derivationMeasure Y hY s) ≠ ⊤) (T : V)
    (p : G.Production T) (hU : 0 < G.expectedCountsUnder μ T p) : 0 < Y T p := by
  have hsum := hasSum_toReal_mul_useCount μ p (lintegral_derivProductionCount_ne_top μ hμ p)
  obtain ⟨τ, hτ⟩ : ∃ τ, 0 < (μ {τ}).toReal * (τ.useCount ⟨T, p⟩ : ℝ) := by
    by_contra h
    push Not at h
    exact hU.ne' (hsum.unique (hasSum_zero.congr_fun fun τ =>
      le_antisymm (h τ) (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))))
  have hμτ : 0 < (μ {τ}).toReal := pos_of_mul_pos_left hτ (Nat.cast_nonneg _)
  have huse : 0 < τ.useCount ⟨T, p⟩ := by
    exact_mod_cast pos_of_mul_pos_right hτ ENNReal.toReal_nonneg
  by_contra hP
  have hP0 : Y T p = 0 := le_antisymm (not_lt.1 hP) (hY.1 T p)
  have hprob : τ.prob Y = 0 := by
    rw [Derivation.prob_eq_prod_pow_useCount]
    exact Finset.prod_eq_zero (Finset.mem_univ T) (Finset.prod_eq_zero (Finset.mem_univ p)
      (by rw [hP0]; exact zero_pow huse.ne'))
  apply htop
  rw [discreteRelEntropy_eq]
  refine discDiv_eq_top_of_ne_zero_of_eq_zero _ _ τ ?_ (measure_ne_top _ _) ?_
  · exact (ENNReal.toReal_pos_iff.1 hμτ).1.ne'
  · rw [RootConditioning.derivationMeasure_singleton G hY hYsub, hprob, ENNReal.ofReal_zero]

open InformationTheory in
/-- **Positive rows on the used productions give finite divergence**: a probability law `μ` of
finite mean size is at finite divergence from the law of proper subcritical rows `Y` positive on
every production `μ` uses in expectation. -/
theorem discreteRelEntropy_derivationMeasure_ne_top (μ : Measure (G.Derivation s))
    [IsProbabilityMeasure μ] (hμ : G.HasFiniteMeanSize μ) {Y : G.ProdFun}
    (hY : G.IsProperLaw Y) (hYsub : G.IsSubcriticalLaw Y)
    (hYpos : ∀ T (p : G.Production T), 0 < G.expectedCountsUnder μ T p → 0 < Y T p) :
    discreteRelEntropy μ (G.derivationMeasure Y hY s) ≠ ⊤ := by
  set U := G.expectedCountsUnder μ with hUdef
  have hsum : ∀ T (p : G.Production T),
      HasSum (fun τ => (μ {τ}).toReal * (τ.useCount ⟨T, p⟩ : ℝ)) (U T p) := fun T p =>
    hasSum_toReal_mul_useCount μ p (lintegral_derivProductionCount_ne_top μ hμ p)
  have hused : ∀ τ : G.Derivation s, 0 < (μ {τ}).toReal →
      ∀ T (p : G.Production T), 0 < τ.useCount ⟨T, p⟩ → 0 < U T p := fun τ hτ T p hc =>
    lt_of_lt_of_le (mul_pos hτ (by exact_mod_cast hc))
      (le_hasSum (hsum T p) τ fun σ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
  set w : G.ProdFun := fun T p => -Real.log (Y T p) with hwdef
  have hle : ∀ T (p : G.Production T), Y T p ≤ 1 := fun T p => by
    rw [← hY.2 T]
    exact Finset.single_le_sum (fun q _ => hY.1 T q) (Finset.mem_univ p)
  have hw : ∀ T (p : G.Production T), 0 ≤ w T p := fun T p =>
    neg_nonneg.2 (Real.log_nonpos (hY.1 T p) (hle T p))
  set L : G.Derivation s → ℝ := fun τ =>
    ∑ T, ∑ p : G.Production T, (τ.useCount ⟨T, p⟩ : ℝ) * w T p with hLdef
  have hL0 : ∀ τ, 0 ≤ L τ := fun τ => Finset.sum_nonneg fun T _ =>
    Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (hw T p)
  have hxL : HasSum (fun τ : G.Derivation s => (μ {τ}).toReal * L τ)
      (∑ T, ∑ p : G.Production T, U T p * w T p) := by
    have h := hasSum_sum fun T (_ : T ∈ Finset.univ) =>
      hasSum_sum fun p (_ : p ∈ Finset.univ) => (hsum T p).mul_right (w T p)
    refine h.congr_fun fun τ => ?_
    simp only [hLdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun p _ => by ring
  have hterm : ∀ τ : G.Derivation s,
      klTerm (μ {τ}).toReal ((G.derivationMeasure Y hY s) {τ}).toReal ≤
        ENNReal.ofReal ((μ {τ}).toReal * L τ) + ENNReal.ofReal (τ.prob Y) := by
    intro τ
    rw [RootConditioning.derivationMeasure_singleton G hY hYsub,
      ENNReal.toReal_ofReal (Derivation.prob_nonneg hY.1 τ)]
    set a := (μ {τ}).toReal with ha
    rcases (ENNReal.toReal_nonneg : 0 ≤ (μ {τ}).toReal).eq_or_lt with h0 | hpos
    · rw [← ha] at h0
      rw [klTerm_of_nonpos h0.ge]
      exact le_add_self
    · rw [← ha] at hpos
      have hupos : ∀ T (p : G.Production T), 0 < τ.useCount ⟨T, p⟩ → 0 < Y T p :=
        fun T p hc => hYpos T p (hused τ hpos T p hc)
      have hb : 0 < τ.prob Y := Derivation.prob_pos_of_useCount hupos
      have hlog : Real.log (τ.prob Y) = -L τ := by
        rw [Derivation.log_prob_eq_sum hupos, hLdef, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun T _ => by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun p _ => by rw [hwdef]; ring
      have ha1 : a ≤ 1 := by
        rw [ha]
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := {τ}))
      rw [klTerm, if_neg (not_le.2 hpos), if_neg (not_le.2 hb)]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      have hal : a * Real.log a ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le ha1)
      rw [Real.log_div hpos.ne' hb.ne', hlog]
      nlinarith
  rw [discreteRelEntropy_eq, discDiv]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
  rw [ENNReal.tsum_add]
  refine ENNReal.add_ne_top.2 ⟨?_, ne_top_of_le_ne_top ENNReal.one_ne_top
    (tsum_ofReal_prob_le_one hY s)⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun τ => mul_nonneg ENNReal.toReal_nonneg (hL0 τ))
    hxL.summable]
  exact ENNReal.ofReal_ne_top

/-- **The law of count-ratio rows reproduces the expected uses**: for a probability law `μ` of
finite mean size on a grammar and proper subcritical rows `Q` that are the count ratios
`N_μ(p)/N_μ(R)` on every rule `μ` visits, the law of `Q` has the expected uses of `μ`. -/
theorem expectedCountsUnder_derivationMeasure_of_countRatio
    (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ] (hμ : G.HasFiniteMeanSize μ)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hQsub : G.IsSubcriticalLaw Q)
    (h₁ : ∀ R (p : G.Production R), 0 < G.ruleMass (G.expectedCountsUnder μ) R →
      Q R p = G.expectedCountsUnder μ R p / G.ruleMass (G.expectedCountsUnder μ) R) :
    G.expectedCountsUnder (G.derivationMeasure Q hQ s) = G.expectedCountsUnder μ := by
  set U := G.expectedCountsUnder μ with hUdef
  have hUnn : ∀ R (p : G.Production R), 0 ≤ U R p := fun _ _ => ENNReal.toReal_nonneg
  have hUQ : ∀ R (p : G.Production R), U R p = G.ruleMass U R * Q R p := fun R p => by
    have hm : 0 ≤ G.ruleMass U R := by
      rw [ruleMass_apply]; exact Finset.sum_nonneg fun q _ => hUnn R q
    rcases hm.eq_or_lt with h0 | h
    · have hz : U R p = 0 := by
        rw [ruleMass_apply] at h0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hUnn R q).1 h0.symm p
          (Finset.mem_univ p)
      rw [hz, ← h0, zero_mul]
    · rw [h₁ R p h, mul_div_cancel₀ _ h.ne']
  funext R p
  have h := lintegral_useCount_of_conservesFlow hQ hQsub s
    (conservesFlow_expectedCountsUnder μ hμ) hUQ R p
  simp_rw [VisitationNeumann.useCount_cast] at h
  rw [expectedCountsUnder_apply, h, ENNReal.toReal_ofReal (hUnn R p)]

open InformationTheory in
/-- **The Pythagorean identity at the count-ratio rows.** For a probability law `μ` of finite mean
size on a grammar, proper subcritical rows `Q` that are the count ratios of `μ` on every
rule `μ` visits, and any proper subcritical rows `Y`:
`KL_s(μ ‖ P_Y) = KL_s(μ ‖ P_Q) + KL_s(P_Q ‖ P_Y)` in `[0, ∞]`, with `KL_s(μ ‖ P_Q)` finite; and a
`Y` at the same divergence from `μ` as `Q` has the rows of `Q` on every rule `μ` visits. -/
theorem discreteRelEntropy_derivationMeasure_eq_add_of_countRatio
    (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ] (hμ : G.HasFiniteMeanSize μ)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hQsub : G.IsSubcriticalLaw Q)
    (h₁ : ∀ R (p : G.Production R), 0 < G.ruleMass (G.expectedCountsUnder μ) R →
      Q R p = G.expectedCountsUnder μ R p / G.ruleMass (G.expectedCountsUnder μ) R)
    {Y : G.ProdFun} (hY : G.IsProperLaw Y) (hYsub : G.IsSubcriticalLaw Y) :
    discreteRelEntropy μ (G.derivationMeasure Q hQ s) ≠ ⊤ ∧
    discreteRelEntropy μ (G.derivationMeasure Y hY s) =
      discreteRelEntropy μ (G.derivationMeasure Q hQ s) +
        discreteRelEntropy (G.derivationMeasure Q hQ s) (G.derivationMeasure Y hY s) ∧
    (discreteRelEntropy μ (G.derivationMeasure Y hY s) =
        discreteRelEntropy μ (G.derivationMeasure Q hQ s) →
      ∀ R, 0 < G.ruleMass (G.expectedCountsUnder μ) R → ∀ p : G.Production R,
        Y R p = Q R p) := by
  set U := G.expectedCountsUnder μ with hUdef
  have hUnn : ∀ R (p : G.Production R), 0 ≤ U R p := fun _ _ => ENNReal.toReal_nonneg
  have hmass : ∀ R (p : G.Production R), 0 < U R p → 0 < G.ruleMass U R := fun R p h =>
    lt_of_lt_of_le h (Finset.single_le_sum (fun q _ => hUnn R q) (Finset.mem_univ p))
  have hQpos : ∀ T (p : G.Production T), 0 < U T p → 0 < Q T p := fun T p h => by
    rw [h₁ T p (hmass T p h)]
    exact div_pos h (hmass T p h)
  set PQ := G.derivationMeasure Q hQ s with hPQ
  set PY := G.derivationMeasure Y hY s with hPY
  have := isProbabilityMeasure_derivationMeasure hQ hQsub s
  have := isProbabilityMeasure_derivationMeasure hY hYsub s
  have hPQf : G.HasFiniteMeanSize PQ := hasFiniteMeanSize_derivationMeasure hQ hQsub
  have hNQ : G.expectedCountsUnder PQ = U :=
    expectedCountsUnder_derivationMeasure_of_countRatio μ hμ hQ hQsub h₁
  have hfin : discreteRelEntropy μ PQ ≠ ⊤ :=
    discreteRelEntropy_derivationMeasure_ne_top μ hμ hQ hQsub hQpos
  have hQsing : ∀ τ : G.Derivation s, PQ {τ} = ENNReal.ofReal (τ.prob Q) := fun τ =>
    RootConditioning.derivationMeasure_singleton G hQ hQsub τ
  have hQone : ∑' τ : G.Derivation s, τ.prob Q = 1 := by
    have h1 := ProbabilityTheory.Occupancy.tsum_measure_singleton PQ
    have h := ENNReal.hasSum_toReal (h1.symm ▸ ENNReal.one_ne_top)
    rw [← ENNReal.tsum_toReal_eq fun τ => measure_ne_top _ _, h1, ENNReal.toReal_one] at h
    exact (h.congr_fun fun τ => by
      rw [hQsing, ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ)]).tsum_eq
  have hKLQ : discreteRelEntropy μ PQ =
      discDiv (fun τ => μ {τ}) (fun τ => ENNReal.ofReal (τ.prob Q)) := by
    rw [discreteRelEntropy_eq]
    congr 1
    funext τ
    exact hQsing τ
  have hKLQQ : discDiv (fun τ => PQ {τ}) (fun τ => ENNReal.ofReal (τ.prob Q)) = 0 := by
    simp_rw [← hQsing]
    exact discDiv_self_eq_zero _
  by_cases hpos : ∀ T (p : G.Production T), 0 < U T p → 0 < Y T p
  · have hnn : 0 ≤ ∑ T, ∑ p : G.Production T,
        U T p * (Real.log (Q T p) - Real.log (Y T p)) := Finset.sum_nonneg fun T _ => by
      have hrow : ∑ p : G.Production T, U T p * (Real.log (Q T p) - Real.log (Y T p)) =
          ∑ p : G.Production T, U T p * (Real.log (U T p / ∑ j, U T j) - Real.log (Y T p)) :=
        Finset.sum_congr rfl fun p _ => by
          rcases (hUnn T p).eq_or_lt with h0 | h
          · rw [← h0, zero_mul, zero_mul]
          · rw [h₁ T p (hmass T p h)]
            rfl
      have hrow1 : ∑ p : G.Production T, Y T p ≤ 1 := by
        exact (hY.2 T).le
      rw [hrow]
      exact Real.sum_mul_log_div_sum_sub_log_nonneg (hY.1 T) hrow1 (hUnn T) (hpos T)
    have e1 := discreteRelEntropy_derivationMeasure_eq_add_of_pos μ hμ hY hYsub hQ hpos hQpos hnn
    have e2 := discreteRelEntropy_derivationMeasure_eq_add_of_pos PQ hPQf hY hYsub hQ
      (by rw [hNQ]; exact hpos) (by rw [hNQ]; exact hQpos) (by rw [hNQ]; exact hnn)
    rw [hNQ, hKLQQ, zero_add, hQone, sub_self, ENNReal.ofReal_zero, add_zero] at e2
    rw [hQone, sub_self, ENNReal.ofReal_zero, add_zero, ← hKLQ, ← e2] at e1
    refine ⟨hfin, e1, fun heq R hR p => ?_⟩
    have h0 : discreteRelEntropy PQ PY = 0 := by
      rw [heq] at e1
      exact (ENNReal.add_right_inj hfin).1 (e1.symm.trans (add_zero _).symm)
    have hsing : PQ = PY := by
      refine Measure.ext_of_singleton fun τ => ?_
      rw [discreteRelEntropy_eq, discDiv, ENNReal.tsum_eq_zero] at h0
      have h := (klTerm_eq_zero_iff ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 (h0 τ)
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h
    have hNY : G.expectedCountsUnder PY = U := by rw [← hsing]; exact hNQ
    rw [hPY, expectedCountsUnder_derivationMeasure hY hYsub s] at hNY
    have hv : ∀ q : G.Production R, U R q = G.treeLawVisitation Y s R * Y R q := fun q =>
      (congrFun (congrFun hNY R) q).symm
    have hRm : G.ruleMass U R = G.treeLawVisitation Y s R := by
      rw [ruleMass_apply]
      simp_rw [hv]
      rw [← Finset.mul_sum, hY.2 R, mul_one]
    rw [h₁ R p hR, hv p, hRm, mul_div_cancel_left₀ _ (hRm ▸ hR).ne']
  · push Not at hpos
    obtain ⟨T, p, hU, hYp⟩ := hpos
    have htop1 : discreteRelEntropy μ PY = ⊤ := by
      by_contra h
      exact (not_lt.2 hYp) (pos_of_discreteRelEntropy_derivationMeasure_ne_top μ hμ hY hYsub h
        T p hU)
    have htop2 : discreteRelEntropy PQ PY = ⊤ := by
      by_contra h
      exact (not_lt.2 hYp) (pos_of_discreteRelEntropy_derivationMeasure_ne_top PQ hPQf hY hYsub h
        T p (by rw [hNQ]; exact hU))
    refine ⟨hfin, by rw [htop1, htop2, add_top], fun heq => ?_⟩
    rw [htop1] at heq
    exact absurd heq.symm hfin

open InformationTheory in
/-- **The maximisation step is the closest gated pricing, with a Pythagorean identity**, on
either arm, at an admissible grammar. For a probability law `μ` of finite mean size, let `P⁺` be
the law at the maximisation step of `μ` (base shares `m⁰` a share vector). Then `KL_s(μ ‖ P⁺)` is
finite, and for every gated closed share vector `m` of either arm at every admissible charge `γ'`,
with law `P_m`: `KL_s(μ ‖ P_m) = KL_s(μ ‖ P⁺) + KL_s(P⁺ ‖ P_m)` in `[0, ∞]`; a competitor at the
divergence of `P⁺` has the output rows of the maximisation step on every rule `μ` visits. -/
theorem arm_mStep_pythagorean (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (μ : Measure (G.Derivation s)) [IsProbabilityMeasure μ] (hμ : G.HasFiniteMeanSize μ) :
    discreteRelEntropy μ (bif cut then
        G.cutRepricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s else
        G.repricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s) ≠ ⊤ ∧
    ∀ (cut' : Bool) (γ' : G.ProdFun), G.IsAdmissibleGrammar s γ' →
      ∀ m : G.ProdFun, (G.cutIf cut').IsGatedClosedShare m →
        discreteRelEntropy μ (bif cut' then G.cutRepricedMeasure γ' m s else
            G.repricedMeasure γ' m s) =
          discreteRelEntropy μ (bif cut then
              G.cutRepricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s else
              G.repricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s) +
            discreteRelEntropy (bif cut then
              G.cutRepricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s else
              G.repricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s)
              (bif cut' then G.cutRepricedMeasure γ' m s else G.repricedMeasure γ' m s) ∧
        (discreteRelEntropy μ (bif cut' then G.cutRepricedMeasure γ' m s else
              G.repricedMeasure γ' m s) =
            discreteRelEntropy μ (bif cut then
              G.cutRepricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s else
              G.repricedMeasure γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) s) →
          ∀ R, 0 < G.ruleMass (G.expectedCountsUnder μ) R → ∀ p : G.Production R,
            (G.cutIf cut').repricedOutput γ' m R p =
              (G.cutIf cut).repricedOutput γ
                (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) R p) := by
  have hg := isGatedClosedShare_mStep G s γ hadm cut hm0 μ hμ
  obtain ⟨hQ, hQsub, -, hrows⟩ := exists_rowsMeasure_repricedOutput_eq_derivationMeasure G hadm
    cut hg
  erw [(arm_repricedMeasure_eq_rowsMeasure G cut γ _ s).trans hrows]
  have hQ₁ : ∀ R (p : G.Production R), 0 < G.ruleMass (G.expectedCountsUnder μ) R → _ :=
    fun R p hR => repricedOutput_mStep G s γ hadm cut hm0 μ hμ R hR p
  refine ⟨(discreteRelEntropy_derivationMeasure_eq_add_of_countRatio μ hμ hQ hQsub
    hQ₁ hQ hQsub).1, fun cut' γ' hadm' m hm => ?_⟩
  obtain ⟨hY, hYsub, -, hrowsY⟩ := exists_rowsMeasure_repricedOutput_eq_derivationMeasure G hadm'
    cut' hm
  rw [(arm_repricedMeasure_eq_rowsMeasure G cut' γ' m s).trans hrowsY]
  exact (discreteRelEntropy_derivationMeasure_eq_add_of_countRatio μ hμ hQ hQsub
    hQ₁ hY hYsub).2

/-- **The expected charge of the law at a share vector reads its expected uses**, on
either arm, at an admissible grammar: for every production function `f`,
`Γ̄^f_{P_m}(s) = Σ_p f(p)·t^m_s(p)`. -/
theorem expectedCharge_drawnChart_eq_sum_drawnUses {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    (f : G.ProdFun) :
    G.expectedCharge f (G.drawnChart cut γ m) s =
      ∑ a : Σ T, G.Production T, f a.1 a.2 * G.drawnUses cut γ m s a.1 a.2 := by
  obtain ⟨hQ, -, hQsub⟩ := drawnChart_safe hadm cut hm
  obtain ⟨hP, hPf⟩ := (anchoredFlow_instances G s γ hadm cut).2.2.1 m hm
  rw [expectedCharge_eq_integral_pathStat hQ hQsub f s, ← shareLaw_of_isProperLaw _ _ _ _ _ hQ]
  simp_rw [pathStat_eq_sum_useCount, mul_comm _ (f _ _)]
  rw [integral_sum_mul_useCount _ hPf f, expectedCountsUnder_shareLaw hadm cut hm]

omit [DecidableEq V] in
/-- A finite mixture of probability laws with nonnegative proportions summing to one is a
probability law. -/
theorem isProbabilityMeasure_sum_smul {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1) (ν : ι → Measure (G.Derivation s))
    (hν : ∀ i ∈ S, IsProbabilityMeasure (ν i)) :
    IsProbabilityMeasure (∑ i ∈ S, ENNReal.ofReal (w i) • ν i) := by
  constructor
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [Measure.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i hi => by rw [(hν i hi).measure_univ, mul_one],
    ← ENNReal.ofReal_sum_of_nonneg hw, hw1, ENNReal.ofReal_one]

omit [DecidableEq V] in
/-- A finite mixture of laws of finite mean size has finite mean size. -/
theorem hasFiniteMeanSize_sum_smul {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (ν : ι → Measure (G.Derivation s)) (hν : ∀ i ∈ S, G.HasFiniteMeanSize (ν i)) :
    G.HasFiniteMeanSize (∑ i ∈ S, ENNReal.ofReal (w i) • ν i) := by
  unfold HasFiniteMeanSize
  rw [lintegral_finsetSum_measure]
  refine (ENNReal.sum_lt_top.2 fun i hi => ?_).ne
  rw [lintegral_smul_measure]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 (hν i hi))

/-- **The average of fitted laws** on an admissible grammar. For laws `P_k` at admissible charges
`γ_k` and share vectors `m_k` (arms `cut_k`) and proportions `fr_k > 0` summing to one, the
averaged expected uses `N = Σ_k fr_k·t^{P_k}_s` conserve flow with root mass `𝟙_s`; the mixture
`Σ_k fr_k P_k` is a probability law of finite mean size; and at every admissible charge `γ` and
base shares `m⁰` a share vector, on either arm, the count-system shares of `N` are the
maximisation step at the mixture, their drawn rows are `Σ_k fr_k v_k(R) P_k(p|R) / Σ_k fr_k v_k(R)`,
and their expected charge at every positive charge `γ'` is `Σ_k fr_k Γ̄^{γ'}_{P_k}(s)`.
-/
theorem countSystemShares_mixture_theory (G : Skeleton V) (s : V) (K : ℕ) (fr : Fin K → ℝ)
    (hfr : ∀ k, 0 < fr k) (hfr1 : ∑ k, fr k = 1) (cuts : Fin K → Bool)
    (γs ms : Fin K → G.ProdFun) (hγs : ∀ k, G.IsAdmissibleGrammar s (γs k))
    (hms : ∀ k, G.IsShareVector (ms k)) :
    G.ConservesFlow (fun R p => ∑ k, fr k * G.drawnUses (cuts k) (γs k) (ms k) s R p)
        (Pi.single s 1) ∧
    IsProbabilityMeasure (∑ k, ENNReal.ofReal (fr k) • G.shareLaw (cuts k) (γs k) (ms k) s) ∧
    G.HasFiniteMeanSize (∑ k, ENNReal.ofReal (fr k) • G.shareLaw (cuts k) (γs k) (ms k) s) ∧
    ∀ (cut : Bool) (γ m0 : G.ProdFun), G.IsAdmissibleGrammar s γ → G.IsShareVector m0 →
      (G.cutIf cut).countSystemShares γ m0
          (fun R p => ∑ k, fr k * G.drawnUses (cuts k) (γs k) (ms k) s R p) =
        (bif cut then
          G.cutMStep γ m0 (∑ k, ENNReal.ofReal (fr k) • G.shareLaw (cuts k) (γs k) (ms k) s) else
          G.mStep γ m0 (∑ k, ENNReal.ofReal (fr k) • G.shareLaw (cuts k) (γs k) (ms k) s)) ∧
      (∀ R (p : G.Production R),
        G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0
            (fun R p => ∑ k, fr k * G.drawnUses (cuts k) (γs k) (ms k) s R p)) R p =
          (∑ k, fr k * G.treeLawVisitation (G.drawnChart (cuts k) (γs k) (ms k)) s R *
              G.drawnChart (cuts k) (γs k) (ms k) R p) /
            ∑ k, fr k * G.treeLawVisitation (G.drawnChart (cuts k) (γs k) (ms k)) s R) ∧
      ∀ γ' : G.ProdFun, G.IsPositiveCharge γ' →
        G.expectedCharge γ' (G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0
            (fun R p => ∑ k, fr k * G.drawnUses (cuts k) (γs k) (ms k) s R p))) s =
          ∑ k, fr k * G.expectedCharge γ' (G.drawnChart (cuts k) (γs k) (ms k)) s := by
  set N : G.ProdFun := fun R p => ∑ k, fr k * G.drawnUses (cuts k) (γs k) (ms k) s R p with hNdef
  set μ := ∑ k, ENNReal.ofReal (fr k) • G.shareLaw (cuts k) (γs k) (ms k) s with hμdef
  have hinst : ∀ k, IsProbabilityMeasure (G.shareLaw (cuts k) (γs k) (ms k) s) ∧
      G.HasFiniteMeanSize (G.shareLaw (cuts k) (γs k) (ms k) s) := fun k =>
    (anchoredFlow_instances G s (γs k) (hγs k) (cuts k)).2.2.1 (ms k) (hms k)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_sum_smul _ fr
    (fun k _ => (hfr k).le) hfr1 _ fun k _ => (hinst k).1
  have hfin : G.HasFiniteMeanSize μ := hasFiniteMeanSize_sum_smul _ fr _ fun k _ => (hinst k).2
  have hK : Nonempty (Fin K) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hfr1
    exact zero_ne_one hfr1
  obtain ⟨k₀⟩ := hK
  have hNμ : G.expectedCountsUnder μ = N := by
    funext R p
    rw [hμdef, expectedCountsUnder_sum_smul _ fr (fun k _ => (hfr k).le) _
      (fun k _ => (hinst k).2) R p]
    exact Finset.sum_congr rfl fun k _ => by
      rw [expectedCountsUnder_shareLaw (hγs k) (cuts k) (hms k)]
  have hflow : G.ConservesFlow N (Pi.single s 1) :=
    hNμ ▸ conservesFlow_expectedCountsUnder μ hfin
  have hanch : G.IsAnchored N (Pi.single s 1) := hNμ ▸ isAnchored_expectedCountsUnder μ hfin
  refine ⟨hflow, hprob, hfin, fun cut γ m0 hadm hm0 => ?_⟩
  have hdu : ∀ k R (p : G.Production R), 0 < G.drawnUses (cuts k) (γs k) (ms k) s R p :=
    fun k R p => by
      have h := lintegral_useCount_shareLaw_pos (hγs k) (cuts k) (hms k) R p
      rw [lintegral_useCount_shareLaw (hγs k) (cuts k) (hms k) R p] at h
      exact ENNReal.ofReal_pos.1 h
  have hNpos : ∀ R (p : G.Production R), 0 < N R p := fun R p =>
    Finset.sum_pos (fun k _ => mul_pos (hfr k) (hdu k R p)) ⟨k₀, Finset.mem_univ _⟩
  obtain ⟨hC, hCu⟩ := drawnUses_countSystemShares hadm cut hm0 hNpos hflow
  refine ⟨?_, fun R p => ?_, fun γ' _ => ?_⟩
  · change (G.cutIf cut).countSystemShares γ m0 N =
      (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ)
    have hc : (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) =
        (G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder μ) := by
      cases cut <;> rfl
    rw [hc, hNμ]
  · change G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0 N) R p = _
    obtain ⟨p₀⟩ : Nonempty (G.Production R) := Fintype.card_pos_iff.1 (G.n_pos R)
    have hRm : 0 < G.ruleMass N R := by
      rw [ruleMass_apply]
      exact Finset.sum_pos (fun q _ => hNpos R q) ⟨p₀, Finset.mem_univ _⟩
    rw [(countSystemShares_of_anchored hadm cut hm0 hflow hanch).2.2.1 R hRm p, ruleMass_apply]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by rw [drawnUses_apply, mul_assoc]; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [drawnUses_apply, ← mul_assoc, ← Finset.mul_sum]
      rw [(drawnChart_safe (hγs k) (cuts k) (hms k)).1.2 R, mul_one]
      rfl
  · change G.expectedCharge γ' (G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0 N))
      s = _
    rw [expectedCharge_drawnChart_eq_sum_drawnUses hadm cut hC γ', hCu]
    simp_rw [expectedCharge_drawnChart_eq_sum_drawnUses (hγs _) (cuts _) (hms _) γ',
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hNdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The plug-in estimate on either arm is the maximisation step at the posterior mixture of the
exact observations of a nonempty corpus under the law at the base shares (a share vector, at an
admissible grammar). -/
theorem arm_plugIn_eq_arm_mStep (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (c : G.Corpus s) (hc : 0 < c.size) :
    (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0) =
      (bif cut then G.cutMStep γ m0 ((ObservationData.ofCorpus c hc).posteriorMix
          (bif cut then G.cutRepricedMeasure γ m0 s else G.repricedMeasure γ m0 s)) else
        G.mStep γ m0 ((ObservationData.ofCorpus c hc).posteriorMix
          (bif cut then G.cutRepricedMeasure γ m0 s else G.repricedMeasure γ m0 s))) := by
  rw [← arm_emStep_ofCorpus_eq_plugInEstimate G s γ hadm cut m0 c hc m0
    (isFed_arm_of_isShareVector G hadm cut _ hm0)]
  cases cut <;> simp only [cond_true, cond_false] <;> rfl

/-- **The plug-in reproduces every weighted mean accumulated statistic of its corpus**, on either
arm, at an admissible grammar (base shares `m⁰` a share vector): for a nonempty corpus `c` and every
production function `f`, the expected accumulated `f` of the plug-in's pricing output from `s` is
the corpus's weighted mean `Σ_i ω_i Σ_u f(p_u(τ_i)) / Σ_i ω_i`. -/
theorem expectedCharge_arm_plugIn (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (c : G.Corpus s) (hc : 0 < c.size) (f : G.ProdFun) :
    G.expectedCharge f ((G.cutIf cut).repricedOutput γ
        (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0)) s =
      (∑ i, c.weight i * (c.tree i).pathStat f) / ∑ i, c.weight i := by
  have hfed := isFed_arm_of_isShareVector G hadm cut (ObservationData.ofCorpus c hc) hm0
  obtain ⟨hprob, hfinμ⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed G hadm cut
    _ hfed
  have hplug := arm_plugIn_eq_arm_mStep G s γ hadm cut hm0 c hc
  generalize hμ : (ObservationData.ofCorpus c hc).posteriorMix
    (bif cut then G.cutRepricedMeasure γ m0 s else G.repricedMeasure γ m0 s) = μ
    at hprob hfinμ hplug
  have hobs : ∀ i : Fin c.size,
      (bif cut then G.cutRepricedMeasure γ m0 s else G.repricedMeasure γ m0 s) {c.tree i} ≠ 0 :=
    fun i => by
      cases cut
      · exact (hfed.obs_pos i).ne'
      · exact (hfed.obs_pos i).ne'
  have hPg : (G.cutIf cut).IsGatedClosedShare m0 :=
    IsGatedClosedShare.of_pos (G.cutIf_productive cut hadm.productive) hm0.1 hm0.2
  have hPp := (arm_repricedMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut hPg).1
  have hNμ : G.expectedCountsUnder μ = fun R p => c.totalWeight⁻¹ * c.count R p := by
    rw [← hμ]
    exact expectedCountsUnder_posteriorMix_ofCorpus c hc _ hobs
  have hg := isGatedClosedShare_mStep G s γ hadm cut hm0 μ hfinμ
  obtain ⟨hQ, hQsub, -, -⟩ := exists_rowsMeasure_repricedOutput_eq_derivationMeasure G hadm cut hg
  have hQ₁ : ∀ R (p : G.Production R), 0 < G.ruleMass (G.expectedCountsUnder μ) R →
      (G.cutIf cut).repricedOutput γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) R p =
        G.expectedCountsUnder μ R p / G.ruleMass (G.expectedCountsUnder μ) R :=
    fun R p hR => repricedOutput_mStep G s γ hadm cut hm0 μ hfinμ R hR p
  have := isProbabilityMeasure_derivationMeasure hQ hQsub s
  have key : G.expectedCharge f ((G.cutIf cut).repricedOutput γ
      (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ)) s =
      ∑ a : Σ T, G.Production T, f a.1 a.2 * (c.totalWeight⁻¹ * c.count a.1 a.2) := by
    rw [expectedCharge_eq_integral_pathStat hQ hQsub f s]
    simp_rw [pathStat_eq_sum_useCount, mul_comm _ (f _ _)]
    rw [integral_sum_mul_useCount _ (hasFiniteMeanSize_derivationMeasure hQ hQsub) f,
      expectedCountsUnder_derivationMeasure_of_countRatio μ hfinμ hQ hQsub hQ₁, hNμ]
  have hrow : (G.cutIf cut).repricedOutput γ
      (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0) =
      (G.cutIf cut).repricedOutput γ (bif cut then G.cutMStep γ m0 μ else G.mStep γ m0 μ) :=
    congrArg _ hplug
  rw [hrow, key]
  have hcast : ∀ (a : Σ T, G.Production T) (τ : G.Derivation s),
      (DerivationLaw.derivProductionCount G a.2 τ).toReal = (τ.useCount a : ℝ) := fun a τ => by
    rw [← VisitationNeumann.useCount_cast, ENNReal.toReal_natCast]
  simp_rw [Corpus.count_apply, hcast, pathStat_eq_sum_useCount, Corpus.totalWeight,
    div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

/-- **The plug-in reproduces the mean accumulated charge**, on either arm, at an admissible grammar
(base shares `m⁰` a share vector). At every nonempty corpus, the expected charge from
`s` of the plug-in's pricing output at every positive charge `γ'` is the corpus's weighted mean
accumulated charge; and under the data model (independent draws from the law at a share vector
`m⋆`), the expectation of the plug-in's expected charge at `γ` on the first `n ≥ 1`
draws (unit weights) is the expected charge of the drawn rows at `m⋆`. -/
theorem arm_plugIn_meanAccumulatedCharge (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) :
    (∀ (c : G.Corpus s), 0 < c.size → ∀ γ' : G.ProdFun, G.IsPositiveCharge γ' →
      G.expectedCharge γ' ((G.cutIf cut).repricedOutput γ
          (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0)) s =
        (∑ i, c.weight i * (G.accumulatedCharge γ' s (c.tree i)).toReal) / ∑ i, c.weight i) ∧
    ∀ (mstar : G.ProdFun), G.IsShareVector mstar →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (τ : ℕ → Ω → G.Derivation s), G.IsDataSample P τ (G.shareLaw cut γ mstar s) →
        ∀ n : ℕ, 0 < n →
          ∫ ω, G.expectedCharge γ ((G.cutIf cut).repricedOutput γ
              (bif cut then
                (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate
                  γ m0 else
                (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate
                  γ m0)) s ∂P =
            G.expectedCharge γ (G.drawnChart cut γ mstar) s := by
  refine ⟨fun c hc γ' hγ' => ?_, fun mstar hmstar Ω _ P τ hds n hn => ?_⟩
  · rw [expectedCharge_arm_plugIn G s γ hadm cut hm0 c hc γ']
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [accumulatedCharge_eq_ofReal_pathStat G (fun R p => (hγ' R p).le),
      ENNReal.toReal_ofReal (ChargeStatistic.pathStat_nonneg (fun R p => (hγ' R p).le) _)]
  · have hval : ∀ ω, G.expectedCharge γ ((G.cutIf cut).repricedOutput γ
        (bif cut then
          (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate
            γ m0 else
          (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate
            γ m0)) s = (∑ i : Fin n, (τ i ω).pathStat γ) / n := fun ω => by
      rw [expectedCharge_arm_plugIn G s γ hadm cut hm0 _ (by simpa [Corpus.ofSeq] using hn) γ]
      simp only [Corpus.ofSeq, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      exact Finset.card_fin n
    simp_rw [hval]
    obtain ⟨hQ, -, hQsub⟩ := drawnChart_safe hadm cut hmstar
    have hlaw : G.shareLaw cut γ mstar s = G.derivationMeasure _ hQ s :=
      shareLaw_of_isProperLaw _ _ _ _ _ hQ
    have hint := integrable_pathStat_of_isSubcriticalLaw hQ hQsub γ s
    rw [← hlaw] at hint
    have hmeas : AEStronglyMeasurable (fun x : G.Derivation s => x.pathStat γ)
        (G.shareLaw cut γ mstar s) := (measurable_of_countable _).aestronglyMeasurable
    have hi : ∀ i : Fin n, ∫ ω, (τ i ω).pathStat γ ∂P =
        G.expectedCharge γ (G.drawnChart cut γ mstar) s := fun i => by
        rw [expectedCharge_eq_integral_pathStat hQ hQsub γ s, ← hlaw]
        exact (hds.hasLaw i).integral_comp hmeas
    have hii : ∀ i : Fin n, Integrable (fun ω => (τ i ω).pathStat γ) P := fun i => by
      have h := hint
      rw [← (hds.hasLaw i).map_eq] at h
      exact h.comp_aemeasurable (hds.hasLaw i).aemeasurable
    rw [integral_div, integral_finsetSum _ fun i _ => hii i]
    simp_rw [hi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end Skeleton

end PricedGrammars
