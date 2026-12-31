/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Classical.InformationTheory.Gibbs
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.PriorMapEstimate
import PricedGrammars.Estimation.ShareEMCandidateAscent
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Sweep.CutSkeletonLaw

/-!
# Generalised expectation-maximisation in shares: checkable rounds and partial rounds

At an admissible grammar `G` with start `s` and charge `γ`, on either arm (the priced skeleton
`G.cutIf cut`), for observation data and a fed share vector `m` with posterior expected counts
`N_m`, write `Q_m(m') = Π_R Π_{p∈R} P_{m'}(p|R)^{N_m(p)}` for the expected complete-data fit of a
candidate share vector `m'` read through its exponential, `P_{m'}` being the re-priced output of
`m'` (a candidate vanishing at a counted production scores `0`). This module proves:

* **Any candidate that does not lower `Q_m` does not lower the fit.** For every gated closed share
  vector `m'` of the priced skeleton, `Q_m(m) ≤ Q_m(m')` implies `L(m) ≤ L(m')`, and
  contrapositively a fit drop forces a `Q_m` drop.
* **The plain round maximises `Q_m`** over the gated closed share vectors.
* **Checkable share mixtures.** A share mixture `(1−ϑ)m⁺ + ϑm'` of the round passing the check
  `Q_m(m) ≤ Q_m(mixture)` does not lower the fit.
* **Every proper subcritical law is a re-priced output.** On either arm, a proper law on `G` is the
  re-priced output of a gated closed share vector of the priced skeleton exactly when it is
  subcritical; the shares the chart reads off it are such a vector.
* **Partial rounds.** The rows equal to the count ratios on a chosen set `C` of counted rules and to
  `m`'s re-priced output elsewhere do not lower `Q_m` at any rule; they are a re-priced output
  exactly when subcritical; and any gated closed share vector printing them does not lower the fit.

## Main results

* `Skeleton.arm_emLikelihood_le_of_prod_rpow_le` — the candidate ascent.
* `Skeleton.prod_rpow_le_prod_rpow_arm_emStep` — the round maximises `Q_m` (base shares a share
  vector).
* `Skeleton.arm_mStep_theory` — the M-step at a probability law of finite mean size is
  gated closed, maximises the score, and is the unique maximiser keeping the base shares on the
  unvisited rules (admissible grammar, either arm, base shares a share vector).
* `Skeleton.prod_rpow_lt_of_arm_emLikelihood_lt` — a fit drop forces a `Q_m` drop.
* `Skeleton.arm_emLikelihood_le_mix_of_prod_rpow_le` — checked share mixtures ascend (base shares a
  share vector, `ϑ ∈ [0, 1]`, `m'` closed, and `ϑ < 1` or `m'` gated).
* `Skeleton.isGatedClosedShare_chartInv_and_repricedOutput_eq` — on a skeleton
  at a positive charge, the shares the chart reads off a proper subcritical law (zeros allowed) are
  a gated closed share vector whose re-priced output is the law.
* `Skeleton.exists_isGatedClosedShare_cutIf_repricedOutput_eq_iff` — at an admissible
  grammar, on either arm, a proper law on `G` is the re-priced output of a gated closed share
  vector of the priced skeleton iff it is subcritical on `G`.
* `Skeleton.partial_round` — the three clauses of partial rounds, for a set `C` of rules
  with positive posterior rule mass.

## Modeling decisions

* **`Q_m` is read through its exponential**, a product of real powers with `0^0 = 1`, so a rule
  or production with zero count contributes the factor `1` and a candidate missing a counted
  production scores `0`; both readings are monotone images of the logarithmic one.
* **Candidates are gated closed share vectors** of the priced skeleton: closed share vectors whose
  support passes the productivity gate, the domain on which the law at `m'` is defined by pricing.
  Every law here is a pricing output; no row is formed or edited. The partial rows and the count
  ratios are compared as numbers; a candidate share vector printing them is read off them by the
  chart, never installed as a row.
* **Subcriticality is read on `G`**; for nonnegative rows it agrees with the cut skeleton's
  (`Skeleton.isSubcriticalLaw_cutGraph_iff`).

## Scope

The ascent statements are one-sided and say nothing about strictness or rates. The partial-round
clauses take `C` among the rules with positive posterior rule mass, where the count ratio exists. A
damped round can fail the check (`GeneralizedEMWitness.damped_round_fails_check`).
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **Any candidate that does not lower the expected complete-data fit does not lower the fit.**
At an admissible grammar, on either arm, for a fed share vector `m` with posterior counts `N_m`
and a gated closed share vector `m'` of the priced skeleton:
`Π P_m^{N_m} ≤ Π P_{m'}^{N_m}` implies `L(m) ≤ L(m')`. -/
theorem arm_emLikelihood_le_of_prod_rpow_le (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (d : G.ObservationData s) {m m' : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m)
    (hm' : (G.cutIf cut).IsGatedClosedShare m')
    (hle : ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m R p ^ G.expectedCountsUnder
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p ≤
      ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m' R p ^ G.expectedCountsUnder
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p) :
    cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m) ≤
      cond cut (G.cutEmLikelihood γ d m') (G.emLikelihood γ d m') := by
  set N := G.expectedCountsUnder
    (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) with hNdef
  set Q : G.ProdFun := (G.cutIf cut).repricedOutput γ m with hQdef
  set Q' : G.ProdFun := (G.cutIf cut).repricedOutput γ m' with hQ'def
  have hN0 : ∀ R (p : G.Production R), 0 ≤ N R p := fun R p => ENNReal.toReal_nonneg
  obtain ⟨hg, -⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  obtain ⟨hQ, -, -, -⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hg
  obtain ⟨hQ', -, -, -⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hm'
  have hsupp : ∀ R (p : G.Production R), 0 < N R p → 0 < Q R p := fun R p h =>
    arm_repricedOutput_pos_of_expectedCountsUnder_pos hadm cut d hm h
  have hL : 0 < ∏ R, ∏ p : G.Production R, Q R p ^ N R p :=
    Finset.prod_pos fun R _ => Finset.prod_pos fun p _ =>
      Real.rpow_pos_of_pos_imp (hN0 R p) (hsupp R p)
  have hR := hL.trans_le hle
  have hsupp' : ∀ R (p : G.Production R), 0 < N R p → 0 < Q' R p := by
    intro R p hp
    refine (hQ'.1 R p).lt_of_ne fun h0 => ?_
    have hne := Finset.prod_ne_zero_iff.1 hR.ne' R (Finset.mem_univ R)
    refine Finset.prod_ne_zero_iff.1 hne p (Finset.mem_univ p) ?_
    have hz : Q' R p = 0 := h0.symm
    rw [hz, Real.zero_rpow hp.ne']
  obtain ⟨h1, h2, h3⟩ := sum_mul_log_sub_le_log_arm_emLikelihood_sub hadm cut d hm hm' hsupp'
  have hlogprod : ∀ X : G.ProdFun, (∀ R (p : G.Production R), 0 < N R p → 0 < X R p) →
      Real.log (∏ R, ∏ p : G.Production R, X R p ^ N R p) =
        ∑ R, ∑ p : G.Production R, N R p * Real.log (X R p) := by
    intro X hXs
    rw [Real.log_prod fun R _ => (Finset.prod_pos fun p _ =>
      Real.rpow_pos_of_pos_imp (hN0 R p) (hXs R p)).ne']
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Real.log_prod fun p _ => (Real.rpow_pos_of_pos_imp (hN0 R p) (hXs R p)).ne']
    exact Finset.sum_congr rfl fun p _ => Real.log_rpow_of_pos_imp (hN0 R p) (hXs R p)
  have hlog : ∑ R, ∑ p : G.Production R, N R p * Real.log (Q R p) ≤
      ∑ R, ∑ p : G.Production R, N R p * Real.log (Q' R p) := by
    have := Real.log_le_log hL hle
    rwa [hlogprod Q hsupp, hlogprod Q' hsupp'] at this
  have h0 : 0 ≤ ∑ R, ∑ p : G.Production R, N R p * (Real.log (Q' R p) - Real.log (Q R p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  exact (Real.log_le_log_iff h1 h2).1 (by linarith)

/-- **The round maximises the expected complete-data fit** over the gated closed share vectors of
the priced skeleton: at an admissible grammar with base shares a share vector, on either arm, for
a fed `m`, `Π P_{m'}^{N_m} ≤ Π P_{m⁺}^{N_m}`. -/
theorem prod_rpow_le_prod_rpow_arm_emStep (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) (d : G.ObservationData s) {m m' : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m)
    (hm' : (G.cutIf cut).IsGatedClosedShare m') :
    ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m' R p ^ G.expectedCountsUnder
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p ≤
      ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ
          (cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m)) R p ^ G.expectedCountsUnder
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p := by
  obtain ⟨hg, hobs⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  obtain ⟨hQ', -, -, -⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hm'
  obtain ⟨hprob, hfin⟩ :=
    G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d hg hobs
  set q := d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s) with hqdef
  set N := G.expectedCountsUnder q with hNdef
  have hN0 : ∀ R (p : G.Production R), 0 ≤ N R p := fun R p => ENNReal.toReal_nonneg
  have key : ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m' R p ^ N R p ≤
      ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ
        ((G.cutIf cut).countSystemShares γ m0 N) R p ^ N R p := by
    refine (prod_rpow_le_prod_countRatio_rpow hQ' hN0).trans_eq
      (Finset.prod_congr rfl fun R _ => ?_)
    by_cases hR : 0 < G.ruleMass N R
    · exact Finset.prod_congr rfl fun p _ => by
        rw [G.repricedOutput_countSystemShares_expectedCountsUnder s γ hadm cut hm0 q hfin R hR p]
    · have hz : ∀ p : G.Production R, N R p = 0 := by
        intro p
        have hsum : ∑ p, N R p = 0 := le_antisymm (by rw [← ruleMass_apply]; exact not_lt.1 hR)
          (Finset.sum_nonneg fun p _ => hN0 R p)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hN0 R p).1 hsum p (Finset.mem_univ p)
      exact Finset.prod_congr rfl fun p _ => by rw [hz p, Real.rpow_zero, Real.rpow_zero]
  cases cut <;> exact key

/-- **The M-step at a law of finite mean size**, on either arm of an admissible grammar with base
shares a share vector: it is a gated closed share vector priced by its mask (its re-priced output
proper, positive on its support and subcritical), it maximises the expected
complete-data score `Π_R Π_p P_{γ,m}(p|R)^{N_q(p)}` among the gated closed share vectors of the
priced skeleton, and it is the only maximiser keeping the base shares on the rules `q` never
visits. -/
theorem arm_mStep_theory (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun}
    (hm0 : G.IsShareVector m0) (q : Measure (G.Derivation s)) (hq1 : IsProbabilityMeasure q)
    (hq : G.HasFiniteMeanSize q) :
    (G.cutIf cut).IsGatedClosedShare (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q) ∧
    (((G.cutIf cut).maskSub ((G.cutIf cut).supportOf
        (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q)
        (@isGatedClosedShare_mStep _ _ _ G s γ hadm cut m0 hm0 q hq1
          hq).share.isKeptSet_supportMask)).Productive ∧
      ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf
        (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q)
        (@isGatedClosedShare_mStep _ _ _ G s γ hadm cut m0 hm0 q hq1
          hq).share.isKeptSet_supportMask)).IsNonnegFixedPoint
        ((G.cutIf cut).maskCharge γ ((G.cutIf cut).supportOf
          (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q)
          (@isGatedClosedShare_mStep _ _ _ G s γ hadm cut m0 hm0 q hq1
            hq).share.isKeptSet_supportMask))
        ((G.cutIf cut).maskSubShares ((G.cutIf cut).supportOf
          (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q)
          (@isGatedClosedShare_mStep _ _ _ G s γ hadm cut m0 hm0 q hq1
            hq).share.isKeptSet_supportMask)
          ((G.cutIf cut).faceShares (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q)
            (@isGatedClosedShare_mStep _ _ _ G s γ hadm cut m0 hm0 q hq1
              hq).share.isKeptSet_supportMask))
        ((G.cutIf cut).repricedChargedLfp γ
          (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q)) ∧
      G.IsProperLaw ((G.cutIf cut).repricedOutput γ
        (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q)) ∧
      (∀ R (p : G.Production R), 0 < (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q) R p →
        0 < (G.cutIf cut).repricedOutput γ
          (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q) R p) ∧
      G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ
        (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q))) ∧
    (∀ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
      ∏ R, ∏ p : G.Production R,
          (G.cutIf cut).repricedOutput γ m R p ^ G.expectedCountsUnder q R p ≤
        ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ
          (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q) R p ^
            G.expectedCountsUnder q R p) ∧
    ∀ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m →
      (∀ R, ¬ 0 < G.ruleMass (G.expectedCountsUnder q) R →
        ∀ p : G.Production R, m R p = m0 R p) →
      ∏ R, ∏ p : G.Production R,
          (G.cutIf cut).repricedOutput γ m R p ^ G.expectedCountsUnder q R p =
        ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ
          (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q) R p ^
            G.expectedCountsUnder q R p →
      m = bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q := by
  have := hq1
  set N := G.expectedCountsUnder q with hNdef
  have hN : ∀ R (p : G.Production R), 0 ≤ N R p := fun _ _ => ENNReal.toReal_nonneg
  have hmass_pos : ∀ R (p : G.Production R), 0 < N R p → 0 < G.ruleMass N R := fun R p h => by
    rw [ruleMass]
    exact lt_of_lt_of_le h (Finset.single_le_sum (fun q _ => hN R q) (Finset.mem_univ p))
  have hrow : ∀ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ
      (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q) R p ^ N R p =
      ∏ p : G.Production R, (N R p / G.ruleMass N R) ^ N R p := fun R =>
    Finset.prod_congr rfl fun p _ => by
      rcases (hN R p).eq_or_lt with h0 | hpos
      · rw [← h0, Real.rpow_zero, Real.rpow_zero]
      · exact congrArg (fun x => x ^ N R p)
          (repricedOutput_mStep G s γ hadm cut hm0 q hq R (hmass_pos R p hpos) p)
  have hmb : ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ
      (bif cut then G.cutMStep γ m0 q else G.mStep γ m0 q) R p ^ N R p =
      ∏ R, ∏ p : G.Production R, (N R p / G.ruleMass N R) ^ N R p :=
    Finset.prod_congr rfl fun R _ => hrow R
  refine ⟨isGatedClosedShare_mStep G s γ hadm cut hm0 q hq,
    G.repricedOutput_pricing_of_isGatedClosedShare hadm cut
      (isGatedClosedShare_mStep G s γ hadm cut hm0 q hq), fun m hm => ?_,
    fun m hm hzero heq => ?_⟩
  · exact (prod_rpow_le_prod_countRatio_rpow
      (G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hm).2.2.1 hN).trans_eq
      hmb.symm
  · have hb_pos : ∀ R, 0 < ∏ p : G.Production R, (N R p / G.ruleMass N R) ^ N R p := fun R =>
      Finset.prod_pos fun p _ => by
        rcases (hN R p).eq_or_lt with h0 | hpos
        · rw [← h0, Real.rpow_zero]
          exact one_pos
        · exact Real.rpow_pos_of_pos (div_pos hpos (hmass_pos R p hpos)) _
    have hproper := (G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hm).2.2.1
    have hsum1 : ∀ R, ∑ p, (G.cutIf cut).repricedOutput γ m R p = 1 := fun R =>
      hproper.2 R
    have ha_le : ∀ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m R p ^ N R p ≤
        ∏ p : G.Production R, (N R p / G.ruleMass N R) ^ N R p := fun R =>
      prod_rpow_le_prod_rpow_self (hproper.1 R) (hsum1 R).le (hN R)
    have ha_nn : ∀ R, 0 ≤ ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m R p ^ N R p :=
      fun R => Finset.prod_nonneg fun p _ => Real.rpow_nonneg (hproper.1 R p) _
    rw [hmb] at heq
    have hall : ∀ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m R p ^ N R p =
        ∏ p : G.Production R, (N R p / G.ruleMass N R) ^ N R p := by
      by_contra hne
      push Not at hne
      obtain ⟨R₀, hR₀⟩ := hne
      have hlt₀ := lt_of_le_of_ne (ha_le R₀) hR₀
      by_cases hz : ∃ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m R p ^ N R p = 0
      · obtain ⟨R₁, hR₁⟩ := hz
        rw [Finset.prod_eq_zero (Finset.mem_univ R₁) hR₁] at heq
        exact (Finset.prod_pos fun R _ => hb_pos R).ne' heq.symm
      · push Not at hz
        exact (Finset.prod_lt_prod (fun R _ => lt_of_le_of_ne (ha_nn R) (hz R).symm)
          (fun R _ => ha_le R) ⟨R₀, Finset.mem_univ _, hlt₀⟩).ne heq
    refine eq_mStep_of_proportional G s γ hadm cut m0 q hq hm (fun R hR => ?_) hzero
    have hfix := (drawnChart_gated_safe hadm cut hm).2.2.2.2
    have hΓpos := chargedLfp_pos_of_fixedPoint (G := G.cutIf cut)
      (fun T p => hadm.charge_pos T p) ⟨hm.nonneg, hm.share⟩ hfix R
    have hΓ : (G.cutIf cut).repricedChargedLfp γ m = (G.cutIf cut).chargedLfp γ m :=
      repricedChargedLfp_eq (G.cutIf cut) γ m
    have hn : (0 : ℝ) < (G.cutIf cut).n R := by
      exact_mod_cast Nat.pos_of_ne_zero ((G.cutIf cut).n_ne_zero R)
    refine ⟨(G.cutIf cut).n R / (G.ruleMass N R * (G.cutIf cut).chargedLfp γ m R),
      fun p => ?_⟩
    have hx := Real.eq_div_sum_of_prod_rpow_eq (hproper.1 R) (hsum1 R) (hN R) hR (hall R) p
    have hc : (G.cutIf cut).repricedOutput γ m R p =
        m R p * (G.cutIf cut).chargedLfp γ m R / ((G.cutIf cut).n R *
          (G.cutIf cut).prodCharge γ ((G.cutIf cut).chargedLfp γ m) p) :=
      rfl
    have hpc : 0 < (G.cutIf cut).prodCharge γ ((G.cutIf cut).chargedLfp γ m) p := by
      unfold Skeleton.prodCharge
      exact add_pos_of_pos_of_nonneg (hadm.charge_pos R p) (Finset.sum_nonneg fun S _ =>
        mul_nonneg (Nat.cast_nonneg _) (hfix.1 S))
    rw [hΓ]
    change m R p =
      _ * (N R p * (G.cutIf cut).prodCharge γ ((G.cutIf cut).chargedLfp γ m) p)
    rw [hc] at hx
    change _ = N R p / G.ruleMass N R at hx
    rw [div_eq_div_iff (mul_pos hn hpc).ne' hR.ne'] at hx
    rw [div_mul_eq_mul_div, eq_div_iff (mul_pos hR hΓpos).ne']
    linarith [hx]

/-- **A fit drop forces a drop of the expected complete-data fit**: at an admissible grammar, on
either arm, for a fed `m` and a gated closed share vector `m'` of the priced skeleton,
`L(m') < L(m)` implies `Π P_{m'}^{N_m} < Π P_m^{N_m}`. -/
theorem prod_rpow_lt_of_arm_emLikelihood_lt (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (d : G.ObservationData s) {m m' : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m)
    (hm' : (G.cutIf cut).IsGatedClosedShare m')
    (hlt : cond cut (G.cutEmLikelihood γ d m') (G.emLikelihood γ d m') <
      cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m)) :
    ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m' R p ^ G.expectedCountsUnder
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p <
      ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m R p ^ G.expectedCountsUnder
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p :=
  lt_of_not_ge fun h => (arm_emLikelihood_le_of_prod_rpow_le hadm cut d hm hm' h).not_gt hlt

/-- **Checked share mixtures ascend**: at an admissible grammar with base shares a share vector, on
either arm, for a fed `m`, `ϑ ∈ [0, 1]` and a closed share vector `m'` with `ϑ < 1` or `m'`
gated, the share mixture `(1−ϑ)m⁺ + ϑm'` passing `Π P_m^{N_m} ≤ Π P_{mix}^{N_m}` does not lower
the fit. -/
theorem arm_emLikelihood_le_mix_of_prod_rpow_le (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (m0 : G.ProdFun) (hm0 : G.IsShareVector m0) (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) {ϑ : ℝ} (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1)
    {m' : G.ProdFun} (hm' : G.IsClosedShare m') (h : ϑ < 1 ∨ (G.cutIf cut).IsGatedClosedShare m')
    (hle : ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m R p ^ G.expectedCountsUnder
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p ≤
      ∏ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ
          ((1 - ϑ) • cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m) + ϑ • m') R p ^
        G.expectedCountsUnder
          (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p) :
    cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m) ≤
      cond cut (G.cutEmLikelihood γ d ((1 - ϑ) • cond cut (G.cutEmStep γ m0 d m)
          (G.emStep γ m0 d m) + ϑ • m'))
        (G.emLikelihood γ d ((1 - ϑ) • cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m) +
          ϑ • m')) :=
  arm_emLikelihood_le_of_prod_rpow_le hadm cut d hm
    (G.isGatedClosedShare_mix_arm_emStep s γ hadm cut m0 hm0 d hm h0 h1 hm' h) hle

/-- **The shares the chart reads off print every proper subcritical law, zeros included.** On a
skeleton at a positive charge, the shares the chart reads off a proper subcritical law
`Q` are a gated closed
share vector (its support is that of `Q`, which is productive) whose re-priced output is `Q`. -/
theorem isGatedClosedShare_chartInv_and_repricedOutput_eq {Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) :
    G.IsGatedClosedShare (G.chartInv γ Q) ∧ G.repricedOutput γ (G.chartInv γ Q) = Q := by
  have hfix :=
    ChargedChartBijection.isNonnegFixedPoint_chartInv_expectedCharge hγ hQ hsub
  have hclosed : G.IsClosedShare (G.chartInv γ Q) := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · rw [chartInv_apply]
      exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hQ.1 R p))
        (ChargedChartBijection.prodChargeAtExpected_pos hγ hQ.1 R p).le)
        (ChargedChartBijection.expectedCharge_pos hγ hQ hsub R).le
    · have hE := (ChargedChartBijection.expectedCharge_pos hγ hQ hsub R).ne'
      simp only [chartInv_apply]
      rw [← Finset.sum_div, div_eq_iff hE]
      simp only [mul_assoc]
      rw [← Finset.mul_sum, ChargedChartBijection.sum_mul_prodChargeAtExpected hsub γ R]
  have hprod := G.productive_maskSub_of_isNonnegFixedPoint γ hγ _ hclosed hfix.1
  refine ⟨⟨hclosed.1, hclosed.2, hprod⟩, ?_⟩
  rw [repricedOutput_eq, chart_eq,
    G.chargedLfp_eq_of_isNonnegFixedPoint_of_isClosedShare γ hγ _ hclosed hprod
      hfix.1]
  exact hfix.2

/-- **The re-priced outputs are exactly the subcritical laws**: at an admissible grammar, on either
arm, a proper law on `G` is the re-priced output of a gated closed share vector of the priced
skeleton if and only if it is subcritical on `G`. -/
theorem exists_isGatedClosedShare_cutIf_repricedOutput_eq_iff (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    (∃ m' : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m' ∧
        (G.cutIf cut).repricedOutput γ m' = Q) ↔ G.IsSubcriticalLaw Q := by
  refine ⟨fun ⟨m', hm', hout⟩ => ?_, fun hsub => ?_⟩
  · rw [← hout]
    exact (G.repricedOutput_pricing_of_isGatedClosedShare hadm cut hm').2.2.2.2
  · exact ⟨_, isGatedClosedShare_chartInv_and_repricedOutput_eq
      hadm.charge_pos hQ (G.isSubcriticalLaw_cutIf cut hQ.1 hsub)⟩

/-- **Partial rounds.** At an admissible grammar, on either arm, for a fed `m` with posterior counts
`N_m` and a set `C` of rules of positive posterior rule mass, the rows `N_m(p)/N_m(R)` on `C` and
`m`'s re-priced output elsewhere: do not lower any per-rule factor `Π_p P(p|R)^{N_m(p)}`; are the
re-priced output of a gated closed share vector of the priced skeleton iff they are subcritical on
`G`; and any gated closed share vector printing them has fit at least `L(m)`. -/
theorem partial_round (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (d : G.ObservationData s)
    {m : G.ProdFun} (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) (C : Finset V)
    (hC : ∀ R ∈ C, 0 < G.ruleMass (G.expectedCountsUnder
      (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s)))) R) :
    (∀ R, ∏ p : G.Production R, (G.cutIf cut).repricedOutput γ m R p ^ G.expectedCountsUnder
          (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p ≤
        ∏ p : G.Production R, (if R ∈ C then G.expectedCountsUnder
            (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p /
            G.ruleMass (G.expectedCountsUnder
              (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s)))) R
          else (G.cutIf cut).repricedOutput γ m R p) ^ G.expectedCountsUnder
          (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p) ∧
      ((∃ m' : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m' ∧
          (G.cutIf cut).repricedOutput γ m' = fun R p => if R ∈ C then G.expectedCountsUnder
            (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p /
            G.ruleMass (G.expectedCountsUnder
              (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s)))) R
          else (G.cutIf cut).repricedOutput γ m R p) ↔
        G.IsSubcriticalLaw fun R p => if R ∈ C then G.expectedCountsUnder
            (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p /
            G.ruleMass (G.expectedCountsUnder
              (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s)))) R
          else (G.cutIf cut).repricedOutput γ m R p) ∧
      ∀ m' : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m' →
        ((G.cutIf cut).repricedOutput γ m' = fun R p => if R ∈ C then G.expectedCountsUnder
            (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) R p /
            G.ruleMass (G.expectedCountsUnder
              (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s)))) R
          else (G.cutIf cut).repricedOutput γ m R p) →
        cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m) ≤
          cond cut (G.cutEmLikelihood γ d m') (G.emLikelihood γ d m') := by
  set N := G.expectedCountsUnder
    (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) with hNdef
  set Q : G.ProdFun := (G.cutIf cut).repricedOutput γ m with hQdef
  set P : G.ProdFun := fun R p => if R ∈ C then N R p / G.ruleMass N R else Q R p with hPdef
  have hN0 : ∀ R (p : G.Production R), 0 ≤ N R p := fun R p => ENNReal.toReal_nonneg
  obtain ⟨hg, -⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  obtain ⟨hQ, -, -, -⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hg
  have hrule : ∀ R, ∏ p : G.Production R, Q R p ^ N R p ≤ ∏ p : G.Production R, P R p ^ N R p := by
    intro R
    by_cases hR : R ∈ C
    · simp only [hPdef, if_pos hR, ruleMass_apply]
      exact prod_rpow_le_prod_rpow_self (hQ.1 R) (hQ.2 R).le (hN0 R)
    · simp only [hPdef, if_neg hR, le_refl]
  have hP : G.IsProperLaw P := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · by_cases hRC : R ∈ C
      · simp only [hPdef, if_pos hRC]
        exact div_nonneg (hN0 R p) (hC R hRC).le
      · simp only [hPdef, if_neg hRC]
        exact hQ.1 R p
    · by_cases hRC : R ∈ C
      · simp only [hPdef, if_pos hRC]
        rw [← Finset.sum_div, ← ruleMass_apply, div_self (hC R hRC).ne']
      · simp only [hPdef, if_neg hRC]
        exact hQ.2 R
  refine ⟨hrule, exists_isGatedClosedShare_cutIf_repricedOutput_eq_iff hadm cut hP,
    fun m' hm' hout => arm_emLikelihood_le_of_prod_rpow_le hadm cut d hm hm' ?_⟩
  rw [hout]
  exact Finset.prod_le_prod (fun R _ => Finset.prod_nonneg fun p _ =>
    Real.rpow_nonneg (hQ.1 R p) _) fun R _ => hrule R

end Skeleton

end PricedGrammars
