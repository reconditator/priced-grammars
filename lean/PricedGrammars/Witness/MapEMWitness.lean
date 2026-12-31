/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Estimation.ShareEM
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.MapEMRounds
import PricedGrammars.Estimation.ShareEMConvergence
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Witness: priors read as counts on a grammar with a branching cyclic component

On the one-rule grammar `S → ⟨S⟩⟨S⟩⟨S⟩ | a` (`MapEMWitness.skeleton`, the stay `true` listed first)
two facts about priors read as counts are proved. A uniform pseudo-count `c > 0` added to both
productions of `T` observations of `a`, read as frequencies, gives the row
`(c/(2c + T), (c + T)/(2c + T))` with mean `3c/(2c + T)`: critical at `c = T`, supercritical above,
and from `c = T` on the drawn rows of no share vector at any positive charge. The flow-conserving
prior (the expected uses of the base) never tips the grammar: at the unit charge with equal base
shares, the MAP round's row at the stay is `N^pr t^0_s(stay)/(N^pr v⁰_s(S) + 1)`, at most the base
row `P⁰(stay) = Γ̄/(2(1 + 3Γ̄))` with `Γ̄ = (2 + √10)/3`, and `0.139 < P⁰(stay) < 0.140`.

## Main results

* `MapEMWitness.skeleton_isAdmissibleGrammar` — the witness is an admissible grammar at every
  positive charge.
* `MapEMWitness.uniform_not_prior` — the uniform pseudo-count row, its mean matrix and radius, its
  failure to be subcritical from `c = T` on, and that it is no share vector's drawn rows.
* `MapEMWitness.prior_never_tips` — the MAP round's row at the stay on the one-node data, the base
  solved charge `(2 + √10)/3`, its quadratic, the base row and the bracket `(0.139, 0.140)`.

## Modeling decisions

* The uniform pseudo-count row is a ROW computation from counts, stated only as this witness: it is
  the count ratios of `(c, c + T)`, from `c = T` on the pricing output of no share vector.
* "The one-node derivation" is the set of derivations that never apply the stay; the data are any
  observation data all of whose observations are that set, with weights summing to one, so the data
  mass is `1` (a corpus of `T` observations at strength `N` is this form at strength `N/T`).
* The full skeleton is read (one rule, so the cut skeleton is the same).

## Scope

This module works one hand-built grammar at the unit charge (the second statement) or at any
positive charge (the first); nothing here is a result about every admissible grammar. The
expected size of the critical row is not stated separately.

## Tags

witness, prior, pseudo-counts, MAP round, subcritical
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace MapEMWitness

open Skeleton

/-- **The witness skeleton** `S → ⟨S⟩⟨S⟩⟨S⟩ | a`: one rule, the production `true` referencing the
rule three times (the stay) and the terminal production `false`. -/
@[reducible] def skeleton : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 3 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The witness is an admissible grammar at every positive charge**: its one rule is the
start, and the terminal production makes it productive. -/
theorem skeleton_isAdmissibleGrammar {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) :
    skeleton.IsAdmissibleGrammar () γ :=
  ⟨fun _ => CountFlow.UsedReaches.refl,
    fun _ => IsProductive.step (show skeleton.Production () from false)
      fun _ hS => absurd (by simp) hS,
    fun R _ p => hγ R p⟩

/-- The production charges of the witness at the unit charge and a constant state `w`. -/
theorem prodCharge_const (w : ℝ) (p : Bool) :
    skeleton.prodCharge skeleton.unitCharge (fun _ => w) (R := ()) p =
      1 + (if p then 3 else 0) * w := by
  simp only [prodCharge, Fintype.univ_punit, Finset.sum_singleton, Nat.cast_ite,
    Nat.cast_ofNat, Nat.cast_zero]
  rfl

/-- **The uniform pseudo-count is not a prior of this kind.** On `S → ⟨S⟩⟨S⟩⟨S⟩ | a`, the counts
`(c, c + T)` (`T` observations of `a` and the same pseudo-count `c > 0` on both productions) read as
frequencies give the row `(c/(2c + T), (c + T)/(2c + T))`, a proper row with mean matrix `3c/(2c +
T)`; its radius is `1` at `c = T` and exceeds `1` above; from `c = T` on the row is not subcritical,
and no share vector at any positive charge, on either arm, has it as drawn rows. The row is formed
from counts only as this witness; from `c = T` on it is the pricing output of no share vector. -/
theorem uniform_not_prior :
    ∀ c T : ℝ, 0 < c → 0 < T →
      (fun R p => (fun _ p => cond (show Bool from p) c (c + T) : skeleton.ProdFun) R p /
          skeleton.ruleMass (fun _ p => cond (show Bool from p) c (c + T) : skeleton.ProdFun) R) =
              (fun _ p => cond (show Bool from p) (c / (2 * c + T)) ((c + T) / (2 * c + T))) ∧
      skeleton.IsProperLaw (fun R p => (fun _ p => cond (show Bool from p) c (c + T) :
          skeleton.ProdFun) R p / skeleton.ruleMass (fun _ p => cond (show Bool from p) c (c + T) :
              skeleton.ProdFun) R) ∧
      skeleton.meanMatrix (fun R p => (fun _ p => cond (show Bool from p) c (c + T) :
          skeleton.ProdFun) R p / skeleton.ruleMass (fun _ p => cond (show Bool from p) c (c + T) :
              skeleton.ProdFun) R) () () = 3 * c / (2 * c + T) ∧
      (c = T → Matrix.realRadius (skeleton.meanMatrix (fun R p => (fun _ p => cond (show Bool from
          p) c (c + T) : skeleton.ProdFun) R p / skeleton.ruleMass (fun _ p => cond (show Bool from
              p) c (c + T) : skeleton.ProdFun) R)) = 1) ∧
      (T < c → 1 < Matrix.realRadius (skeleton.meanMatrix (fun R p => (fun _ p => cond (show Bool
          from p) c (c + T) : skeleton.ProdFun) R p / skeleton.ruleMass (fun _ p => cond (show Bool
              from p) c (c + T) : skeleton.ProdFun) R))) ∧
      (T ≤ c → ¬ skeleton.IsSubcriticalLaw (fun R p => (fun _ p => cond (show Bool from p) c (c +
          T) : skeleton.ProdFun) R p / skeleton.ruleMass (fun _ p => cond (show Bool from p) c (c +
              T) : skeleton.ProdFun) R) ∧
        ∀ (cut : Bool) (γ m : skeleton.ProdFun), skeleton.IsPositiveCharge γ →
          skeleton.IsShareVector m → skeleton.drawnChart cut γ m ≠ (fun R p => (fun _ p => cond
              (show Bool from p) c (c + T) : skeleton.ProdFun) R p / skeleton.ruleMass (fun _ p =>
                  cond (show Bool from p) c (c + T) : skeleton.ProdFun) R)) := by
  intro c T hc hT
  have hden : 0 < 2 * c + T := by linarith
  have hrow : (fun R p => (fun _ p => cond (show Bool from p) c (c + T) : skeleton.ProdFun) R p /
      skeleton.ruleMass (fun _ p => cond (show Bool from p) c (c + T) : skeleton.ProdFun) R) = (fun
          _ p => cond (show Bool from p) (c / (2 * c + T))
      ((c + T) / (2 * c + T))) := by
    funext R p
    cases R
    have hmass : skeleton.ruleMass (fun _ p => cond (show Bool from p) c (c + T) :
        skeleton.ProdFun) () = 2 * c + T := by
      change ∑ p : Bool, cond p c (c + T) = _
      rw [Fintype.sum_bool]
      simp only [cond_true, cond_false]
      ring
    change cond (show Bool from p) c (c + T) / skeleton.ruleMass (fun _ p => cond (show Bool from
        p) c (c + T) : skeleton.ProdFun) () = _
    rw [hmass]
    cases (show Bool from p) <;> rfl
  rw [hrow]
  have hmean : skeleton.meanMatrix (fun _ p => cond (show Bool from p) (c / (2 * c + T))
      ((c + T) / (2 * c + T))) () () = 3 * c / (2 * c + T) := by
    rw [meanMatrix_apply]
    change ∑ p : Bool, cond p (c / (2 * c + T)) ((c + T) / (2 * c + T)) *
      ((if p then 3 else 0 : ℕ) : ℝ) = _
    rw [Fintype.sum_bool]
    simp only [cond_true, cond_false, if_true, Bool.false_eq_true, if_false, Nat.cast_ofNat,
      Nat.cast_zero, mul_zero, add_zero]
    ring
  have hrad : Matrix.realRadius (skeleton.meanMatrix (fun _ p => cond (show Bool from p)
      (c / (2 * c + T)) ((c + T) / (2 * c + T)))) = 3 * c / (2 * c + T) := by
    rw [Matrix.realRadius_unit (by rw [hmean]; positivity), hmean]
  have hnot : T ≤ c → ¬ skeleton.IsSubcriticalLaw (fun _ p => cond (show Bool from p)
      (c / (2 * c + T)) ((c + T) / (2 * c + T))) := by
    intro hTc hsub
    have h := (Matrix.realRadius_lt_one_iff _).2 hsub
    rw [hrad, div_lt_one hden] at h
    linarith
  refine ⟨rfl, ⟨fun R p => ?_, fun R => ?_⟩, hmean, fun hcT => ?_, fun hTc => ?_,
    fun hTc => ⟨hnot hTc, fun cut γ m hγ hm heq => ?_⟩⟩
  · cases R
    cases p <;> simp only [cond_true, cond_false] <;> positivity
  · change ∑ p : Bool, cond p (c / (2 * c + T)) ((c + T) / (2 * c + T)) = 1
    rw [Fintype.sum_bool]
    simp only [cond_true, cond_false]
    field_simp
    ring
  · rw [hrad, hcT, div_eq_one_iff_eq (by linarith)]
    ring
  · rw [hrad, one_lt_div hden]
    linarith
  · have hsub := (drawnChart_safe (skeleton_isAdmissibleGrammar hγ) cut hm).2.2
    rw [heq] at hsub
    exact hnot hTc hsub

/-- **The flow-conserving prior never tips the grammar.** On `S → ⟨S⟩⟨S⟩⟨S⟩ | a` at the unit
charge, with base the equal shares and observation data all of whose observations are the
derivations that never apply the stay (the one-node derivation `a`): at every strength `N^pr > 0`
and every fed `m`, the MAP round's drawn row at the stay is `N^pr t^0_s(stay)/(N^pr v⁰_s(S) + 1)`,
at most the base's drawn row `P⁰(stay)`; the base's solved charge is `Γ̄ = (2 + √10)/3`, the
positive root of `3Γ̄² − 4Γ̄ − 2 = 0`, `P⁰(stay) = Γ̄/(2(1 + 3Γ̄))`, and
`0.139 < P⁰(stay) < 0.140 < 1/3`. -/
theorem prior_never_tips :
    ∀ d : skeleton.ObservationData (),
      (∀ i, (d.obs i).carrier = {τ | τ.useCount ⟨(), true⟩ = 0}) →
      ∀ Npr : ℝ, 0 < Npr → ∀ m : skeleton.ProdFun,
        (if (false : Bool) then skeleton.IsCutFed skeleton.unitCharge d m
          else skeleton.IsFed skeleton.unitCharge d m) →
        skeleton.drawnChart false skeleton.unitCharge ((skeleton.cutIf false).countSystemShares
            skeleton.unitCharge skeleton.equalShares (skeleton.expectedCountsUnder (d.posteriorMix
                (cond false (skeleton.cutRepricedMeasure skeleton.unitCharge m ())
                    (skeleton.repricedMeasure skeleton.unitCharge m ()))) + skeleton.priorCounts
                        false skeleton.unitCharge skeleton.equalShares () Npr)) () true =
          Npr * skeleton.drawnUses false skeleton.unitCharge skeleton.equalShares () () true /
            (Npr * skeleton.drawnTreeLawVisitation false skeleton.unitCharge skeleton.equalShares ()
                () +
                1)
          ∧
        skeleton.drawnChart false skeleton.unitCharge ((skeleton.cutIf false).countSystemShares
            skeleton.unitCharge skeleton.equalShares (skeleton.expectedCountsUnder (d.posteriorMix
                (cond false (skeleton.cutRepricedMeasure skeleton.unitCharge m ())
                    (skeleton.repricedMeasure skeleton.unitCharge m ()))) + skeleton.priorCounts
                        false skeleton.unitCharge skeleton.equalShares () Npr)) () true ≤
                            skeleton.drawnChart false skeleton.unitCharge skeleton.equalShares ()
                                true ∧
        skeleton.chargedLfp skeleton.unitCharge skeleton.equalShares () = (2 + Real.sqrt
            10) / 3 ∧
        3 * skeleton.chargedLfp skeleton.unitCharge skeleton.equalShares () ^ 2 - 4 *
            skeleton.chargedLfp skeleton.unitCharge skeleton.equalShares () - 2 = 0 ∧
        skeleton.drawnChart false skeleton.unitCharge skeleton.equalShares () true =
            skeleton.chargedLfp skeleton.unitCharge skeleton.equalShares () / (2 * (1 + 3
                * skeleton.chargedLfp skeleton.unitCharge skeleton.equalShares ())) ∧
        (0.139 : ℝ) < skeleton.drawnChart false skeleton.unitCharge skeleton.equalShares () true ∧
            skeleton.drawnChart false skeleton.unitCharge skeleton.equalShares () true < 0.140 ∧
                (0.140 : ℝ) < 1 / 3 := by
  intro d hd Npr hNpr m hm
  have hadm := skeleton_isAdmissibleGrammar (γ := skeleton.unitCharge) fun _ _ => one_pos
  have hm0 : skeleton.IsShareVector skeleton.equalShares := isShareVector_equalShares
  have hn : skeleton.n () = 2 := Fintype.card_bool
  obtain ⟨hprob, hfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed skeleton
    hadm false d hm
  set Nf := skeleton.expectedCountsUnder (d.posteriorMix (cond false
    (skeleton.cutRepricedMeasure skeleton.unitCharge m ()) (skeleton.repricedMeasure
      skeleton.unitCharge m ()))) with hNf
  have hflow := conservesFlow_expectedCountsUnder _ hfin
  have hNt : Nf () true = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (hflow.count_nonneg () true)
    obtain ⟨i, τ, hτ, hu⟩ := exists_mem_obs_useCount_pos_of_expectedCountsUnder_pos d _ h
    rw [hd i] at hτ
    change τ.useCount ⟨(), true⟩ = 0 at hτ
    omega
  have hNsum : Nf () true + Nf () false = 1 := by
    have h := hflow.balance ()
    rw [ruleMass_apply, countInflow_apply] at h
    change ∑ p : Bool, Nf () p = (Pi.single () (1 : ℝ) : Unit → ℝ) () +
      ∑ T : Unit, ∑ q : Bool, Nf T q * ((if q then 3 else 0 : ℕ) : ℝ) at h
    simp only [Fintype.sum_bool, Fintype.univ_punit, Finset.sum_singleton, Pi.single_eq_same,
      if_true, Bool.false_eq_true, if_false, Nat.cast_ofNat, Nat.cast_zero, mul_zero,
      add_zero] at h
    rw [hNt] at h ⊢
    linarith
  obtain ⟨-, hchart, -⟩ := augmentedCounts_round hadm false hm0 hNpr _ hfin
  set v := skeleton.drawnTreeLawVisitation false skeleton.unitCharge skeleton.equalShares () ()
    with hv
  have hvpos : 0 < v := drawnTreeLawVisitation_pos hadm false hm0 ()
  have hmassA : skeleton.ruleMass (skeleton.expectedCountsUnder (d.posteriorMix (cond false
      (skeleton.cutRepricedMeasure skeleton.unitCharge m ()) (skeleton.repricedMeasure
          skeleton.unitCharge m ()))) + skeleton.priorCounts false skeleton.unitCharge
              skeleton.equalShares () Npr) () = 1 + Npr * v := by
    have hU := ruleMass_drawnUses hadm false hm0 ()
    rw [hv, ← hU, ← hNsum]
    simp only [ruleMass_apply, Pi.add_apply, priorCounts_apply, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [show ∑ p : skeleton.Production (), Nf () p = Nf () true + Nf () false from
      Fintype.sum_bool _]
  have h1 : skeleton.drawnChart false skeleton.unitCharge ((skeleton.cutIf false).countSystemShares
      skeleton.unitCharge skeleton.equalShares (skeleton.expectedCountsUnder (d.posteriorMix (cond
          false (skeleton.cutRepricedMeasure skeleton.unitCharge m ()) (skeleton.repricedMeasure
              skeleton.unitCharge m ()))) + skeleton.priorCounts false skeleton.unitCharge
                  skeleton.equalShares () Npr)) () true =
      Npr * skeleton.drawnUses false skeleton.unitCharge skeleton.equalShares () () true /
        (Npr * v + 1) := by
    rw [hchart () true, hmassA, Pi.add_apply, Pi.add_apply, priorCounts_apply]
    change (Nf () true + _) / _ = _
    rw [hNt, zero_add, add_comm (1 : ℝ)]
  -- the base pricing
  set x : ℝ := (2 + Real.sqrt 10) / 3 with hx
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
  have hs0 := Real.sqrt_nonneg 10
  have hxpos : 0 < x := by positivity
  have hq : 3 * x ^ 2 - 4 * x - 2 = 0 := by rw [hx]; nlinarith
  have hsolve : skeleton.chargedLfp skeleton.unitCharge skeleton.equalShares =
      fun _ => x := by
    refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
      (fun _ _ => one_pos) hm0.1 ⟨fun _ => hxpos.le, fun R => ?_⟩
    cases R
    rw [chargedPhiAtShares, hn]
    change ((2 : ℕ) : ℝ) / ∑ p : Bool, 1 * (skeleton.prodCharge skeleton.unitCharge
      (fun _ => x) (R := ()) p)⁻¹ = x
    rw [Fintype.sum_bool, prodCharge_const, prodCharge_const]
    simp only [if_true, Bool.false_eq_true, if_false, zero_mul, add_zero, one_mul, inv_one]
    have h3 : (0 : ℝ) < 1 + 3 * x := by positivity
    rw [div_eq_iff (by positivity)]
    field_simp
    push_cast
    nlinarith
  have hGam : skeleton.chargedLfp skeleton.unitCharge skeleton.equalShares () = x := by rw
      [hsolve]
  have hP0 : skeleton.drawnChart false skeleton.unitCharge skeleton.equalShares () true = x / (2 *
      (1 + 3 * x)) := by
    change 1 * skeleton.chargedLfp skeleton.unitCharge skeleton.equalShares () /
      ((skeleton.n () : ℝ) * skeleton.prodCharge skeleton.unitCharge
        (skeleton.chargedLfp skeleton.unitCharge skeleton.equalShares) (R := ()) true) = _
    rw [hsolve, hn, prodCharge_const]
    simp
  have hP0nn : 0 ≤ skeleton.drawnChart false skeleton.unitCharge skeleton.equalShares () true := by
      rw [hP0]; positivity
  have hb1 : (3.1 : ℝ) < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hb2 : Real.sqrt 10 < 3.2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨h1, ?_, hGam, by rw [hGam]; exact hq, by rw [hP0, hGam], ?_, ?_, by norm_num⟩
  · rw [h1, drawnUses_apply, ← hv, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [hP0, lt_div_iff₀ (by positivity), hx]
    nlinarith
  · rw [hP0, div_lt_iff₀ (by positivity), hx]
    nlinarith

end MapEMWitness

end PricedGrammars
