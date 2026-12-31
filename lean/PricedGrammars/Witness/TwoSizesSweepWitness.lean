/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
public import PricedGrammars.Sweep.ExactRepeatMeasure
public import PricedGrammars.Sweep.Ramp.SizeCapContract
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.Classical.InformationTheory.LogSumInequality
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.Sweep.FinsetBrackets
import PricedGrammars.Sweep.Ramp.GeometricClockStages
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.Ramp.SizeCapNestingFinite
import PricedGrammars.Sweep.Ramp.StageLevelReadings

/-!
# The two-size grammar: the relative entropy falls into a stage of infinite strength

The grammar `s → a | ⟨A⟩`, `A → b` has two derivations, one of size `1` and one of size `2`. At the
base `(9/10, 1/10)` the sweep on the geometric clock from one draw, under the exact measure with
the budget `δ = 77785/100000`, starts from the base at stage `0`, meets the budget at stage `1`
with a finite strength, and has no law within the budget at stage `2`, whose law is therefore the
least-reading one. The relative entropy from the base falls from stage `1` to stage `2` by more
than the tolerance, although the frontier does not move.

## Main results

* `TwoSizesSweepWitness.discreteRelEntropy_stageLaws_two_add_lt` — the statement above, at every
  ratio cap and every tolerance `0 < η ≤ 1/4`.

## Modeling decisions

* The argument is made on any two outcomes `a`, `b` of sizes `1` and `2` with base masses `9/10`
  and `1/10`, and applied to the derivations of the grammar.
* The base is given by its rows; it is, at every positive charge, the chart image of a share vector.

## Scope

* One hand-built grammar and one budget: a witness that the finite strength of the later stage is
  needed for the relative entropy of the stage laws to fall by at most the tolerance, and that the
  frontier standing still does not replace it.

## Tags

witness, sweep, stage strength, relative entropy, frontier
-/

@[expose] public section

open MeasureTheory PricedGrammars.Occupancy PricedGrammars.Ramp ClassInvariantLaw

open scoped ENNReal NNReal

namespace PricedGrammars.TwoSizesSweepWitness

/-! ### Two outcomes -/

section TwoOutcomes

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  {a b : T}

omit [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] in
/-- A sum over two outcomes. -/
lemma hasSum_two (hT : ∀ τ, τ = a ∨ τ = b) (hab : a ≠ b) (f : T → ℝ) : HasSum f (f a + f b) := by
  classical
  rw [← Finset.sum_pair hab]
  exact hasSum_sum_of_ne_finset_zero fun τ hτ => absurd (hT τ) (by simpa using hτ)

/-- The two masses of a probability law on two outcomes add to `1`. -/
lemma toReal_right (hT : ∀ τ, τ = a ∨ τ = b) (hab : a ≠ b) (Q : Measure T)
    [IsProbabilityMeasure Q] : (Q {b}).toReal = 1 - (Q {a}).toReal := by
  have h := (RepeatPenalty.hasSum_toReal_measure_singleton Q).unique
    (hasSum_two hT hab fun τ => (Q {τ}).toReal)
  linarith

/-- **The reading on two outcomes** under the exact measure, multiplied out by the draws. Here
`1 ≤ m`, `Q` is a probability law, as is every stage law of the draw family `F`, and `Ma`, `Mb` are
the miss probabilities of the two outcomes in `F`. -/
lemma mul_reading_two (hT : ∀ τ, τ = a ∨ τ = b) (hab : a ≠ b) {κ : Type*} {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T) [IsProbabilityMeasure Q]
    {m : ℕ} (hm : 1 ≤ m) {Ma Mb : ℝ} (hMa : (F.missProb a).toReal = Ma)
    (hMb : (F.missProb b).toReal = Mb) :
    (m + F.drawCount) * exactMeasure.reading F Q m =
      m + F.drawCount - 2 + Ma * (1 - (Q {a}).toReal) ^ m + Mb * (Q {a}).toReal ^ m := by
  classical
  have h := reading_exactMeasure_mem_of_finset hF Q hm {a, b} (S := 0) zero_le_one
    fun τ hτ => absurd (hT τ) (by simpa using hτ)
  rw [zero_mul, add_zero] at h
  have h := le_antisymm h.2 h.1
  rw [h, Finset.sum_pair hab, hMa, hMb, toReal_right hT hab Q]
  have hs : ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {a}).toReal +
      ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {b}).toReal = F.drawCount := by
    rw [← Finset.sum_add_distrib, DrawFamily.drawCount, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := hF k hk
    rw [toReal_right hT hab (F.law k)]
    ring
  linear_combination hs

/-- **The relative entropy on two outcomes** of a probability law from a probability base charging
both. -/
lemma toReal_discreteRelEntropy_two (hT : ∀ τ, τ = a ∨ τ = b) (hab : a ≠ b) (P Q : Measure T)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : ∀ τ, P {τ} ≠ 0) :
    InformationTheory.discreteRelEntropy Q P ≠ ⊤ ∧
      (InformationTheory.discreteRelEntropy Q P).toReal =
        (Q {a}).toReal * Real.log ((Q {a}).toReal / (P {a}).toReal) +
          (1 - (Q {a}).toReal) * Real.log ((1 - (Q {a}).toReal) / (P {b}).toReal) := by
  have hfin : Finite T := Set.finite_univ_iff.1 ((Set.toFinite {a, b}).subset fun τ _ => hT τ)
  have hne := InformationTheory.discreteRelEntropy_ne_top_of_finite P hP Q
  refine ⟨hne, ?_⟩
  have h := (InformationTheory.toReal_discreteRelEntropy_eq_tsum Q P hne).2
  rw [h, (hasSum_two hT hab fun τ => (Q {τ}).toReal *
    Real.log ((Q {τ}).toReal / (P {τ}).toReal)).tsum_eq, toReal_right hT hab Q]

/-- **Relative entropy at least `0.98`** from the base `(9/10, 1/10)`, where the first mass is
between `0` and `0.311`. -/
lemma le_relEntropy_of_le {q : ℝ} (h0 : 0 ≤ q) (h : q ≤ 311 / 1000) :
    98 / 100 ≤ q * Real.log (q / (9 / 10)) + (1 - q) * Real.log ((1 - q) / (1 / 10)) := by
  have key : ∀ {x p c : ℝ}, 0 ≤ x → 0 < p → 0 < c →
      x * Real.log c + x - p * c ≤ x * Real.log (x / p) := by
    intro x p c hx hp hc
    rcases hx.eq_or_lt with rfl | hx
    · simp only [zero_mul, zero_add, zero_sub, Left.neg_nonpos_iff]
      positivity
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx (mul_pos hp hc))
    have h2 : x / p = c * (x / (p * c)) := by field_simp
    rw [h2, Real.log_mul hc.ne' (div_pos hx (mul_pos hp hc)).ne']
    have h3 := mul_le_mul_of_nonneg_left h1 hx.le
    have h4 : x * (1 - (x / (p * c))⁻¹) = x - p * c := by field_simp
    linarith
  have l2 := Real.log_two_gt_d9
  have l3 := Real.log_two_lt_d9
  have e1 : -(3 / 2 * Real.log 2) ≤ Real.log (354 / 1000) := by
    have h1 : 0 ≤ Real.log (2 ^ 3 * (354 / 1000) ^ 2) := Real.log_nonneg (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have e2 : 11 / 4 * Real.log 2 ≤ Real.log (6728 / 1000) := by
    have h1 : 0 ≤ Real.log ((6728 / 1000) ^ 4 / 2 ^ 11) := Real.log_nonneg (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have k1 := key (p := 9 / 10) (c := 354 / 1000) h0 (by norm_num) (by norm_num)
  have k2 := key (x := 1 - q) (p := 1 / 10) (c := 6728 / 1000) (by linarith) (by norm_num)
    (by norm_num)
  have m1 := mul_le_mul_of_nonneg_left e1 h0
  have m2 := mul_le_mul_of_nonneg_left e2 (by linarith : 0 ≤ 1 - q)
  nlinarith

/-- **Relative entropy at most `0.67`** from the base `(9/10, 1/10)`, where the first mass is
between `0.44` and `1`. -/
lemma relEntropy_le_of_ge {q : ℝ} (h0 : 44 / 100 ≤ q) (h1 : q ≤ 1) :
    q * Real.log (q / (9 / 10)) + (1 - q) * Real.log ((1 - q) / (1 / 10)) ≤ 67 / 100 := by
  have key : ∀ {x p c : ℝ}, 0 ≤ x → 0 < p → 0 < c →
      x * Real.log (x / p) ≤ x * Real.log c + x * (x / (p * c) - 1) := by
    intro x p c hx hp hc
    rcases hx.eq_or_lt with rfl | hx
    · simp
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx (mul_pos hp hc))
    have h2 : x / p = c * (x / (p * c)) := by field_simp
    rw [h2, Real.log_mul hc.ne' (div_pos hx (mul_pos hp hc)).ne']
    have h3 := mul_le_mul_of_nonneg_left h1 hx.le
    linarith
  have l2 := Real.log_two_gt_d9
  have l3 := Real.log_two_lt_d9
  have e1 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have e2 : Real.log (565 / 100) ≤ 5 / 2 * Real.log 2 := by
    have h1 : 0 ≤ Real.log (2 ^ 5 / (565 / 100) ^ 2) := Real.log_nonneg (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have k1 := key (x := q) (p := 9 / 10) (c := 1 / 2) (by linarith) (by norm_num) (by norm_num)
  have k2 := key (x := 1 - q) (p := 1 / 10) (c := 565 / 100) (by linarith) (by norm_num)
    (by norm_num)
  have m2 := mul_le_mul_of_nonneg_left e2 (by linarith : 0 ≤ 1 - q)
  rw [e1] at k1
  have m1 : q * -Real.log 2 ≤ q * -(6931 / 10000) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have m3 : (1 - q) * (5 / 2 * Real.log 2) ≤ (1 - q) * (17329 / 10000) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  norm_num at k1 k2
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]

/-! ### The stages -/

variable {sz : T → ℕ}

/-- **A member of the truncated family with a prescribed mass on two outcomes.** On two outcomes
`a`, `b` of sizes at most `1` and at least `2`, both charged by the probability law `P`, for every
level `J ≥ 2` and every `q ∈ (0, 1)` some probability law of the family of the size truncated at
`J` has mass `q` on `a`. -/
private lemma exists_isMember_truncatedSize_toReal_eq (hT : ∀ τ, τ = a ∨ τ = b)
    (hsa : sz a ≤ 1) (hsb : 2 ≤ sz b) (P : Measure T) [IsProbabilityMeasure P] (hPa : P {a} ≠ 0)
    (hPb0 : P {b} ≠ 0) {J : ℕ} (hJ : 2 ≤ J) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ Q : Measure T, IsProbabilityMeasure Q ∧ IsMember P (truncatedSize sz J) Q ∧
      (Q {a}).toReal = q := by
  have hab : a ≠ b := fun h => by rw [h] at hsa; omega
  set pa : ℝ := (P {a}).toReal with hpa
  have hPb : (P {b}).toReal = 1 - pa := toReal_right hT hab P
  have h0 : 0 < pa := ENNReal.toReal_pos hPa (measure_ne_top _ _)
  have h1 : pa < 1 := by
    have := ENNReal.toReal_pos hPb0 (measure_ne_top _ _)
    linarith
  obtain ⟨Q, hQp, hQm, hQ⟩ := exists_isMember_truncatedSize_of_hasSum (P : Measure T) sz J
    (f := fun n => if n ≤ 1 then q / pa else (1 - q) / (1 - pa))
    (fun n => by split_ifs <;> [positivity; exact div_pos (by linarith) (by linarith)])
    (fun n hn => by rw [if_neg (by omega), if_neg (by omega)])
    (by
      have h := hasSum_two hT hab fun τ => ((P : Measure T) {τ}).toReal *
        (if sz τ ≤ 1 then q / pa else (1 - q) / (1 - pa))
      rw [hPb, ← hpa, if_pos hsa, if_neg (by omega : ¬ sz b ≤ 1), mul_div_cancel₀ _ h0.ne',
        mul_div_cancel₀ _ (sub_ne_zero.2 h1.ne')] at h
      convert h using 1
      ring)
  refine ⟨Q, hQp, hQm, ?_⟩
  rw [hQ, ← hpa, if_pos hsa, mul_div_cancel₀ _ h0.ne']

/-- **Level `2` does not qualify** on two outcomes `a`, `b` of sizes at most `1` and at least `2`
with base masses `9/10` on `a` and `1/10` on `b`: at a history of probability laws with at least
three draws, six further draws, a budget `δ` within which every probability law has mass at most
`311/1000` on `a`, and a tolerance `η ≤ 1/4`. -/
private lemma not_isQualifyingLevel_two (hT : ∀ τ, τ = a ∨ τ = b) (hsa : sz a ≤ 1)
    (hsb : 2 ≤ sz b) (P : ProbabilityMeasure T) (hPa : ((P : Measure T) {a}).toReal = 9 / 10)
    (C : CappedRamp.RatioCap.{0} T) {κ : Type} {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hD : 3 ≤ F.drawCount) {δ η : ℝ}
    (hle : ∀ (Q : Measure T) [IsProbabilityMeasure Q], exactMeasure.reading F Q 6 ≤ δ →
      (Q {a}).toReal ≤ 311 / 1000) (hη1 : η ≤ 1 / 4) :
    ¬ CappedRamp.IsQualifyingLevel C P sz exactMeasure δ η F 6 2 := by
  intro hq
  have hab : a ≠ b := fun h => by rw [h] at hsa; omega
  have hPb : ((P : Measure T) {b}).toReal = 1 / 10 := by
    rw [toReal_right hT hab, hPa]; norm_num
  have hP : ∀ τ, (P : Measure T) {τ} ≠ 0 := by
    intro τ h
    rcases hT τ with rfl | rfl
    · rw [h] at hPa; norm_num at hPa
    · rw [h] at hPb; norm_num at hPb
  obtain ⟨-, -, hs, ht, hg⟩ := hq
  set lam := (leastStrength P sz ((2 : ℕ) : ℕ∞) exactMeasure F 6 δ).toNNReal
  have hread := (isLeast_leastStrength P sz _ exactMeasure hF (by norm_num) hs).1
  have hqa := hle _ hread
  have hlt : truncatedSize sz ((2 : ℕ) : ℕ∞) a < truncatedSize sz ((2 : ℕ) : ℕ∞) b := by
    simp only [truncatedSize_eq]
    exact ((min_le_left _ _).trans (by exact_mod_cast hsa : (sz a : ℕ∞) ≤ 1)).trans_lt
      (lt_min (by exact_mod_cast (show 1 < sz b by omega)) (by norm_num))
  obtain ⟨Z, hZ0, -, hZ⟩ := exists_truncatedProjection_singleton_eq P sz hF
    (m := 6) (by norm_num) lam 2 hP (fun τ τ' h => by
      have : τ = τ' := by
        rcases hT τ with rfl | rfl <;> rcases hT τ' with rfl | rfl <;>
          first | rfl | exact absurd h hlt.ne | exact absurd h hlt.ne'
      rw [this]; exact ⟨rfl, rfl⟩)
  set Q := truncatedProjection P sz ((2 : ℕ) : ℕ∞) exactMeasure F 6 lam
  have hpow : ∀ τ, 0 ≤ (F.missProb τ).toReal * (1 - ((Q : Measure T) {τ}).toReal) ^ (6 - 1) ∧
      (F.missProb τ).toReal * (1 - ((Q : Measure T) {τ}).toReal) ^ (6 - 1) ≤ 1 := by
    intro τ
    have h1 := RepeatMeasure.toReal_measure_singleton_le_one (Q : Measure T) τ
    have h2 : (F.missProb τ).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using DrawFamily.missProb_le_one _ τ)
    have h3 := pow_nonneg (sub_nonneg.2 h1) (6 - 1)
    have h4 := pow_le_one₀ (n := 6 - 1) (sub_nonneg.2 h1)
      (by linarith [ENNReal.toReal_nonneg (a := (Q : Measure T) {τ})])
    exact ⟨mul_nonneg ENNReal.toReal_nonneg h3, mul_le_one₀ h2 h3 h4⟩
  have hlam : (1 : ℝ) ≤ lam := by
    by_contra hcon
    have hl0 := lam.coe_nonneg
    have ha := hZ a
    have hb := hZ b
    rw [hPa] at ha
    rw [hPb, toReal_right hT hab] at hb
    have e1 : (1 / 3 : ℝ) ≤ Real.exp
        (-(lam * (1 - (F.missProb a).toReal * (1 - ((Q : Measure T) {a}).toReal) ^ (6 - 1)))) := by
      refine le_trans ?_ (Real.exp_le_exp.2 (?_ : (-1 : ℝ) ≤ _))
      · rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
      · nlinarith [hpow a]
    have e2 : Real.exp (-(lam * (1 - (F.missProb b).toReal *
        (1 - (1 - ((Q : Measure T) {a}).toReal)) ^ (6 - 1)))) ≤ 1 := by
      refine Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hl0 ?_))
      have := (hpow b).2
      rw [toReal_right hT hab] at this
      linarith
    rw [eq_div_iff hZ0.ne'] at ha hb
    nlinarith
  have hgap := CappedRamp.two_mul_le_stageGap C P sz exactMeasure hF (by norm_num)
    lam (J := 2) (τ₀ := b) hsb.ge ht
  rw [hPb] at hgap
  have hn : (8 : ℝ) ≤ ((F.drawCount + 6 - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 8 ≤ F.drawCount + 6 - 1)
  nlinarith [mul_le_mul hlam hn (by norm_num) lam.coe_nonneg]

/-- **The sweep on two outcomes** of sizes `1` and `2` with base masses `9/10` and `1/10`: the
stages `0`, `1` and `2` under the exact measure, the budget `77785/100000`, a tolerance in
`(0, 1/4]` and the geometric clock from `1`. -/
theorem stages_two (hT : ∀ τ, τ = a ∨ τ = b) (hab : a ≠ b) (hsa : sz a = 1) (hsb : sz b = 2)
    (P : ProbabilityMeasure T) (hPa : ((P : Measure T) {a}).toReal = 9 / 10)
    (C : CappedRamp.RatioCap.{0} T) {δ η : ℝ} (hδ : δ = 77785 / 100000) (hη : 0 < η)
    (hη1 : η ≤ 1 / 4) {N : ℕ → ℕ} (hNdef : N = StageClock.geometricCheckpoints 1)
    {law : ℕ → ProbabilityMeasure T}
    (hlaw : law = CappedRamp.stageLaws C P sz exactMeasure δ η N) :
    CappedRamp.stageStrength C P sz exactMeasure δ η N law 0 = 0 ∧
      CappedRamp.stageStrength C P sz exactMeasure δ η N law 1 ≠ 0 ∧
      CappedRamp.stageStrength C P sz exactMeasure δ η N law 1 ≠ ⊤ ∧
      CappedRamp.stageStrength C P sz exactMeasure δ η N law 2 = ⊤ ∧
      CappedRamp.stageFrontier C P sz exactMeasure δ η N law 1 = 3 ∧
      CappedRamp.stageFrontier C P sz exactMeasure δ η N law 2 = 3 ∧
      InformationTheory.discreteRelEntropy (law 2 : Measure T) (P : Measure T) +
          ENNReal.ofReal η <
        InformationTheory.discreteRelEntropy (law 1 : Measure T) (P : Measure T) := by
  classical
  have hfin : Finite T := Set.finite_univ_iff.1 ((Set.toFinite {a, b}).subset fun τ _ => hT τ)
  have hN : StageClock.IsSlackCheckpoints N 1 := by
    rw [hNdef]; exact StageClock.isSlackCheckpoints_geometricCheckpoints_one
  have hPb : ((P : Measure T) {b}).toReal = 1 / 10 := by
    rw [toReal_right hT hab, hPa]; norm_num
  have hP : ∀ τ, (P : Measure T) {τ} ≠ 0 := by
    intro τ h
    rcases hT τ with rfl | rfl
    · rw [h] at hPa; norm_num at hPa
    · rw [h] at hPb; norm_num at hPb
  have hsz : ∀ τ, sz τ < 3 := fun τ => by rcases hT τ with rfl | rfl <;> omega
  have hsz1 : ∀ τ, 1 ≤ sz τ := fun τ => by rcases hT τ with rfl | rfl <;> omega
  have hF := fun k i (_ : i ∈ (StageClock.earlierStages N law k).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law k i
  obtain ⟨hm0, hm1, hm2⟩ := StageClock.stageDrawCount_geometricCheckpoints_one
  obtain ⟨hD0, hh0⟩ := StageClock.earlierStages_geometricCheckpoints_zero law
  obtain ⟨hD1, hh1⟩ := StageClock.earlierStages_geometricCheckpoints_one law
  obtain ⟨hD2, hh2⟩ := StageClock.earlierStages_geometricCheckpoints_two law
  rw [← hNdef] at hm0 hm1 hm2 hD0 hh0 hD1 hh1 hD2 hh2
  -- stage `0`
  have hr0 : ∀ (Q : Measure T) [IsProbabilityMeasure Q],
      3 * exactMeasure.reading (StageClock.earlierStages N law 0) Q 3 =
        1 + (1 - (Q {a}).toReal) ^ 3 + (Q {a}).toReal ^ 3 := by
    intro Q _
    have h := mul_reading_two hT hab (hF 0) Q (m := 3) (by norm_num) (hh0 a).2 (hh0 b).2
    rw [hD0] at h
    push_cast at h
    linarith
  have h0 := CappedRamp.stage_eq_base_of_reading_le C P sz exactMeasure (δ := δ) hN hη.le 0
    (J := 3) (by norm_num) (fun i _ => by
      rw [tailDensityRatio, ENNReal.iSup_eq_zero.2 fun τ => ENNReal.iSup_eq_zero.2 fun h =>
        absurd (hsz τ) (not_lt.2 h)]
      exact ENNReal.zero_ne_top) (by
      rw [← hlaw, hm0]
      have := hr0 (P : Measure T)
      rw [hPa] at this
      rw [hδ]
      linarith)
  rw [← hlaw] at h0
  -- stage `1`
  have hr1 : ∀ (Q : Measure T) [IsProbabilityMeasure Q],
      9 * exactMeasure.reading (StageClock.earlierStages N law 1) Q 6 =
        7 + 1 / 1000 * (1 - (Q {a}).toReal) ^ 6 + 729 / 1000 * (Q {a}).toReal ^ 6 := by
    intro Q _
    have h := mul_reading_two hT hab (hF 1) Q (m := 6) (by norm_num) (hh1 a).2 (hh1 b).2
    rw [hD1, h0.2, hPa, hPb] at h
    push_cast at h
    linarith
  have hle1 : ∀ (Q : Measure T) [IsProbabilityMeasure Q],
      exactMeasure.reading (StageClock.earlierStages N law 1) Q 6 ≤ δ →
        (Q {a}).toReal ≤ 311 / 1000 := by
    intro Q _ hQ
    by_contra hcon
    have h1 := pow_lt_pow_left₀ (not_le.1 hcon) (by norm_num) (by norm_num : (6 : ℕ) ≠ 0)
    have h2 := hr1 Q
    have h3 : 0 ≤ (1 - (Q {a}).toReal) ^ 6 := by positivity
    rw [hδ] at hQ
    norm_num at h1
    linarith
  have hbase1 : ¬ exactMeasure.reading (StageClock.earlierStages N law 1) (P : Measure T) 6 ≤ δ :=
    fun h => by have := hle1 _ h; rw [hPa] at this; norm_num at this
  have hq3 : CappedRamp.IsQualifyingLevel C P sz exactMeasure δ η
      (StageClock.earlierStages N law 1) 6 3 := by
    obtain ⟨Q, hQp, hQm, hQ⟩ := exists_isMember_truncatedSize_toReal_eq hT hsa.le hsb.ge
      (P : Measure T) (hP a) (hP b) (J := 3) (q := 211 / 1000) (by norm_num) (by norm_num)
      (by norm_num)
    refine CappedRamp.isQualifyingLevel_of_finite C P sz exactMeasure (hF 1) (by norm_num) hη.le
      hsz (leastStrength_ne_top_of_lt P sz _ exactMeasure (hF 1) (by norm_num) hQm
        (InformationTheory.discreteRelEntropy_ne_top_of_finite _ hP Q) ?_)
    have h := hr1 Q
    rw [hQ] at h
    rw [hδ]
    norm_num at h ⊢
    linarith
  have hJ1 : CappedRamp.truncationLevel C P sz exactMeasure δ η
      (StageClock.earlierStages N law 1) 6 = 3 := by
    refine CappedRamp.truncationLevel_eq_of_isQualifyingLevel _ _ _ _ _ _ _ _ _ hq3
      fun J hJ hq => ?_
    interval_cases J
    · exact absurd hq.1 (by norm_num)
    · obtain ⟨Q, hQ, hQδ⟩ := hq.2.1
      rw [eq_of_isMember_truncatedSize_one hsz1 hQ] at hQδ
      exact hbase1 hQδ
    · exact not_isQualifyingLevel_two hT hsa.le hsb.ge P hPa C (hF 1) hD1.ge hle1 hη1 hq
  have hE1 : ∃ J, CappedRamp.IsQualifyingLevel C P sz exactMeasure δ η
      (StageClock.earlierStages N law 1) (StageClock.stageDrawCount N (N (1 + 1)) 1) J := by
    rw [hm1]; exact ⟨3, hq3⟩
  have hs1 := CappedRamp.stageLaws_spec_of_exists C P sz exactMeasure hN 1
    (by rw [← hlaw]; exact hE1)
  rw [← hlaw, hm1] at hs1
  have hqa := hle1 _ hs1.2.2.1
  set q₁ := ((law 1 : Measure T) {a}).toReal with hq₁
  have hq₁0 : 0 ≤ q₁ := ENNReal.toReal_nonneg
  have hq₁c : 1 / 1000 * (1 - q₁) ^ 6 + 729 / 1000 * q₁ ^ 6 ≤ 65 / 100000 := by
    have h := hr1 (law 1 : Measure T)
    have h' := hs1.2.2.1
    rw [hδ] at h'
    linarith
  -- stage `2`
  have hr2 : ∀ (Q : Measure T) [IsProbabilityMeasure Q],
      25 * exactMeasure.reading (StageClock.earlierStages N law 2) Q 16 =
        23 + 1 / 1000 * (1 - q₁) ^ 6 * (1 - (Q {a}).toReal) ^ 16 +
          729 / 1000 * q₁ ^ 6 * (Q {a}).toReal ^ 16 := by
    intro Q _
    have h := mul_reading_two hT hab (hF 2) Q (m := 16) (by norm_num) (hh2 a).2 (hh2 b).2
    rw [hD2, h0.2, hPa, hPb, toReal_right hT hab (law 1 : Measure T), ← hq₁] at h
    push_cast at h
    rw [show (16 : ℝ) + 9 = 25 by norm_num] at h
    rw [h]
    ring
  have hE2 : ¬ ∃ J, CappedRamp.IsQualifyingLevel C P sz exactMeasure δ η
      (StageClock.earlierStages N law 2) (StageClock.stageDrawCount N (N (2 + 1)) 2) J := by
    rw [hm2]
    rintro ⟨J, -, ⟨Q, hQ, hQδ⟩, -⟩
    have := hQ.isProbabilityMeasure
    have h := hr2 Q
    have h1 : 0 ≤ 1 / 1000 * (1 - q₁) ^ 6 * (1 - (Q {a}).toReal) ^ 16 := by positivity
    have h2 : 0 ≤ 729 / 1000 * q₁ ^ 6 * (Q {a}).toReal ^ 16 := by positivity
    rw [hδ] at hQδ
    linarith
  have hs2 : CappedRamp.stageStrength C P sz exactMeasure δ η N law 2 = ⊤ := by
    rw [hlaw]
    exact (CappedRamp.stageStrength_eq_top_iff C P sz exactMeasure hN hη.le hP 2).2
      (by rw [← hlaw]; exact hE2)
  have hJ2 : CappedRamp.stageFrontier C P sz exactMeasure δ η N law 2 = 3 := by
    rw [CappedRamp.stageFrontier, CappedRamp.truncationLevel_of_not_exists _ _ _ _ _ _ _ _ hE2]
    have : sSup (sz '' {τ | (P : Measure T) {τ} ≠ 0}) = 2 := by
      refine IsGreatest.csSup_eq ⟨⟨b, hP b, hsb⟩, ?_⟩
      rintro _ ⟨τ, -, rfl⟩
      exact Nat.le_of_lt_succ (hsz τ)
    rw [this]
  have hl2 := CappedRamp.isLeastReadingProjection_stageLaws_of_not_exists C P sz exactMeasure
    (δ := δ) (η := η) (N := N) hP 2 (by rw [← hlaw]; exact hE2)
  rw [← hlaw, hm2] at hl2
  set q₂ := ((law 2 : Measure T) {a}).toReal with hq₂
  have hq₂0 : 0 ≤ q₂ := ENNReal.toReal_nonneg
  have hq₂1 : q₂ ≤ 1 := RepeatMeasure.toReal_measure_singleton_le_one (law 2 : Measure T) a
  have hq₂l : 44 / 100 ≤ q₂ := by
    by_contra hcon
    have hcon := not_le.1 hcon
    obtain ⟨Q, hQp, hQm, hQ⟩ := exists_isMember_truncatedSize_toReal_eq hT hsa.le hsb.ge
      (P : Measure T) (hP a) (hP b) (J := 3) (q := 465 / 1000) (by norm_num) (by norm_num)
      (by norm_num)
    have h := hl2.2.1 Q hQm.of_truncatedSize.isClosureMember
    have e1 := hr2 Q
    have e2 := hr2 (law 2 : Measure T)
    rw [hQ] at e1
    rw [← hq₂] at e2
    have e3 := pow_le_pow_left₀ (by norm_num) (by linarith : (56 / 100 : ℝ) ≤ 1 - q₂) 16
    have e4 : 0 ≤ 729 / 1000 * q₁ ^ 6 * q₂ ^ 16 := by positivity
    have e5 := pow_le_pow_left₀ (by norm_num) (by linarith : (689 / 1000 : ℝ) ≤ 1 - q₁) 6
    have hA : 1069 / 10000000 ≤ 1 / 1000 * (1 - q₁) ^ 6 := by
      have : (1069 / 10000000 : ℝ) ≤ 1 / 1000 * (689 / 1000) ^ 6 := by norm_num
      linarith
    set A := 1 / 1000 * (1 - q₁) ^ 6
    set B := 729 / 1000 * q₁ ^ 6
    have e6 := mul_le_mul_of_nonneg_left e3 (by linarith : 0 ≤ A)
    have e7 : A * (56 / 100) ^ 16 ≤ A * (1 - 465 / 1000) ^ 16 + B * (465 / 1000) ^ 16 := by
      linarith
    norm_num at e7
    linarith
  -- the relative entropies
  obtain ⟨hK1, hK1'⟩ := toReal_discreteRelEntropy_two hT hab (P : Measure T) (law 1 : Measure T) hP
  obtain ⟨hK2, hK2'⟩ := toReal_discreteRelEntropy_two hT hab (P : Measure T) (law 2 : Measure T) hP
  rw [hPa, hPb] at hK1' hK2'
  refine ⟨h0.1, fun h => hbase1 ?_, hs1.1, hs2, ?_, hJ2, ?_⟩
  · unfold CappedRamp.stageStrength at h
    rw [hm1] at h
    exact (leastStrength_eq_zero_iff P sz _ exactMeasure (hF 1) (by norm_num)).1 h
  · unfold CappedRamp.stageFrontier
    rw [hm1, hJ1]
  · rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hK2, ENNReal.ofReal_ne_top⟩) hK1,
      ENNReal.toReal_add hK2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le, hK1', hK2']
    have := le_relEntropy_of_le hq₁0 hqa
    have := relEntropy_le_of_ge hq₂l hq₂1
    linarith

end TwoOutcomes

/-! ### The grammar -/

open Skeleton DerivationLaw

/-- **The two-size grammar**: rules `s = 0` and `A = 1`; `s → a | ⟨A⟩` (productions `0`, `1`) and
`A → b`. -/
abbrev skeleton : Skeleton (Fin 2) where
  Production R := Fin (if R = 0 then 2 else 1)
  eFin _ := inferInstance
  nonempty R := ⟨⟨0, by split_ifs <;> norm_num⟩⟩
  mult R p S := if R = 0 ∧ p.val = 1 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

lemma mult_zero_one_of_ne (U : Fin 2) (hU : U ≠ 1) :
    skeleton.mult 0 (1 : Fin 2) U = 0 := by
  fin_cases U
  · decide
  · exact absurd rfl hU

/-- The derivation `s → a` of the two-size grammar, of size `1`. -/
def shortDeriv : skeleton.Derivation 0 :=
  childlessDeriv (0 : Fin 2) (by decide)

/-- The derivation `A → b` of the two-size grammar. -/
def exitDeriv : skeleton.Derivation 1 :=
  childlessDeriv (0 : Fin 1) (by decide)

/-- The derivation `s → ⟨A⟩`, `A → b` of the two-size grammar, of size `2`. -/
def longDeriv : skeleton.Derivation 0 :=
  singleChildDeriv (1 : Fin 2) mult_zero_one_of_ne exitDeriv

/-- **The two derivations of the two-size grammar** from `s`: `s → a`, and `s → ⟨A⟩` with `A → b`.
-/
theorem eq_shortDeriv_or_eq_longDeriv (τ : skeleton.Derivation 0) :
    τ = shortDeriv ∨ τ = longDeriv := by
  cases τ with
  | node p ch =>
    obtain rfl | rfl : p = (0 : Fin 2) ∨ p = (1 : Fin 2) := by
      change Fin 2 at p; fin_cases p <;> simp
    · exact Or.inl (node_eq_childlessDeriv (G := skeleton) (R := 0) (0 : Fin 2) (by decide) ch)
    · refine Or.inr ((node_eq_singleChildDeriv (G := skeleton) (R := 0) (1 : Fin 2)
        mult_zero_one_of_ne (by decide : skeleton.mult 0 (1 : Fin 2) 1 = 1) ch).trans
          (congrArg _ ?_))
      cases ch 1 ⟨0, by decide⟩ with
      | node p' ch' =>
        obtain rfl : p' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact node_eq_childlessDeriv (G := skeleton) (R := 1) (0 : Fin 1) (by decide) ch'

lemma nodeCount_shortDeriv : nodeCount shortDeriv = 1 := nodeCount_childlessDeriv _ _

lemma nodeCount_longDeriv : nodeCount longDeriv = 2 := by
  rw [longDeriv, nodeCount_singleChildDeriv _ _ (by decide : skeleton.mult 0 (1 : Fin 2) 1 = 1),
    exitDeriv, nodeCount_childlessDeriv]

lemma shortDeriv_ne_longDeriv : shortDeriv ≠ longDeriv := fun h => by
  have := congrArg nodeCount h
  rw [nodeCount_shortDeriv, nodeCount_longDeriv] at this
  norm_num at this

/-- **The two-size grammar is productive and its start reaches every rule.** -/
theorem admissible : skeleton.Productive ∧ skeleton.IsPreconditioned 0 := by
  refine ⟨(absorbing_iff_productive skeleton).1 fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · exact ⟨shortDeriv⟩
    · exact ⟨exitDeriv⟩
  · fin_cases R
    · exact (reach_iff_eq_or_reach skeleton).2 (Or.inl rfl)
    · exact (reach_iff_eq_or_reach skeleton).2
        (Or.inr (Relation.TransGen.single ⟨(1 : Fin 2), by decide⟩))

/-- **Every proper law of the two-size grammar with the start row `(9/10, 1/10)`** is strictly
positive and subcritical. -/
theorem isPositiveLaw_and_isSubcriticalLaw {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hP0 : P 0 = ![9 / 10, 1 / 10]) :
    skeleton.IsPositiveLaw P ∧ skeleton.IsSubcriticalLaw P := by
  have h00 : P 0 (0 : Fin 2) = 9 / 10 := by rw [hP0]; rfl
  have h01 : P 0 (1 : Fin 2) = 1 / 10 := by rw [hP0]; rfl
  have h1 : P 1 (0 : Fin 1) = 1 := by
    have h := hPp.2 1
    change ∑ p : Fin 1, P 1 p = 1 at h
    rwa [Fin.sum_univ_one] at h
  refine ⟨fun R p => ?_, isSubcriticalLaw_of_meanMatrix_mulVec_lt hPp.1 (d := ![2, 1])
    (fun R => by fin_cases R <;> norm_num) fun R => ?_⟩
  · fin_cases R
    · change Fin 2 at p
      fin_cases p
      · exact h00.symm ▸ (by norm_num)
      · exact h01.symm ▸ (by norm_num)
    · obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact h1.symm ▸ one_pos
  · fin_cases R
    · have : (skeleton.meanMatrix P).mulVec ![2, 1] 0 = P 0 (1 : Fin 2) := by
        have h : ∀ S : Fin 2, skeleton.meanMatrix P 0 S =
            P 0 (0 : Fin 2) * (skeleton.mult 0 (0 : Fin 2) S : ℝ) +
              P 0 (1 : Fin 2) * (skeleton.mult 0 (1 : Fin 2) S : ℝ) :=
          fun S => Fin.sum_univ_two (fun p : Fin 2 => P 0 p * (skeleton.mult 0 p S : ℝ))
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
        simp
      change (skeleton.meanMatrix P).mulVec ![2, 1] 0 < 2
      rw [this, h01]; norm_num
    · have : (skeleton.meanMatrix P).mulVec ![2, 1] 1 = 0 := by
        have h : ∀ S : Fin 2, skeleton.meanMatrix P 1 S =
            P 1 (0 : Fin 1) * (skeleton.mult 1 (0 : Fin 1) S : ℝ) :=
          fun S => Fin.sum_univ_one (fun p : Fin 1 => P 1 p * (skeleton.mult 1 p S : ℝ))
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
        simp
      change (skeleton.meanMatrix P).mulVec ![2, 1] 1 < 1
      rw [this]; norm_num

/-- **The relative entropy of the stage laws falls into a stage of infinite strength**, on the
two-size grammar `s → a | ⟨A⟩`, `A → b`, whose start reaches every rule and which has two
derivations, of sizes `1` and `2`. Every proper law with the start row `(9/10, 1/10)` is strictly
positive, subcritical and, at every positive charge, the chart image of a share vector. For the
sweep from it, at every ratio cap, under the exact measure, with the budget `77785/100000`, every
tolerance `0 < η ≤ 1/4` and the geometric clock from `1`: stage `1` has a strength that is neither
zero nor infinite, stage `2` has infinite strength, both frontiers are `3`, and the relative entropy
from the base falls from stage `1` to stage `2` by more than `η`. -/
theorem discreteRelEntropy_stageLaws_two_add_lt :
    skeleton.Productive ∧ skeleton.IsPreconditioned 0 ∧
    ∀ (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P), P 0 = ![9 / 10, 1 / 10] →
      skeleton.IsPositiveLaw P ∧ skeleton.IsSubcriticalLaw P ∧
      (∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
        ∃ m : skeleton.ProdFun, skeleton.IsShareVector m ∧ skeleton.chart γ m = P) ∧
      ∀ Pm : ProbabilityMeasure (skeleton.Derivation 0),
        (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0 →
        ∀ (C : CappedRamp.RatioCap.{0} (skeleton.Derivation 0)) (η : ℝ), 0 < η → η ≤ 1 / 4 →
          let N := StageClock.geometricCheckpoints 1
          let law := CappedRamp.stageLaws C Pm nodeCount exactMeasure (77785 / 100000) η N
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (77785 / 100000) η N law 1 ≠ 0 ∧
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (77785 / 100000) η N law 1 ≠ ⊤ ∧
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (77785 / 100000) η N law 2 = ⊤ ∧
          CappedRamp.stageFrontier C Pm nodeCount exactMeasure (77785 / 100000) η N law 1 = 3 ∧
          CappedRamp.stageFrontier C Pm nodeCount exactMeasure (77785 / 100000) η N law 2 = 3 ∧
          InformationTheory.discreteRelEntropy (law 2 : Measure (skeleton.Derivation 0))
              (Pm : Measure (skeleton.Derivation 0)) + ENNReal.ofReal η <
            InformationTheory.discreteRelEntropy (law 1 : Measure (skeleton.Derivation 0))
              (Pm : Measure (skeleton.Derivation 0)) := by
  refine ⟨admissible.1, admissible.2, fun P hPp hP0 => ?_⟩
  obtain ⟨hpos, hsub⟩ := isPositiveLaw_and_isSubcriticalLaw hPp hP0
  refine ⟨hpos, hsub, fun γ hγ => ⟨skeleton.chartInv γ P,
    ChargedChartBijection.isShareVector_chartInv hγ hPp hpos hsub,
    ChargedChartBijection.chart_chartInv hγ hPp hpos hsub⟩, fun Pm hPm C η hη hη1 => ?_⟩
  have hPa : ((Pm : Measure (skeleton.Derivation 0)) {shortDeriv}).toReal = 9 / 10 := by
    have h : P 0 (0 : Fin 2) = 9 / 10 := by rw [hP0]; rfl
    rw [hPm, RootConditioning.derivationMeasure_singleton _ _ hsub, shortDeriv,
      prob_childlessDeriv, h, ENNReal.toReal_ofReal (by norm_num)]
  exact (stages_two eq_shortDeriv_or_eq_longDeriv shortDeriv_ne_longDeriv nodeCount_shortDeriv
    nodeCount_longDeriv Pm hPa C rfl hη hη1 rfl rfl).2

end PricedGrammars.TwoSizesSweepWitness
