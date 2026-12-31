/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapContract
public import PricedGrammars.Witness.ThreeSizesFactorFallNumbers
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannTuning
import PricedGrammars.Pricing.FlatBaseLaws
import PricedGrammars.Pricing.FlatBaseMaxEntropy
import PricedGrammars.Sweep.Ramp.GeometricClockStages
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.StageLevelReadings

/-!
# The three-size grammars: a stage's factor falls in the size

From the flat base a longer derivation is the rarer, and one would expect a stage of the sweep to
thin it the less. On the grammar with `10⁶` derivations of size `1`, three of size `2` and `13·10⁶`
of size `k + 3`, `k ≥ 10⁶`, at the budget `10⁻⁶`, the third stage does the reverse. The second
stage, at a very large strength, raises the three derivations of size `2` until they are as stale as
the many of size `1`; at the third stage those three, few and already drawn from heavily, are the
staler, and are thinned the more.

## Main results

* `ThreeSizesFactorFallWitness.factor_size_two_lt_factor_size_one` — on the grammars, from the flat
  base: at stage `2` the factor `Q(τ)/P(τ)` at size `2` is strictly below the factor at size `1`,
  the strength being positive and finite and the frontier beyond `2`.
* `ThreeSizesFactorFallWitness.stages_factor_fall` — the same on any outcomes of three sizes with
  these counts, at the base masses `ThreeSizesFactorFallWitness.IsWitnessBase`.
* `ThreeSizesFactorFallWitness.stage_zero`, `ThreeSizesFactorFallWitness.stage_one` — the two stages
  before it: the base itself, and a law that spends the whole budget.
* `ThreeSizesFactorFallWitness.isWitnessBase_of_geometric` — masses `x^{|τ|}/Z` of the flat base's
  mean size are such base masses.
* `ThreeSizesFactorFallWitness.chargedLfp_unitCharge_equalShares` — the solved unit charge at equal
  shares, which is the flat base's expected size
  (`Skeleton.hasSum_prob_sizeTiltRows_boltzmannParameter_mul_nodeCount`).

## Modeling decisions

* The flat base is the pricing output at the unit charge of the Boltzmann share vector
  `Skeleton.boltzmannShares`; its tuned parameter is not computed, only bracketed from its expected
  size.
* A stage's factor at a derivation is the quotient `Q(τ)/P(τ)` in `[0, ∞]`; the base charges every
  derivation, so it is finite.
* The sweep is `CappedRamp.stageLaws` at the exact measure and any ratio cap, on the geometric clock
  from `1`, whose first three stages draw `3`, `6` and `16` times.

## Scope

* A hand-built family of grammars with one budget: a witness that the factor of a stage need not
  grow with the size, though the base is flat. It says nothing of smaller counts, and nothing of a
  stage after the third.

## Tags

witness, sweep, size factor, flat base
-/

@[expose] public section

open MeasureTheory PricedGrammars.Occupancy PricedGrammars.Ramp ClassInvariantLaw

open scoped ENNReal NNReal

namespace PricedGrammars.ThreeSizesFactorFallWitness

open ThreeSizesSweepWitness ThreeSizesFactorFall

section Stages

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] {sz : T → ℕ} {K L s : ℕ}

/-- **The data of a stage at which some level qualifies**: its frontier, its finite strength, its
law as the truncated projection at both, and its reading: at most the budget, and equal to it at a
positive strength. Here the measure is exact, the clock is slack and `law` is the sweep's sequence
of stage laws from `P`. -/
lemma exists_stage_data [Countable T] (C : CappedRamp.RatioCap.{0} T)
    (P : ProbabilityMeasure T) {δ η : ℝ} {N : ℕ → ℕ} {σ : ℝ}
    (hN : StageClock.IsSlackCheckpoints N σ) {law : ℕ → ProbabilityMeasure T}
    (hlaw : law = CappedRamp.stageLaws C P sz exactMeasure δ η N) (k : ℕ) {m : ℕ}
    (hm : StageClock.stageDrawCount N (N (k + 1)) k = m)
    (hE : ∃ J, CappedRamp.IsQualifyingLevel C P sz exactMeasure δ η
      (StageClock.earlierStages N law k) m J) :
    ∃ (J : ℕ) (lam : ℝ≥0), CappedRamp.stageFrontier C P sz exactMeasure δ η N law k = J ∧
      CappedRamp.stageStrength C P sz exactMeasure δ η N law k = lam ∧
      law k = truncatedProjection P sz J exactMeasure (StageClock.earlierStages N law k) m lam ∧
      exactMeasure.reading (StageClock.earlierStages N law k) (law k : Measure T) m ≤ δ ∧
      (0 < lam → exactMeasure.reading (StageClock.earlierStages N law k) (law k : Measure T) m =
        δ) := by
  have h := CappedRamp.stageLaws_spec_of_exists C P sz exactMeasure hN k
    (by rw [← hlaw, hm]; exact hE)
  rw [← hlaw, hm] at h
  refine ⟨_, _, rfl, (ENNReal.coe_toNNReal h.1).symm, h.2.1, h.2.2.1, fun h0 => h.2.2.2 ?_⟩
  rw [← ENNReal.coe_toNNReal h.1]
  exact ENNReal.coe_pos.2 h0

variable [Fintype T]

/-- **The point masses of a ramp on three sizes**, at a level `J ≥ 3`, where the miss probability
`miss` of the history reads the size alone: there is `Z > 0` with
`v = p·e^{−λ(1 − miss·(1 − v)^{m−1})}/Z` at every outcome. Here the outcomes are those of three
sizes with three of size `2`, `P` has positive masses `p` by size, the history's stage laws are
probability laws, `m ≥ 1`, and `Q`, with masses `v` by size, is the truncated projection at strength
`λ` under the exact measure. -/
lemma exists_normalizer (h : IsThreeSize sz K 3 L s) (P : ProbabilityMeasure T) {p : ℕ → ℝ}
    (hp : ∀ n, 0 < p n) (hP : ∀ τ, ((P : Measure T) {τ}).toReal = p (sz τ)) {κ : Type*}
    {F : DrawFamily T κ} (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ}
    (hm : 1 ≤ m) {miss : ℕ → ℝ} (hmiss : ∀ τ, (F.missProb τ).toReal = miss (sz τ)) {lam : ℝ≥0}
    {J : ℕ} (hJ : 3 ≤ J) {Q : ProbabilityMeasure T}
    (hQ : Q = truncatedProjection P sz J exactMeasure F m lam) {v : ℕ → ℝ}
    (hv : ∀ τ, ((Q : Measure T) {τ}).toReal = v (sz τ)) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ τ, v (sz τ) =
      p (sz τ) * Real.exp (-(lam * (1 - miss (sz τ) * (1 - v (sz τ)) ^ (m - 1)))) / Z := by
  have hP0 : ∀ τ, (P : Measure T) {τ} ≠ 0 := fun τ h0 => by
    have := hP τ
    rw [h0, ENNReal.toReal_zero] at this
    exact (hp _).ne this
  have hs3 := h.three_le
  obtain ⟨Z, hZ, -, hpt⟩ := exists_truncatedProjection_singleton_eq P sz hF hm lam J hP0
    fun τ τ' hττ => by
      have hsz : sz τ = sz τ' := by
        rw [truncatedSize, truncatedSize] at hττ
        have h1 : min (sz τ) J = min (sz τ') J :=
          Nat.cast_injective (R := ℕ∞) (by
            rwa [Nat.mono_cast.map_min, Nat.mono_cast.map_min])
        rcases h.cases τ with h2 | h2 | h2 <;> rcases h.cases τ' with h3 | h3 | h3 <;> omega
      refine ⟨(ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_,
        (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top ENNReal.one_ne_top
          (F.missProb_le_one τ)) (ne_top_of_le_ne_top ENNReal.one_ne_top
            (F.missProb_le_one τ'))).1 ?_⟩
      · rw [hP, hP, hsz]
      · rw [hmiss, hmiss, hsz]
  refine ⟨Z, hZ, fun τ => ?_⟩
  have h1 := hpt τ
  rwa [← hQ, hv, hP, hmiss] at h1

omit [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T] in
/-- At strength zero masses of the ramp's form keep the base's ratio, so the long outcomes keep the
factor of size `2`: `v 2·p s = v s·p 2`. Here `v (sz τ) = p (sz τ)·e^{−λ·g (sz τ)}/Z` at every
outcome `τ`, `λ = 0`, and there are outcomes of sizes `2` and `s`. -/
lemma tied_of_zero {p v : ℕ → ℝ} (g : ℕ → ℝ) {lam : ℝ≥0} {Z : ℝ} {τ₂ τ₃ : T} (h2 : sz τ₂ = 2)
    (h3 : sz τ₃ = s) (h : ∀ τ, v (sz τ) = p (sz τ) * Real.exp (-(lam * g (sz τ))) / Z)
    (hl : lam = 0) : v 2 * p s = v s * p 2 := by
  have e2 := h τ₂
  have e3 := h τ₃
  rw [h2, hl, NNReal.coe_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at e2
  rw [h3, hl, NNReal.coe_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at e3
  rw [e2, e3]
  ring

/-- **The base masses of the witness**, by size: `p n` is the mass of one outcome of size `n`, for
the witness's counts (`10⁶` outcomes of size `1`, three of size `2` and `13·10⁶` of size `s`). It is
positive at every `n`, at size `2` it is between `0.19/10⁶` and `0.1905/10⁶`, and the long outcomes,
those of size `s`, have together at most `e^(−900000)`. -/
structure IsWitnessBase (p : ℕ → ℝ) (s : ℕ) : Prop where
  /-- Every mass is positive. -/
  pos : ∀ n, 0 < p n
  /-- The mass of one outcome of size `2` is at least `0.19/10⁶`. -/
  le_two : 19 / 100 ≤ 10 ^ 6 * p 2
  /-- The mass of one outcome of size `2` is at most `0.1905/10⁶`. -/
  two_le : 10 ^ 6 * p 2 ≤ 1905 / 10000
  /-- The long outcomes hold together at most `e^(−900000)`. -/
  last_le_exp : 13 * 10 ^ 6 * p s ≤ Real.exp (-900000)

/-- At the base masses of the witness the long outcomes hold together at most `10⁻⁹`. -/
theorem IsWitnessBase.last_le {p : ℕ → ℝ} {s : ℕ} (h : IsWitnessBase p s) :
    13 * 10 ^ 6 * p s ≤ 1 / 10 ^ 9 :=
  h.last_le_exp.trans ThreeSizesFactorFall.exp_neg_nine_hundred_thousand_le

/-- The scaled masses of a probability law whose masses `v` read the size add to one:
`10⁶·v 1 + 3·(10⁶·v 2)/10⁶ + 13·10⁶·v s = 1`. Here the outcomes have the witness's counts, `s` their
third size. -/
lemma sum_scaled (h : IsThreeSize sz K 3 L s) (hK : (K : ℝ) = 10 ^ 6)
    (hL : (L : ℝ) = 13 * 10 ^ 6) (Q : Measure T) [IsProbabilityMeasure Q] {v : ℕ → ℝ}
    (hv : ∀ τ, (Q {τ}).toReal = v (sz τ)) :
    10 ^ 6 * v 1 + 3 * (10 ^ 6 * v 2) / 10 ^ 6 + 13 * 10 ^ 6 * v s = 1 := by
  have h1 := h.sum_mass Q hv
  rw [hK, hL] at h1
  push_cast at h1
  rw [← h1]
  ring

/-- The mass of the `10⁶` outcomes of size `1` together is between `1 − 10⁻⁶` and `1`. Here the
outcomes have the witness's counts and `P` is a probability law whose point masses are the witness's
base masses `p`, read by size. -/
lemma IsWitnessBase.one_mem (h : IsThreeSize sz K 3 L s) (hK : (K : ℝ) = 10 ^ 6)
    (hL : (L : ℝ) = 13 * 10 ^ 6) (P : ProbabilityMeasure T) {p : ℕ → ℝ} (hb : IsWitnessBase p s)
    (hP : ∀ τ, ((P : Measure T) {τ}).toReal = p (sz τ)) :
    999999 / 1000000 ≤ 10 ^ 6 * p 1 ∧ 10 ^ 6 * p 1 ≤ 1 := by
  have hsum := sum_scaled h hK hL (P : Measure T) hP
  have h2 := hb.pos 2
  have h3 := hb.pos s
  have h4 := hb.two_le
  have h5 := hb.last_le
  norm_num at hsum h4 h5 ⊢
  constructor <;> linarith

omit [MeasurableSingletonClass T] [Fintype T] in
/-- A probability law whose point masses are the witness's base masses, read by size, charges every
outcome. -/
lemma IsWitnessBase.ne_zero {P : ProbabilityMeasure T} {p : ℕ → ℝ} (hb : IsWitnessBase p s)
    (hP : ∀ τ, ((P : Measure T) {τ}).toReal = p (sz τ)) (τ : T) : (P : Measure T) {τ} ≠ 0 :=
  fun h0 => by
    have := hP τ
    rw [h0, ENNReal.toReal_zero] at this
    exact (hb.pos _).ne this

omit [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T] in
/-- A tie of the long outcomes to those of size `2`, in the scaled masses. -/
lemma tie_scaled {p v : ℕ → ℝ} (h : v 2 * p s = v s * p 2) :
    13 * 10 ^ 6 * v s * (10 ^ 6 * p 2) = 10 ^ 6 * v 2 * (13 * 10 ^ 6 * p s) := by
  linear_combination (-13 * 10 ^ 12) * h

/-- **Stage `0` is the base**, at strength zero. Here the outcomes have the witness's three sizes
and counts, `P` has the witness's base masses, the measure is exact, the budget is `10⁻⁶`, the clock
is geometric from `1` and the tolerance is nonnegative. -/
lemma stage_zero (h : IsThreeSize sz K 3 L s) (hK : (K : ℝ) = 10 ^ 6)
    (hL : (L : ℝ) = 13 * 10 ^ 6) (P : ProbabilityMeasure T) {p : ℕ → ℝ} (hb : IsWitnessBase p s)
    (hP : ∀ τ, ((P : Measure T) {τ}).toReal = p (sz τ)) (C : CappedRamp.RatioCap.{0} T) {δ : ℝ}
    (hδ : δ = 1 / 10 ^ 6) {η : ℝ} (hη : 0 ≤ η) {N : ℕ → ℕ}
    (hNdef : N = StageClock.geometricCheckpoints 1) {law : ℕ → ProbabilityMeasure T}
    (hlaw : law = CappedRamp.stageLaws C P sz exactMeasure δ η N) :
    CappedRamp.stageStrength C P sz exactMeasure δ η N law 0 = 0 ∧ law 0 = P := by
  have hN : StageClock.IsSlackCheckpoints N 1 := by
    rw [hNdef]; exact StageClock.isSlackCheckpoints_geometricCheckpoints_one
  have hd0 := StageClock.stageDrawCount_geometricCheckpoints_one.1
  rw [← hNdef] at hd0
  have ha0 : 0 < 10 ^ 6 * p 1 := mul_pos (by norm_num) (hb.pos 1)
  have hc0 : 0 < 13 * 10 ^ 6 * p s := mul_pos (by norm_num) (hb.pos s)
  have h1 : exactMeasure.reading (StageClock.earlierStages N law 0) (P : Measure T) 3 ≤ δ := by
    have h2 := h.reading_zero law (P : Measure T) hP
    have h3 := total_scaled (p 1) 0 0 (p 2) 0 0 (p s) 0 0
    have h4 := total_base_le ha0.le (by linarith [hb.le_two]) (by linarith [hb.two_le]) hc0.le
      (sum_scaled h hK hL (P : Measure T) hP)
    rw [← hNdef, hK, hL] at h2
    simp only [mul_zero] at h3
    push_cast at h2
    rw [h3, ← h2] at h4
    rw [hδ]
    norm_num at h4 ⊢
    linarith
  rw [hlaw] at h1 ⊢
  exact CappedRamp.stage_eq_base_of_reading_le C P sz exactMeasure hN hη 0 le_rfl
    (fun i _ => i.elim0) (by rw [hd0]; exact h1)

/-- **Stage `1`**: its masses read the size, use the whole budget, and lie where
`ThreeSizesFactorFall.stageOne_numbers` puts them. Here the outcomes have the witness's counts, `P`
has the witness's base masses, which are those of stage `0`, the measure is exact, the budget is
`10⁻⁶`, the clock is geometric from `1` and the tolerance is nonnegative. -/
lemma stage_one (h : IsThreeSize sz K 3 L s) (hK : (K : ℝ) = 10 ^ 6)
    (hL : (L : ℝ) = 13 * 10 ^ 6) (P : ProbabilityMeasure T) {p : ℕ → ℝ}
    (hbase : IsWitnessBase p s) (hP : ∀ τ, ((P : Measure T) {τ}).toReal = p (sz τ))
    (C : CappedRamp.RatioCap.{0} T) {δ : ℝ} (hδ : δ = 1 / 10 ^ 6) {η : ℝ} (hη : 0 ≤ η) {N : ℕ → ℕ}
    (hNdef : N = StageClock.geometricCheckpoints 1) {law : ℕ → ProbabilityMeasure T}
    (hlaw : law = CappedRamp.stageLaws C P sz exactMeasure δ η N)
    (hu : ∀ τ, ((law 0 : Measure T) {τ}).toReal = p (sz τ)) :
    ∃ u : ℕ → ℝ, (∀ n, 0 < u n) ∧ (∀ τ, ((law 1 : Measure T) {τ}).toReal = u (sz τ)) ∧
      total (10 ^ 6 * p 1) (10 ^ 6 * u 1) 0 (10 ^ 6 * p 2) (10 ^ 6 * u 2) 0
        (13 * 10 ^ 6 * p s) (13 * 10 ^ 6 * u s) 0 = 9 ∧
      2 / 10 ≤ 10 ^ 6 * u 1 ∧ 10 ^ 6 * u 1 ≤ 2505 / 10000 ∧ 10 ^ 6 * u 2 ≤ 1 ∧
      3 * (10 ^ 6 * p 1) + 5 * (10 ^ 6 * u 1) - 3 * (10 ^ 6 * p 2) - 1 / 1000 ≤
        5 * (10 ^ 6 * u 2) := by
  have hs3 := h.three_le
  have hP0 := hbase.ne_zero hP
  have hN : StageClock.IsSlackCheckpoints N 1 := by
    rw [hNdef]; exact StageClock.isSlackCheckpoints_geometricCheckpoints_one
  obtain ⟨-, hd1, hd2⟩ := StageClock.stageDrawCount_geometricCheckpoints_one
  rw [← hNdef] at hd1
  obtain ⟨ha, hm1⟩ := hbase.one_mem h hK hL P hP
  have hc2 := hbase.last_le
  obtain ⟨hp, hb, hb1, hc1⟩ := hbase
  obtain ⟨τ₁, hτ₁⟩ := h.exists_one
  obtain ⟨τ₂, hτ₂⟩ := h.exists_two
  obtain ⟨τ₃, hτ₃⟩ := h.exists_last
  have ha0 : 0 < 10 ^ 6 * p 1 := mul_pos (by norm_num) (hp 1)
  have hc0 : 0 < 13 * 10 ^ 6 * p s := mul_pos (by norm_num) (hp s)
  have hsum := sum_scaled h hK hL (P : Measure T) hP
  have hr1 : ∀ {Q : Measure T} [IsProbabilityMeasure Q] {v : ℕ → ℝ},
      (∀ τ, (Q {τ}).toReal = v (sz τ)) →
        10 ^ 6 * (9 * exactMeasure.reading (StageClock.earlierStages N law 1) Q 6) =
          total (10 ^ 6 * p 1) (10 ^ 6 * v 1) 0 (10 ^ 6 * p 2) (10 ^ 6 * v 2) 0
            (13 * 10 ^ 6 * p s) (13 * 10 ^ 6 * v s) 0 := by
    intro Q _ v hv
    have h2 := h.reading_one law hu Q hv
    have h3 := total_scaled (p 1) (v 1) 0 (p 2) (v 2) 0 (p s) (v s) 0
    rw [← hNdef, hK, hL] at h2
    simp only [mul_zero] at h3
    push_cast at h2
    rw [h3, ← h2]
  have hF1 := fun i (_ : i ∈ (StageClock.earlierStages N law 1).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law 1 i
  have hE1 : ∃ J, CappedRamp.IsQualifyingLevel C P sz exactMeasure δ η
      (StageClock.earlierStages N law 1) 6 J := by
    obtain ⟨Q, hQp, hQm, hQ⟩ := h.exists_isMember (P : Measure T) hp hP
      (a := 1 / 1000 / 10 ^ 6) (b := 1 / 1000 / 10 ^ 6)
      (c := (1 - 1 / 1000 - 3 / 1000 / 10 ^ 6) / (13 * 10 ^ 6)) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hK, hL]; norm_num)
    refine CappedRamp.exists_isQualifyingLevel_of_isMember_lt C P hP0 sz exactMeasure hF1
      (by norm_num) hη (hQm 3 le_rfl).of_truncatedSize ?_
    have h1 := hr1 (v := fun n => if n = 1 then 1 / 1000 / 10 ^ 6 else if n = 2 then
      1 / 1000 / 10 ^ 6 else (1 - 1 / 1000 - 3 / 1000 / 10 ^ 6) / (13 * 10 ^ 6)) hQ
    simp only [if_true, if_neg (show ¬ (2 : ℕ) = 1 by norm_num), if_neg (show ¬ s = 1 by omega),
      if_neg (show ¬ s = 2 by omega)] at h1
    rw [mul_div_cancel₀ _ (by norm_num : (10 ^ 6 : ℝ) ≠ 0),
      mul_div_cancel₀ _ (by norm_num : (13 * 10 ^ 6 : ℝ) ≠ 0)] at h1
    have h2 := stageOne_test_lt ha0.le hm1 (by linarith : 0 ≤ 10 ^ 6 * p 2) (by linarith) hc0.le hc2
      (σ := 1 - 1 / 1000 - 3 / 1000 / 10 ^ 6) (by norm_num) (by norm_num)
    rw [← h1] at h2
    rw [hδ, lt_div_iff₀ (by norm_num)]
    linarith
  obtain ⟨J₁, l₁, -, -, hlaw1, hle1, hpos1⟩ := exists_stage_data C P hN hlaw 1 hd1 hE1
  have hmem1 : IsMember (P : Measure T) (truncatedSize sz J₁) (law 1 : Measure T) := by
    rw [hlaw1]
    exact (isMinimizer_truncatedProjection P exactMeasure sz J₁ hF1 (by norm_num) l₁).1
  obtain ⟨u, hu0, hu1, hu2⟩ := h.exists_mass (P : Measure T) hp hP hmem1
  have hy0 : 0 < 10 ^ 6 * u 1 := mul_pos (by norm_num) (hu0 1)
  have hw0 : 0 < 10 ^ 6 * u 2 := mul_pos (by norm_num) (hu0 2)
  have hσ0 : 0 < 13 * 10 ^ 6 * u s := mul_pos (by norm_num) (hu0 s)
  have hsum1 := sum_scaled h hK hL (law 1 : Measure T) hu1
  have hle1' : total (10 ^ 6 * p 1) (10 ^ 6 * u 1) 0 (10 ^ 6 * p 2) (10 ^ 6 * u 2) 0
      (13 * 10 ^ 6 * p s) (13 * 10 ^ 6 * u s) 0 ≤ 9 := by
    rw [← hr1 hu1]
    rw [hδ, le_div_iff₀ (by norm_num)] at hle1
    linarith
  have hJ1 : 3 ≤ J₁ := by
    by_contra hcon
    have hJ : J₁ ≤ 2 := by omega
    exact stageOne_tied_false ha hm1 hb hb1 hc0.le hc2 hy0.le hw0.le hσ0.le hsum1
      (tie_scaled (hu2 hJ)) hle1'
  obtain ⟨Z₁, hZ1, hpt1⟩ := exists_normalizer h P hp hP hF1 (by norm_num)
    (miss := fun n => (1 - p n) ^ 3) (fun τ => by
      rw [hNdef, ((StageClock.earlierStages_geometricCheckpoints_one law).2 τ).2, hu]) hJ1 hlaw1 hu1
  have hform1 : ∀ {n : ℕ} {q : ℝ}, 0 < q → (∃ τ, sz τ = n) → q * u n =
      q * p n * Real.exp (-(l₁ * stale (q * p n / q) (q * u n / q) 0 5 0)) / Z₁ := by
    rintro n q hq ⟨τ, rfl⟩
    rw [mul_div_cancel_left₀ _ hq.ne', mul_div_cancel_left₀ _ hq.ne', stale]
    nth_rewrite 1 [hpt1 τ]
    norm_num
    ring
  have htot1 : total (10 ^ 6 * p 1) (10 ^ 6 * u 1) 0 (10 ^ 6 * p 2) (10 ^ 6 * u 2) 0
      (13 * 10 ^ 6 * p s) (13 * 10 ^ 6 * u s) 0 = 9 := by
    refine le_antisymm hle1' ?_
    rcases eq_or_lt_of_le (zero_le (a := l₁)) with hl | hl
    · -- at strength zero the law is the base, which ties the long outcomes to those of size `2`
      exact absurd hle1' fun hle => stageOne_tied_false ha hm1 hb hb1 hc0.le hc2 hy0.le hw0.le
        hσ0.le hsum1 (tie_scaled <| tied_of_zero
          (fun n => 1 - (1 - p n) ^ 3 * (1 - u n) ^ 5) hτ₂ hτ₃ hpt1 hl.symm) hle
    · rw [← hr1 hu1, hpos1 hl, hδ]
      norm_num
  exact ⟨u, hu0, hu1, htot1, stageOne_numbers ha0 hb hb1 hc0 hc1 hsum hy0 hw0 hσ0 hsum1
    l₁.coe_nonneg hZ1 (hform1 (by norm_num) ⟨τ₁, hτ₁⟩) (hform1 (by norm_num) ⟨τ₂, hτ₂⟩)
    (hform1 (by norm_num) ⟨τ₃, hτ₃⟩) htot1⟩

/-- **Three stages on three sizes.** `10⁶` outcomes of size `1`, three of size `2` and `13·10⁶` of
size `s ≥ 3`, at the base masses `IsWitnessBase`. Under the exact measure, the budget `1/10⁶`, the
geometric clock from `1` and any ratio cap and tolerance `η ≥ 0`, stage `2` has a positive finite
strength and a frontier beyond `2`, and its factor at size `2` is strictly below its factor at size
`1`. -/
theorem stages_factor_fall (h : IsThreeSize sz K 3 L s) (hK : (K : ℝ) = 10 ^ 6)
    (hL : (L : ℝ) = 13 * 10 ^ 6) (P : ProbabilityMeasure T) {p : ℕ → ℝ}
    (hbase : IsWitnessBase p s) (hP : ∀ τ, ((P : Measure T) {τ}).toReal = p (sz τ))
    (C : CappedRamp.RatioCap.{0} T) {δ : ℝ} (hδ : δ = 1 / 10 ^ 6) {η : ℝ} (hη : 0 ≤ η) {N : ℕ → ℕ}
    (hNdef : N = StageClock.geometricCheckpoints 1) {law : ℕ → ProbabilityMeasure T}
    (hlaw : law = CappedRamp.stageLaws C P sz exactMeasure δ η N) :
    CappedRamp.stageStrength C P sz exactMeasure δ η N law 2 ≠ 0 ∧
      CappedRamp.stageStrength C P sz exactMeasure δ η N law 2 ≠ ⊤ ∧
      2 < CappedRamp.stageFrontier C P sz exactMeasure δ η N law 2 ∧
      ∀ τ τ', sz τ = 1 → sz τ' = 2 →
        (law 2 : Measure T) {τ'} / (P : Measure T) {τ'} <
          (law 2 : Measure T) {τ} / (P : Measure T) {τ} := by
  have hu : ∀ τ, ((law 0 : Measure T) {τ}).toReal = p (sz τ) := by
    rw [(stage_zero h hK hL P hbase hP C hδ hη hNdef hlaw).2]; exact hP
  obtain ⟨u, hu0, hu1, htot1, hyl, hyu, hw1, hyw⟩ :=
    stage_one h hK hL P hbase hP C hδ hη hNdef hlaw hu
  have hs3 := h.three_le
  have hP0 := hbase.ne_zero hP
  have hN : StageClock.IsSlackCheckpoints N 1 := by
    rw [hNdef]; exact StageClock.isSlackCheckpoints_geometricCheckpoints_one
  obtain ⟨-, hd1, hd2⟩ := StageClock.stageDrawCount_geometricCheckpoints_one
  rw [← hNdef] at hd2
  obtain ⟨ha, hm1⟩ := hbase.one_mem h hK hL P hP
  have hc2 := hbase.last_le
  obtain ⟨hp, hb, hb1, hc1⟩ := hbase
  obtain ⟨τ₁, hτ₁⟩ := h.exists_one
  obtain ⟨τ₂, hτ₂⟩ := h.exists_two
  obtain ⟨τ₃, hτ₃⟩ := h.exists_last
  have ha0 : 0 < 10 ^ 6 * p 1 := mul_pos (by norm_num) (hp 1)
  have hc0 : 0 < 13 * 10 ^ 6 * p s := mul_pos (by norm_num) (hp s)
  have hsum := sum_scaled h hK hL (P : Measure T) hP
  have hy0 : 0 < 10 ^ 6 * u 1 := mul_pos (by norm_num) (hu0 1)
  have hw0 : 0 < 10 ^ 6 * u 2 := mul_pos (by norm_num) (hu0 2)
  have hσ0 : 0 < 13 * 10 ^ 6 * u s := mul_pos (by norm_num) (hu0 s)
  have hsum1 := sum_scaled h hK hL (law 1 : Measure T) hu1
  have hσ1 : 13 * 10 ^ 6 * u s ≤ 1 - 10 ^ 6 * u 1 := by
    have : 0 ≤ 3 * (10 ^ 6 * u 2) / 10 ^ 6 := by positivity
    linarith
  have hF2 := fun i (_ : i ∈ (StageClock.earlierStages N law 2).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law 2 i
  have hr2 : ∀ {Q : Measure T} [IsProbabilityMeasure Q] {v : ℕ → ℝ},
      (∀ τ, (Q {τ}).toReal = v (sz τ)) →
        10 ^ 6 * (25 * exactMeasure.reading (StageClock.earlierStages N law 2) Q 16) =
          total (10 ^ 6 * p 1) (10 ^ 6 * u 1) (10 ^ 6 * v 1) (10 ^ 6 * p 2) (10 ^ 6 * u 2)
            (10 ^ 6 * v 2) (13 * 10 ^ 6 * p s) (13 * 10 ^ 6 * u s) (13 * 10 ^ 6 * v s) := by
    intro Q _ v hv
    have h2 := h.reading_two law hu hu1 Q hv
    rw [← hNdef, hK, hL] at h2
    push_cast at h2
    rw [total_scaled, ← h2]
  have hE2 : ∃ J, CappedRamp.IsQualifyingLevel C P sz exactMeasure δ η
      (StageClock.earlierStages N law 2) 16 J := by
    obtain ⟨Q, hQp, hQm, hQ⟩ := h.exists_isMember (P : Measure T) hp hP
      (a := 1 / 1000 / 10 ^ 6) (b := 1 / 1000 / 10 ^ 6)
      (c := (1 - 1 / 1000 - 3 / 1000 / 10 ^ 6) / (13 * 10 ^ 6)) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hK, hL]; norm_num)
    refine CappedRamp.exists_isQualifyingLevel_of_isMember_lt C P hP0 sz exactMeasure hF2
      (by norm_num) hη (hQm 3 le_rfl).of_truncatedSize ?_
    have h1 := hr2 (v := fun n => if n = 1 then 1 / 1000 / 10 ^ 6 else if n = 2 then
      1 / 1000 / 10 ^ 6 else (1 - 1 / 1000 - 3 / 1000 / 10 ^ 6) / (13 * 10 ^ 6)) hQ
    simp only [if_true, if_neg (show ¬ (2 : ℕ) = 1 by norm_num), if_neg (show ¬ s = 1 by omega),
      if_neg (show ¬ s = 2 by omega)] at h1
    rw [mul_div_cancel₀ _ (by norm_num : (10 ^ 6 : ℝ) ≠ 0),
      mul_div_cancel₀ _ (by norm_num : (13 * 10 ^ 6 : ℝ) ≠ 0)] at h1
    have h2 := stageTwo_test_lt ha0.le hm1 (by linarith : 0 ≤ 10 ^ 6 * p 2) (by linarith) hc0.le hc2
      hyl hyu hw0.le hw1 hσ0.le hσ1 (ρ := 1 - 1 / 1000 - 3 / 1000 / 10 ^ 6) (by norm_num)
      (by norm_num) htot1.le
    rw [← h1] at h2
    rw [hδ, lt_div_iff₀ (by norm_num)]
    linarith
  obtain ⟨J₂, l₂, hfr2, hstr2, hlaw2, hle2, -⟩ := exists_stage_data C P hN hlaw 2 hd2 hE2
  have hmem2 : IsMember (P : Measure T) (truncatedSize sz J₂) (law 2 : Measure T) := by
    rw [hlaw2]
    exact (isMinimizer_truncatedProjection P exactMeasure sz J₂ hF2 (by norm_num) l₂).1
  obtain ⟨v, hv0, hv1, hv2⟩ := h.exists_mass (P : Measure T) hp hP hmem2
  have hz0 : 0 < 10 ^ 6 * v 1 := mul_pos (by norm_num) (hv0 1)
  have ht0 : 0 < 10 ^ 6 * v 2 := mul_pos (by norm_num) (hv0 2)
  have hρ0 : 0 < 13 * 10 ^ 6 * v s := mul_pos (by norm_num) (hv0 s)
  have hsum2 := sum_scaled h hK hL (law 2 : Measure T) hv1
  have hle2' : total (10 ^ 6 * p 1) (10 ^ 6 * u 1) (10 ^ 6 * v 1) (10 ^ 6 * p 2) (10 ^ 6 * u 2)
      (10 ^ 6 * v 2) (13 * 10 ^ 6 * p s) (13 * 10 ^ 6 * u s) (13 * 10 ^ 6 * v s) ≤ 25 := by
    rw [← hr2 hv1]
    rw [hδ, le_div_iff₀ (by norm_num)] at hle2
    linarith
  have hlow2 : ∀ {J : ℕ}, J ≤ 2 → (J ≤ 2 → v 2 * p s = v s * p 2) → False := fun hJ hv' =>
    stageTwo_tied_false ha0.le hm1 hb hb1 hc0.le hc2 hy0.le (by linarith) hw0.le hw1 hσ0.le
      (by linarith) hz0.le ht0.le hρ0.le hsum2 (tie_scaled (hv' hJ)) hle2'
  have hJ2 : 3 ≤ J₂ := by
    by_contra hcon
    exact hlow2 (J := J₂) (by omega) hv2
  obtain ⟨Z₂, hZ2, hpt2⟩ := exists_normalizer h P hp hP hF2 (by norm_num)
    (miss := fun n => (1 - p n) ^ 3 * (1 - u n) ^ 6) (fun τ => by
      rw [hNdef, ((StageClock.earlierStages_geometricCheckpoints_two law).2 τ).2, hu, hu1]) hJ2
    hlaw2 hv1
  have hform2 : ∀ {n : ℕ} {q : ℝ}, 0 < q → (∃ τ, sz τ = n) → q * v n =
      q * p n * Real.exp (-(l₂ * stale (q * p n / q) (q * u n / q) (q * v n / q) 6 15)) / Z₂ := by
    rintro n q hq ⟨τ, rfl⟩
    rw [mul_div_cancel_left₀ _ hq.ne', mul_div_cancel_left₀ _ hq.ne', mul_div_cancel_left₀ _ hq.ne',
      stale]
    nth_rewrite 1 [hpt2 τ]
    norm_num
    ring
  have hl2 : 0 < l₂ := by
    refine lt_of_le_of_ne (zero_le (a := l₂)) fun hl => ?_
    exact hlow2 (J := 0) (by norm_num) fun _ => tied_of_zero
      (fun n => 1 - (1 - p n) ^ 3 * (1 - u n) ^ 6 * (1 - v n) ^ 15) hτ₂ hτ₃ hpt2 hl.symm
  have hfac := stageTwo_factor_lt ha hm1 hb hb1 hc0.le hc2 hyl hyu hw0.le hw1 hyw hσ0.le hsum1 hz0
    ht0 hρ0.le hsum2 (NNReal.coe_pos.2 hl2) hZ2 (hform2 (by norm_num) ⟨τ₁, hτ₁⟩)
    (hform2 (by norm_num) ⟨τ₂, hτ₂⟩) htot1.ge hle2'
  refine ⟨?_, ?_, ?_, fun τ τ' h1 h2 => ?_⟩
  · rw [hstr2]
    exact ENNReal.coe_ne_zero.2 hl2.ne'
  · rw [hstr2]
    exact ENNReal.coe_ne_top
  · rw [hfr2]
    omega
  · refine (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (measure_ne_top _ _) (hP0 τ'))
      (ENNReal.div_ne_top (measure_ne_top _ _) (hP0 τ))).1 ?_
    rw [ENNReal.toReal_div, ENNReal.toReal_div, hv1, hv1, hP, hP, h1, h2,
      div_lt_div_iff₀ (hp 2) (hp 1)]
    norm_num at hfac
    linarith

end Stages

/-! ### The flat base -/

section FlatBase

open Skeleton DerivationLaw

variable {K L k : ℕ} [NeZero L]

/-- The production charges at the unit charge of the three-size grammar with three terminals at `T`.
-/
lemma prodCharge_unitCharge (Γ : Fin 4 → ℝ) :
    (skeleton K 3 L k).prodCharge (skeleton K 3 L k).unitCharge Γ (startProd 0) = 1 + Γ 1 ∧
      (∀ i : Fin K, (skeleton K 3 L k).prodCharge (skeleton K 3 L k).unitCharge Γ
        (startProd i.succ) = 1) ∧
      (skeleton K 3 L k).prodCharge (skeleton K 3 L k).unitCharge Γ (midProd 0) = 1 + Γ 2 ∧
      (∀ i : Fin 3, (skeleton K 3 L k).prodCharge (skeleton K 3 L k).unitCharge Γ
        (midProd i.succ) = 1) ∧
      (∀ j : Fin L, (skeleton K 3 L k).prodCharge (skeleton K 3 L k).unitCharge Γ
        (deepProd j) = 1 + k * Γ 3) ∧
      (skeleton K 3 L k).prodCharge (skeleton K 3 L k).unitCharge Γ wordProd = 1 := by
  refine ⟨?_, fun i => ?_, ?_, fun i => ?_, fun j => ?_, ?_⟩ <;>
    rw [Skeleton.prodCharge, Skeleton.unitCharge]
  · rw [Finset.sum_eq_single 1 (fun S _ hS => by
      rw [mult_startProd_zero S hS, Nat.cast_zero, zero_mul]) (by simp),
      mult_startProd_zero_one, Nat.cast_one, one_mul]
  · rw [Finset.sum_eq_zero fun S _ => by rw [mult_startProd_succ i S, Nat.cast_zero, zero_mul],
      add_zero]
  · rw [Finset.sum_eq_single 2 (fun S _ hS => by
      rw [mult_midProd_zero S hS, Nat.cast_zero, zero_mul]) (by simp),
      mult_midProd_zero_two, Nat.cast_one, one_mul]
  · rw [Finset.sum_eq_zero fun S _ => by rw [mult_midProd_succ i S, Nat.cast_zero, zero_mul],
      add_zero]
  · rw [Finset.sum_eq_single 3 (fun S _ hS => by
      rw [mult_deepProd j S hS, Nat.cast_zero, zero_mul]) (by simp), mult_deepProd_three]
  · rw [Finset.sum_eq_zero fun S _ => by rw [mult_wordProd S, Nat.cast_zero, zero_mul], add_zero]

/-- **The solved unit charge at equal shares** of the three-size grammar with three terminals at
`T`, at the start. -/
lemma chargedLfp_unitCharge_equalShares :
    (skeleton K 3 L k).chargedLfp (skeleton K 3 L k).unitCharge (skeleton K 3 L k).equalShares 0 =
      (K + 1) / (K + (3 * k + 7) / (7 * k + 15)) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_neZero L)
  set Γ : Fin 4 → ℝ := ![(K + 1) / (K + (3 * k + 7) / (7 * k + 15)), 4 * (k + 2) / (3 * k + 7),
    k + 1, 1] with hΓ
  have h : (skeleton K 3 L k).IsNonnegFixedPoint (skeleton K 3 L k).unitCharge
      (skeleton K 3 L k).equalShares Γ := by
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := prodCharge_unitCharge (K := K) (L := L) (k := k) Γ
    refine ⟨fun R => ?_, fun R => ?_⟩
    · fin_cases R
      · exact (by positivity : (0 : ℝ) ≤ (K + 1) / (K + (3 * k + 7) / (7 * k + 15)))
      · exact (by positivity : (0 : ℝ) ≤ 4 * (k + 2) / (3 * k + 7))
      · exact (by positivity : (0 : ℝ) ≤ k + 1)
      · exact zero_le_one
    · fin_cases R
      · change ((Fintype.card (Fin (K + 1)) : ℕ) : ℝ) / ∑ i : Fin (K + 1), (1 : ℝ) *
          ((skeleton K 3 L k).prodCharge (skeleton K 3 L k).unitCharge Γ (startProd i))⁻¹ =
            (K + 1) / (K + (3 * k + 7) / (7 * k + 15))
        rw [Fin.sum_univ_succ, e0, Finset.sum_congr rfl fun i _ => by rw [e1 i], Fintype.card_fin]
        have h1 : Γ 1 = 4 * (k + 2) / (3 * k + 7) := rfl
        have h2 : (1 + 4 * ((k : ℝ) + 2) / (3 * k + 7))⁻¹ = (3 * k + 7) / (7 * k + 15) := by
          field_simp
          ring
        rw [h1, h2]
        simp only [inv_one, mul_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [add_comm (K : ℝ) ((3 * k + 7) / (7 * k + 15))]
      · change ((Fintype.card (Fin (3 + 1)) : ℕ) : ℝ) / ∑ i : Fin (3 + 1), (1 : ℝ) *
          ((skeleton K 3 L k).prodCharge (skeleton K 3 L k).unitCharge Γ (midProd i))⁻¹ =
            4 * (k + 2) / (3 * k + 7)
        rw [Fin.sum_univ_succ, e2, Finset.sum_congr rfl fun i _ => by rw [e3 i], Fintype.card_fin]
        have h1 : Γ 2 = k + 1 := rfl
        rw [h1]
        simp only [inv_one, mul_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp
        ring
      · change ((Fintype.card (Fin L) : ℕ) : ℝ) / ∑ j : Fin L, (1 : ℝ) *
          ((skeleton K 3 L k).prodCharge (skeleton K 3 L k).unitCharge Γ (deepProd j))⁻¹ = k + 1
        rw [Finset.sum_congr rfl fun j _ => by rw [e4 j], Fintype.card_fin]
        have h1 : Γ 3 = 1 := rfl
        rw [h1]
        simp only [mul_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
        ring
      · change ((Fintype.card (Fin 1) : ℕ) : ℝ) / ∑ _i : Fin 1, (1 : ℝ) *
          ((skeleton K 3 L k).prodCharge (skeleton K 3 L k).unitCharge Γ wordProd)⁻¹ = 1
        rw [e5]
        simp
  have h0 := ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos)
    (fun _ _ => one_pos) h
  exact congrFun h0 0

/-- **Geometric masses of the tuned mean size are the witness's base masses**, with third size
`n + 1`. Here `n ≥ 10⁶`, `x > 0` and `Z > 0`, the masses `x^m/Z` on the witness's counts at the
sizes `1`, `2` and `n + 1` add to one, and their mean size `E` satisfies
`0.5713 ≤ 10⁶·(E − 1) ≤ 4/7`. -/
lemma isWitnessBase_of_geometric {n : ℕ} (hn : 10 ^ 6 ≤ n) {x Z E : ℝ} (hx : 0 < x) (hZ : 0 < Z)
    (hsum : 10 ^ 6 * (x ^ 1 / Z) + 3 * (x ^ 2 / Z) + 13 * 10 ^ 6 * (x ^ (n + 1) / Z) = 1)
    (hmean : 10 ^ 6 * (x ^ 1 / Z * 1) + 3 * (x ^ 2 / Z * 2) +
      13 * 10 ^ 6 * (x ^ (n + 1) / Z * (n + 1)) = E)
    (hE : 5713 / 10000 ≤ 10 ^ 6 * (E - 1)) (hE1 : 10 ^ 6 * (E - 1) ≤ 4 / 7) :
    IsWitnessBase (fun m => x ^ m / Z) (n + 1) := by
  have hn1 : (1000000 : ℝ) ≤ n := by exact_mod_cast (by simpa using hn : 1000000 ≤ n)
  set q := x / Z with hq
  have hq0 : 0 < q := div_pos hx hZ
  have e1 : x ^ 1 / Z = q := by rw [pow_one]
  have e2 : x ^ 2 / Z = x * q := by rw [hq]; ring
  have e3 : x ^ (n + 1) / Z = x ^ n * q := by rw [hq]; ring
  rw [e1, e2, e3] at hsum hmean
  set y := x ^ n * q with hy
  have hy0 : 0 < y := mul_pos (pow_pos hx n) hq0
  have hxq : 0 < x * q := mul_pos hx hq0
  have hny : 0 ≤ (n : ℝ) * y := by positivity
  have hnn : 1000000 * y ≤ n * y := mul_le_mul_of_nonneg_right hn1 hy0.le
  have hdiff : 3 * (x * q) + 13 * 10 ^ 6 * (n * y) = E - 1 := by
    linear_combination hmean - hsum
  norm_num at hsum hdiff hE hE1
  have hq1 : 9999 / 10000 ≤ 1000000 * q := by linarith
  have hq2 : 1000000 * q ≤ 1 := by linarith
  have hx5 : x ≤ 1 / 5 := by
    by_contra hcon
    have hcon := not_le.1 hcon
    have : 1 / 5 * q ≤ x * q := mul_le_mul_of_nonneg_right hcon.le hq0.le
    linarith
  -- the long outcomes are out of sight
  have hxn : x ^ n ≤ (1 / 5) ^ n := pow_le_pow_left₀ hx.le hx5 n
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 40 := ⟨n - 40, by omega⟩
  have hj : (j : ℝ) + 40 ≤ 2 ^ (j + 40) := by
    have := (Nat.lt_two_pow_self (n := j + 40)).le
    exact_mod_cast this
  have hsmall : ((j + 40 : ℕ) : ℝ) * y ≤ (2 / 5) ^ 40 / 1000000 := by
    have h1 : ((j + 40 : ℕ) : ℝ) * x ^ (j + 40) ≤ (2 / 5) ^ 40 := by
      calc ((j + 40 : ℕ) : ℝ) * x ^ (j + 40) ≤ 2 ^ (j + 40) * (1 / 5) ^ (j + 40) := by
            push_cast
            exact mul_le_mul hj hxn (by positivity) (by positivity)
        _ = (2 / 5) ^ j * (2 / 5) ^ 40 := by
            rw [← mul_pow, ← pow_add]; norm_num
        _ ≤ 1 * (2 / 5) ^ 40 := by
            gcongr
            exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = (2 / 5) ^ 40 := one_mul _
    have h2 : q ≤ 1 / 1000000 := by linarith
    calc ((j + 40 : ℕ) : ℝ) * y = ((j + 40 : ℕ) : ℝ) * x ^ (j + 40) * q := by rw [hy]; ring
      _ ≤ (2 / 5) ^ 40 * (1 / 1000000) := mul_le_mul h1 h2 hq0.le (by positivity)
      _ = (2 / 5) ^ 40 / 1000000 := by ring
  have hpow : (2 / 5 : ℝ) ^ 40 ≤ 1 / 10 ^ 15 := by norm_num
  have hsmall' : ((j + 40 : ℕ) : ℝ) * y ≤ 1 / 10 ^ 15 / 1000000 :=
    hsmall.trans (div_le_div_of_nonneg_right hpow (by norm_num))
  norm_num at hsmall' hnn hdiff
  refine ⟨fun m => div_pos (pow_pos hx m) hZ, ?_, ?_, ?_⟩
  · rw [e2]; norm_num; linarith
  · rw [e2]; norm_num; linarith
  · rw [e3]
    have hj2 : 900000 ≤ (j : ℝ) + 38 := by push_cast at hn1; linarith
    have h5 : (1 / 5 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h6 : (1 / 5 : ℝ) ^ (j + 38) ≤ Real.exp (-900000) := by
      calc (1 / 5 : ℝ) ^ (j + 38) ≤ Real.exp (-1) ^ (j + 38) :=
            pow_le_pow_left₀ (by norm_num) h5 _
        _ = Real.exp (((j + 38 : ℕ) : ℝ) * -1) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (-900000) := Real.exp_le_exp.2 (by push_cast; linarith)
    calc 13 * 10 ^ 6 * y = x ^ (j + 40) * (13 * (1000000 * q)) := by rw [hy]; ring
      _ ≤ (1 / 5) ^ (j + 40) * (13 * 1) := by gcongr
      _ = (1 / 5) ^ (j + 38) * (13 / 25) := by ring
      _ ≤ Real.exp (-900000) * 1 := by gcongr; norm_num
      _ = Real.exp (-900000) := mul_one _

/-- **How many derivations of each size** the three-size grammar with three terminals at `T` has. -/
lemma ncard_nodeCount :
    {τ : (skeleton K 3 L k).Derivation 0 | nodeCount τ = 1}.ncard = K ∧
      {τ : (skeleton K 3 L k).Derivation 0 | nodeCount τ = 2}.ncard = 3 ∧
      {τ : (skeleton K 3 L k).Derivation 0 | nodeCount τ = k + 3}.ncard = L := by
  classical
  have : Fintype ((skeleton K 3 L k).Derivation 0) := Fintype.ofFinite _
  have key : ∀ n : ℕ, ({τ : (skeleton K 3 L k).Derivation 0 | nodeCount τ = n}.ncard : ℝ) =
      K * (if 1 = n then 1 else 0) + (3 : ℕ) * (if 2 = n then 1 else 0) +
        L * (if k + 3 = n then 1 else 0) := fun n => by
    rw [← sum_nodeCount fun i => if i = n then 1 else 0, Finset.sum_boole,
      Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  refine ⟨?_, ?_, ?_⟩
  · have := key 1
    rw [if_pos rfl, if_neg (by norm_num), if_neg (by omega)] at this
    exact Nat.cast_injective (R := ℝ) (this.trans (by simp))
  · have := key 2
    rw [if_neg (by norm_num), if_pos rfl, if_neg (by omega)] at this
    exact Nat.cast_injective (R := ℝ) (this.trans (by simp))
  · have := key (k + 3)
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl] at this
    exact Nat.cast_injective (R := ℝ) (this.trans (by simp))

/-- **A stage's factor falls in the size, at the flat base.** On the three-size grammars
`s → ⟨T⟩ | a₁ | … | a_K`, `T → ⟨U⟩ | b₁ | b₂ | b₃`, `U → c₁⟨W⟩ᵏ | … | c_L⟨W⟩ᵏ`, `W → w` with
`K = 10⁶`, `L = 13·10⁶` and `k ≥ 10⁶`, which are productive with every rule reachable, there are
`10⁶` derivations of size `1`, three of size `2` and `13·10⁶` of size `k + 3`. The flat base, the
pricing output at the unit charge of the Boltzmann share vector, is proper, strictly positive and
subcritical. For the sweep from it under the exact measure, with the budget `10⁻⁶` and the geometric
clock from `1`, at every ratio cap and every tolerance `η ≥ 0`: stage `2` has a positive finite
strength and a frontier beyond `2`, and its factor `Q(τ)/P(τ)` at a derivation of size `2` is
strictly below its factor at a derivation of size `1`. -/
theorem factor_size_two_lt_factor_size_one (hK : K = 10 ^ 6) (hL : L = 13 * 10 ^ 6)
    (hk : 10 ^ 6 ≤ k) :
    (skeleton K 3 L k).Productive ∧ (skeleton K 3 L k).IsPreconditioned 0 ∧
    {τ : (skeleton K 3 L k).Derivation 0 | nodeCount τ = 1}.ncard = K ∧
    {τ : (skeleton K 3 L k).Derivation 0 | nodeCount τ = 2}.ncard = 3 ∧
    {τ : (skeleton K 3 L k).Derivation 0 | nodeCount τ = k + 3}.ncard = L ∧
    ∀ P : (skeleton K 3 L k).ProdFun,
      P = (skeleton K 3 L k).chart (skeleton K 3 L k).unitCharge
        ((skeleton K 3 L k).boltzmannShares 0) →
      ∃ hPp : (skeleton K 3 L k).IsProperLaw P,
        (skeleton K 3 L k).IsPositiveLaw P ∧ (skeleton K 3 L k).IsSubcriticalLaw P ∧
        ∀ Pm : ProbabilityMeasure ((skeleton K 3 L k).Derivation 0),
          (Pm : Measure ((skeleton K 3 L k).Derivation 0)) =
            (skeleton K 3 L k).derivationMeasure P hPp 0 →
          ∀ (C : CappedRamp.RatioCap.{0} ((skeleton K 3 L k).Derivation 0)) (η : ℝ), 0 ≤ η →
          let N := StageClock.geometricCheckpoints 1
          let law := CappedRamp.stageLaws C Pm nodeCount exactMeasure (1 / 10 ^ 6) η N
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (1 / 10 ^ 6) η N law 2 ≠ 0 ∧
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (1 / 10 ^ 6) η N law 2 ≠ ⊤ ∧
          2 < CappedRamp.stageFrontier C Pm nodeCount exactMeasure (1 / 10 ^ 6) η N law 2 ∧
          ∀ τ τ' : (skeleton K 3 L k).Derivation 0, nodeCount τ = 1 → nodeCount τ' = 2 →
            (law 2 : Measure ((skeleton K 3 L k).Derivation 0)) {τ'} /
                (Pm : Measure ((skeleton K 3 L k).Derivation 0)) {τ'} <
              (law 2 : Measure ((skeleton K 3 L k).Derivation 0)) {τ} /
                (Pm : Measure ((skeleton K 3 L k).Derivation 0)) {τ} := by
  classical
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at hk
  obtain ⟨hG, hpre⟩ := admissible (K := K) (M := 3) (L := L) hk0
  obtain ⟨hc1, hc2, hc3⟩ := ncard_nodeCount (K := K) (L := L) (k := k)
  refine ⟨hG, hpre, hc1, hc2, hc3, fun P hPf => ?_⟩
  obtain ⟨hPp, hpos, hsub⟩ := laws_of_eq_chart_boltzmannShares hG hpre hPf
  refine ⟨hPp, hpos, hsub, fun Pm hPm C η hη => ?_⟩
  have hfl : P = (skeleton K 3 L k).sizeTiltRows (skeleton K 3 L k).unitCharge
      ((skeleton K 3 L k).boltzmannParameter 0) := by
    rw [hPf, chart_unitCharge_boltzmannShares hG hpre]
  have : Fintype ((skeleton K 3 L k).Derivation 0) := Fintype.ofFinite _
  have hKr : (K : ℝ) = 10 ^ 6 := by rw [hK]; norm_num
  have hLr : (L : ℝ) = 13 * 10 ^ 6 := by rw [hL]; norm_num
  have h3 := isThreeSize_nodeCount (K := K) (M := 3) (L := L) (k := k) (by rw [hK]; norm_num)
    (by norm_num)
  have hx0 := boltzmannParameter_pos (G := skeleton K 3 L k) 0
  have hfin : ∀ R, BranchingGap.sizeTransform (skeleton K 3 L k) (skeleton K 3 L k).unitCharge
      ((skeleton K 3 L k).boltzmannParameter 0) R ≠ ⊤ :=
    sizeTransform_ne_top_of_start hG hpre (fun _ _ => one_pos) hx0
      (sizeTransform_ne_top_of_lt_sizeWall (ofReal_boltzmannParameter_lt_sizeWall hG 0))
  have hne := sizeTransform_unitCharge_ne_zero hG hx0
  have hprob : ∀ τ : (skeleton K 3 L k).Derivation 0, τ.prob P =
      (skeleton K 3 L k).boltzmannParameter 0 ^ nodeCount τ /
        (BranchingGap.sizeTransform (skeleton K 3 L k) (skeleton K 3 L k).unitCharge
          ((skeleton K 3 L k).boltzmannParameter 0) 0).toReal := fun τ => by
    rw [hfl]; exact prob_sizeTiltRows_unitCharge hfin hne τ
  have hZ := ENNReal.toReal_pos (hne 0) (hfin 0)
  have hmean := hasSum_prob_sizeTiltRows_boltzmannParameter_mul_nodeCount hG 0 hpre
  rw [← hfl, chargedLfp_unitCharge_equalShares] at hmean
  simp only [hprob] at hmean
  generalize (skeleton K 3 L k).boltzmannParameter 0 = x at *
  generalize (BranchingGap.sizeTransform (skeleton K 3 L k) (skeleton K 3 L k).unitCharge x
    0).toReal = Z at *
  have hmass : ∀ τ, ((Pm : Measure ((skeleton K 3 L k).Derivation 0)) {τ}).toReal =
      (fun m => x ^ m / Z) (nodeCount τ) := fun τ => by
    rw [hPm, RootConditioning.derivationMeasure_singleton _ _ hsub,
      ENNReal.toReal_ofReal (Derivation.prob_nonneg hPp.1 _), hprob]
  have hs1 := h3.sum_mass (Pm : Measure ((skeleton K 3 L k).Derivation 0))
    (v := fun m => x ^ m / Z) hmass
  have hs2 := (hasSum_fintype _).unique hmean
  rw [sum_nodeCount fun m => x ^ m / Z * m] at hs2
  rw [hKr, hLr] at hs1 hs2
  have hkr : (1000000 : ℝ) ≤ k := by exact_mod_cast (by simpa using hk : 1000000 ≤ k)
  have hk1 : (0 : ℝ) < 7 * k + 15 := by positivity
  have hθ : (3 * (k : ℝ) + 7) / (7 * k + 15) = 1 - (4 * k + 8) / (7 * k + 15) := by
    field_simp; ring
  have hθ1 : (4 * (k : ℝ) + 8) / (7 * k + 15) ≤ 4 / 7 := by
    rw [div_le_div_iff₀ hk1 (by norm_num)]; linarith
  have hθ2 : 57141 / 100000 ≤ (4 * (k : ℝ) + 8) / (7 * k + 15) := by
    rw [le_div_iff₀ hk1]; linarith
  rw [hθ] at hs2
  generalize (4 * (k : ℝ) + 8) / (7 * k + 15) = θ at *
  have hE : ((10 : ℝ) ^ 6 + 1) / (10 ^ 6 + (1 - θ)) - 1 = θ / (10 ^ 6 + (1 - θ)) := by
    have : (10 : ℝ) ^ 6 + (1 - θ) ≠ 0 := by norm_num; linarith
    field_simp
    ring
  have hE0 : (0 : ℝ) < 10 ^ 6 + (1 - θ) := by norm_num; linarith
  have hbase : IsWitnessBase (fun m => x ^ m / Z) (k + 3) := by
    refine isWitnessBase_of_geometric (n := k + 2) (by omega) hx0 hZ ?_ ?_ ?_ ?_
      (E := ((10 : ℝ) ^ 6 + 1) / (10 ^ 6 + (1 - θ)))
    · exact_mod_cast hs1
    · rw [← hs2]; push_cast; ring
    · rw [hE, ← mul_div_assoc, le_div_iff₀ hE0]; norm_num; linarith
    · rw [hE, ← mul_div_assoc, div_le_iff₀ hE0]; norm_num; linarith
  exact stages_factor_fall h3 hKr hLr Pm hbase hmass C rfl hη rfl rfl

end FlatBase

end PricedGrammars.ThreeSizesFactorFallWitness
