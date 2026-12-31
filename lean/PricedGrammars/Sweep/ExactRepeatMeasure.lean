/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.RepeatMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon

/-!
# The exact measure: the expected repeat fraction as a repeat measure

A run draws in stages, stage `i` making `n_i` independent draws from a law `μ_i` on a countable
set of outcomes with measurable singletons. Its expected repeat fraction is
`rep(N) = 1 − E U(N)/N`, `U(N)` the number of distinct outcomes among its `N` draws. This file
shows that `rep` itself is a repeat measure (`RepeatMeasure`): the *exact measure*,
with per-derivation gradient `φ_τ(q) = 1 − Π_i (1 − μ_i(τ))^{n_i} (1 − q)^{m − 1}` (the
probability that a draw of `τ` coincides with one of the run's other draws), run total the
expected repeats `N − E U` and gradient bound `1`. It then identifies the total, the reading
and the gradient of the exact measure with the expected repeats, the expected repeat fraction
and the miss probability of the run, and proves that every repeat measure reads a run at least as
high as the exact one.

## Main definitions

* `Ramp.profileMiss` — the miss probability `Π_i (1 − a_i)^{n_i}` read from a mass
  profile.
* `Ramp.exactGradient` — the exact gradient
  `φ(q) = 1 − Π_i (1 − a_i)^{n_i} (1 − q)^{m − 1}`.
* `Ramp.exactMeasure` — the exact measure, a `RepeatMeasure` on countable
  outcomes with measurable singletons.

## Main results

* `Ramp.exactMeasure` — every condition of the interface holds for the exact gradient,
  the expected repeats and the bound `1`; its run consistency is
  `Ramp.profileRepeats_cons` (a stage of `m` draws from a probability law adds `m`
  times the stage part `Σ_τ ∫_0^{Q(τ)} φ_τ` to the expected repeats, over a history of
  probability laws).
* `Ramp.one_sub_toReal_profileMiss_le` — the union bound
  `1 − Π_i (1 − a_i)^{n_i} ≤ Σ_i n_i a_i` for masses at most one.
* `Ramp.total_exactMeasure`, `runReading_exactMeasure`, `reading_exactMeasure` — the
  exact measure's total is `N − E U`; its reading is the expected repeat fraction
  `Occupancy.DrawFamily.repeatFraction` of the run, for a run of at least one draw.
* `Ramp.grad_exactMeasure`, `bound_exactMeasure` — its gradient at a stage is
  `1 − h(τ)(1 − q)^{m − 1}`, `h` the history's miss probability, and its gradient bound is `1`.
* `Ramp.total_exactMeasure_le`, `runReading_exactMeasure_le`, `reading_exactMeasure_le`
  — the lower half of the sandwich: every repeat measure reads a run, and a stage, at least as
  high as the exact measure, with probability laws throughout.

## Modeling decisions

* **The gradient reads the miss probability in `ℝ≥0∞`.** `exactGradient h m q` is
  `1 − (Π_i (1 − a_i)^{n_i}).toReal · (1 − q)^{m − 1}`, the product formed in `ℝ≥0∞` with
  truncated subtraction. For masses at most one (every mass profile of a run) it is the formula
  `1 − Π_i (1 − a_i)^{n_i} (1 − q)^{m − 1}`; the `ℝ≥0∞` form makes the miss probability lie in
  `[0, 1]` for every profile, so the pointwise conditions of the interface hold without a mass
  hypothesis, and at a stage it is literally `1 − h(τ)(1 − q)^{m − 1}` with `h` the miss
  probability `Occupancy.DrawFamily.missProb` (`grad_exactMeasure`).
* **`m − 1` is truncated.** At `m = 0` the stage factor is `1`; the run total is unaffected (a
  stage of no draws adds `0`).
* **The run total is `profileRepeats`**, the expected repeats `N − E U` in `ℝ`, so domination of
  the expected repeats holds with equality. Run consistency is a computation: the stage part of
  one outcome, times `m`, is `m Q(τ) − h(τ)(1 − (1 − Q(τ))^m)`, and the second terms sum to the
  growth of the expected distinct count (`RepeatPenalty.hasSum_missProb_mul_one_sub_pow`).
* **Bridges are propositional equalities** between the generic objects read at the exact measure
  and the objects of `Occupancy`; their hypotheses are those under which the two sides agree, not
  those of a run. JUNK VALUES differ on a run of no draws: the generic reading is then `0` and
  `Occupancy.DrawFamily.repeatFraction` is `1`, so the reading bridges ask for at least one draw.
* **Values in `ℝ`**, as in the interface.

## Scope

The instance is constructed on countable outcomes with measurable singletons only. The per-draw
reading and the gradient are read in the run's own terms in `ExactMeasureBridges`; the ramp, its
budget objects and the sweep at the exact measure are the objects over a repeat measure read at
`Ramp.exactMeasure`, and no second copy of them in the expected repeats is stated; the upper half of
the sandwich (the collision measure above every repeat measure) is not proved here; the
comparison `rep ≤ ℛ` is of readings and totals only, and no pointwise comparison of the gradients
of other repeat measures with the exact one is claimed.

## Tags

repeat measure, expected repeat fraction, expected distinct count, miss probability, coincidence
probability, run consistency
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T]

/-! ### The miss probability of a mass profile -/

/-- **The miss probability read from a mass profile**, `Π_i (1 − a_i)^{n_i}`: the probability that
none of the history's draws equals an outcome on which the stages of `n_i` draws put the masses
`a_i`. The difference `1 − a_i` is truncated: a mass above one gives `0`. -/
noncomputable def profileMiss (h : Multiset (ℝ≥0∞ × ℕ)) : ℝ≥0∞ :=
  (h.map fun x => (1 - x.1) ^ x.2).prod

/-- Adding a stage to a mass profile multiplies its miss probability by `(1 − a)^n`. -/
lemma profileMiss_cons (x : ℝ≥0∞ × ℕ) (h : Multiset (ℝ≥0∞ × ℕ)) :
    profileMiss (x ::ₘ h) = (1 - x.1) ^ x.2 * profileMiss h := by
  simp [profileMiss]

/-- The miss probability of a mass profile is at most one. -/
lemma profileMiss_le_one (h : Multiset (ℝ≥0∞ × ℕ)) : profileMiss h ≤ 1 := by
  induction h using Multiset.induction_on with
  | empty => simp [profileMiss]
  | cons x h ih =>
    rw [profileMiss_cons]
    exact mul_le_one' (pow_le_one₀ zero_le tsub_le_self) ih

/-- The miss probability of a mass profile, read in `ℝ`, is at most one. -/
lemma toReal_profileMiss_le_one (h : Multiset (ℝ≥0∞ × ℕ)) : (profileMiss h).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using profileMiss_le_one h)

/-- The miss probability of the mass profile of a family at an outcome `τ` is the family's miss
probability of `τ`. -/
lemma profileMiss_massProfile_lawProfile {ι : Type*} (F : DrawFamily T ι) (τ : T) :
    profileMiss (massProfile F.lawProfile τ) = F.missProb τ := by
  simp only [profileMiss, massProfile, DrawFamily.lawProfile, Multiset.map_map,
    Function.comp_def]
  rfl

/-- **The union bound for a mass profile**: `1 − Π_i (1 − a_i)^{n_i} ≤ Σ_i n_i a_i`, for stages of
`n_i` draws with masses `a_i` at most one. -/
lemma one_sub_toReal_profileMiss_le {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) :
    1 - (profileMiss h).toReal ≤ profileHits h := by
  induction h using Multiset.induction_on with
  | empty => simp [profileMiss, profileHits]
  | cons x h ih =>
    have hx : x.1 ≤ 1 := hh x (Multiset.mem_cons_self _ _)
    have hh' : IsMassProfile h := fun y hy => hh y (Multiset.mem_cons_of_mem hy)
    have ih := ih hh'
    rw [profileMiss_cons, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le hx ENNReal.one_ne_top, ENNReal.toReal_one]
    simp only [profileHits, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    have ha0 : 0 ≤ x.1.toReal := ENNReal.toReal_nonneg
    have ha1 : x.1.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
    have hd0 : 0 ≤ (profileMiss h).toReal := ENNReal.toReal_nonneg
    have hd1 := toReal_profileMiss_le_one h
    have hP0 : 0 ≤ (1 - x.1.toReal) ^ x.2 := pow_nonneg (by linarith) _
    have hP1 : (1 - x.1.toReal) ^ x.2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hb : 1 + (x.2 : ℝ) * (-x.1.toReal) ≤ (1 + -x.1.toReal) ^ x.2 :=
      one_add_mul_le_pow (by linarith) _
    rw [← sub_eq_add_neg] at hb
    nlinarith [mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 hd1)]

/-! ### The exact gradient -/

/-- **The exact per-derivation gradient** `φ(q) = 1 − Π_i (1 − a_i)^{n_i} (1 − q)^{m − 1}`, read at
a mass profile `(a_i, n_i)`, a stage of `m` draws and a candidate mass `q`: the probability that a
draw of the outcome coincides with one of the run's other draws (the history's and the stage's other
`m − 1`, truncated at `m = 0`). -/
noncomputable def exactGradient (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) (q : ℝ) : ℝ :=
  1 - (profileMiss h).toReal * (1 - q) ^ (m - 1)

/-- `x^k − y^k ≤ k (x − y)` for `0 ≤ y ≤ x ≤ 1` and a natural number `k`. -/
lemma pow_sub_pow_le_natCast_mul {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) (k : ℕ) :
    x ^ k - y ^ k ≤ k * (x - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : y ^ k ≤ 1 := pow_le_one₀ hy (hyx.trans hx)
    have h2 : 0 ≤ x ^ k - y ^ k := sub_nonneg.2 (pow_le_pow_left₀ hy hyx k)
    have h3 := mul_le_mul_of_nonneg_right hx h2
    have h4 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hyx)
    have he : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + y ^ k * (x - y) := by ring
    rw [he]
    push_cast
    linarith

/-- `∫_0^q (1 − d (1 − u)^k) du = q − d (1 − (1 − q)^{k+1})/(k + 1)` for real `d` and `q` and a
natural number `k`. -/
lemma integral_one_sub_mul_one_sub_pow (d q : ℝ) (k : ℕ) :
    ∫ u in (0 : ℝ)..q, (1 - d * (1 - u) ^ k) = q - d * (1 - (1 - q) ^ (k + 1)) / (k + 1) := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun u : ℝ => d * (1 - u) ^ k).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k), integral_pow]
  simp
  ring

/-- **The stage part of one outcome, times the draws**:
`m ∫_0^q (1 − d (1 − u)^{m−1}) du = m q − d (1 − (1 − q)^m)`, the integrand being the exact gradient
of a stage of `m` draws and `d` the miss probability of the mass profile. -/
lemma natCast_mul_integral_exactGradient (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) (q : ℝ) :
    (m : ℝ) * ∫ u in (0 : ℝ)..q, exactGradient h m u =
      m * q - (profileMiss h).toReal * (1 - (1 - q) ^ m) := by
  simp only [exactGradient]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, integral_one_sub_mul_one_sub_pow]
    push_cast
    field_simp

/-- The subtracted term of the exact gradient lies in `[0, 1]` on `[0, 1]`. -/
lemma exactGradient_mem {h : Multiset (ℝ≥0∞ × ℕ)} (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ (profileMiss h).toReal * (1 - q) ^ (m - 1) ∧
      (profileMiss h).toReal * (1 - q) ^ (m - 1) ≤ 1 :=
  ⟨mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (by linarith) _),
    mul_le_one₀ (toReal_profileMiss_le_one h) (pow_nonneg (by linarith) _)
      (pow_le_one₀ (by linarith) (by linarith))⟩

/-- The exact gradient is nonnegative on `[0, 1]`. -/
lemma exactGradient_nonneg (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : 0 ≤ exactGradient h m q :=
  sub_nonneg.2 (exactGradient_mem m hq0 hq1).2

/-- The exact gradient is at most one on `[0, 1]`. -/
lemma exactGradient_le_one (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : exactGradient h m q ≤ 1 :=
  sub_le_self _ (exactGradient_mem m hq0 hq1).1

/-- The exact gradient is continuous in the candidate mass. -/
lemma continuous_exactGradient (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) :
    Continuous (exactGradient h m) := by
  unfold exactGradient
  fun_prop

/-- The integral of the exact gradient over `[0, q]`, `q ∈ [0, 1]`, is nonnegative. -/
lemma integral_exactGradient_nonneg (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : 0 ≤ ∫ u in (0 : ℝ)..q, exactGradient h m u :=
  intervalIntegral.integral_nonneg hq0 fun _ hu =>
    exactGradient_nonneg h m hu.1 (hu.2.trans hq1)

/-- The integral of the exact gradient over `[0, q]`, `q ∈ [0, 1]`, is at most `q`. -/
lemma integral_exactGradient_le (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : ∫ u in (0 : ℝ)..q, exactGradient h m u ≤ q := by
  have := intervalIntegral.integral_mono_on hq0
    ((continuous_exactGradient h m).intervalIntegrable 0 q)
    (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun u hu =>
      exactGradient_le_one h m hu.1 (hu.2.trans hq1)
  simpa using this

/-- The terms of an exact stage part against a probability law are summable. -/
lemma summable_integral_exactGradient [MeasurableSingletonClass T] [Countable T]
    (g : T → Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) (Q : Measure T) [IsProbabilityMeasure Q] :
    Summable fun τ => ∫ u in (0 : ℝ)..(Q {τ}).toReal, exactGradient (g τ) m u :=
  Summable.of_nonneg_of_le
    (fun τ => integral_exactGradient_nonneg _ m ENNReal.toReal_nonneg
      (RepeatMeasure.toReal_measure_singleton_le_one Q τ))
    (fun τ => integral_exactGradient_le _ m ENNReal.toReal_nonneg
      (RepeatMeasure.toReal_measure_singleton_le_one Q τ))
    (RepeatPenalty.hasSum_toReal_measure_singleton Q).summable

/-- **Comparison of exact stage parts**: a pointwise larger gradient on `[0, 1]` gives a larger
stage part against a probability law. -/
lemma stagePartOf_exactGradient_mono [MeasurableSingletonClass T] [Countable T]
    {p p' : Multiset (Measure T × ℕ)} {m m' : ℕ} (Q : Measure T) [IsProbabilityMeasure Q]
    (hle : ∀ τ (u : ℝ), 0 ≤ u → u ≤ 1 → exactGradient (massProfile p τ) m u ≤
      exactGradient (massProfile p' τ) m' u) :
    stagePartOf exactGradient p m Q ≤ stagePartOf exactGradient p' m' Q := by
  refine (summable_integral_exactGradient _ m Q).tsum_le_tsum (fun τ => ?_)
    (summable_integral_exactGradient _ m' Q)
  have hq1 := RepeatMeasure.toReal_measure_singleton_le_one Q τ
  exact intervalIntegral.integral_mono_on ENNReal.toReal_nonneg
    ((continuous_exactGradient _ m).intervalIntegrable _ _)
    ((continuous_exactGradient _ m').intervalIntegrable _ _)
    fun u hu => hle τ u hu.1 (hu.2.trans hq1)

/-! ### The expected repeats of a law profile -/

/-- **The expected repeats of a family, read through its law profile**: `N − E U` in `ℝ`, `N` the
draws and `E U` the expected number of distinct outcomes. -/
lemma profileRepeats_lawProfile {ι : Type*} (F : DrawFamily T ι) :
    profileRepeats F.lawProfile = F.drawCount - F.expectedDistinct.toReal := by
  rw [profileRepeats, DrawFamily.sum_map_snd_lawProfile, DrawFamily.expectedDistinct_eq]
  congr 3
  funext τ
  rw [← profileMiss_massProfile_lawProfile]
  simp only [profileMiss, massProfile, Multiset.map_map, Function.comp_def]

/-- Every profile is the law profile of a family of draws. -/
lemma exists_lawProfile_eq (p : Multiset (Measure T × ℕ)) :
    ∃ (ι : Type) (F : DrawFamily T ι), F.lawProfile = p := by
  refine ⟨Fin p.toList.length,
    ⟨Finset.univ, fun i => (p.toList.get i).1, fun i => (p.toList.get i).2⟩, ?_⟩
  rw [DrawFamily.lawProfile, Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList p]
  congr 1
  exact List.ofFn_get _

/-- **Run consistency of the expected repeats**: adding a stage of `m` draws from a probability
law `Q` to a profile of probability laws adds `m` times the exact stage part. -/
theorem profileRepeats_cons [MeasurableSingletonClass T] [Countable T]
    {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    profileRepeats ((Q, m) ::ₘ p) =
      profileRepeats p + m * stagePartOf exactGradient p m Q := by
  obtain ⟨ι, F, rfl⟩ := exists_lawProfile_eq p
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) := fun k hk =>
    hp _ (Multiset.mem_map_of_mem _ hk)
  have hsum : HasSum (fun τ => (m : ℝ) * ∫ u in (0 : ℝ)..(Q {τ}).toReal,
      exactGradient (massProfile F.lawProfile τ) m u)
      (m - ((F.extend Q m).expectedDistinct.toReal - F.expectedDistinct.toReal)) := by
    have h := ((RepeatPenalty.hasSum_toReal_measure_singleton Q).mul_left (m : ℝ)).sub
      (RepeatPenalty.hasSum_missProb_mul_one_sub_pow hF Q m)
    rw [mul_one] at h
    refine h.congr_fun fun τ => ?_
    rw [natCast_mul_integral_exactGradient, profileMiss_massProfile_lawProfile]
  rw [← DrawFamily.lawProfile_extend, profileRepeats_lawProfile, profileRepeats_lawProfile,
    stagePartOf, ← tsum_mul_left, hsum.tsum_eq, DrawFamily.drawCount_extend]
  push_cast
  ring

/-! ### The instance -/

/-- **The exact measure**: the repeat measure whose reading is the expected repeat fraction itself,
`ℛ(N; Q) = rep(N; Q)` for a run of at least one draw (`reading_exactMeasure`), with the gradient
`exactGradient`, `φ_τ(q) = 1 − Π_i (1 − μ_i(τ))^{n_i} (1 − q)^{m − 1}` at a stage of `m` draws after
`n_i` draws from each law `μ_i`, the run total `profileRepeats` (the expected repeats `N − E U`) and
the gradient bound `1`. -/
noncomputable def exactMeasure [MeasurableSingletonClass T] [Countable T] :
    RepeatMeasure T where
  gradient := exactGradient
  histTotal := profileRepeats
  gradBound _ _ := 1
  gradient_nonneg h m _ _ hq0 hq1 := exactGradient_nonneg h m hq0 hq1
  gradient_le_gradBound _ _ _ _ _ hq0 hq1 := exactGradient_le_one _ _ hq0 hq1
  monotoneOn_gradient h m _ := by
    intro q hq q' hq' hqq'
    have h1 : (1 - q') ^ (m - 1) ≤ (1 - q) ^ (m - 1) :=
      pow_le_pow_left₀ (by linarith [hq'.2]) (by linarith) _
    have := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := profileMiss h))
    simp only [exactGradient]
    linarith
  continuousOn_gradient h m := (continuous_exactGradient h m).continuousOn
  gradient_pos h m q _ hm hq0 hq1 := by
    have hX : (1 - q) ^ (m - 1) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    have := mul_le_of_le_one_left (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - q) (m - 1))
      (toReal_profileMiss_le_one h)
    simp only [exactGradient]
    linarith
  gradient_zero_le h m hh := by
    simpa [exactGradient] using one_sub_toReal_profileMiss_le hh
  gradient_sub_le h m q q' _ hq0 hqq' hq'1 := by
    have h1 := pow_sub_pow_le_natCast_mul (by linarith : (0 : ℝ) ≤ 1 - q')
      (by linarith : 1 - q' ≤ 1 - q) (by linarith : 1 - q ≤ 1) (m - 1)
    have h2 : 0 ≤ (1 - q) ^ (m - 1) - (1 - q') ^ (m - 1) :=
      sub_nonneg.2 (pow_le_pow_left₀ (by linarith) (by linarith) _)
    have h3 := mul_le_of_le_one_left h2 (toReal_profileMiss_le_one h)
    simp only [exactGradient]
    nlinarith
  histTotal_zero := by simp [profileRepeats]
  histTotal_cons p Q m hp _ := profileRepeats_cons hp Q m
  stagePart_le_cons p μ Q n m _ _ _ := by
    refine stagePartOf_exactGradient_mono Q fun τ u hu0 hu1 => ?_
    have hX : 0 ≤ (1 - u) ^ (m - 1) := pow_nonneg (by linarith) _
    have hD : (profileMiss (massProfile ((μ, n) ::ₘ p) τ)).toReal ≤
        (profileMiss (massProfile p τ)).toReal := by
      rw [massProfile, Multiset.map_cons, profileMiss_cons, ENNReal.toReal_mul]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using pow_le_one₀ zero_le tsub_le_self))
    have := mul_le_mul_of_nonneg_right hD hX
    simp only [exactGradient, massProfile] at this ⊢
    linarith
  stagePart_mono p Q m m' _ _ hmm' := by
    refine stagePartOf_exactGradient_mono Q fun τ u hu0 hu1 => ?_
    have h1 : (1 - u) ^ (m' - 1) ≤ (1 - u) ^ (m - 1) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    have := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := profileMiss
      (massProfile p τ)))
    simp only [exactGradient]
    linarith
  profileRepeats_le_histTotal _ _ := le_rfl

/-! ### The readings of the exact measure -/

section Readings

variable [MeasurableSingletonClass T] [Countable T] {ι κ : Type*}

/-- **The run total at the exact measure is the expected repeats** `N − E U` of the family, `N` its
draws and `E U` its expected number of distinct outcomes. -/
theorem total_exactMeasure (F : DrawFamily T κ) :
    (exactMeasure : RepeatMeasure T).total F = F.drawCount - F.expectedDistinct.toReal :=
  profileRepeats_lawProfile F

/-- **The exact measure reads the expected repeat fraction** of a family with at least one
draw. -/
theorem runReading_exactMeasure {F : DrawFamily T κ} (hF : F.drawCount ≠ 0) :
    (exactMeasure : RepeatMeasure T).runReading F = F.repeatFraction := by
  rw [RepeatMeasure.runReading, total_exactMeasure, DrawFamily.repeatFraction, sub_div,
    div_self (Nat.cast_ne_zero.2 hF)]

/-- **`ℛ(N; Q) = rep(N; Q)` at the exact measure**: the reading of a stage of draws from `Q` that
brings the run to `N` draws is the expected repeat fraction of the extended family, when the run has
at least one draw. -/
theorem reading_exactMeasure (F : DrawFamily T κ) (Q : Measure T) {m : ℕ}
    (hN : m + F.drawCount ≠ 0) :
    (exactMeasure : RepeatMeasure T).reading F Q m = (F.extend Q m).repeatFraction :=
  runReading_exactMeasure (by rwa [DrawFamily.drawCount_extend])

/-- **The gradient of the exact measure at a stage**: `φ_τ(q) = 1 − h(τ)·(1 − q)^{m − 1}`, `h(τ)`
the history's miss probability of `τ`, for a stage of `m` draws (`m − 1` truncated). -/
theorem grad_exactMeasure (F : DrawFamily T κ) (m : ℕ) (τ : T) (q : ℝ) :
    (exactMeasure : RepeatMeasure T).grad F m τ q =
      1 - (F.missProb τ).toReal * (1 - q) ^ (m - 1) := by
  change exactGradient _ m q = _
  rw [exactGradient, profileMiss_massProfile_lawProfile]

/-- **The gradient bound of the exact measure is `1`.** -/
theorem bound_exactMeasure (F : DrawFamily T κ) (m : ℕ) :
    (exactMeasure : RepeatMeasure T).bound F m = 1 := rfl

/-! ### The lower half of the sandwich -/

/-- **Every repeat measure's run total is at least the exact one**, for a family of probability
laws. -/
theorem total_exactMeasure_le (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    (exactMeasure : RepeatMeasure T).total F ≤ R.total F :=
  R.profileRepeats_le_total hF

/-- **Every repeat measure reads a run at least as high as the exact measure**, for a family of
probability laws. -/
theorem runReading_exactMeasure_le (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    (exactMeasure : RepeatMeasure T).runReading F ≤ R.runReading F :=
  div_le_div_of_nonneg_right (total_exactMeasure_le R hF) (Nat.cast_nonneg _)

/-- **`rep(N; Q) ≤ ℛ(N; Q)`**: every repeat measure `ℛ` reads a stage of draws from `Q` that brings
the run to `N` draws at least as high as the exact measure, with probability laws in the history and
the candidate. -/
theorem reading_exactMeasure_le (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    (exactMeasure : RepeatMeasure T).reading F Q m ≤ R.reading F Q m :=
  runReading_exactMeasure_le R (RepeatPenalty.isProbabilityMeasure_extend_law hF m)

end Readings

end Ramp

end PricedGrammars
