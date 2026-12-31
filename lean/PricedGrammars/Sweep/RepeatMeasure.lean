/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PricedGrammars.Sweep.StageDrawRepeats

/-!
# Repeat measures: the readings of a run in stages

A run draws in stages: stage `i` makes `n_i` independent draws from a law `μ_i` on a countable
set of outcomes (derivations). A *repeat measure* `ℛ` gives the run a reading `ℛ(N) ≥ 0` of its
repeats, `N` its number of draws, never below the expected repeat fraction
`rep(N) = 1 − E U(N)/N`, `U(N)` the number of distinct outcomes among the draws. The reading is
built stage by stage: a stage of `m` draws from `Q` added to a history adds `m` times its *stage
part* `ℛ_st(Q) = Σ_τ ∫_0^{Q(τ)} φ_τ(u) du`, where the *per-derivation gradient* `φ_τ` reads the
outcome `τ` only through the masses the earlier stages put on it, their draw counts and `m`. This
file names the interface and its readings, and proves the elementary facts every repeat measure
shares.

## Main definitions

* `Occupancy.DrawFamily.lawProfile` — the multiset of (law, draw count) pairs of a family of
  draws.
* `Ramp.massProfile`, `Ramp.profileHits` — the (mass at `τ`, draw count) pairs
  of a profile, and the expected number `Σ_i n_i μ_i(τ)` of draws equal to `τ`.
* `Ramp.IsLawProfile`, `Ramp.IsMassProfile` — profiles of probability laws, of
  masses at most one.
* `Ramp.stagePartOf` — the stage part `Σ_τ ∫_0^{Q(τ)} φ_τ` of a gradient.
* `Ramp.profileRepeats` — the expected repeats `N − E U` of a profile, in `ℝ`.
* `RepeatMeasure` — the interface: a gradient, a run total, a gradient bound and
  the conditions they meet.
* `RepeatMeasure.total`, `runReading`, `reading`, `perDraw`, `stagePart`, `grad`,
  `bound` — the readings of a family of draws: `N·ℛ`, `ℛ(N)`, `ℛ(N; Q)`, `r(N; Q)`, `ℛ_st(Q)`,
  `φ_τ(q)` and `Λ`.

## Main results

* `Occupancy.DrawFamily.lawProfile_extend` — adding a stage conses its pair onto the profile.
* `RepeatMeasure.union_ceiling` — `φ_τ(q) ≤ Σ_i n_i μ_i(τ) + (m − 1)q` on
  `[0, 1]`, over a mass profile.
* `RepeatMeasure.stagePartOf_nonneg`, `RepeatMeasure.summable_stagePartOf` — over
  a profile of probability laws and against a probability law `Q`: the stage part is
  nonnegative, and its terms are summable, each at most `Λ·Q(τ)` (`integral_gradient_le`);
  countable outcomes with measurable singletons for the summability.
* `RepeatMeasure.histTotal_nonneg` — the run total of a profile of probability laws
  is nonnegative.
* `RepeatMeasure.total_extend`, `reading_eq` — with probability laws throughout,
  `N·ℛ(N; Q) = h + m·ℛ_st(Q)` and `ℛ(N; Q) = (h + m·ℛ_st(Q))/N`, `h` the history's total and
  `N` the run's draws.
* `RepeatMeasure.toReal_perDraw`, `perDraw_ne_top` — with probability laws throughout, the per-draw
  reading read in `ℝ` is `(h + m·ℛ_st(Q))/m`; for any laws it is finite at a stage of at least one
  draw.
* `RepeatMeasure.profileRepeats_le_total` — the reading dominates the expected
  repeats.

## Modeling decisions

* **Histories are multisets.** A history is read through its law profile, a multiset of
  (law, draw count) pairs: every reading is symmetric in the earlier stages by construction, and
  the stage indices of a family play no role.
* **The gradient sees a derivation only through its mass profile.** `gradient h m q` takes the
  multiset `h` of (mass at `τ`, draw count) pairs of the history, the stage's draw count `m` and
  the candidate mass `q`; so the stage part is separable over derivations, `Σ_τ Φ_τ(Q(τ))` with
  `Φ_τ(q) = ∫_0^q φ_τ`, and `Φ_τ` is convex since `φ_τ` is nondecreasing.
* **The conditions, field by field.** Domination of the expected repeats is
  `profileRepeats_le_histTotal`; the bounded, continuous, nondecreasing gradient is
  `gradient_nonneg`, `gradient_le_gradBound`, `monotoneOn_gradient`, `continuousOn_gradient`,
  with `gradient_pos` at stages of at least two draws; the history's union bound is
  `gradient_zero_le`; the curvature bound is `gradient_sub_le`; run consistency is
  `histTotal_zero` and `histTotal_cons`, with `stagePart_le_cons` and `stagePart_mono` (the stage
  part does not fall when the history grows or the stage lengthens). The pointwise conditions are
  asked over mass profiles (masses at most one), and `gradient_le_gradBound` over profiles of
  probability laws: those are the only histories a run produces.
* **Values in `ℝ`, masses read through `toReal`.** Gradients, totals and the stage part are real;
  the per-draw reading `perDraw` is in `ℝ≥0∞`, to enter a Lagrangian whose relative entropy may be
  infinite. JUNK VALUES: `runReading` is `0` for a family with no draw; `perDraw` at `m = 0` is
  `⊤` when the total is positive.
* **The stage part is a `tsum`.** It is `0` when its terms are not summable; they are summable over
  countable outcomes with measurable singletons (`summable_stagePartOf`), the setting of every
  run.

## Scope

The interface and its elementary consequences only. No instance is constructed here (the exact
repeat fraction and the collision count are the intended ones), and nothing here proves that the
two instances bracket every repeat measure, any convexity of the stage part in the law `Q`, or
anything about a ramp or a sweep built on a repeat measure. The bounds `integral_gradient_le`
and `union_ceiling` are one-sided. No certified reading (a computed bracket around a reading) is
part of the interface.

## Tags

repeat measure, expected repeats, stage part, gradient, union bound, run consistency
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Occupancy.DrawFamily

variable {T : Type*} [MeasurableSpace T] {ι : Type*}

/-- **The law profile of a family of draws**: the multiset of (law, draw count) pairs of its
stages. Every reading of a repeat measure reads a history through it. -/
noncomputable def lawProfile (F : DrawFamily T ι) : Multiset (Measure T × ℕ) :=
  F.stages.val.map fun k => (F.law k, F.count k)

/-- **Adding a stage conses its pair onto the law profile.** -/
lemma lawProfile_extend (F : DrawFamily T ι) (Q : Measure T) (m : ℕ) :
    (F.extend Q m).lawProfile = (Q, m) ::ₘ F.lawProfile := by
  simp [lawProfile, extend, Finset.insertNone, Multiset.map_map, Function.comp_def]

/-- The draw counts of the law profile add up to the family's number of draws. -/
lemma sum_map_snd_lawProfile (F : DrawFamily T ι) :
    (F.lawProfile.map Prod.snd).sum = F.drawCount := by
  simp only [lawProfile, drawCount, Multiset.map_map, Function.comp_def]
  rfl

end Occupancy.DrawFamily

namespace Ramp

open Occupancy

variable {T : Type*} [MeasurableSpace T]

/-! ### Profiles -/

/-- **The mass profile at an outcome**: the multiset of (mass at `τ`, draw count) pairs of a law
profile. -/
noncomputable def massProfile (p : Multiset (Measure T × ℕ)) (τ : T) :
    Multiset (ℝ≥0∞ × ℕ) :=
  p.map fun x => (x.1 {τ}, x.2)

/-- **The expected number of draws equal to an outcome**, `Σ_i n_i μ_i(τ)`, from its mass
profile. An infinite mass reads `0`; a law has none. -/
noncomputable def profileHits (h : Multiset (ℝ≥0∞ × ℕ)) : ℝ :=
  (h.map fun x => (x.2 : ℝ) * x.1.toReal).sum

/-- **A profile of probability laws**: every law of the profile is a probability law. -/
def IsLawProfile (p : Multiset (Measure T × ℕ)) : Prop :=
  ∀ x ∈ p, IsProbabilityMeasure x.1

/-- **A mass profile of masses at most one.** -/
def IsMassProfile (h : Multiset (ℝ≥0∞ × ℕ)) : Prop :=
  ∀ x ∈ h, x.1 ≤ 1

/-- **The stage part of a gradient** against a history profile `p`, at a stage of `m` draws from
`Q`: `Σ_τ ∫_0^{Q(τ)} φ_τ(u) du`, `φ_τ` the gradient read at the mass profile of the history at
`τ` and the stage's draw count `m`. JUNK VALUES: `0` where the series diverges; a non-integrable
term enters as `0`. -/
noncomputable def stagePartOf (g : Multiset (ℝ≥0∞ × ℕ) → ℕ → ℝ → ℝ)
    (p : Multiset (Measure T × ℕ)) (m : ℕ) (Q : Measure T) : ℝ :=
  ∑' τ, ∫ u in (0 : ℝ)..(Q {τ}).toReal, g (massProfile p τ) m u

/-- **The expected repeats of a profile**, `N − Σ_τ [1 − Π_i (1 − μ_i(τ))^{n_i}]` with `N` the
profile's number of draws, in `ℝ`. JUNK VALUE: the subtracted sum reads `0` where it is infinite. -/
noncomputable def profileRepeats (p : Multiset (Measure T × ℕ)) : ℝ :=
  ((p.map Prod.snd).sum : ℝ) -
    (∑' τ, (1 - (p.map fun x : Measure T × ℕ => (1 - x.1 {τ}) ^ x.2).prod)).toReal

/-- Adding a probability law to a profile of probability laws keeps it one. -/
lemma IsLawProfile.cons {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) : IsLawProfile ((Q, m) ::ₘ p) := by
  intro x hx
  rcases Multiset.mem_cons.1 hx with rfl | hx
  · infer_instance
  · exact hp x hx

/-- The law profile of a family of probability laws is a profile of probability laws. -/
lemma isLawProfile_lawProfile {ι : Type*} {F : DrawFamily T ι}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) : IsLawProfile F.lawProfile := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
  exact hF k hk

/-- The mass profile of a profile of probability laws has masses at most one. -/
lemma IsLawProfile.isMassProfile {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (τ : T) :
    IsMassProfile (massProfile p τ) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  have := hp y hy
  exact prob_le_one

/-- The expected number of draws of a family equal to `τ`, read from its mass profile. -/
lemma profileHits_massProfile_lawProfile {ι : Type*} (F : DrawFamily T ι) (τ : T) :
    profileHits (massProfile F.lawProfile τ) =
      ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {τ}).toReal := by
  simp only [profileHits, massProfile, DrawFamily.lawProfile, Multiset.map_map, Function.comp_def]
  rfl

/-! ### The interface -/

end Ramp

section

open Ramp
open Occupancy
variable {T : Type*} [MeasurableSpace T]

/-- **A repeat measure**: a reading of the repeats of a run in stages, fixed with the run. It
reads a run through its law profile `p` (the stages' laws with their draw counts): `histTotal p`
is `N·ℛ` of the run, `N` its number of draws. Adding a stage of `m` draws from `Q` adds `m` times
the stage part `Σ_τ ∫_0^{Q(τ)} φ_τ`, the per-derivation gradient
`φ_τ(q) = gradient (massProfile p τ) m q` reading `τ` only through the history's masses on it and
the draw counts. The gradient is continuous, nondecreasing, between `0` and the gradient bound,
positive at positive mass on a stage of at least two draws, at most the history's expected hits
at `0`, of slope at most `m − 1`; the total is `0` on the empty run, consistent with the stages,
and dominates the expected repeats; the stage part does not fall when the history grows or the
stage lengthens. -/
structure RepeatMeasure (T : Type*) [MeasurableSpace T] where
  /-- The per-derivation gradient `φ_τ`, read at the mass profile of `τ`, the stage's draws `m`
  and the candidate mass `q`. -/
  gradient : Multiset (ℝ≥0∞ × ℕ) → ℕ → ℝ → ℝ
  /-- `N·ℛ` of a whole run, read through its law profile. -/
  histTotal : Multiset (Measure T × ℕ) → ℝ
  /-- The gradient bound `Λ` of a stage (history profile, the stage's draw count). -/
  gradBound : Multiset (Measure T × ℕ) → ℕ → ℝ
  /-- The gradient is nonnegative on `[0, 1]`. -/
  gradient_nonneg : ∀ h m q, IsMassProfile h → 0 ≤ q → q ≤ 1 → 0 ≤ gradient h m q
  /-- The gradient is at most the gradient bound of the stage. -/
  gradient_le_gradBound : ∀ p, IsLawProfile p → ∀ (m : ℕ) (τ : T) (q : ℝ), 0 ≤ q → q ≤ 1 →
    gradient (massProfile p τ) m q ≤ gradBound p m
  /-- The gradient is nondecreasing on `[0, 1]`. -/
  monotoneOn_gradient : ∀ h m, IsMassProfile h → MonotoneOn (gradient h m) (Set.Icc 0 1)
  /-- The gradient is continuous on `[0, 1]`. -/
  continuousOn_gradient : ∀ h m, ContinuousOn (gradient h m) (Set.Icc 0 1)
  /-- The gradient is positive at positive mass on a stage of at least two draws. -/
  gradient_pos : ∀ h m q, IsMassProfile h → 2 ≤ m → 0 < q → q ≤ 1 → 0 < gradient h m q
  /-- The history's union bound: at mass `0` the gradient is at most the expected hits. -/
  gradient_zero_le : ∀ h m, IsMassProfile h → gradient h m 0 ≤ profileHits h
  /-- Curvature: the gradient's slope is at most `m − 1`. -/
  gradient_sub_le : ∀ h m q q', IsMassProfile h → 0 ≤ q → q ≤ q' → q' ≤ 1 →
    gradient h m q' - gradient h m q ≤ ((m - 1 : ℕ) : ℝ) * (q' - q)
  /-- The empty run reads `0`. -/
  histTotal_zero : histTotal 0 = 0
  /-- Run consistency: a stage adds `m` times its stage part. -/
  histTotal_cons : ∀ p (Q : Measure T) (m : ℕ), IsLawProfile p → IsProbabilityMeasure Q →
    histTotal ((Q, m) ::ₘ p) = histTotal p + m * stagePartOf gradient p m Q
  /-- The stage part does not fall when a stage joins the history. -/
  stagePart_le_cons : ∀ p (μ Q : Measure T) (n m : ℕ), IsLawProfile p →
    IsProbabilityMeasure μ → IsProbabilityMeasure Q →
    stagePartOf gradient p m Q ≤ stagePartOf gradient ((μ, n) ::ₘ p) m Q
  /-- The stage part does not fall when the stage lengthens. -/
  stagePart_mono : ∀ p (Q : Measure T) (m m' : ℕ), IsLawProfile p → IsProbabilityMeasure Q →
    m ≤ m' → stagePartOf gradient p m Q ≤ stagePartOf gradient p m' Q
  /-- Domination of the expected repeats. -/
  profileRepeats_le_histTotal : ∀ p, IsLawProfile p → profileRepeats p ≤ histTotal p

namespace RepeatMeasure

variable (R : RepeatMeasure T)

/-! ### Elementary facts on profiles -/

/-- **The gradient bound is nonnegative** over a profile of probability laws. -/
lemma gradBound_nonneg [Nonempty T] {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p)
    (m : ℕ) : 0 ≤ R.gradBound p m := by
  obtain ⟨τ⟩ := ‹Nonempty T›
  exact (R.gradient_nonneg _ m 0 (hp.isMassProfile τ) le_rfl zero_le_one).trans
    (R.gradient_le_gradBound p hp m τ 0 le_rfl zero_le_one)

/-- **The union ceiling**: `φ_τ(q) ≤ Σ_i n_i μ_i(τ) + (m − 1)·q` on `[0, 1]`, from the history's
union bound and the curvature bound. Here the masses of the history's profile are at most one, and
`φ_τ` is the gradient at a stage of `m` draws. -/
lemma union_ceiling {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) (m : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    R.gradient h m q ≤ profileHits h + ((m - 1 : ℕ) : ℝ) * q := by
  have h1 := R.gradient_sub_le h m 0 q hh le_rfl hq0 hq1
  have h2 := R.gradient_zero_le h m hh
  linarith

/-- The gradient is interval integrable on `[0, q]` for `q ∈ [0, 1]`. -/
lemma intervalIntegrable_gradient (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : IntervalIntegrable (R.gradient h m) volume 0 q := by
  refine ((R.continuousOn_gradient h m).mono ?_).intervalIntegrable
  rw [Set.uIcc_of_le hq0]
  exact Set.Icc_subset_Icc le_rfl hq1

/-- The integral of the gradient over `[0, q]`, `q ∈ [0, 1]`, is nonnegative. Here the masses of the
history's profile are at most one. -/
lemma integral_gradient_nonneg {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) (m : ℕ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ ∫ u in (0 : ℝ)..q, R.gradient h m u :=
  intervalIntegral.integral_nonneg hq0 fun _ hu =>
    R.gradient_nonneg h m _ hh hu.1 (hu.2.trans hq1)

/-- **One term of the stage part is at most `Λ·q`**: the integral of the gradient over `[0, q]`,
`q ∈ [0, 1]`, against a profile of probability laws, `Λ` the gradient bound of the stage. -/
lemma integral_gradient_le {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (m : ℕ) (τ : T)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ u in (0 : ℝ)..q, R.gradient (massProfile p τ) m u ≤ R.gradBound p m * q := by
  have hle : ∫ u in (0 : ℝ)..q, R.gradient (massProfile p τ) m u ≤
      ∫ _ in (0 : ℝ)..q, R.gradBound p m :=
    intervalIntegral.integral_mono_on hq0 (R.intervalIntegrable_gradient _ m hq0 hq1)
      intervalIntegrable_const fun u hu =>
        R.gradient_le_gradBound p hp m τ u hu.1 (hu.2.trans hq1)
  simpa [mul_comm] using hle

/-- The mass of a probability law at an outcome, read in `ℝ`, is at most one. -/
lemma toReal_measure_singleton_le_one (Q : Measure T) [IsProbabilityMeasure Q] (τ : T) :
    (Q {τ}).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- **The stage part is nonnegative** over a profile of probability laws, against a probability
law. -/
lemma stagePartOf_nonneg {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (m : ℕ)
    (Q : Measure T) [IsProbabilityMeasure Q] : 0 ≤ stagePartOf R.gradient p m Q :=
  tsum_nonneg fun τ => R.integral_gradient_nonneg (hp.isMassProfile τ) m ENNReal.toReal_nonneg
    (toReal_measure_singleton_le_one Q τ)

/-- **The terms of the stage part are summable** over countable outcomes with measurable singletons,
each being at most `Λ·Q(τ)`, `Λ` the gradient bound of the stage. Here `Q` and the laws of the
history's profile are probability laws. -/
lemma summable_stagePartOf [MeasurableSingletonClass T] [Countable T]
    {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (m : ℕ) (Q : Measure T)
    [IsProbabilityMeasure Q] :
    Summable fun τ => ∫ u in (0 : ℝ)..(Q {τ}).toReal, R.gradient (massProfile p τ) m u := by
  have hQ : Summable fun τ => (Q {τ}).toReal := by
    refine ENNReal.summable_toReal ?_
    have := Measure.tsum_indicator_apply_singleton Q Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at this
    rw [this]
    exact measure_ne_top Q _
  refine Summable.of_nonneg_of_le (fun τ => R.integral_gradient_nonneg (hp.isMassProfile τ) m
    ENNReal.toReal_nonneg (toReal_measure_singleton_le_one Q τ)) (fun τ => R.integral_gradient_le
      hp m τ ENNReal.toReal_nonneg (toReal_measure_singleton_le_one Q τ)) (hQ.mul_left _)

/-- **The run total of a profile of probability laws is nonnegative**, by run consistency from
the empty run. -/
lemma histTotal_nonneg {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) :
    0 ≤ R.histTotal p := by
  induction p using Multiset.induction_on with
  | empty => rw [R.histTotal_zero]
  | cons x p ih =>
    have hp' : IsLawProfile p := fun y hy => hp y (Multiset.mem_cons_of_mem hy)
    have hx : IsProbabilityMeasure x.1 := hp x (Multiset.mem_cons_self _ _)
    obtain ⟨Q, m⟩ := x
    rw [R.histTotal_cons p Q m hp' hx]
    exact add_nonneg (ih hp') (mul_nonneg (Nat.cast_nonneg _) (R.stagePartOf_nonneg hp' m Q))

/-! ### The readings of a family of draws -/

variable {κ : Type*}

/-- **`N·ℛ` of a run**: the run total read through the family's law profile (the history's
reading `h` when the family is the history of a stage). -/
noncomputable def total (F : DrawFamily T κ) : ℝ := R.histTotal F.lawProfile

/-- **`ℛ(N)` of a run**: the run total per draw. JUNK VALUE `0` for a family with no draw. -/
noncomputable def runReading (F : DrawFamily T κ) : ℝ := R.total F / F.drawCount

/-- **`ℛ(N; Q)`**: the reading of the run when the history `F` is extended by a stage of `m`
draws from `Q`. -/
noncomputable def reading (F : DrawFamily T κ) (Q : Measure T) (m : ℕ) : ℝ :=
  R.runReading (F.extend Q m)

/-- **`r(N; Q)`**: the run's reading counted per draw of the stage, `N·ℛ(N; Q)/m`, in `ℝ≥0∞`.
JUNK VALUE `⊤` at `m = 0` with a positive total. -/
noncomputable def perDraw (F : DrawFamily T κ) (Q : Measure T) (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (R.total (F.extend Q m)) / m

/-- **The stage part `ℛ_st(Q)`** of a stage of `m` draws from `Q` against the history `F`. -/
noncomputable def stagePart (F : DrawFamily T κ) (m : ℕ) (Q : Measure T) : ℝ :=
  stagePartOf R.gradient F.lawProfile m Q

/-- **The per-derivation gradient `φ_τ(q)`** at a stage of `m` draws against the history `F`. -/
noncomputable def grad (F : DrawFamily T κ) (m : ℕ) (τ : T) (q : ℝ) : ℝ :=
  R.gradient (massProfile F.lawProfile τ) m q

/-- **The gradient bound `Λ`** of a stage of `m` draws against the history `F`. -/
noncomputable def bound (F : DrawFamily T κ) (m : ℕ) : ℝ := R.gradBound F.lawProfile m

variable {F : DrawFamily T κ}

/-- **Run consistency for a family**: `N·ℛ(N; Q) = h + m·ℛ_st(Q)`, `h` the history's total and `m`
the draws of the added stage. Here the candidate `Q` and the laws of the history are probability
laws. -/
lemma total_extend (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    R.total (F.extend Q m) = R.total F + m * R.stagePart F m Q := by
  rw [total, DrawFamily.lawProfile_extend,
    R.histTotal_cons _ Q m (isLawProfile_lawProfile hF) inferInstance]
  rfl

/-- **The reading of a stage**: `ℛ(N; Q) = (h + m·ℛ_st(Q))/N`, `h` the history's total and `N` the
history's draws plus `m`. Here the candidate `Q` and the laws of the history are probability laws.
-/
lemma reading_eq (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    R.reading F Q m = (R.total F + m * R.stagePart F m Q) / (F.drawCount + m) := by
  rw [reading, runReading, R.total_extend hF Q m, DrawFamily.drawCount_extend]
  push_cast
  rw [add_comm (m : ℝ)]

/-- The total of a family of probability laws is nonnegative. -/
lemma total_nonneg (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) : 0 ≤ R.total F :=
  R.histTotal_nonneg (isLawProfile_lawProfile hF)

/-- **The stage part is nonnegative.** Here the candidate `Q` and the laws of the history are
probability laws. -/
lemma stagePart_nonneg (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ)
    (Q : Measure T) [IsProbabilityMeasure Q] : 0 ≤ R.stagePart F m Q :=
  R.stagePartOf_nonneg (isLawProfile_lawProfile hF) m Q

/-- **The per-draw reading is finite** at a stage of at least one draw. -/
lemma perDraw_ne_top (Q : Measure T) {m : ℕ} (hm : 1 ≤ m) : R.perDraw F Q m ≠ ⊤ :=
  ENNReal.div_ne_top ENNReal.ofReal_ne_top (by exact_mod_cast (by omega : m ≠ 0))

/-- **The per-draw reading in `ℝ`**: `r(N; Q) = (h + m·ℛ_st(Q))/m` (both sides `0` at `m = 0`), `h`
the history's total. Here the candidate `Q` and the laws of the history are probability laws. -/
lemma toReal_perDraw (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    (R.perDraw F Q m).toReal = (R.total F + m * R.stagePart F m Q) / m := by
  rw [perDraw, ENNReal.toReal_div, ENNReal.toReal_ofReal (R.total_extend hF Q m ▸
    add_nonneg (R.total_nonneg hF) (mul_nonneg (Nat.cast_nonneg _) (R.stagePart_nonneg hF m Q))),
    R.total_extend hF Q m, ENNReal.toReal_natCast]

/-- **The union ceiling at a stage**: `φ_τ(q) ≤ Σ_k n_k μ_k(τ) + (m − 1)·q` on `[0, 1]`, at a stage
of `m` draws against `n_k` draws from each law `μ_k` of the history. Here the laws of the history
are probability laws. -/
lemma grad_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) (τ : T) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    R.grad F m τ q ≤ ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {τ}).toReal +
      ((m - 1 : ℕ) : ℝ) * q := by
  rw [grad, ← profileHits_massProfile_lawProfile]
  exact R.union_ceiling ((isLawProfile_lawProfile hF).isMassProfile τ) m hq0 hq1

/-- **The reading dominates the expected repeats** of a family of probability laws. -/
lemma profileRepeats_le_total (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    profileRepeats F.lawProfile ≤ R.total F :=
  R.profileRepeats_le_histTotal _ (isLawProfile_lawProfile hF)

end RepeatMeasure

end


end PricedGrammars
