/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.Sweep.Ramp.RampRepeatPenalty
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon

/-!
# Convexity over a repeat measure, and the sufficiency of the stationarity form

A run draws in stages and a repeat measure `ℛ` (`RepeatMeasure`) reads its repeats.
Fix the history (earlier stages of probability laws) and a stage of `m` draws from a candidate
law `Q`. The measure's per-draw reading is `ℛ_d(Q) = h/m + ℛ_st(Q)`, `h` the history's total and
`ℛ_st(Q) = Σ_τ ℛ_τ(Q(τ))` the stage part, `ℛ_τ(q) = ∫_0^q ℛ′_τ` with `ℛ′_τ` the per-derivation
gradient. Because `ℛ′_τ` is nondecreasing on `[0, 1]`, each `ℛ_τ` lies above its tangents there;
summing over derivations gives the tangent inequality
`ℛ_d(Q) + Σ_τ ℛ′_τ(Q(τ))·(Q'(τ) − Q(τ)) ≤ ℛ_d(Q')` and convexity of the stage part, the per-draw
reading and the reading along mixtures. With the strict convexity of the relative entropy, the
penalised objective `KL(Q ‖ P) + λ·ℛ_d(Q)` is strictly convex on its effective domain, so its
minimiser over a class-invariant family is unique; and a member in stationarity form
(`q_c = p_c·exp(−λ ς_c)/Z`, `ς_c` the staleness) is a minimiser, by the Gibbs inequality and the
tangent inequality.

## Main results

* `RepeatMeasure.integral_gradient_tangent`, `integral_gradient_mix_le` — one
  term `ℛ_τ(q) = ∫_0^q ℛ′_τ` of the stage part lies above its tangents on `[0, 1]` and is convex
  there (the gradient read at a mass profile).
* `RepeatMeasure.stagePartOf_add_tsum_le` — the tangent inequality of the stage
  part, over a profile of probability laws and for probability laws `Q`, `Q'`.
* `RepeatMeasure.stagePartOf_mix_le`, `stagePart_mix_le`, `perDraw_mix_le`,
  `reading_mix_le` — the stage part, the per-draw reading (in `[0, ∞]`, every draw count) and
  the reading (in `ℝ`) are convex along mixtures `a·Q₁ + (1 − a)·Q₂` of probability laws, over a
  history of probability laws.
* `RepeatMeasure.toReal_perDraw_add_tsum_le` — the tangent inequality of the
  per-draw reading, at a stage of at least one draw.
* `Ramp.lagrangian_mix_lt` — the penalised objective is strictly convex between two
  distinct probability laws of finite relative entropy, at a weight in `(0, 1)`, over a history
  of probability laws and at a stage of at least one draw.
* `Ramp.IsMinimizer.eq` — the minimiser over the family is unique (history of
  probability laws, a stage of at least one draw).
* `Ramp.tsum_mul_ofReal_grad_eq_tsum_mul_staleness`, `tsum_toReal_mul_grad_eq` — the
  staleness pairing: a law with a class-constant density against the base pairs with the
  gradients as with the class staleness.
* `Ramp.isMinimizer_of_isStationaryForm` — **a member in stationarity form minimises
  the penalised objective**, for a probability base, a history of probability laws and a stage of
  at least one draw.

## Modeling decisions

* **Every repeat measure at once.** The statements quantify over an arbitrary
  `RepeatMeasure`; the only properties of the measure used are its interface
  fields: the gradient is nonnegative, bounded by the gradient bound, nondecreasing and
  continuous on `[0, 1]`, and run consistency (through `RepeatMeasure.toReal_perDraw`). No
  instance-specific formula is used.
* **Convexity from tangents.** Convexity of `ℛ_τ` is derived from the tangent inequality at the
  mixed point, itself from the monotone gradient by comparing integrals; no differentiability is
  invoked.
* **Mixtures and values.** A mixture is `a • Q₁ + (1 − a) • Q₂` with `a : ℝ≥0`, `a ≤ 1`, on a
  countable set with measurable singletons. The stage part and the reading are compared in `ℝ`,
  the per-draw reading, the relative entropy and the objective in `[0, ∞]`. At `m = 0` the
  per-draw reading is a junk value independent of the candidate, so its convexity holds there
  trivially; the strict and tangent statements ask for `1 ≤ m`.
* **Laws named, not built.** Mixtures and minimisers are laws named by properties; nothing here
  forms a generator's law. A member of the family is drawn from the draw law of the node
  counter's conditional rows (`Skeleton.stage_drawLaw_theory`).

## Scope

Convexity, uniqueness and sufficiency only. Nothing here proves that a member in stationarity
form exists, that a minimiser exists, or that every minimiser is in stationarity form
(necessity); nor anything about the dependence on the strength. The objective's convexity is in
the candidate law with the history fixed. Uniqueness and sufficiency assume the history's laws
are probability laws and the stage has at least one draw; sufficiency assumes a probability
base.
Over every repeat measure, so at the exact measure `Ramp.exactMeasure` (whose reading is the
run's expected repeat fraction) too; no separate statement in the class coincidence probabilities
is made.

## Tags

convexity, tangent inequality, repeat measure, stage part, Gibbs inequality, stationarity,
penalised projection
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T]

end Ramp

section

open Ramp
open ClassInvariantLaw Occupancy
variable {T : Type*} [MeasurableSpace T]

namespace RepeatMeasure

variable (R : RepeatMeasure T)

/-! ### One derivation: the integral of a nondecreasing gradient -/

/-- **The tangent inequality of one term of the stage part**: for masses `q, q' ∈ [0, 1]`,
`ℛ_τ(q) + ℛ′_τ(q)·(q' − q) ≤ ℛ_τ(q')`, `ℛ_τ(q) = ∫_0^q ℛ′_τ` and `ℛ′_τ` the gradient at a mass
profile. -/
lemma integral_gradient_tangent {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) (m : ℕ)
    {q q' : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq'0 : 0 ≤ q') (hq'1 : q' ≤ 1) :
    (∫ u in (0 : ℝ)..q, R.gradient h m u) + R.gradient h m q * (q' - q) ≤
      ∫ u in (0 : ℝ)..q', R.gradient h m u := by
  have hint : IntervalIntegrable (R.gradient h m) volume q q' := by
    refine ((R.continuousOn_gradient h m).mono ?_).intervalIntegrable
    intro x hx
    rcases Set.mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (R.intervalIntegrable_gradient h m hq0 hq1) hint]
  have hmono := R.monotoneOn_gradient h m hh
  rcases le_total q q' with hle | hle
  · have hc := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
      (fun u hu => hmono ⟨hq0, hq1⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩ hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hc
    linarith
  · have hc := intervalIntegral.integral_mono_on hle hint.symm intervalIntegrable_const
      (fun u hu => hmono ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨hq0, hq1⟩ hu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hc
    rw [intervalIntegral.integral_symm q' q]
    linarith

/-- **One term of the stage part is convex in the mass**: `ℛ_τ(a·x + (1 − a)·y) ≤ a·ℛ_τ(x) +
(1 − a)·ℛ_τ(y)` for `x, y ∈ [0, 1]` and `a ∈ [0, 1]`, `ℛ_τ(q) = ∫_0^q ℛ′_τ`. -/
lemma integral_gradient_mix_le {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) (m : ℕ)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {a : ℝ≥0} (ha : a ≤ 1) :
    ∫ u in (0 : ℝ)..(a * x + ((1 - a : ℝ≥0) : ℝ) * y), R.gradient h m u ≤
      a * (∫ u in (0 : ℝ)..x, R.gradient h m u) +
        ((1 - a : ℝ≥0) : ℝ) * ∫ u in (0 : ℝ)..y, R.gradient h m u := by
  have hb : ((1 - a : ℝ≥0) : ℝ) = 1 - a := by rw [NNReal.coe_sub ha, NNReal.coe_one]
  have ha0 : (0 : ℝ) ≤ a := NNReal.coe_nonneg a
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  rw [hb]
  set z : ℝ := a * x + (1 - a) * y with hz
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by nlinarith
  have tx := R.integral_gradient_tangent hh m hz0 hz1 hx0 hx1
  have ty := R.integral_gradient_tangent hh m hz0 hz1 hy0 hy1
  have hsum : (a : ℝ) * (x - z) + (1 - a) * (y - z) = 0 := by rw [hz]; ring
  have key : (a : ℝ) * (R.gradient h m z * (x - z)) + (1 - a) * (R.gradient h m z * (y - z)) =
      0 := by
    rw [mul_left_comm, mul_left_comm (1 - (a : ℝ)), ← mul_add, hsum, mul_zero]
  nlinarith [mul_le_mul_of_nonneg_left tx ha0, mul_le_mul_of_nonneg_left ty (sub_nonneg.2 ha1)]

/-! ### The stage part -/

variable [MeasurableSingletonClass T] [Countable T]

/-- Against a profile of probability laws, the pairing of the gradient at one probability law with
the masses of another is summable: each term is at most the gradient bound `Λ` times a mass. -/
lemma summable_gradient_mul {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (m : ℕ)
    (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    Summable fun τ => R.gradient (massProfile p τ) m (Q {τ}).toReal * (Q' {τ}).toReal :=
  Summable.of_nonneg_of_le
    (fun τ => mul_nonneg (R.gradient_nonneg _ m _ (hp.isMassProfile τ) ENNReal.toReal_nonneg
      (toReal_measure_singleton_le_one Q τ)) ENNReal.toReal_nonneg)
    (fun τ => mul_le_mul_of_nonneg_right (R.gradient_le_gradBound p hp m τ _
      ENNReal.toReal_nonneg (toReal_measure_singleton_le_one Q τ)) ENNReal.toReal_nonneg)
    ((RepeatPenalty.hasSum_toReal_measure_singleton Q').summable.mul_left _)

/-- **The tangent inequality of the stage part**: against a profile of probability laws, for
probability laws `Q`, `Q'`, `ℛ_st(Q) + Σ_τ ℛ′_τ(Q(τ))·(Q'(τ) − Q(τ)) ≤ ℛ_st(Q')`, `ℛ_st` the stage
part and `ℛ′_τ` the gradient at `τ`. -/
theorem stagePartOf_add_tsum_le {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (m : ℕ)
    (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    stagePartOf R.gradient p m Q + ∑' τ, R.gradient (massProfile p τ) m (Q {τ}).toReal *
        ((Q' {τ}).toReal - (Q {τ}).toReal) ≤ stagePartOf R.gradient p m Q' := by
  have hs : Summable fun τ => R.gradient (massProfile p τ) m (Q {τ}).toReal *
      ((Q' {τ}).toReal - (Q {τ}).toReal) := by
    simp_rw [mul_sub]
    exact (R.summable_gradient_mul hp m Q Q').sub (R.summable_gradient_mul hp m Q Q)
  rw [stagePartOf, stagePartOf, ← (R.summable_stagePartOf hp m Q).tsum_add hs]
  exact ((R.summable_stagePartOf hp m Q).add hs).tsum_le_tsum
    (fun τ => R.integral_gradient_tangent (hp.isMassProfile τ) m ENNReal.toReal_nonneg
      (toReal_measure_singleton_le_one Q τ) ENNReal.toReal_nonneg
      (toReal_measure_singleton_le_one Q' τ))
    (R.summable_stagePartOf hp m Q')

omit [MeasurableSingletonClass T] [Countable T] in
/-- A mixture of two probability laws with weight `a ∈ [0, 1]` is a probability law. -/
lemma isProbabilityMeasure_mix (Q₁ Q₂ : Measure T) [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure Q₂] {a : ℝ≥0} (ha : a ≤ 1) :
    IsProbabilityMeasure (a • Q₁ + (1 - a) • Q₂) :=
  ⟨by rw [Measure.add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
    measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.coe_add,
    add_tsub_cancel_of_le ha, ENNReal.coe_one]⟩

/-- **The stage part is convex along mixtures** of the candidate law, against a profile of
probability laws: `ℛ_st(a·Q₁ + (1 − a)·Q₂) ≤ a·ℛ_st(Q₁) + (1 − a)·ℛ_st(Q₂)`, for probability laws
`Q₁`, `Q₂` and a weight `a ∈ [0, 1]`. -/
theorem stagePartOf_mix_le {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (m : ℕ)
    (Q₁ Q₂ : Measure T) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] {a : ℝ≥0}
    (ha : a ≤ 1) :
    stagePartOf R.gradient p m (a • Q₁ + (1 - a) • Q₂) ≤
      a * stagePartOf R.gradient p m Q₁ + ((1 - a : ℝ≥0) : ℝ) * stagePartOf R.gradient p m Q₂ := by
  have := isProbabilityMeasure_mix Q₁ Q₂ ha
  have h₁ := (R.summable_stagePartOf hp m Q₁).mul_left (a : ℝ)
  have h₂ := (R.summable_stagePartOf hp m Q₂).mul_left ((1 - a : ℝ≥0) : ℝ)
  rw [stagePartOf, stagePartOf, stagePartOf, ← tsum_mul_left, ← tsum_mul_left,
    ← h₁.tsum_add h₂]
  refine (R.summable_stagePartOf hp m _).tsum_le_tsum (fun τ => ?_) (h₁.add h₂)
  rw [RepeatPenalty.toReal_mix_apply]
  exact R.integral_gradient_mix_le (hp.isMassProfile τ) m ENNReal.toReal_nonneg
    (toReal_measure_singleton_le_one Q₁ τ) ENNReal.toReal_nonneg
    (toReal_measure_singleton_le_one Q₂ τ) ha

/-! ### The readings of a stage -/

variable {κ : Type*} {F : DrawFamily T κ}

/-- **The stage part of a family is convex along mixtures** of the candidate law, over a history of
probability laws, for two probability laws and a weight in `[0, 1]`. -/
theorem stagePart_mix_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ)
    (Q₁ Q₂ : Measure T) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] {a : ℝ≥0}
    (ha : a ≤ 1) :
    R.stagePart F m (a • Q₁ + (1 - a) • Q₂) ≤
      a * R.stagePart F m Q₁ + ((1 - a : ℝ≥0) : ℝ) * R.stagePart F m Q₂ :=
  R.stagePartOf_mix_le (isLawProfile_lawProfile hF) m Q₁ Q₂ ha

/-- **The per-draw reading is convex along mixtures** of the candidate law, in `[0, ∞]`:
`ℛ_d(a·Q₁ + (1 − a)·Q₂) ≤ a·ℛ_d(Q₁) + (1 − a)·ℛ_d(Q₂)`, over a history of probability laws, for
probability laws `Q₁`, `Q₂`, a weight `a ∈ [0, 1]` and every draw count of the stage. -/
theorem perDraw_mix_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q₁ Q₂ : Measure T) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] {a : ℝ≥0}
    (ha : a ≤ 1) (m : ℕ) :
    R.perDraw F (a • Q₁ + (1 - a) • Q₂) m ≤
      a * R.perDraw F Q₁ m + ((1 - a : ℝ≥0) : ℝ≥0∞) * R.perDraw F Q₂ m := by
  have := isProbabilityMeasure_mix Q₁ Q₂ ha
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hc : ∀ (Q : Measure T) [IsProbabilityMeasure Q],
        R.perDraw F Q 0 = ENNReal.ofReal (R.total F) / 0 := fun Q _ => by
      rw [perDraw, R.total_extend hF Q 0, Nat.cast_zero, zero_mul, add_zero, Nat.cast_zero]
    rw [hc, hc, hc, ← add_mul, ← ENNReal.coe_add, add_tsub_cancel_of_le ha, ENNReal.coe_one,
      one_mul]
  · have hm1 : 1 ≤ m := hm
    have hfin : (a : ℝ≥0∞) * R.perDraw F Q₁ m + ((1 - a : ℝ≥0) : ℝ≥0∞) * R.perDraw F Q₂ m ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (R.perDraw_ne_top Q₁ hm1),
        ENNReal.mul_ne_top ENNReal.coe_ne_top (R.perDraw_ne_top Q₂ hm1)⟩
    rw [← ENNReal.toReal_le_toReal (R.perDraw_ne_top _ hm1) hfin,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (R.perDraw_ne_top Q₁ hm1))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (R.perDraw_ne_top Q₂ hm1)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      R.toReal_perDraw hF, R.toReal_perDraw hF, R.toReal_perDraw hF]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hb : ((1 - a : ℝ≥0) : ℝ) = 1 - a := by rw [NNReal.coe_sub ha, NNReal.coe_one]
    have hconv := R.stagePart_mix_le hF m Q₁ Q₂ ha
    rw [hb] at hconv ⊢
    rw [div_le_iff₀ hm0]
    have heq : ((a : ℝ) * ((R.total F + m * R.stagePart F m Q₁) / m) +
        (1 - a) * ((R.total F + m * R.stagePart F m Q₂) / m)) * m =
        R.total F + m * (a * R.stagePart F m Q₁ + (1 - a) * R.stagePart F m Q₂) := by
      field_simp
      ring
    rw [heq]
    nlinarith

/-- **The reading of the run is convex along mixtures** of the candidate law, in `ℝ`:
`ℛ(N; a·Q₁ + (1 − a)·Q₂) ≤ a·ℛ(N; Q₁) + (1 − a)·ℛ(N; Q₂)`, over a history of probability laws, for
probability laws `Q₁`, `Q₂` and a weight `a ∈ [0, 1]`. -/
theorem reading_mix_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q₁ Q₂ : Measure T) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] {a : ℝ≥0}
    (ha : a ≤ 1) (m : ℕ) :
    R.reading F (a • Q₁ + (1 - a) • Q₂) m ≤
      a * R.reading F Q₁ m + ((1 - a : ℝ≥0) : ℝ) * R.reading F Q₂ m := by
  have := isProbabilityMeasure_mix Q₁ Q₂ ha
  rw [R.reading_eq hF, R.reading_eq hF, R.reading_eq hF]
  have hb : ((1 - a : ℝ≥0) : ℝ) = 1 - a := by rw [NNReal.coe_sub ha, NNReal.coe_one]
  have hconv := R.stagePart_mix_le hF m Q₁ Q₂ ha
  rw [hb] at hconv ⊢
  set D : ℝ := (F.drawCount : ℝ) + m with hD
  have hD0 : 0 ≤ D := by positivity
  have heq : (a : ℝ) * ((R.total F + m * R.stagePart F m Q₁) / D) +
      (1 - a) * ((R.total F + m * R.stagePart F m Q₂) / D) =
      (R.total F + m * (a * R.stagePart F m Q₁ + (1 - a) * R.stagePart F m Q₂)) / D := by
    ring
  rw [heq]
  refine div_le_div_of_nonneg_right ?_ hD0
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- **The tangent inequality of the per-draw reading**: over a history of probability laws, at a
stage of at least one draw and for probability laws `Q`, `Q'`,
`ℛ_d(Q) + Σ_τ ℛ′_τ(Q(τ))·(Q'(τ) − Q(τ)) ≤ ℛ_d(Q')`, read in `ℝ`, `ℛ_d` the per-draw reading and
`ℛ′_τ` the gradient at `τ`. -/
theorem toReal_perDraw_add_tsum_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    {m : ℕ} (hm : 1 ≤ m) (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    (R.perDraw F Q m).toReal + ∑' τ, R.grad F m τ (Q {τ}).toReal *
        ((Q' {τ}).toReal - (Q {τ}).toReal) ≤ (R.perDraw F Q' m).toReal := by
  rw [R.toReal_perDraw hF, R.toReal_perDraw hF]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have ht := R.stagePartOf_add_tsum_le (isLawProfile_lawProfile hF) m Q Q'
  have h1 : (R.total F + m * R.stagePart F m Q) / m = R.total F / m + R.stagePart F m Q := by
    field_simp
  have h2 : (R.total F + m * R.stagePart F m Q') / m = R.total F / m + R.stagePart F m Q' := by
    field_simp
  rw [h1, h2]
  simp only [stagePart, grad] at ht ⊢
  linarith

end RepeatMeasure

end

namespace Ramp

open ClassInvariantLaw Occupancy
variable {T : Type*} [MeasurableSpace T]

/-! ### The penalised objective -/

variable [MeasurableSingletonClass T] [Countable T] {ι κ : Type*}

/-- **The penalised objective is strictly convex along mixtures** of two distinct probability
laws of finite relative entropy, at a weight `a ∈ (0, 1)`, over a history of probability laws
and at a stage of at least one draw. -/
theorem lagrangian_mix_lt (P : Measure T) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    {Q₁ Q₂ : Measure T} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] (hne : Q₁ ≠ Q₂)
    (h₁ : InformationTheory.discreteRelEntropy Q₁ P ≠ ⊤) (h₂ : InformationTheory.discreteRelEntropy
        Q₂ P ≠ ⊤) {a : ℝ≥0}
    (ha0 : 0 < a) (ha1 : a < 1) :
    lagrangian P R F m lam (a • Q₁ + (1 - a) • Q₂) <
      a * lagrangian P R F m lam Q₁ + ((1 - a : ℝ≥0) : ℝ≥0∞) * lagrangian P R F m lam Q₂ := by
  rw [lagrangian_eq, lagrangian_eq, lagrangian_eq]
  calc InformationTheory.discreteRelEntropy (a • Q₁ + (1 - a) • Q₂) P +
        (lam : ℝ≥0∞) * R.perDraw F (a • Q₁ + (1 - a) • Q₂) m
      < (a * InformationTheory.discreteRelEntropy Q₁ P + ((1 - a : ℝ≥0) : ℝ≥0∞)
          * InformationTheory.discreteRelEntropy Q₂ P) +
        lam * (a * R.perDraw F Q₁ m + ((1 - a : ℝ≥0) : ℝ≥0∞) * R.perDraw F Q₂ m) :=
        ENNReal.add_lt_add_of_lt_of_le
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (R.perDraw_ne_top _ hm))
          (RepeatPenalty.discreteRelEntropy_mix_lt P hne h₁ h₂ ha0 ha1)
          (by gcongr; exact R.perDraw_mix_le hF Q₁ Q₂ ha1.le m)
    _ = _ := by ring

omit [MeasurableSingletonClass T] [Countable T] in
/-- **The objective of the base is finite** at a stage of at least one draw: it is `λ·ℛ_d(P)`. -/
lemma lagrangian_self_ne_top (P : Measure T) (R : RepeatMeasure T) (F : DrawFamily T κ)
    {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0) : lagrangian P R F m lam P ≠ ⊤ := by
  rw [lagrangian_eq, InformationTheory.discreteRelEntropy_self, zero_add]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (R.perDraw_ne_top P hm)

variable {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι} {R : RepeatMeasure T}
  {F : DrawFamily T κ} {m : ℕ} {lam : ℝ≥0}

/-- The objective of a minimiser over the family of a probability base is finite, at a stage of at
least one draw. -/
lemma IsMinimizer.lagrangian_ne_top {Q : Measure T} (h : IsMinimizer P cls R F m lam Q)
    (hm : 1 ≤ m) : lagrangian P R F m lam Q ≠ ⊤ :=
  ne_top_of_le_ne_top (lagrangian_self_ne_top P R F hm lam) (h.2 P (isMember_self P cls))

/-- The relative entropy of a minimiser over the family of a probability base is finite, at a stage
of at least one draw. -/
lemma IsMinimizer.discreteRelEntropy_ne_top {Q : Measure T} (h : IsMinimizer P cls R F m lam Q)
    (hm : 1 ≤ m) : InformationTheory.discreteRelEntropy Q P ≠ ⊤ :=
  ne_top_of_le_ne_top (h.lagrangian_ne_top hm) le_self_add

/-- **The minimiser is unique** over the family of a probability base, over a history of probability
laws and at a stage of at least one draw: the objective is strictly convex along mixtures of two
members of finite relative entropy and the family is closed under mixtures. -/
theorem IsMinimizer.eq (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m)
    {Q₁ Q₂ : Measure T} (h₁ : IsMinimizer P cls R F m lam Q₁)
    (h₂ : IsMinimizer P cls R F m lam Q₂) : Q₁ = Q₂ := by
  by_contra hne
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure h₁.1)
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure h₂.1)
  set a : ℝ≥0 := 1 / 2 with ha
  have ha0 : 0 < a := by norm_num [ha]
  have ha1 : a < 1 := by rw [ha]; norm_num
  have hL : lagrangian P R F m lam Q₁ = lagrangian P R F m lam Q₂ :=
    le_antisymm (h₁.2 Q₂ h₂.1) (h₂.2 Q₁ h₁.1)
  have hmix := h₁.2 _ ((ClassInvariantLaw.IsMember.mix h₁.1) h₂.1 ha1.le)
  have hlt := lagrangian_mix_lt P R hF hm lam hne (h₁.discreteRelEntropy_ne_top hm)
    (h₂.discreteRelEntropy_ne_top hm) ha0 ha1
  rw [← hL, ← add_mul, ← ENNReal.coe_add, add_tsub_cancel_of_le ha1.le, ENNReal.coe_one,
    one_mul] at hlt
  exact absurd hmix (not_le.2 hlt)

/-! ### Sufficiency of the stationarity form -/

omit [IsProbabilityMeasure P] in
/-- **The staleness pairing.** For a law `Q'` with a class-constant density against a finite base,
`Σ_τ Q'{τ}·ℛ′_τ(Q{τ}) = Σ_τ Q'{τ}·ς_{cls τ}(Q)`: pairing such a law with the per-derivation
gradients is pairing it with the class staleness. -/
theorem tsum_mul_ofReal_grad_eq_tsum_mul_staleness (P : Measure T) [IsFiniteMeasure P]
    (cls : T → ι) (R : RepeatMeasure T) (F : DrawFamily T κ) (Q : Measure T) (m : ℕ)
    {Q' : Measure T} {d : ι → ℝ≥0∞} (hd : ∀ τ, Q' {τ} = d (cls τ) * P {τ}) :
    ∑' τ, Q' {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) =
      ∑' τ, Q' {τ} * staleness P cls R F Q m (cls τ) := by
  set g : T → ℝ≥0∞ := fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) with hg
  have hL : ∀ τ, Q' {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) = d (cls τ) * g τ :=
    fun τ => by rw [hd, hg, mul_assoc]
  have hR : ∑' τ, Q' {τ} * staleness P cls R F Q m (cls τ) =
      ∑' c, d c * ∑' τ, (cls ⁻¹' {c}).indicator g τ := by
    calc ∑' τ, Q' {τ} * staleness P cls R F Q m (cls τ)
        = ∑' τ, P {τ} * (d (cls τ) * staleness P cls R F Q m (cls τ)) :=
          tsum_congr fun τ => by rw [hd]; ring
      _ = ∑' c, P (cls ⁻¹' {c}) * (d c * staleness P cls R F Q m c) :=
          ClassInvariantLaw.tsum_mul_comp_cls P cls (fun c => d c * staleness P cls R F Q m c)
      _ = ∑' c, d c * ∑' τ, (cls ⁻¹' {c}).indicator g τ :=
          tsum_congr fun c => by rw [mul_left_comm, measure_mul_staleness]
  rw [hR, tsum_congr hL]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun τ => ?_
  rw [tsum_eq_single (cls τ)]
  · rw [Set.indicator_of_mem (show τ ∈ cls ⁻¹' {cls τ} from Set.mem_singleton (cls τ))]
  · intro c hc
    rw [Set.indicator_of_notMem (fun h : τ ∈ cls ⁻¹' {c} => hc (Set.mem_singleton_iff.1 h).symm),
      mul_zero]

omit [IsProbabilityMeasure P] in
/-- **The staleness pairing in `ℝ`**: for a history of probability laws, a probability law `Q`
and a finite law `Q'` with a class-constant density against a finite base,
`Σ_τ Q'(τ)·ℛ′_τ(Q(τ)) = Σ_τ Q'(τ)·ς_{cls τ}(Q)`. -/
theorem tsum_toReal_mul_grad_eq (P : Measure T) [IsFiniteMeasure P] (cls : T → ι)
    (R : RepeatMeasure T) (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) {Q' : Measure T} [IsFiniteMeasure Q'] {d : ι → ℝ≥0∞}
    (hd : ∀ τ, Q' {τ} = d (cls τ) * P {τ}) :
    ∑' τ, (Q' {τ}).toReal * R.grad F m τ (Q {τ}).toReal =
      ∑' τ, (Q' {τ}).toReal * (staleness P cls R F Q m (cls τ)).toReal := by
  have h := congrArg ENNReal.toReal (tsum_mul_ofReal_grad_eq_tsum_mul_staleness P cls R F Q m hd)
  rw [ENNReal.tsum_toReal_eq fun τ => ENNReal.mul_ne_top (measure_ne_top _ _)
      ENNReal.ofReal_ne_top,
    ENNReal.tsum_toReal_eq fun τ => ENNReal.mul_ne_top (measure_ne_top _ _)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (staleness_le_bound P cls R hF Q m _))] at h
  simp only [ENNReal.toReal_mul] at h
  rw [← h]
  refine tsum_congr fun τ => ?_
  rw [ENNReal.toReal_ofReal (show 0 ≤ R.grad F m τ (Q {τ}).toReal from R.gradient_nonneg _ m _
    ((isLawProfile_lawProfile hF).isMassProfile τ) ENNReal.toReal_nonneg
    (RepeatMeasure.toReal_measure_singleton_le_one Q τ))]

/-- **A member in stationarity form minimises the penalised objective** over the family, for a
history of probability laws and a stage of at least one draw: the Gibbs inequality
`KL(Q' ‖ P) + λ⟨Q', ς⟩ ≥ −ln Z` (with equality at `Q`) and the tangent inequality
`ℛ_d(Q') ≥ ℛ_d(Q) + ⟨Q', ς⟩ − ⟨Q, ς⟩` of the convex per-draw reading add up to
`ℒ_λ(Q) ≤ ℒ_λ(Q')`. -/
theorem isMinimizer_of_isStationaryForm (R : RepeatMeasure T)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) {Q : Measure T}
    (hQ : ClassInvariantLaw.IsMember P cls Q) (hst : IsStationaryForm P cls R F m lam Q) :
    IsMinimizer P cls R F m lam Q := by
  refine ⟨hQ, fun Q' hQ' => ?_⟩
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ)
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ')
  by_cases hK' : InformationTheory.discreteRelEntropy Q' P = ⊤
  · rw [lagrangian_eq P R F m lam Q', hK', top_add]
    exact le_top
  obtain ⟨Z, hZ, hstat⟩ := hst
  obtain ⟨d, -, hd, hdc⟩ := (ClassInvariantLaw.IsMember.exists_density hQ)
  obtain ⟨d', -, hd', -⟩ := (ClassInvariantLaw.IsMember.exists_density
      hQ')
  set w : T → ℝ := fun τ => (P {τ}).toReal with hw
  set q : T → ℝ := fun τ => (Q {τ}).toReal with hqdef
  set q' : T → ℝ := fun τ => (Q' {τ}).toReal with hq'def
  set s : T → ℝ := fun τ => (staleness P cls R F Q m (cls τ)).toReal with hs
  set u : T → ℝ := fun τ => -((lam : ℝ) * s τ) - Real.log Z with hu
  set B : ℝ := max (R.bound F m) 0 with hB
  have hs0 : ∀ τ, 0 ≤ s τ := fun τ => ENNReal.toReal_nonneg
  have hsB : ∀ τ, s τ ≤ B := fun τ => by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (staleness_le_bound P cls R hF Q m (cls τ))
    rwa [ENNReal.toReal_ofReal'] at h
  -- the stationary law is an exponential density
  have hq : ∀ τ, q τ = w τ * Real.exp (u τ) := fun τ => by
    by_cases hP : P {τ} = 0
    · simp only [hqdef, hw, hd τ, hP, mul_zero, ENNReal.toReal_zero, zero_mul]
    · have hpc : P (cls ⁻¹' {cls τ}) ≠ 0 := fun h =>
        hP (measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_singleton (cls τ))) h)
      have hpos : 0 < (P (cls ⁻¹' {cls τ})).toReal :=
        ENNReal.toReal_pos hpc (measure_ne_top _ _)
      have h := hstat (cls τ) hpc
      rw [hdc, ENNReal.toReal_mul] at h
      have hdτ : (d (cls τ)).toReal =
          Real.exp (-((lam : ℝ) * (staleness P cls R F Q m (cls τ)).toReal)) / Z := by
        field_simp at h ⊢
        nlinarith [h]
      simp only [hqdef, hw, hu, hs, hd τ, ENNReal.toReal_mul, hdτ, Real.exp_sub,
        Real.exp_log hZ]
      ring
  have hw0 : ∀ τ, 0 ≤ w τ := fun τ => ENNReal.toReal_nonneg
  have hq'n : ∀ τ, 0 ≤ q' τ := fun τ => ENNReal.toReal_nonneg
  have hw1 : HasSum w 1 := RepeatPenalty.hasSum_toReal_measure_singleton P
  have hq1 : HasSum q 1 := RepeatPenalty.hasSum_toReal_measure_singleton Q
  have hq'1 : HasSum q' 1 := RepeatPenalty.hasSum_toReal_measure_singleton Q'
  -- the pairings with the staleness
  have hsum_s : ∀ (μ : Measure T) [IsProbabilityMeasure μ],
      Summable fun τ => (μ {τ}).toReal * s τ := fun μ _ =>
    Summable.of_nonneg_of_le (fun τ => mul_nonneg ENNReal.toReal_nonneg (hs0 τ))
      (fun τ => mul_le_mul_of_nonneg_left (hsB τ) ENNReal.toReal_nonneg)
      ((RepeatPenalty.hasSum_toReal_measure_singleton μ).summable.mul_right B)
  set A : ℝ := ∑' τ, q τ * s τ with hA
  set A' : ℝ := ∑' τ, q' τ * s τ with hA'
  have hqs : HasSum (fun τ => q τ * s τ) A := (hsum_s Q).hasSum
  have hq's : HasSum (fun τ => q' τ * s τ) A' := (hsum_s Q').hasSum
  -- the relative entropy of the stationary law
  have hqu : HasSum (fun τ => q τ * u τ) (-((lam : ℝ) * A) - Real.log Z * 1) := by
    have h := (hqs.mul_left (-(lam : ℝ))).sub (hq1.mul_left (Real.log Z))
    rw [show -(lam : ℝ) * A - Real.log Z * 1 = -((lam : ℝ) * A) - Real.log Z * 1 by ring] at h
    exact h.congr_fun fun τ => by simp only [hu]; ring
  have hq'u : HasSum (fun τ => q' τ * u τ) (-((lam : ℝ) * A') - Real.log Z * 1) := by
    have h := (hq's.mul_left (-(lam : ℝ))).sub (hq'1.mul_left (Real.log Z))
    rw [show -(lam : ℝ) * A' - Real.log Z * 1 = -((lam : ℝ) * A') - Real.log Z * 1 by ring] at h
    exact h.congr_fun fun τ => by simp only [hu]; ring
  have hKterm : ∀ τ, InformationTheory.klTerm (q τ) (w τ) =
      ENNReal.ofReal (q τ * u τ - q τ + w τ) ∧ 0 ≤ q τ * u τ - q τ + w τ :=
    fun τ => RepeatPenalty.klTerm_of_eq_mul_exp (hw0 τ) (hq τ)
  have hKs := (hqu.sub hq1).add hw1
  have hK : InformationTheory.discreteRelEntropy Q P =
      ENNReal.ofReal (-((lam : ℝ) * A) - Real.log Z * 1 - 1 + 1) := by
    rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discDiv, ← hKs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun τ => (hKterm τ).2) hKs.summable]
    exact tsum_congr fun τ => (hKterm τ).1
  -- the Gibbs inequality for the competitor
  have hK'fin : ∀ τ, InformationTheory.klTerm (q' τ) (w τ) ≠ ⊤ := fun τ =>
    ne_top_of_le_ne_top hK' (InformationTheory.klTerm_le_discDiv _ _ τ)
  have hK'sum : HasSum (fun τ => (InformationTheory.klTerm (q' τ) (w τ)).toReal)
      (InformationTheory.discreteRelEntropy Q' P).toReal := by
    rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discDiv] at hK' ⊢
    rw [ENNReal.tsum_toReal_eq hK'fin]
    exact (ENNReal.summable_toReal hK').hasSum
  have hgibbs : -((lam : ℝ) * A') - Real.log Z * 1 + 1 ≤ (InformationTheory.discreteRelEntropy Q'
      P).toReal + 1 :=
    hasSum_le (fun τ => by
        have h := RepeatPenalty.mul_add_le_klTerm_toReal (hq'n τ) (hw0 τ) (hK'fin τ) (u τ)
        rwa [← hq τ] at h)
      (hq'u.add hw1) (hK'sum.add hq1)
  -- the tangent inequality of the per-draw reading
  have hpair : ∑' τ, q τ * R.grad F m τ (Q {τ}).toReal = A :=
    tsum_toReal_mul_grad_eq P cls R hF Q m hd
  have hpair' : ∑' τ, q' τ * R.grad F m τ (Q {τ}).toReal = A' :=
    tsum_toReal_mul_grad_eq P cls R hF Q m hd'
  have hsg : ∀ (μ : Measure T) [IsProbabilityMeasure μ],
      Summable fun τ => (μ {τ}).toReal * R.grad F m τ (Q {τ}).toReal := fun μ _ =>
    ((R.summable_gradient_mul (isLawProfile_lawProfile hF) m Q μ).congr fun τ => by
      rw [mul_comm]; rfl)
  have hdiff : ∑' τ, R.grad F m τ (Q {τ}).toReal * ((Q' {τ}).toReal - (Q {τ}).toReal) =
      A' - A := by
    rw [← hpair, ← hpair', ← (hsg Q').tsum_sub (hsg Q)]
    exact tsum_congr fun τ => by ring
  have htan := R.toReal_perDraw_add_tsum_le hF hm Q Q'
  rw [hdiff] at htan
  -- the two objectives in `ℝ`
  have hr := R.perDraw_ne_top (F := F) Q hm
  have hr' := R.perDraw_ne_top (F := F) Q' hm
  have hKfin : InformationTheory.discreteRelEntropy Q P ≠ ⊤ := by rw [hK]; exact
      ENNReal.ofReal_ne_top
  rw [← ENNReal.toReal_le_toReal (lagrangian_ne_top_of hKfin hr) (lagrangian_ne_top_of hK' hr'),
    toReal_lagrangian hKfin hr, toReal_lagrangian hK' hr', hK,
    ENNReal.toReal_ofReal (by rw [← hKs.tsum_eq]; exact tsum_nonneg fun τ => (hKterm τ).2)]
  have hl : (0 : ℝ) ≤ lam := NNReal.coe_nonneg lam
  nlinarith [mul_le_mul_of_nonneg_left htan hl]

end Ramp

end PricedGrammars
