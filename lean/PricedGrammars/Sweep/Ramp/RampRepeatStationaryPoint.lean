/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.Sweep.Ramp.RampRepeatPenalty
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Topology.MonotoneRoot
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon

/-!
# Over a repeat measure, a member in stationarity form exists and moves continuously

A run draws in stages and a repeat measure `ℛ` (`RepeatMeasure`) reads its repeats
through a per-derivation gradient `φ_τ`, continuous and nondecreasing on `[0, 1]` and between `0`
and the gradient bound `Λ` of the stage. Fix a history of probability laws and a stage of `m`
draws. The staleness of class `c` of a member of the class-invariant family of a base `P`
depends only on the member's density `t = q_c/p_c` on that class:
`ς_c(t) = p_c⁻¹·Σ_{cls τ = c} P{τ}·φ_τ(t·P{τ})`, continuous, nondecreasing and in `[0, Λ]`. So
the stationarity form `q_c = p_c·exp(−λ ς_c)/Z` is one equation per class,
`t·exp(λ ς_c(t)) = y` with the level `y = 1/Z`, whose left side is strictly increasing and
continuous in `t`: it has one root `t_c(λ, y)`, continuous in `(λ, y)`, in `[y·e^{−λΛ}, y]` for
`y ≥ 0`. The total mass `Σ_c p_c·t_c(λ, y)` is strictly increasing and continuous in `y`, at most
`1` at `y = 1` and at least `1` at `y = e^{λΛ}`; its level of total mass one,
`y(λ) ∈ [1, e^{λΛ}]`, is continuous in `λ`. The member with class factors `t_c(λ, y(λ))` is in
stationarity form with normaliser `Z = 1/y(λ) ∈ [e^{−λΛ}, 1]`; its relative entropy, its stage
part, its reading and (at a stage of at least one draw) its per-draw reading are continuous in
`λ`.

## Main definitions

* `Ramp.densityStaleness P cls R F m c t` — the staleness of class `c` at density `t`,
  in `ℝ`.
* `Ramp.stationarityMap P cls R F m c λ t` — `t·exp(λ ς_c(t))`.
* `Ramp.stationarityRoot P cls R F m c λ y` — its root at level `y`.
* `Ramp.stationarityMass P cls R F m λ y` — the total mass `Σ_c p_c·t_c(λ, y)`.
* `Ramp.stationarityLevel P cls R F m λ` — the level of total mass one.
* `Ramp.stationarityDensity P cls R F m λ c` — the class density `t_c(λ, y(λ))`.
* `Ramp.stationaryLaw P cls R F m λ` — the member with these class factors.

## Main results

All over a history `F` of probability laws (`hF`). The base is a finite measure for the staleness at
a density and for the roots, and a probability law for the total mass, the level and what follows.

* `Ramp.continuous_densityStaleness`, `monotone_densityStaleness`,
  `densityStaleness_nonneg`, `densityStaleness_le_bound` — the staleness at a density is
  continuous, nondecreasing and in `[0, Λ]` (the upper bound on a nonempty outcome set).
* `Ramp.continuous_stationarityRoot`, `continuous_stationarityLevel`,
  `continuous_stationarityDensity` — the roots, the level and the class densities are continuous.
* `Ramp.stationarityLevel_mem`, `inv_stationarityLevel_mem`, `stationarityDensity_mem` —
  `y ∈ [1, e^{λΛ}]`, `Z = 1/y ∈ [e^{−λΛ}, 1]`, `t_c ∈ [e^{−λΛ}, e^{λΛ}]`, for a probability base.
* `Ramp.isMember_stationaryLaw`, `isStationaryForm_stationaryLaw` — **a member in stationarity form
  exists**, for a probability base.
* `Ramp.toReal_staleness_stationaryLaw` — its staleness is the staleness at its class
  density.
* `Ramp.toReal_stationaryLaw_singleton_eq`, `toReal_stationaryLaw_preimage_eq` — its point and class
  masses are the base's times `exp(−λ ς)/Z`, `Z = 1/y`.
* `Ramp.continuous_discreteRelEntropy_stationaryLaw`,
  `continuous_stagePart_stationaryLaw`, `continuous_reading_stationaryLaw`,
  `continuous_perDraw_stationaryLaw` — the relative entropy, the stage part, the reading and the
  per-draw reading are continuous in the strength (the last at a stage of at least one draw).

## Modeling decisions

* **Every repeat measure at once.** Only interface fields of the measure are used: the gradient
  is nonnegative, at most the gradient bound, nondecreasing and continuous on `[0, 1]`, and run
  consistency (through `RepeatMeasure.reading_eq` and `RepeatMeasure.toReal_perDraw`). The
  constants are read off the measure's gradient bound `Λ` (`RepeatMeasure.bound`), as
  `e^{±λΛ}`.
* **The density is clamped.** `ς_c(t)` reads the gradient at `min (max t 0 · P{τ}) 1`, so the
  gradient is only read on `[0, 1]`, where the interface describes it, and the stationarity
  equation is strictly increasing on all of `ℝ`; at the member's own densities neither clamp is
  active.
* **The history is of probability laws.** The interface asks monotonicity and nonnegativity of
  the gradient only at mass profiles, and its bound only at profiles of probability laws, so
  every property of the construction is stated under `hF`; the definitions themselves take no
  hypothesis and carry junk values otherwise.
* **Roots named by choice.** `stationarityRoot` and `stationarityLevel` choose a root. JUNK VALUES
  `0` and `1` when there is none, which under `hF` never happens for a finite base (surjectivity)
  and a
  probability base (intermediate values); uniqueness is by strict monotonicity.
* **Laws named, not built.** `stationaryLaw` NAMES the member in stationarity form as an
  existence witness; it is not a generation mechanism and edits no probability. A generator
  draws a member of the family from the draw law of the node counter's conditional rows
  (`Skeleton.stage_drawLaw_theory`).

## Scope

Existence of a member in stationarity form, and continuity in the strength along it, for every
repeat measure, every probability base on a countable set with measurable singletons, every class
map, every history of probability laws and every stage. That it is the minimiser follows from
`Ramp.isMinimizer_of_isStationaryForm` (a stage of at least one draw) and is not
restated here; nor is uniqueness (`Ramp.IsMinimizer.eq`). Continuity of the per-draw
reading assumes a stage of at least one draw (at `m = 0` it is a junk value). Nothing here bounds
the strength's effect beyond the brackets `e^{±λΛ}`, which are one-sided in `Λ`.
Over every repeat measure, so at the exact measure `Ramp.exactMeasure` (`Λ = 1`, the staleness
being the class coincidence probability, `Ramp.ofReal_grad_exactMeasure`) too; no separate
statement in the class coincidence probabilities is made.

## Tags

stationarity, fixed point, intermediate value theorem, continuity, repeat measure, staleness
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] {ι κ : Type*}

/-! ### The staleness of a class at a density -/

/-- **The staleness of class `c` at density `t`**: the staleness `ς_c` of a candidate law whose
point masses on the class are `t·P{τ}`, read in `ℝ`, `ς_c(t) = p_c⁻¹·Σ_{cls τ = c} P{τ}·φ_τ(t·P{τ})`
with `p_c` the base's class mass and `φ_τ` the measure's gradient at the stage. The mass `t·P{τ}`
enters as `min (max t 0 · P{τ}) 1`, so the gradient is read on `[0, 1]` only and the function is
defined on all of `ℝ`; over a finite base and a history of probability laws it is continuous and
nondecreasing there (`continuous_densityStaleness`, `monotone_densityStaleness`). JUNK VALUE: `0`
where `p_c = 0`. -/
noncomputable def densityStaleness (P : Measure T) (cls : T → ι) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (c : ι) (t : ℝ) : ℝ :=
  ((P (cls ⁻¹' {c})).toReal)⁻¹ * ∑' τ, (cls ⁻¹' {c}).indicator (fun τ => (P {τ}).toReal *
    R.grad F m τ (min (max t 0 * (P {τ}).toReal) 1)) τ

/-- **The stationarity equation** of class `c` at strength `λ`: `t ↦ t·exp(λ·ς_c(t))`. A class
density `t` of a law in stationarity form at level `y = 1/Z` solves `t·exp(λ ς_c(t)) = y`. -/
noncomputable def stationarityMap (P : Measure T) (cls : T → ι) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (c : ι) (lam : ℝ≥0) (t : ℝ) : ℝ :=
  t * Real.exp (lam * densityStaleness P cls R F m c t)

/-- The clamped mass `min (max t 0 · w) 1` lies in `[0, 1]` for `w ≥ 0`. -/
lemma clampMass_mem {w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    0 ≤ min (max t 0 * w) 1 ∧ min (max t 0 * w) 1 ≤ 1 :=
  ⟨le_min (mul_nonneg (le_max_right t 0) hw) zero_le_one, min_le_right _ _⟩

/-- The per-outcome term of the staleness at a density, at an outcome of base mass `w ≥ 0`, lies in
`[0, w·Λ]`, `Λ` the gradient bound of the stage. Here the laws of the history are probability laws.
-/
lemma densityStalenessTerm_mem (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) {w : ℝ} (hw : 0 ≤ w)
    (t : ℝ) (τ : T) :
    0 ≤ w * R.grad F m τ (min (max t 0 * w) 1) ∧
      w * R.grad F m τ (min (max t 0 * w) 1) ≤ w * R.bound F m := by
  have hq := clampMass_mem hw t
  exact ⟨mul_nonneg hw (R.gradient_nonneg _ m _
      ((isLawProfile_lawProfile hF).isMassProfile τ) hq.1 hq.2),
    mul_le_mul_of_nonneg_left (R.gradient_le_gradBound _ (isLawProfile_lawProfile hF) m τ _
      hq.1 hq.2) hw⟩

variable [MeasurableSingletonClass T] [Countable T]

section Root

variable (P : Measure T) [IsFiniteMeasure P] (cls : T → ι) (R : RepeatMeasure T)
  (F : DrawFamily T κ) (m : ℕ) (c : ι)

omit [MeasurableSingletonClass T] [Countable T] [IsFiniteMeasure P] in
/-- The norms of the terms of the staleness at a density are dominated by `P{τ}·Λ` on the class, `P`
the base and `Λ` the gradient bound of the stage. Here the laws of the history are probability laws.
-/
lemma norm_densityStalenessTerm_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (t : ℝ) (τ : T) :
    ‖(cls ⁻¹' {c}).indicator (fun τ => (P {τ}).toReal *
      R.grad F m τ (min (max t 0 * (P {τ}).toReal) 1)) τ‖ ≤
        (cls ⁻¹' {c}).indicator (fun τ => (P {τ}).toReal) τ * R.bound F m := by
  by_cases hτ : τ ∈ cls ⁻¹' {c}
  · simp only [Set.indicator_of_mem hτ, Real.norm_eq_abs]
    have h := densityStalenessTerm_mem R hF m (ENNReal.toReal_nonneg (a := P {τ})) t τ
    rw [abs_of_nonneg h.1]
    exact h.2
  · simp [Set.indicator_of_notMem hτ]

/-- The terms of the staleness at a density are summable. Here the base is a finite measure and the
laws of the history are probability laws. -/
lemma summable_densityStalenessTerm (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (t : ℝ) :
    Summable (fun τ => (cls ⁻¹' {c}).indicator (fun τ => (P {τ}).toReal *
      R.grad F m τ (min (max t 0 * (P {τ}).toReal) 1)) τ) :=
  Summable.of_norm_bounded
    ((RepeatPenalty.hasSum_indicator_toReal P cls c).summable.mul_right _)
    fun τ => norm_densityStalenessTerm_le P cls R F m c hF t τ

omit [MeasurableSingletonClass T] [Countable T] [IsFiniteMeasure P] in
/-- The staleness at a density is nonnegative. Here the laws of the history are probability laws. -/
lemma densityStaleness_nonneg (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (t : ℝ) :
    0 ≤ densityStaleness P cls R F m c t := by
  refine mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (tsum_nonneg fun τ => ?_)
  by_cases hτ : τ ∈ cls ⁻¹' {c}
  · rw [Set.indicator_of_mem hτ]
    exact (densityStalenessTerm_mem R hF m (ENNReal.toReal_nonneg (a := P {τ})) t τ).1
  · rw [Set.indicator_of_notMem hτ]

/-- **The staleness at a density is at most the gradient bound `Λ`** (on a nonempty set of
outcomes). Here the base is a finite measure and the laws of the history are probability laws. -/
lemma densityStaleness_le_bound [Nonempty T]
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (t : ℝ) :
    densityStaleness P cls R F m c t ≤ R.bound F m := by
  unfold densityStaleness
  have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (isLawProfile_lawProfile hF) m
  have hle := hasSum_le (fun τ => ?_) (summable_densityStalenessTerm P cls R F m c hF t).hasSum
    ((RepeatPenalty.hasSum_indicator_toReal P cls c).mul_right (R.bound F m))
  · rcases (ENNReal.toReal_nonneg (a := P (cls ⁻¹' {c}))).eq_or_lt with h0 | hpos
    · rw [← h0, inv_zero, zero_mul]
      exact hΛ
    · calc _ ≤ ((P (cls ⁻¹' {c})).toReal)⁻¹ * ((P (cls ⁻¹' {c})).toReal * R.bound F m) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hpos.le)
        _ = R.bound F m := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  · exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      (norm_densityStalenessTerm_le P cls R F m c hF t τ))

omit [MeasurableSingletonClass T] [Countable T] [IsFiniteMeasure P] in
/-- The staleness at a density reads the density through `max t 0`. -/
lemma densityStaleness_max (t : ℝ) :
    densityStaleness P cls R F m c (max t 0) = densityStaleness P cls R F m c t := by
  simp only [densityStaleness, max_eq_left (le_max_right t 0)]

/-- **The staleness at a density is continuous in the density.** Here the base is a finite measure
and the laws of the history are probability laws. -/
theorem continuous_densityStaleness (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    Continuous (densityStaleness P cls R F m c) := by
  unfold densityStaleness
  refine continuous_const.mul (continuous_tsum (fun τ => ?_)
    ((RepeatPenalty.hasSum_indicator_toReal P cls c).summable.mul_right _)
    fun τ t => norm_densityStalenessTerm_le P cls R F m c hF t τ)
  by_cases hτ : τ ∈ cls ⁻¹' {c}
  · simp only [Set.indicator_of_mem hτ]
    refine continuous_const.mul ((R.continuousOn_gradient _ m).comp_continuous
      (by fun_prop) fun t => ?_)
    exact clampMass_mem ENNReal.toReal_nonneg t
  · simp only [Set.indicator_of_notMem hτ]
    exact continuous_const

/-- **The staleness at a density is nondecreasing in the density.** Here the base is a finite
measure and the laws of the history are probability laws. -/
theorem monotone_densityStaleness (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    Monotone (densityStaleness P cls R F m c) := by
  intro t₁ t₂ ht
  unfold densityStaleness
  refine mul_le_mul_of_nonneg_left (hasSum_le (fun τ => ?_)
    (summable_densityStalenessTerm P cls R F m c hF t₁).hasSum
    (summable_densityStalenessTerm P cls R F m c hF t₂).hasSum)
    (inv_nonneg.2 ENNReal.toReal_nonneg)
  by_cases hτ : τ ∈ cls ⁻¹' {c}
  · simp only [Set.indicator_of_mem hτ]
    have hw : 0 ≤ (P {τ}).toReal := ENNReal.toReal_nonneg
    refine mul_le_mul_of_nonneg_left (R.monotoneOn_gradient _ m
      ((isLawProfile_lawProfile hF).isMassProfile τ) (clampMass_mem hw t₁)
      (clampMass_mem hw t₂) ?_) hw
    exact min_le_min_right 1 (mul_le_mul_of_nonneg_right (max_le_max ht le_rfl) hw)
  · simp only [Set.indicator_of_notMem hτ, le_refl]

/-! ### The stationarity equation and its root -/

/-- **The stationarity equation is strictly increasing in the density.** Here the base is a finite
measure and the laws of the history are probability laws. -/
theorem strictMono_stationarityMap (hF : ∀ k ∈ F.stages,
    IsProbabilityMeasure (F.law k)) (lam : ℝ≥0) :
    StrictMono (stationarityMap P cls R F m c lam) := by
  intro t₁ t₂ ht
  simp only [stationarityMap]
  have hg := monotone_densityStaleness P cls R F m c hF
  have hneg : ∀ t ≤ 0, densityStaleness P cls R F m c t = densityStaleness P cls R F m c 0 :=
    fun t h => by rw [← densityStaleness_max, max_eq_right h, ← densityStaleness_max, max_self]
  rcases le_or_gt t₁ 0 with h1 | h1
  · rcases le_or_gt t₂ 0 with h2 | h2
    · rw [hneg t₁ h1, hneg t₂ h2]
      exact mul_lt_mul_of_pos_right ht (Real.exp_pos _)
    · have e1 : t₁ * Real.exp (lam * densityStaleness P cls R F m c t₁) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
      have e2 : 0 < t₂ * Real.exp (lam * densityStaleness P cls R F m c t₂) :=
        mul_pos h2 (Real.exp_pos _)
      linarith
  · calc t₁ * Real.exp (lam * densityStaleness P cls R F m c t₁)
        ≤ t₁ * Real.exp (lam * densityStaleness P cls R F m c t₂) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hg ht.le)
            (NNReal.coe_nonneg lam))) h1.le
      _ < t₂ * Real.exp (lam * densityStaleness P cls R F m c t₂) :=
          mul_lt_mul_of_pos_right ht (Real.exp_pos _)

/-- The stationarity equation is continuous in the density. Here the base is a finite measure and
the laws of the history are probability laws. -/
theorem continuous_stationarityMap (hF : ∀ k ∈ F.stages,
    IsProbabilityMeasure (F.law k)) (lam : ℝ≥0) :
    Continuous (stationarityMap P cls R F m c lam) :=
  continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul
    (continuous_densityStaleness P cls R F m c hF)))

omit [MeasurableSingletonClass T] [Countable T] [IsFiniteMeasure P] in
/-- The stationarity equation is continuous in the strength. -/
theorem continuous_stationarityMap_strength (t : ℝ) :
    Continuous fun lam : ℝ≥0 => stationarityMap P cls R F m c lam t :=
  continuous_const.mul (Real.continuous_exp.comp (NNReal.continuous_coe.mul continuous_const))

/-- At a density `t ≥ 0` the stationarity equation at strength `λ` lies between `t` and `t·e^{λΛ}`,
`Λ` the gradient bound of the stage. Here the base is a finite measure and the laws of the history
are probability laws. -/
lemma stationarityMap_mem [Nonempty T] (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {t : ℝ}
    (ht : 0 ≤ t) (lam : ℝ≥0) :
    t ≤ stationarityMap P cls R F m c lam t ∧
      stationarityMap P cls R F m c lam t ≤ t * Real.exp (lam * R.bound F m) := by
  have h0 := densityStaleness_nonneg P cls R F m c hF t
  have h1 := densityStaleness_le_bound P cls R F m c hF t
  have hl := NNReal.coe_nonneg lam
  constructor
  · exact le_mul_of_one_le_right ht (Real.one_le_exp (mul_nonneg hl h0))
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hl)) ht

omit [MeasurableSingletonClass T] [Countable T] [IsFiniteMeasure P] in
/-- At a nonpositive density the stationarity equation is at most the density. Here the laws of the
history are probability laws. -/
lemma stationarityMap_le_self (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {t : ℝ}
    (ht : t ≤ 0) (lam : ℝ≥0) : stationarityMap P cls R F m c lam t ≤ t := by
  have h := Real.one_le_exp (mul_nonneg (NNReal.coe_nonneg lam)
    (densityStaleness_nonneg P cls R F m c hF t))
  simp only [stationarityMap]
  nlinarith

omit [MeasurableSingletonClass T] [Countable T] [IsFiniteMeasure P] in
/-- At a nonnegative density the stationarity equation is at least the density. Here the laws of the
history are probability laws. -/
lemma le_stationarityMap (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {t : ℝ} (ht : 0 ≤ t)
    (lam : ℝ≥0) : t ≤ stationarityMap P cls R F m c lam t :=
  le_mul_of_one_le_right ht (Real.one_le_exp (mul_nonneg (NNReal.coe_nonneg lam)
    (densityStaleness_nonneg P cls R F m c hF t)))

/-- **The stationarity equation takes every real value.** Here the base is a finite measure and the
laws of the history are probability laws. -/
theorem surjective_stationarityMap (hF : ∀ k ∈ F.stages,
    IsProbabilityMeasure (F.law k)) (lam : ℝ≥0) :
    Function.Surjective (stationarityMap P cls R F m c lam) :=
  (continuous_stationarityMap P cls R F m c hF lam).surjective
    (tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun _ ht =>
      le_stationarityMap P cls R F m c hF ht lam) tendsto_id)
    (tendsto_atBot_mono' _ ((eventually_le_atBot 0).mono fun _ ht =>
      stationarityMap_le_self P cls R F m c hF ht lam) tendsto_id)

omit [MeasurableSingletonClass T] [Countable T] [IsFiniteMeasure P] in
open Classical in
/-- **The class density at strength `λ` and level `y`**: the root `t` of the stationarity equation
`t·exp(λ ς_c(t)) = y` (unique over a history of probability laws, `strictMono_stationarityMap`).
JUNK VALUE `0` when there is no root, which never happens for a finite base over a history of
probability laws (`surjective_stationarityMap`). -/
noncomputable def stationarityRoot (lam : ℝ≥0) (y : ℝ) : ℝ :=
  if h : ∃ t, stationarityMap P cls R F m c lam t = y then h.choose else 0

/-- The class density solves the stationarity equation, at every strength and every level. Here the
base is a finite measure and the laws of the history are probability laws. -/
lemma stationarityMap_stationarityRoot (hF : ∀ k ∈ F.stages,
    IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)
    (y : ℝ) : stationarityMap P cls R F m c lam (stationarityRoot P cls R F m c lam y) = y := by
  have h : ∃ t, stationarityMap P cls R F m c lam t = y :=
      surjective_stationarityMap P cls R F m c hF lam y
  rw [stationarityRoot, dif_pos h]
  exact h.choose_spec

/-- **The class density depends continuously on the strength and the level.** Here the base is a
finite measure and the laws of the history are probability laws. -/
theorem continuous_stationarityRoot (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    Continuous fun x : ℝ≥0 × ℝ => stationarityRoot P cls R F m c x.1 x.2 :=
  StrictMono.continuous_of_strictMono_of_eq_zero
    (fun x t => stationarityMap P cls R F m c x.1 t - x.2)
    (fun x _ _ h => sub_lt_sub_right (strictMono_stationarityMap P cls R F m c hF x.1 h) _)
    (fun t => ((continuous_stationarityMap_strength P cls R F m c t).comp continuous_fst).sub
      continuous_snd)
    (fun x => sub_eq_zero.2 (stationarityMap_stationarityRoot P cls R F m c hF x.1 x.2))

/-- The class density is strictly increasing in the level. Here the base is a finite measure and the
laws of the history are probability laws. -/
theorem strictMono_stationarityRoot (hF : ∀ k ∈ F.stages,
    IsProbabilityMeasure (F.law k)) (lam : ℝ≥0) :
    StrictMono (stationarityRoot P cls R F m c lam) := by
  intro y₁ y₂ h
  rw [← (strictMono_stationarityMap P cls R F m c hF lam).lt_iff_lt,
      stationarityMap_stationarityRoot P cls R F m c hF,
    stationarityMap_stationarityRoot P cls R F m c hF]
  exact h

/-- At a level `y ≥ 0` the class density at strength `λ` lies in `[y·e^{−λΛ}, y]`, `Λ` the gradient
bound of the stage, and is nonnegative. Here the base is a finite measure and the laws of the
history are probability laws. -/
lemma stationarityRoot_mem [Nonempty T] (hF : ∀ k ∈ F.stages,
    IsProbabilityMeasure (F.law k)) {y : ℝ}
    (hy : 0 ≤ y) (lam : ℝ≥0) :
    0 ≤ stationarityRoot P cls R F m c lam y ∧
      y * Real.exp (-(lam * R.bound F m)) ≤ stationarityRoot P cls R F m c lam y ∧
      stationarityRoot P cls R F m c lam y ≤ y := by
  have hr := stationarityMap_stationarityRoot P cls R F m c hF lam y
  have h0 : 0 ≤ stationarityRoot P cls R F m c lam y := by
    by_contra hneg
    have hn : stationarityRoot P cls R F m c lam y < 0 := lt_of_not_ge hneg
    have := stationarityMap_le_self P cls R F m c hF hn.le lam
    linarith
  have hm := stationarityMap_mem P cls R F m c hF h0 lam
  refine ⟨h0, ?_, by linarith [hm.1]⟩
  have h2 : y ≤ stationarityRoot P cls R F m c lam y * Real.exp (lam * R.bound F m) := by
    have := hm.2
    rwa [hr] at this
  calc y * Real.exp (-(lam * R.bound F m))
      ≤ stationarityRoot P cls R F m c lam y * Real.exp (lam * R.bound F m) *
          Real.exp (-(lam * R.bound F m)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = stationarityRoot P cls R F m c lam y := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The class density is at most the level in absolute value. Here the base is a finite measure and
the laws of the history are probability laws. -/
lemma abs_stationarityRoot_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)
    (y : ℝ) : |stationarityRoot P cls R F m c lam y| ≤ |y| := by
  have hr := stationarityMap_stationarityRoot P cls R F m c hF lam y
  rcases le_or_gt 0 (stationarityRoot P cls R F m c lam y) with h0 | hneg
  · have := le_stationarityMap P cls R F m c hF h0 lam
    rw [hr] at this
    rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans this)]
    exact this
  · have := stationarityMap_le_self P cls R F m c hF hneg.le lam
    rw [hr] at this
    rw [abs_of_neg hneg, abs_of_neg (this.trans_lt hneg)]
    linarith

end Root

/-! ### The level and the class densities -/

section Level

variable (P : Measure T) [IsProbabilityMeasure P] (cls : T → ι) (R : RepeatMeasure T)
  (F : DrawFamily T κ) (m : ℕ)

/-- **The total mass at level `y`**: `Σ_c p_c·t_c(λ, y)`, `t_c(λ, y)` the class density
(`stationarityRoot`) and `p_c` the base's class mass. The level of a law in stationarity form is the
`y` at which it is `1`. JUNK VALUE: `0` where the series diverges. -/
noncomputable def stationarityMass (lam : ℝ≥0) (y : ℝ) : ℝ :=
  ∑' c, (P (cls ⁻¹' {c})).toReal * stationarityRoot P cls R F m c lam y

omit [IsProbabilityMeasure P] in
/-- The terms of the total mass are dominated by `p_c·|y|`. -/
lemma norm_classMass_mul_stationarityRoot_le [IsFiniteMeasure P]
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (c : ι) (lam : ℝ≥0) (y : ℝ) :
    ‖(P (cls ⁻¹' {c})).toReal * stationarityRoot P cls R F m c lam y‖ ≤
      (P (cls ⁻¹' {c})).toReal * |y| := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_stationarityRoot_le P cls R F m c hF lam
      y) ENNReal.toReal_nonneg

/-- The terms of the total mass are summable. Here the base and the laws of the history are
probability laws. -/
lemma summable_stationarityMass (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)
    (y : ℝ) : Summable fun c => (P (cls ⁻¹' {c})).toReal * stationarityRoot P cls R F m c lam y :=
  Summable.of_norm_bounded ((RepeatPenalty.hasSum_classMass P cls).summable.mul_right |y|)
    fun c => norm_classMass_mul_stationarityRoot_le P cls R F m hF c lam y

/-- **The total mass is strictly increasing in the level.** Here the base and the laws of the
history are probability laws. -/
theorem strictMono_stationarityMass (hF : ∀ k ∈ F.stages,
    IsProbabilityMeasure (F.law k)) (lam : ℝ≥0) :
    StrictMono (stationarityMass P cls R F m lam) := by
  intro y₁ y₂ h
  obtain ⟨c₀, hc₀⟩ := RepeatPenalty.exists_classMass_pos P cls
  have hle : ∀ c, (P (cls ⁻¹' {c})).toReal * stationarityRoot P cls R F m c lam y₁ ≤
      (P (cls ⁻¹' {c})).toReal * stationarityRoot P cls R F m c lam y₂ := fun c =>
    mul_le_mul_of_nonneg_left ((strictMono_stationarityRoot P cls R F m c hF lam).monotone h.le)
      ENNReal.toReal_nonneg
  exact hasSum_lt hle (mul_lt_mul_of_pos_left (strictMono_stationarityRoot P cls R F m c₀
      hF lam h) hc₀)
    (summable_stationarityMass P cls R F m hF lam y₁).hasSum
    (summable_stationarityMass P cls R F m hF lam y₂).hasSum

/-- The total mass is continuous in the strength. Here the base and the laws of the history are
probability laws. -/
theorem continuous_stationarityMass_strength (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (y : ℝ) : Continuous fun lam => stationarityMass P cls R F m lam y :=
  continuous_tsum (fun c =>
      continuous_const.mul ((continuous_stationarityRoot P cls R F m c hF).comp
      (continuous_id.prodMk continuous_const)))
    ((RepeatPenalty.hasSum_classMass P cls).summable.mul_right |y|)
    fun c lam => norm_classMass_mul_stationarityRoot_le P cls R F m hF c lam y

/-- The total mass is continuous in the level on every bounded interval. Here the base and the laws
of the history are probability laws. -/
theorem continuousOn_stationarityMass (hF : ∀ k ∈ F.stages,
    IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)
    (a b : ℝ) : ContinuousOn (stationarityMass P cls R F m lam) (Set.Icc a b) :=
  continuousOn_tsum (fun c =>
      (continuous_const.mul ((continuous_stationarityRoot P cls R F m c hF).comp
      (continuous_const.prodMk continuous_id))).continuousOn)
    ((RepeatPenalty.hasSum_classMass P cls).summable.mul_right (max |a| |b|))
    fun c y hy => (norm_classMass_mul_stationarityRoot_le P cls R F m hF c lam y).trans
      (mul_le_mul_of_nonneg_left (abs_le_max_abs_abs hy.1 hy.2) ENNReal.toReal_nonneg)

/-- **A level of total mass one exists** in `[1, e^{λΛ}]`, at every strength `λ`, `Λ` the gradient
bound of the stage. Here the base and the laws of the history are probability laws. -/
theorem exists_stationarityMass_eq_one (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (lam : ℝ≥0) :
    ∃ y ∈ Set.Icc 1 (Real.exp (lam * R.bound F m)), stationarityMass P cls R F m lam y = 1 := by
  have := nonempty_of_isProbabilityMeasure P
  have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (isLawProfile_lawProfile hF) m
  have h1 : stationarityMass P cls R F m lam 1 ≤ 1 :=
    hasSum_le (fun c => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (stationarityRoot_mem P cls R F m c hF zero_le_one lam).2.2)
      (summable_stationarityMass P cls R F m hF lam 1).hasSum (RepeatPenalty.hasSum_classMass P cls)
  have h2 : 1 ≤ stationarityMass P cls R F m lam (Real.exp (lam * R.bound F m)) := by
    refine hasSum_le (fun c => le_mul_of_one_le_right ENNReal.toReal_nonneg ?_)
      (RepeatPenalty.hasSum_classMass P cls) (summable_stationarityMass P cls R F m hF lam _).hasSum
    have := (stationarityRoot_mem P cls R F m c hF (Real.exp_pos (lam * R.bound F m)).le lam).2.1
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  exact intermediate_value_Icc (Real.one_le_exp (mul_nonneg (NNReal.coe_nonneg lam) hΛ))
    (continuousOn_stationarityMass P cls R F m hF lam _ _) ⟨h1, h2⟩

omit [IsProbabilityMeasure P] [MeasurableSingletonClass T] [Countable T] in
open Classical in
/-- **The level of the law in stationarity form at strength `λ`**: the `y` of total mass one
(unique over a history of probability laws, `strictMono_stationarityMass`; it is `1/Z` for the
normaliser `Z` of the stationarity form). JUNK VALUE `1` when there is none, which never happens
for a probability base over a history of probability laws. -/
noncomputable def stationarityLevel (lam : ℝ≥0) : ℝ :=
  if h : ∃ y, stationarityMass P cls R F m lam y = 1 then h.choose else 1

/-- The level has total mass one. Here the base and the laws of the history are probability laws. -/
lemma stationarityMass_stationarityLevel (hF : ∀ k ∈ F.stages,
    IsProbabilityMeasure (F.law k)) (lam : ℝ≥0) :
    stationarityMass P cls R F m lam (stationarityLevel P cls R F m lam) = 1 := by
  obtain ⟨y, -, hy⟩ := exists_stationarityMass_eq_one P cls R F m hF lam
  have h : ∃ y, stationarityMass P cls R F m lam y = 1 := ⟨y, hy⟩
  rw [stationarityLevel, dif_pos h]
  exact h.choose_spec

/-- **The level lies in `[1, e^{λΛ}]`**, `λ` the strength and `Λ` the gradient bound of the stage.
Here the base and the laws of the history are probability laws. -/
lemma stationarityLevel_mem (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (lam : ℝ≥0) :
    stationarityLevel P cls R F m lam ∈ Set.Icc 1 (Real.exp (lam * R.bound F m)) := by
  obtain ⟨y, hy, hy1⟩ := exists_stationarityMass_eq_one P cls R F m hF lam
  rwa [(strictMono_stationarityMass P cls R F m hF lam).injective
    ((stationarityMass_stationarityLevel P cls R F m hF lam).trans hy1.symm)]

/-- **The normaliser `Z = 1/y` lies in `[e^{−λΛ}, 1]`**, `y` the level, `λ` the strength and `Λ` the
gradient bound of the stage. Here the base and the laws of the history are probability laws. -/
lemma inv_stationarityLevel_mem (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (lam : ℝ≥0) :
    (stationarityLevel P cls R F m lam)⁻¹ ∈ Set.Icc (Real.exp (-(lam * R.bound F m))) 1 := by
  have hl := stationarityLevel_mem P cls R F m hF lam
  refine ⟨?_, inv_le_one_of_one_le₀ hl.1⟩
  rw [Real.exp_neg]
  exact inv_anti₀ (zero_lt_one.trans_le hl.1) hl.2

/-- **The level depends continuously on the strength.** Here the base and the laws of the history
are probability laws. -/
theorem continuous_stationarityLevel (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    Continuous (stationarityLevel P cls R F m) :=
  StrictMono.continuous_of_strictMono_of_eq_zero (fun lam y =>
      stationarityMass P cls R F m lam y - 1)
    (fun lam _ _ h => sub_lt_sub_right (strictMono_stationarityMass P cls R F m hF lam h) _)
    (fun y => (continuous_stationarityMass_strength P cls R F m hF y).sub continuous_const)
    (fun lam => sub_eq_zero.2 (stationarityMass_stationarityLevel P cls R F m hF lam))

omit [IsProbabilityMeasure P] [MeasurableSingletonClass T] [Countable T] in
/-- **The class density of the law in stationarity form at strength `λ`**: the root of the
stationarity equation of the class at the level `y = stationarityLevel`. Over a probability base and
a history of probability laws it is `t_c = exp(−λ ς_c)·y`, `ς_c` the class staleness of that law
(`stationarityDensity_eq`). -/
noncomputable def stationarityDensity (lam : ℝ≥0) (c : ι) : ℝ :=
  stationarityRoot P cls R F m c lam (stationarityLevel P cls R F m lam)

/-- **The class densities depend continuously on the strength.** Here the base and the laws of the
history are probability laws. -/
theorem continuous_stationarityDensity (hF : ∀ k ∈ F.stages,
    IsProbabilityMeasure (F.law k)) (c : ι) :
    Continuous fun lam => stationarityDensity P cls R F m lam c :=
  (continuous_stationarityRoot P cls R F m c hF).comp
    (continuous_id.prodMk (continuous_stationarityLevel P cls R F m hF))

/-- The class densities lie in `[e^{−λΛ}, e^{λΛ}]`. -/
lemma stationarityDensity_mem (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)
    (c : ι) :
    Real.exp (-(lam * R.bound F m)) ≤ stationarityDensity P cls R F m lam c ∧
      stationarityDensity P cls R F m lam c ≤ Real.exp (lam * R.bound F m) := by
  have := nonempty_of_isProbabilityMeasure P
  have hl := stationarityLevel_mem P cls R F m hF lam
  have h := stationarityRoot_mem P cls R F m c hF (zero_le_one.trans hl.1) lam
  refine ⟨le_trans ?_ h.2.1, h.2.2.trans hl.2⟩
  exact le_mul_of_one_le_left (Real.exp_pos _).le hl.1

/-- The class densities are positive. Here the base and the laws of the history are probability
laws. -/
lemma stationarityDensity_pos (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)
    (c : ι) : 0 < stationarityDensity P cls R F m lam c :=
  (Real.exp_pos _).trans_le (stationarityDensity_mem P cls R F m hF lam c).1

/-- The class densities weighted by the class masses add up to one. Here the base and the laws of
the history are probability laws. -/
lemma hasSum_stationarityDensity (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (lam : ℝ≥0) :
    HasSum (fun c => (P (cls ⁻¹' {c})).toReal * stationarityDensity P cls R F m lam c) 1 := by
  have h :=
      (summable_stationarityMass P cls R F m hF lam (stationarityLevel P cls R F m lam)).hasSum
  rwa [← stationarityMass, stationarityMass_stationarityLevel P cls R F m hF] at h

/-- The density solves its stationarity equation at the level. Here the base and the laws of the
history are probability laws. -/
lemma stationarityDensity_mul_exp (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)
    (c : ι) :
    stationarityDensity P cls R F m lam c *
        Real.exp (lam * densityStaleness P cls R F m c (stationarityDensity P cls R F m lam c)) =
      stationarityLevel P cls R F m lam :=
  stationarityMap_stationarityRoot P cls R F m c hF lam _

/-! ### The law in stationarity form -/

omit [IsProbabilityMeasure P] [MeasurableSingletonClass T] [Countable T] in
/-- **The law in stationarity form at strength `λ`** over a repeat measure: the law with class
factors the class densities `stationarityDensity`. Over a probability base and a history of
probability laws it is a member of the family (`isMember_stationaryLaw`), and the factors have
normaliser `1` (`classNormalizer_stationaryLaw`). The law is NAMED by the stationarity property
(`isStationaryForm_stationaryLaw`), as an existence witness; it is not a generation mechanism. A
generator draws a member of the family from the draw law of the node counter's conditional rows
(`Skeleton.stage_drawLaw_theory`). -/
noncomputable def stationaryLaw (lam : ℝ≥0) : Measure T :=
  ClassInvariantLaw.factorLaw P cls fun c => (stationarityDensity P cls R F m lam c).toNNReal

/-- The normaliser of the law in stationarity form is `1`. Here the base and the laws of the history
are probability laws. -/
lemma classNormalizer_stationaryLaw (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (lam : ℝ≥0) :
    ClassInvariantLaw.classNormalizer P cls (fun c => (stationarityDensity P cls R F m lam
        c).toNNReal) = 1 := by
  rw [ClassInvariantLaw.classNormalizer]
  have e1 : ∀ τ, ((stationarityDensity P cls R F m lam (cls τ)).toNNReal : ℝ≥0∞) * P {τ} =
      P {τ} * ENNReal.ofReal (stationarityDensity P cls R F m lam (cls τ)) := fun τ => mul_comm _ _
  have e2 : ∀ c, P (cls ⁻¹' {c}) * ENNReal.ofReal (stationarityDensity P cls R F m lam c) =
      ENNReal.ofReal ((P (cls ⁻¹' {c})).toReal
          * stationarityDensity P cls R F m lam c) := fun c => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [tsum_congr e1,
    ClassInvariantLaw.tsum_mul_comp_cls P cls (fun c =>
        ENNReal.ofReal (stationarityDensity P cls R F m lam c)),
    tsum_congr e2, ← ENNReal.ofReal_tsum_of_nonneg
      (fun c => mul_nonneg ENNReal.toReal_nonneg (stationarityDensity_pos P cls R F m hF lam c).le)
      (hasSum_stationarityDensity P cls R F m hF lam).summable,
    (hasSum_stationarityDensity P cls R F m hF lam).tsum_eq, ENNReal.ofReal_one]

/-- **The law in stationarity form is a member of the family.** Here the base and the laws of the
history are probability laws. -/
theorem isMember_stationaryLaw (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (lam : ℝ≥0) : ClassInvariantLaw.IsMember P cls (stationaryLaw P cls R F m lam) :=
  ⟨_, fun c => Real.toNNReal_pos.2 (stationarityDensity_pos P cls R F m hF lam c),
    by rw [classNormalizer_stationaryLaw P cls R F m hF]; exact ENNReal.one_ne_top, rfl⟩

/-- The law in stationarity form is a probability law. Here the base and the laws of the history are
probability laws. -/
lemma isProbabilityMeasure_stationaryLaw (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (lam : ℝ≥0) : IsProbabilityMeasure (stationaryLaw P cls R F m lam) :=
  (ClassInvariantLaw.IsMember.isProbabilityMeasure (isMember_stationaryLaw
      P cls R F m hF lam))

/-- The point masses of the law in stationarity form: `t_{cls τ}·P{τ}`, `P` the base and `t_c` the
class density. Here the base and the laws of the history are probability laws. -/
lemma stationaryLaw_singleton (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)
    (τ : T) :
    stationaryLaw P cls R F m lam {τ} =
      ENNReal.ofReal (stationarityDensity P cls R F m lam (cls τ)) * P {τ} := by
  rw [stationaryLaw, ClassInvariantLaw.factorLaw_singleton, classNormalizer_stationaryLaw P cls R F
      m hF, inv_one,
    one_mul]
  rfl

/-- The class masses of the law in stationarity form: `t_c·p_c`, `p_c` the base's class mass and
`t_c` the class density. Here the base and the laws of the history are probability laws. -/
lemma stationaryLaw_preimage (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)
    (c : ι) :
    stationaryLaw P cls R F m lam (cls ⁻¹' {c}) =
      ENNReal.ofReal (stationarityDensity P cls R F m lam c) * P (cls ⁻¹' {c}) := by
  rw [stationaryLaw, ClassInvariantLaw.factorLaw_preimage_singleton, classNormalizer_stationaryLaw P
      cls R F m hF,
    inv_one, one_mul]
  rfl

/-- The point masses of the law in stationarity form, in `ℝ`. Here the base and the laws of the
history are probability laws. -/
lemma toReal_stationaryLaw_singleton (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (lam : ℝ≥0) (τ : T) :
    (stationaryLaw P cls R F m lam {τ}).toReal =
      stationarityDensity P cls R F m lam (cls τ) * (P {τ}).toReal := by
  rw [stationaryLaw_singleton P cls R F m hF, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (stationarityDensity_pos P cls R F m hF lam _).le]

/-- **The staleness of the law in stationarity form** is the staleness at its class density. Here
the base and the laws of the history are probability laws. -/
theorem toReal_staleness_stationaryLaw (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (lam : ℝ≥0) (c : ι) :
    (staleness P cls R F (stationaryLaw P cls R F m lam) m c).toReal =
      densityStaleness P cls R F m c (stationarityDensity P cls R F m lam c) := by
  have := isProbabilityMeasure_stationaryLaw P cls R F m hF lam
  set t := stationarityDensity P cls R F m lam c
  have ht : 0 ≤ t := (stationarityDensity_pos P cls R F m hF lam c).le
  rw [staleness, ENNReal.toReal_mul, ENNReal.toReal_inv, densityStaleness]
  congr 1
  rw [ENNReal.tsum_toReal_eq (fun τ => by
    by_cases hτ : τ ∈ cls ⁻¹' {c}
    · rw [Set.indicator_of_mem hτ]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
    · rw [Set.indicator_of_notMem hτ]
      exact ENNReal.zero_ne_top)]
  refine tsum_congr fun τ => ?_
  by_cases hτ : τ ∈ cls ⁻¹' {c}
  · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
    have hcls : cls τ = c := hτ
    have hQ1 := RepeatMeasure.toReal_measure_singleton_le_one (stationaryLaw P cls R F m lam) τ
    have hQ : (stationaryLaw P cls R F m lam {τ}).toReal = t * (P {τ}).toReal := by
      rw [toReal_stationaryLaw_singleton P cls R F m hF, hcls]
    have hg : 0 ≤ R.grad F m τ (stationaryLaw P cls R F m lam {τ}).toReal :=
      R.gradient_nonneg _ m _ ((isLawProfile_lawProfile hF).isMassProfile τ)
        ENNReal.toReal_nonneg hQ1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hg, max_eq_left ht, ← hQ, min_eq_left hQ1]
  · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, ENNReal.toReal_zero]

/-- The class density is `y·exp(−λ ς_c)` at its own staleness `ς_c`, `y` the level and `λ` the
strength. Here the base and the laws of the history are probability laws. -/
lemma stationarityDensity_eq (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)
    (c : ι) :
    stationarityDensity P cls R F m lam c =
      Real.exp (-(lam * (staleness P cls R F (stationaryLaw P cls R F m lam) m c).toReal)) /
        (stationarityLevel P cls R F m lam)⁻¹ := by
  rw [toReal_staleness_stationaryLaw P cls R F m hF, div_inv_eq_mul,
    ← stationarityDensity_mul_exp P cls R F m hF lam c]
  have : Real.exp (-(lam
      * densityStaleness P cls R F m c (stationarityDensity P cls R F m lam c))) *
      Real.exp (lam
          * densityStaleness P cls R F m c (stationarityDensity P cls R F m lam c)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (-(stationarityDensity P cls R F m lam c)) * this

/-- **The point masses of the law in stationarity form are the base's times a factor of the class
staleness**: `Q{τ} = P{τ}·exp(−λ ς_{cls τ})/Z`, `Z = 1/y`. -/
theorem toReal_stationaryLaw_singleton_eq (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (lam : ℝ≥0) (τ : T) :
    (stationaryLaw P cls R F m lam {τ}).toReal = (P {τ}).toReal *
      Real.exp (-(lam * (staleness P cls R F (stationaryLaw P cls R F m lam) m
        (cls τ)).toReal)) / (stationarityLevel P cls R F m lam)⁻¹ := by
  rw [toReal_stationaryLaw_singleton P cls R F m hF, stationarityDensity_eq P cls R F m hF]
  ring

/-- **The class masses of the law in stationarity form**: `q_c = p_c·exp(−λ ς_c)/Z`, `Z = 1/y`,
`p_c` the base's class mass, `ς_c` the class staleness of that law and `y` the level. Here the base
and the laws of the history are probability laws. -/
theorem toReal_stationaryLaw_preimage_eq (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (lam : ℝ≥0) (c : ι) :
    (stationaryLaw P cls R F m lam (cls ⁻¹' {c})).toReal = (P (cls ⁻¹' {c})).toReal *
      Real.exp (-(lam * (staleness P cls R F (stationaryLaw P cls R F m lam) m c).toReal)) /
        (stationarityLevel P cls R F m lam)⁻¹ := by
  rw [stationaryLaw_preimage P cls R F m hF, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (stationarityDensity_pos P cls R F m hF lam _).le,
    stationarityDensity_eq P cls R F m hF]
  ring

/-- **The law in stationarity form is in stationarity form**, with normaliser `Z = 1/y`, `y` the
level (`toReal_stationaryLaw_preimage_eq`). Here the base and the laws of the history are
probability laws. -/
theorem isStationaryForm_stationaryLaw (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (lam : ℝ≥0) : IsStationaryForm P cls R F m lam (stationaryLaw P cls R F m lam) :=
  ⟨(stationarityLevel P cls R F m lam)⁻¹,
    inv_pos.2 (zero_lt_one.trans_le (stationarityLevel_mem P cls R F m hF lam).1),
    fun c _ => toReal_stationaryLaw_preimage_eq P cls R F m hF lam c⟩

/-! ### The objective along the strength -/

/-- The relative-entropy terms of the law in stationarity form are bounded on the strengths
`λ ≤ Λ'`, by `P{τ}·(e^{Λ'Λ}·Λ'Λ + 1)` at the outcome `τ`, `P` the base and `Λ` the gradient bound of
the stage. Here the base and the laws of the history are probability laws. -/
lemma norm_klTerm_stationaryLaw_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    {Λ' lam : ℝ≥0} (h : lam ≤ Λ') (τ : T) :
    ‖(P {τ}).toReal * (stationarityDensity P cls R F m lam (cls τ) *
        Real.log (stationarityDensity P cls R F m lam (cls τ))
            - stationarityDensity P cls R F m lam (cls τ) +
          1)‖ ≤
      (P {τ}).toReal * (Real.exp (Λ' * R.bound F m) * (Λ' * R.bound F m) + 1) := by
  have := nonempty_of_isProbabilityMeasure P
  have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (isLawProfile_lawProfile hF) m
  have ht := stationarityDensity_pos P cls R F m hF lam (cls τ)
  have htΛ : stationarityDensity P cls R F m lam (cls τ) ≤ Real.exp (Λ' * R.bound F m) :=
    (stationarityDensity_mem P cls R F m hF lam (cls τ)).2.trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hΛ))
  have hb := RepeatPenalty.klFun_mem_of_le_exp ht (mul_nonneg (NNReal.coe_nonneg Λ') hΛ) htΛ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hb.1)]
  exact mul_le_mul_of_nonneg_left hb.2 ENNReal.toReal_nonneg

/-- The relative entropy of the law in stationarity form, as a real sum:
`Σ_τ P{τ}·(t ln t − t + 1)`, `P` the base and `t` the class density at the class of `τ`. Here the
base and the laws of the history are probability laws. -/
lemma discreteRelEntropy_stationaryLaw (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (lam : ℝ≥0) :
    InformationTheory.discreteRelEntropy (stationaryLaw P cls R F m lam) P =
      ENNReal.ofReal (∑' τ, (P {τ}).toReal * (stationarityDensity P cls R F m lam (cls τ) *
        Real.log (stationarityDensity P cls R F m lam (cls τ)) -
          stationarityDensity P cls R F m lam (cls τ) + 1)) := by
  have := nonempty_of_isProbabilityMeasure P
  have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (isLawProfile_lawProfile hF) m
  have hb := fun τ => RepeatPenalty.klFun_mem_of_le_exp
    (stationarityDensity_pos P cls R F m hF lam (cls τ)) (mul_nonneg (NNReal.coe_nonneg lam) hΛ)
    (stationarityDensity_mem P cls R F m hF lam (cls τ)).2
  rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discDiv,
      ENNReal.ofReal_tsum_of_nonneg
    (fun τ => mul_nonneg ENNReal.toReal_nonneg (hb τ).1)
    (Summable.of_norm_bounded
      ((RepeatPenalty.hasSum_toReal_measure_singleton P).summable.mul_right _)
      fun τ => norm_klTerm_stationaryLaw_le P cls R F m hF le_rfl τ)]
  refine tsum_congr fun τ => ?_
  rw [toReal_stationaryLaw_singleton P cls R F m hF]
  exact InformationTheory.klTerm_mul_self (stationarityDensity_pos P cls R F m hF lam _).le
      ENNReal.toReal_nonneg

/-- **The relative entropy of the law in stationarity form is continuous in the strength.** Here the
base and the laws of the history are probability laws. -/
theorem continuous_discreteRelEntropy_stationaryLaw
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    Continuous fun lam => InformationTheory.discreteRelEntropy (stationaryLaw P cls R F m lam) P
        := by
  simp_rw [discreteRelEntropy_stationaryLaw P cls R F m hF]
  refine ENNReal.continuous_ofReal.comp (RepeatPenalty.continuous_tsum_of_bounded_on_Iic
    (fun τ => ?_)
    (fun Λ' τ => (P {τ}).toReal * (Real.exp (Λ' * R.bound F m) * (Λ' * R.bound F m) + 1))
    (fun Λ' => (RepeatPenalty.hasSum_toReal_measure_singleton P).summable.mul_right _)
    fun Λ' τ lam h => norm_klTerm_stationaryLaw_le P cls R F m hF h τ)
  have h := continuous_stationarityDensity P cls R F m hF (cls τ)
  exact continuous_const.mul (((Real.continuous_mul_log.comp h).sub h).add continuous_const)

/-- The point masses of the law in stationarity form are continuous in the strength. Here the base
and the laws of the history are probability laws. -/
lemma continuous_toReal_stationaryLaw_singleton
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (τ : T) :
    Continuous fun lam => (stationaryLaw P cls R F m lam {τ}).toReal := by
  simp_rw [toReal_stationaryLaw_singleton P cls R F m hF]
  exact (continuous_stationarityDensity P cls R F m hF (cls τ)).mul continuous_const

/-- The stage-part terms of the law in stationarity form are bounded on the strengths `λ ≤ Λ'`, by
`Λ·e^{Λ'Λ}·P{τ}` at the outcome `τ`, `P` the base and `Λ` the gradient bound of the stage. Here the
base and the laws of the history are probability laws. -/
lemma norm_stagePartTerm_stationaryLaw_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    {Λ' lam : ℝ≥0} (h : lam ≤ Λ') (τ : T) :
    ‖∫ u in (0 : ℝ)..(stationaryLaw P cls R F m lam {τ}).toReal,
        R.gradient (massProfile F.lawProfile τ) m u‖ ≤
      R.bound F m * (Real.exp (Λ' * R.bound F m) * (P {τ}).toReal) := by
  have := nonempty_of_isProbabilityMeasure P
  have := isProbabilityMeasure_stationaryLaw P cls R F m hF lam
  have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (isLawProfile_lawProfile hF) m
  have hp := isLawProfile_lawProfile hF
  have hq1 := RepeatMeasure.toReal_measure_singleton_le_one (stationaryLaw P cls R F m lam) τ
  have h0 := R.integral_gradient_nonneg (hp.isMassProfile τ) m ENNReal.toReal_nonneg hq1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  refine (R.integral_gradient_le hp m τ ENNReal.toReal_nonneg hq1).trans
    (mul_le_mul_of_nonneg_left ?_ hΛ)
  rw [toReal_stationaryLaw_singleton P cls R F m hF]
  exact mul_le_mul_of_nonneg_right ((stationarityDensity_mem P cls R F m hF lam (cls τ)).2.trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hΛ)))
    ENNReal.toReal_nonneg

/-- **The stage part of the law in stationarity form is continuous in the strength.** Here the base
and the laws of the history are probability laws. -/
theorem continuous_stagePart_stationaryLaw
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    Continuous fun lam => R.stagePart F m (stationaryLaw P cls R F m lam) := by
  refine RepeatPenalty.continuous_tsum_of_bounded_on_Iic (fun τ => ?_)
    (fun Λ' τ => R.bound F m * (Real.exp (Λ' * R.bound F m) * (P {τ}).toReal))
    (fun Λ' => ((RepeatPenalty.hasSum_toReal_measure_singleton P).summable.mul_left _).mul_left _)
    fun Λ' τ lam h => norm_stagePartTerm_stationaryLaw_le P cls R F m hF h τ
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (R.intervalIntegrable_gradient (massProfile F.lawProfile τ) m zero_le_one le_rfl)
    (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
  refine hprim.comp_continuous (continuous_toReal_stationaryLaw_singleton P cls R F m hF τ)
    fun lam => ?_
  have := isProbabilityMeasure_stationaryLaw P cls R F m hF lam
  rw [Set.uIcc_of_le zero_le_one]
  exact ⟨ENNReal.toReal_nonneg,
    RepeatMeasure.toReal_measure_singleton_le_one (stationaryLaw P cls R F m lam) τ⟩

/-- **The reading of the run along the law in stationarity form is continuous in the strength.**
Here the base and the laws of the history are probability laws. -/
theorem continuous_reading_stationaryLaw
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) :
    Continuous fun lam => R.reading F (stationaryLaw P cls R F m lam) m := by
  have e : (fun lam => R.reading F (stationaryLaw P cls R F m lam) m) = fun lam =>
      (R.total F + m * R.stagePart F m (stationaryLaw P cls R F m lam)) / (F.drawCount + m) :=
    funext fun lam => by
      have := isProbabilityMeasure_stationaryLaw P cls R F m hF lam
      exact R.reading_eq hF _ m
  rw [e]
  exact (continuous_const.add (continuous_const.mul
    (continuous_stagePart_stationaryLaw P cls R F m hF))).div_const _

/-- **The per-draw reading along the law in stationarity form is continuous in the strength** (a
stage of at least one draw). Here the base and the laws of the history are probability laws. -/
theorem continuous_perDraw_stationaryLaw
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) :
    Continuous fun lam => R.perDraw F (stationaryLaw P cls R F m lam) m := by
  have e : (fun lam => R.perDraw F (stationaryLaw P cls R F m lam) m) = fun lam =>
      ENNReal.ofReal ((R.total F + m * R.stagePart F m (stationaryLaw P cls R F m lam)) / m) :=
    funext fun lam => by
      have := isProbabilityMeasure_stationaryLaw P cls R F m hF lam
      rw [← R.toReal_perDraw hF _ m, ENNReal.ofReal_toReal (R.perDraw_ne_top _ hm)]
  rw [e]
  exact ENNReal.continuous_ofReal.comp ((continuous_const.add (continuous_const.mul
    (continuous_stagePart_stationaryLaw P cls R F m hF))).div_const _)

end Level

end Ramp

end PricedGrammars
