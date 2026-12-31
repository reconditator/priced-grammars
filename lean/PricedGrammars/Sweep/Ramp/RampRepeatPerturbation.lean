/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.RampRepeatPenalty
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.InformationTheory.BoundedDensityRatio
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.Sweep.Ramp.RampRepeatConvexity
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon

/-!
# Moving away from the ramp over a repeat measure

Fix a repeat measure `ℛ` (`RepeatMeasure`) with per-derivation gradient `φ_τ` and gradient bound
`Λ`, a probability base `P` on a countable set, a class map, a history of probability laws and a
stage of `m ≥ 1` draws. Let `Q` minimise `L_λ = KL(· ‖ P) + λ·r` over the class-invariant family,
`r` the measure's per-draw reading. Its point masses are `P{τ}·exp(L − λ ς_{cls τ})` with
`L ∈ [0, λΛ]`, `ς` the class staleness at `Q`. So for every probability law `Q'` the relative
entropy splits exactly, `KL(Q' ‖ P) + λ⟨Q', ς⟩ = KL(Q' ‖ Q) + KL(Q ‖ P) + λ⟨Q, ς⟩` (the three-point
identity), with `⟨·, ς⟩` the pairing `Σ_τ ·{τ}·ς_{cls τ}`. For a member `Q'` of the family the
pairing with `ς` is the pairing with the gradients `φ_τ(Q(τ))`, and the identity becomes
`L_λ(Q') = KL(Q' ‖ Q) + L_λ(Q) + λ·B(Q, Q')`, where the *Bregman gap*
`B(Q, Q') = ℛ_st(Q') − ℛ_st(Q) − Σ_τ φ_τ(Q(τ))·(Q'(τ) − Q(τ))`, equal to
`Σ_τ ∫_{Q(τ)}^{Q'(τ)} (φ_τ(u) − φ_τ(Q(τ))) du`, is the excess of the stage part over its tangent at
`Q`. The gap is at most `((m − 1)/2)·Σ_τ (Q'(τ) − Q(τ))²` (the gradient's slope is at most `m − 1`),
and the stage part itself is `Λ`-Lipschitz in the `ℓ¹` distance. Under a ratio
`Q'/Q ∈ [e^{−t}, e^t]` the squared distance is at most `(e^t − 1)²·Σ_τ Q(τ)²`.

## Main definitions

* `RepeatMeasure.bregman` — the Bregman gap `B(Q, Q')` of the stage part.

## Main results

The statements on a stage are over a repeat measure, a history of probability laws, and probability
laws `Q`, `Q'`, on a countable set with measurable singletons; those on one derivation read the
gradient at masses in `[0, 1]`, against a profile of probability laws for the Lipschitz bound and a
profile of masses at most one for the tangent gap.

* `RepeatMeasure.abs_integral_gradient_sub_le`,
  `integral_gradient_sub_tangent_le_sq` — one derivation: its term of the stage part is
  `Λ`-Lipschitz on `[0, 1]`, and its tangent gap is at most `((m − 1)/2)·(q' − q)²`.
* `RepeatMeasure.hasSum_bregman`, `bregman_nonneg` — the Bregman gap is the sum of
  the tangent gaps of the derivations, and it is nonnegative.
* `RepeatMeasure.bregman_le_sq` — its bound
  `((m − 1)/2)·Σ_τ (Q'(τ) − Q(τ))²`.
* `RepeatMeasure.toReal_perDraw_eq_add_bregman` — at a stage of at least one draw,
  `r(Q') = r(Q) + Σ_τ φ_τ(Q(τ))·(Q'(τ) − Q(τ)) + B(Q, Q')` in `ℝ`.
* `RepeatMeasure.abs_stagePart_sub_le`, `perDraw_le_add_tsum_abs` — the stage part
  and (at a stage of at least one draw) the per-draw reading are `Λ`-Lipschitz in the `ℓ¹`
  distance.
* `Ramp.tsum_sq_sub_le_of_mem_exp` — a ratio in `[e^{−t}, e^t]` gives
  `Σ_τ (Q'(τ) − Q(τ))² ≤ (e^t − 1)²·Σ_τ Q(τ)²`.
* `Ramp.IsMinimizer.exists_log_form` — the minimiser in logarithmic form, `L ∈ [0, λΛ]`.
* `Ramp.IsMinimizer.discreteRelEntropy_add_pairing` — the three-point identity, for
  every probability law `Q'`.
* `Ramp.IsMinimizer.lagrangian_eq_add_bregman` — the three-point identity in Bregman
  form, `L_λ(Q') = KL(Q' ‖ Q) + L_λ(Q) + λ·B(Q, Q')`, for every member `Q'` of the family.
* `Ramp.IsMinimizer.discreteRelEntropy_add_lagrangian_le` — the Pythagorean inequality
  `KL(Q' ‖ Q) + L_λ(Q) ≤ L_λ(Q')` for every member.
* `Ramp.IsMinimizer.lagrangian_le_of_density_bounds` — a probability law `Q'` with
  `Q'/Q ∈ [e^{−t}, e^t]` has `L_λ(Q') ≤ L_λ(Q) + t + 2λΛ(e^t − 1)`.

The statements on the minimiser assume a probability base and a stage of at least one draw.

## Modeling decisions

* **Every repeat measure at once.** Only the interface fields of `RepeatMeasure`
  are used: the gradient is nonnegative, at most `Λ` (`RepeatMeasure.bound`), nondecreasing,
  continuous, of slope at most `m − 1` on `[0, 1]`, and run consistency. Every constant is read
  off `Λ` and `m`; no instance-specific formula appears.
* **The Bregman gap in `ℝ`.** `RepeatMeasure.bregman` is defined from the stage part, which
  differs from the per-draw reading by the history's term alone at a stage of at least one draw;
  the gaps of the per-draw reading and of the stage part therefore agree there
  (`toReal_perDraw_eq_add_bregman`).
* **Values in `[0, ∞]`, identities without subtraction.** The relative entropy, the per-draw
  reading and the objective are in `[0, ∞]`; the three-point identities are additive statements
  there, the Bregman gap entering through `ENNReal.ofReal` (it is nonnegative). The `ℓ¹`
  distance is `Σ_τ ofReal |Q'{τ} − Q{τ}|` in the Lipschitz bound of the per-draw reading, and
  the real sum in the Lipschitz bound of the stage part.
* **Laws named, not built.** `Q'` is any law named by a property (a member of the family, or a law
  within a bounded ratio of the minimiser); nothing here forms a law from another or edits a
  probability.

## Scope

Inequalities and identities around the minimiser, and the curvature bound on the Bregman gap; no
`ℓ¹` bound on the Bregman gap itself is stated here. Nothing here constructs a competitor (such as a
law with frozen factors from a level on), compares two truncation levels, or bounds the staleness or
the density ratio of the minimiser against the base; the bound `Σ_τ Q(τ)² ≤ κ²·Σ_τ P(τ)²` from a
density bound `κ` is not stated here. The Bregman form of the three-point identity and the
Pythagorean inequality need `Q'` to be a member of the family (class-constant density against the
base); the bounded-ratio cost holds for every probability law, at the constant `2λΛ`. All bounds are
one-sided. Over every repeat measure, so at the exact measure `Ramp.exactMeasure` (whose reading is
the run's expected repeat fraction) too; no separate statement in the class coincidence
probabilities is made.

## Tags

relative entropy, Pythagorean inequality, three-point identity, Bregman divergence, repeat
measure, Lipschitz bound, curvature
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

/-! ### One derivation -/

/-- The difference of two terms of the stage part is the integral of the gradient between the two
masses, both in `[0, 1]`. -/
lemma integral_gradient_sub_eq (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) {q q' : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hq'0 : 0 ≤ q') (hq'1 : q' ≤ 1) :
    (∫ u in (0 : ℝ)..q', R.gradient h m u) - ∫ u in (0 : ℝ)..q, R.gradient h m u =
      ∫ u in q..q', R.gradient h m u :=
  intervalIntegral.integral_interval_sub_left (R.intervalIntegrable_gradient h m hq'0 hq'1)
    (R.intervalIntegrable_gradient h m hq0 hq1)

/-- **One term of the stage part is `Λ`-Lipschitz in the mass**: `|Φ(q') − Φ(q)| ≤ Λ·|q' − q|` for
`q, q' ∈ [0, 1]`, `Φ(q) = ∫_0^q φ_τ` with `φ_τ` the gradient at an outcome and `Λ` the gradient
bound, against a profile of probability laws. -/
lemma abs_integral_gradient_sub_le {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (m : ℕ)
    (τ : T) {q q' : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq'0 : 0 ≤ q') (hq'1 : q' ≤ 1) :
    |(∫ u in (0 : ℝ)..q', R.gradient (massProfile p τ) m u) -
        ∫ u in (0 : ℝ)..q, R.gradient (massProfile p τ) m u| ≤ R.gradBound p m * |q' - q| := by
  rw [R.integral_gradient_sub_eq _ m hq0 hq1 hq'0 hq'1]
  have hsub : Set.uIoc q q' ⊆ Set.Icc 0 1 :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ⟨hq0, hq1⟩ ⟨hq'0, hq'1⟩)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := q) (b := q')
    (f := R.gradient (massProfile p τ) m) (C := R.gradBound p m) fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (R.gradient_nonneg _ m u (hp.isMassProfile τ)
        (hsub hu).1 (hsub hu).2)]
      exact R.gradient_le_gradBound p hp m τ u (hsub hu).1 (hsub hu).2
  rwa [Real.norm_eq_abs] at this

/-- **The tangent gap of one term under the curvature bound**:
`Φ(q') − Φ(q) − φ(q)·(q' − q) ≤ ((m − 1)/2)·(q' − q)²` for `q, q' ∈ [0, 1]`, `Φ(q) = ∫_0^q φ` with
`φ` the gradient at a stage of `m` draws, read at a profile of masses at most one (its slope is at
most `m − 1`). -/
lemma integral_gradient_sub_tangent_le_sq {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h)
    (m : ℕ) {q q' : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq'0 : 0 ≤ q') (hq'1 : q' ≤ 1) :
    (∫ u in (0 : ℝ)..q', R.gradient h m u) - (∫ u in (0 : ℝ)..q, R.gradient h m u) -
        R.gradient h m q * (q' - q) ≤ ((m - 1 : ℕ) : ℝ) / 2 * (q' - q) ^ 2 := by
  rw [R.integral_gradient_sub_eq _ m hq0 hq1 hq'0 hq'1]
  set c : ℝ := ((m - 1 : ℕ) : ℝ)
  have hlinint : ∀ a b : ℝ, IntervalIntegrable (fun u => R.gradient h m q + c * (u - q))
      MeasureSpace.volume a b := fun a b =>
    (by fun_prop : Continuous fun u : ℝ => R.gradient h m q + c * (u - q)).intervalIntegrable a b
  have hlin : ∀ a b : ℝ, ∫ u in a..b, (R.gradient h m q + c * (u - q)) =
      R.gradient h m q * (b - a) + c * (((b - q) ^ 2 - (a - q) ^ 2) / 2) := fun a b => by
    have h2 : IntervalIntegrable (fun u : ℝ => c * (u - q)) MeasureSpace.volume a b :=
      (by fun_prop : Continuous fun u : ℝ => c * (u - q)).intervalIntegrable a b
    rw [intervalIntegral.integral_add intervalIntegrable_const h2,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u => u), integral_id]
    ring
  have hint : IntervalIntegrable (R.gradient h m) MeasureSpace.volume q q' :=
    (R.intervalIntegrable_gradient _ m hq0 hq1).symm.trans
      (R.intervalIntegrable_gradient _ m hq'0 hq'1)
  rcases le_total q q' with hle | hle
  · have hc := intervalIntegral.integral_mono_on hle hint (hlinint q q') fun u hu => by
      have := R.gradient_sub_le h m q u hh hq0 hu.1 (hu.2.trans hq'1)
      linarith
    rw [hlin] at hc
    nlinarith
  · have hc := intervalIntegral.integral_mono_on hle (hlinint q' q) hint.symm fun u hu => by
      have := R.gradient_sub_le h m u q hh (hq'0.trans hu.1) hu.2 hq1
      linarith
    rw [hlin, intervalIntegral.integral_symm q q'] at hc
    nlinarith

/-! ### The Bregman gap of the stage part -/

variable {κ : Type*}

/-- **The Bregman gap of the stage part** from `Q` to `Q'` at a stage of `m` draws against the
history `F`: `ℛ_st(Q') − ℛ_st(Q) − Σ_τ φ_τ(Q(τ))·(Q'(τ) − Q(τ))`, the amount by which the stage part
`ℛ_st` exceeds its tangent at `Q`, in `ℝ`, `φ_τ` the gradient at the outcome `τ`. JUNK VALUE: the
series enters as `0` where it diverges. -/
noncomputable def bregman (F : DrawFamily T κ) (m : ℕ) (Q Q' : Measure T) : ℝ :=
  R.stagePart F m Q' - R.stagePart F m Q -
    ∑' τ, R.grad F m τ (Q {τ}).toReal * ((Q' {τ}).toReal - (Q {τ}).toReal)

variable [MeasurableSingletonClass T] [Countable T] {F : DrawFamily T κ}

/-- The distance `|Q'(τ) − Q(τ)|` between two probability laws is summable. -/
lemma summable_abs_sub (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    Summable fun τ => |(Q' {τ}).toReal - (Q {τ}).toReal| :=
  Summable.of_nonneg_of_le (f := fun τ => (Q' {τ}).toReal + (Q {τ}).toReal)
    (fun _ => abs_nonneg _)
    (fun τ => abs_sub_le_iff.2 ⟨by linarith [(ENNReal.toReal_nonneg : 0 ≤ (Q {τ}).toReal)],
      by linarith [(ENNReal.toReal_nonneg : 0 ≤ (Q' {τ}).toReal)]⟩)
    ((RepeatPenalty.hasSum_toReal_measure_singleton Q').summable.add
      (RepeatPenalty.hasSum_toReal_measure_singleton Q).summable)

/-- **The Bregman gap is a sum over derivations** of the tangent gaps
`Φ_τ(Q'(τ)) − Φ_τ(Q(τ)) − φ_τ(Q(τ))·(Q'(τ) − Q(τ))`, summably, `φ_τ` the gradient at the outcome `τ`
and `Φ_τ(q) = ∫_0^q φ_τ`, over a history of probability laws and for probability laws `Q`, `Q'`. -/
lemma hasSum_bregman (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ)
    (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    HasSum (fun τ => (∫ u in (0 : ℝ)..(Q' {τ}).toReal, R.grad F m τ u) -
      (∫ u in (0 : ℝ)..(Q {τ}).toReal, R.grad F m τ u) -
      R.grad F m τ (Q {τ}).toReal * ((Q' {τ}).toReal - (Q {τ}).toReal)) (R.bregman F m Q Q') := by
  have hp := isLawProfile_lawProfile hF
  have hA := R.summable_stagePartOf hp m Q'
  have hB := R.summable_stagePartOf hp m Q
  have hC : Summable fun τ => R.grad F m τ (Q {τ}).toReal *
      ((Q' {τ}).toReal - (Q {τ}).toReal) := by
    simp_rw [mul_sub]
    exact (R.summable_gradient_mul hp m Q Q').sub (R.summable_gradient_mul hp m Q Q)
  exact (hA.hasSum.sub hB.hasSum).sub hC.hasSum

/-- **The tangent inequality**: the Bregman gap is nonnegative, over a history of probability laws
and for probability laws `Q`, `Q'`. -/
lemma bregman_nonneg (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ)
    (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    0 ≤ R.bregman F m Q Q' := by
  have := R.stagePartOf_add_tsum_le (isLawProfile_lawProfile hF) m Q Q'
  unfold bregman stagePart grad
  linarith

/-- **The Bregman gap under the curvature bound**:
`ℛ_st(Q') − ℛ_st(Q) − Σ_τ φ_τ(Q(τ))·(Q'(τ) − Q(τ)) ≤ ((m − 1)/2)·Σ_τ (Q'(τ) − Q(τ))²`, over a
history of probability laws and for probability laws `Q`, `Q'` (`ℛ_st` is the stage part, and each
gradient `φ_τ` has slope at most `m − 1`, `m` the draws of the stage). -/
theorem bregman_le_sq (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ)
    (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    R.bregman F m Q Q' ≤
      ((m - 1 : ℕ) : ℝ) / 2 * ∑' τ, ((Q' {τ}).toReal - (Q {τ}).toReal) ^ 2 := by
  have hsq : Summable fun τ => ((Q' {τ}).toReal - (Q {τ}).toReal) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun τ => by
      have h1 : |(Q' {τ}).toReal - (Q {τ}).toReal| ≤ 1 := abs_sub_le_iff.2
        ⟨by linarith [toReal_measure_singleton_le_one Q' τ,
          (ENNReal.toReal_nonneg : 0 ≤ (Q {τ}).toReal)],
         by linarith [toReal_measure_singleton_le_one Q τ,
          (ENNReal.toReal_nonneg : 0 ≤ (Q' {τ}).toReal)]⟩
      rw [← sq_abs]
      nlinarith [abs_nonneg ((Q' {τ}).toReal - (Q {τ}).toReal)]) (summable_abs_sub Q Q')
  rw [← tsum_mul_left]
  exact hasSum_le (fun τ => R.integral_gradient_sub_tangent_le_sq
      ((isLawProfile_lawProfile hF).isMassProfile τ) m ENNReal.toReal_nonneg
      (toReal_measure_singleton_le_one Q τ) ENNReal.toReal_nonneg
      (toReal_measure_singleton_le_one Q' τ))
    (R.hasSum_bregman hF m Q Q') (hsq.mul_left _).hasSum

omit [MeasurableSingletonClass T] [Countable T] in
/-- **The per-draw reading is its tangent plus the Bregman gap**: at a stage of at least one draw,
over a history of probability laws and for probability laws `Q`, `Q'`,
`r(Q') = r(Q) + Σ_τ φ_τ(Q(τ))·(Q'(τ) − Q(τ)) + B(Q, Q')`, read in `ℝ`, `φ_τ` the gradient at `τ` and
`B` the Bregman gap of the stage part. -/
theorem toReal_perDraw_eq_add_bregman (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    {m : ℕ} (hm : 1 ≤ m) (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    (R.perDraw F Q' m).toReal = (R.perDraw F Q m).toReal +
      ∑' τ, R.grad F m τ (Q {τ}).toReal * ((Q' {τ}).toReal - (Q {τ}).toReal) +
        R.bregman F m Q Q' := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [R.toReal_perDraw hF, R.toReal_perDraw hF, bregman]
  field_simp
  ring

/-- **The stage part is `Λ`-Lipschitz in the `ℓ¹` distance**:
`|ℛ_st(Q') − ℛ_st(Q)| ≤ Λ·Σ_τ |Q'(τ) − Q(τ)|`, over a history of probability laws and for
probability laws `Q`, `Q'`, `Λ` the gradient bound of the stage. -/
theorem abs_stagePart_sub_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ)
    (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    |R.stagePart F m Q' - R.stagePart F m Q| ≤
      R.bound F m * ∑' τ, |(Q' {τ}).toReal - (Q {τ}).toReal| := by
  have hp := isLawProfile_lawProfile hF
  have hA := R.summable_stagePartOf hp m Q'
  have hB := R.summable_stagePartOf hp m Q
  rw [stagePart, stagePart, stagePartOf, stagePartOf, ← hA.tsum_sub hB, ← tsum_mul_left]
  have hS := (hA.sub hB).abs
  have hD := ((summable_abs_sub Q Q').mul_left (R.bound F m))
  refine (Real.norm_eq_abs _ ▸
    norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hS)).trans ?_
  simp only [Real.norm_eq_abs]
  exact hS.tsum_le_tsum (fun τ => R.abs_integral_gradient_sub_le hp m τ ENNReal.toReal_nonneg
    (toReal_measure_singleton_le_one Q τ) ENNReal.toReal_nonneg
    (toReal_measure_singleton_le_one Q' τ)) hD

/-- **The per-draw reading is `Λ`-Lipschitz in the `ℓ¹` distance**: at a stage of at least one draw,
over a history of probability laws and for probability laws `Q`, `Q'`,
`r(Q') ≤ r(Q) + Λ·Σ_τ |Q'(τ) − Q(τ)|` in `[0, ∞]`, `Λ` the gradient bound of the stage. -/
theorem perDraw_le_add_tsum_abs (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ}
    (hm : 1 ≤ m) (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    R.perDraw F Q' m ≤ R.perDraw F Q m +
      ENNReal.ofReal (R.bound F m) * ∑' τ, ENNReal.ofReal |(Q' {τ}).toReal - (Q {τ}).toReal| := by
  have : Nonempty T := nonempty_of_isProbabilityMeasure Q
  have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (isLawProfile_lawProfile hF) m
  set D := ∑' τ, |(Q' {τ}).toReal - (Q {τ}).toReal| with hDdef
  have hD0 : 0 ≤ D := tsum_nonneg fun _ => abs_nonneg _
  have hDe : ∑' τ, ENNReal.ofReal |(Q' {τ}).toReal - (Q {τ}).toReal| = ENNReal.ofReal D :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (summable_abs_sub Q Q')).symm
  have hreal : (R.perDraw F Q' m).toReal ≤ (R.perDraw F Q m).toReal + R.bound F m * D := by
    rw [R.toReal_perDraw hF, R.toReal_perDraw hF]
    have hS := le_of_abs_le (R.abs_stagePart_sub_le hF m Q Q')
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_add' _ _ _ hm0.ne', div_le_div_iff_of_pos_right hm0]
    nlinarith
  calc R.perDraw F Q' m = ENNReal.ofReal (R.perDraw F Q' m).toReal :=
        (ENNReal.ofReal_toReal (R.perDraw_ne_top Q' hm)).symm
    _ ≤ ENNReal.ofReal ((R.perDraw F Q m).toReal + R.bound F m * D) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hΛ hD0),
          ENNReal.ofReal_toReal (R.perDraw_ne_top Q hm), ENNReal.ofReal_mul hΛ, hDe]

end RepeatMeasure

end

namespace Ramp

open ClassInvariantLaw Occupancy
variable {T : Type*} [MeasurableSpace T]

/-! ### A bounded ratio -/

/-- **A ratio `Q'/Q` in `[e^{−t}, e^t]` bounds the squared distance**:
`Σ_τ (Q'(τ) − Q(τ))² ≤ (e^t − 1)²·Σ_τ Q(τ)²` for probability laws, masses read in `ℝ`. -/
theorem tsum_sq_sub_le_of_mem_exp [MeasurableSingletonClass T] [Countable T]
    (Q Q' : Measure T) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] {t : ℝ}
    (h : ∀ τ, ENNReal.ofReal (Real.exp (-t)) * Q {τ} ≤ Q' {τ} ∧
      Q' {τ} ≤ ENNReal.ofReal (Real.exp t) * Q {τ}) :
    ∑' τ, ((Q' {τ}).toReal - (Q {τ}).toReal) ^ 2 ≤
      (Real.exp t - 1) ^ 2 * ∑' τ, (Q {τ}).toReal ^ 2 := by
  have hpt : ∀ τ, ((Q' {τ}).toReal - (Q {τ}).toReal) ^ 2 ≤
      (Real.exp t - 1) ^ 2 * (Q {τ}).toReal ^ 2 := fun τ => by
    have hfin : ∀ x : ℝ, ENNReal.ofReal x * Q {τ} ≠ ⊤ := fun x =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q _)
    have hlo := ENNReal.toReal_mono (measure_ne_top Q' _) (h τ).1
    have hhi := ENNReal.toReal_mono (hfin _) (h τ).2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hlo hhi
    have ha := InformationTheory.abs_sub_le_of_mem_exp ENNReal.toReal_nonneg hlo hhi
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hq2 : Summable fun τ => (Q {τ}).toReal ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun τ => by
      have h1 := RepeatMeasure.toReal_measure_singleton_le_one Q τ
      have h0 : 0 ≤ (Q {τ}).toReal := ENNReal.toReal_nonneg
      nlinarith) (RepeatPenalty.hasSum_toReal_measure_singleton Q).summable
  rw [← tsum_mul_left]
  exact (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hpt (hq2.mul_left _)).tsum_le_tsum hpt
    (hq2.mul_left _)

/-! ### Around the minimiser -/

section Minimizer



open ProbabilityTheory.Occupancy (tsum_measure_singleton)

variable [MeasurableSingletonClass T] [Countable T] {ι κ : Type*} {P : Measure T}
  [IsProbabilityMeasure P] {cls : T → ι} {R : RepeatMeasure T} {F : DrawFamily T κ} {m : ℕ}
  {lam : ℝ≥0}

/-- **The minimiser in logarithmic form**: its point masses are `P{τ}·exp(L − λ ς_{cls τ})` for one
`L ∈ [0, λΛ]` (`L = −ln Z`), `ς` the class staleness, `λ` the strength and `Λ` the gradient bound of
the stage, over a probability base `P` and a history of probability laws at a stage of at least one
draw. -/
theorem IsMinimizer.exists_log_form (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) {Q : Measure T} (h : IsMinimizer P cls R F m lam Q) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ lam * R.bound F m ∧ ∀ τ, (Q {τ}).toReal = (P {τ}).toReal *
      Real.exp (L - lam * (staleness P cls R F Q m (cls τ)).toReal) := by
  obtain ⟨Z, hZl, hZu, hpt, -⟩ := h.exists_factor hF hm
  have hZ0 : 0 < Z := (Real.exp_pos _).trans_le hZl
  refine ⟨-Real.log Z, neg_nonneg.2 (Real.log_nonpos hZ0.le hZu), ?_, fun τ => ?_⟩
  · have := Real.log_le_log (Real.exp_pos _) hZl
    rw [Real.log_exp] at this
    linarith
  · rw [hpt τ, sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZ0,
      Real.exp_neg]
    field_simp

/-- **The three-point identity of the ramp**: for the minimiser `Q` and any probability law `Q'`,
`KL(Q' ‖ P) + λ⟨Q', ς⟩ = KL(Q' ‖ Q) + KL(Q ‖ P) + λ⟨Q, ς⟩`, `ς` the class staleness with `Q` as the
candidate and `⟨·, ς⟩` the pairing `Σ_τ ·{τ}·ς_{cls τ}`, over a probability base `P` and a history
of probability laws at a stage of at least one draw. -/
theorem IsMinimizer.discreteRelEntropy_add_pairing
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) {Q : Measure T}
    (h : IsMinimizer P cls R F m lam Q) (Q' : Measure T) [IsProbabilityMeasure Q'] :
    InformationTheory.discreteRelEntropy Q' P + lam * ∑' τ, Q' {τ} * staleness P cls R F Q m (cls τ)
        =
      InformationTheory.discreteRelEntropy Q' Q +
        (InformationTheory.discreteRelEntropy Q P + lam * ∑' τ, Q {τ} * staleness P cls R F Q m (cls
            τ)) := by
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure h.1)
  obtain ⟨L, hL, -, hpt⟩ := h.exists_log_form hF hm
  have hς : ∀ τ, staleness P cls R F Q m (cls τ) ≠ ⊤ := fun τ =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (staleness_le_bound P cls R hF Q m (cls τ))
  have key : ∀ (μ : Measure T) [IsProbabilityMeasure μ],
      InformationTheory.discreteRelEntropy μ P + 1 + lam * ∑' τ, μ {τ} * staleness P cls R F Q m
          (cls τ) =
        InformationTheory.discreteRelEntropy μ Q + 1 + ENNReal.ofReal L := fun μ _ => by
    have hterm : ∀ τ, InformationTheory.klTerm (μ {τ}).toReal (P {τ}).toReal + Q {τ} +
        μ {τ} * (lam * staleness P cls R F Q m (cls τ)) =
          InformationTheory.klTerm (μ {τ}).toReal (Q {τ}).toReal + P {τ} + μ {τ} * ENNReal.ofReal L
              := fun τ => by
      have h := InformationTheory.klTerm_add_eq_of_eq_mul_exp (q' := (μ {τ}).toReal)
        (w := (P {τ}).toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hL
        (mul_nonneg (NNReal.coe_nonneg lam) (ENNReal.toReal_nonneg
          (a := staleness P cls R F Q m (cls τ))))
      rw [← hpt τ, ENNReal.ofReal_toReal (measure_ne_top Q _),
        ENNReal.ofReal_toReal (measure_ne_top P _), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ _),
        ENNReal.ofReal_mul (NNReal.coe_nonneg lam), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_toReal (hς τ)] at h
      exact h
    have hsum := congrArg (fun g : T → ℝ≥0∞ => ∑' τ, g τ) (funext hterm)
    rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add,
      ProbabilityTheory.Occupancy.tsum_measure_singleton Q,
          ProbabilityTheory.Occupancy.tsum_measure_singleton P, ENNReal.tsum_mul_right,
      ProbabilityTheory.Occupancy.tsum_measure_singleton μ, one_mul] at hsum
    rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discreteRelEntropy_eq,
        InformationTheory.discDiv,
      InformationTheory.discDiv, ← hsum, ← ENNReal.tsum_mul_left]
    congr 2
    exact funext fun τ => mul_left_comm _ _ _
  set S := ∑' τ, Q {τ} * staleness P cls R F Q m (cls τ)
  set S' := ∑' τ, Q' {τ} * staleness P cls R F Q m (cls τ)
  have hQ := key Q
  have hQ' := key Q'
  rw [InformationTheory.discreteRelEntropy_self] at hQ
  have h1 : (InformationTheory.discreteRelEntropy Q P + lam * S) + 1 = ENNReal.ofReal L + 1 := by
    calc (InformationTheory.discreteRelEntropy Q P + lam * S) + 1
        = InformationTheory.discreteRelEntropy Q P + 1 + lam * S := by ring
      _ = 0 + 1 + ENNReal.ofReal L := hQ
      _ = ENNReal.ofReal L + 1 := by ring
  have h2 : (InformationTheory.discreteRelEntropy Q' P + lam * S') + 1 =
      (InformationTheory.discreteRelEntropy Q' Q + ENNReal.ofReal L) + 1 := by
    calc (InformationTheory.discreteRelEntropy Q' P + lam * S') + 1
        = InformationTheory.discreteRelEntropy Q' P + 1 + lam * S' := by
          ring
      _ = InformationTheory.discreteRelEntropy Q' Q + 1 + ENNReal.ofReal L := hQ'
      _ = (InformationTheory.discreteRelEntropy Q' Q + ENNReal.ofReal L) + 1 := by ring
  rw [(ENNReal.add_left_inj ENNReal.one_ne_top).1 h2,
    (ENNReal.add_left_inj ENNReal.one_ne_top).1 h1]

/-- **The three-point identity of the ramp, in Bregman form**: for the minimiser `Q` and a member
`Q'` of the family, `L_λ(Q') = KL(Q' ‖ Q) + L_λ(Q) + λ·B(Q, Q')`, `L_λ` the penalised objective at
strength `λ` and `B` the Bregman gap of the stage part
(`ℛ_st(Q') − ℛ_st(Q) − Σ_τ φ_τ(Q(τ))·(Q'(τ) − Q(τ)) ≥ 0`), over a probability base and a history of
probability laws at a stage of at least one draw. -/
theorem IsMinimizer.lagrangian_eq_add_bregman
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) {Q : Measure T}
    (h : IsMinimizer P cls R F m lam Q) {Q' : Measure T} (hQ' : ClassInvariantLaw.IsMember P cls Q')
        :
    lagrangian P R F m lam Q' = InformationTheory.discreteRelEntropy Q' Q + lagrangian P R F m lam Q
        +
      ENNReal.ofReal (lam * R.bregman F m Q Q') := by
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure h.1)
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ')
  obtain ⟨d, -, hd, -⟩ := (ClassInvariantLaw.IsMember.exists_density h.1)
  obtain ⟨d', -, hd', -⟩ := (ClassInvariantLaw.IsMember.exists_density
      hQ')
  have hid := h.discreteRelEntropy_add_pairing hF hm Q'
  have hς : ∀ τ, staleness P cls R F Q m (cls τ) ≠ ⊤ := fun τ =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (staleness_le_bound P cls R hF Q m (cls τ))
  have hfin : ∀ (μ : Measure T) [IsProbabilityMeasure μ],
      ∑' τ, μ {τ} * staleness P cls R F Q m (cls τ) ≠ ⊤ := fun μ _ =>
    ne_top_of_le_ne_top (b := ∑' τ, μ {τ} * ENNReal.ofReal (R.bound F m))
      (by rw [ENNReal.tsum_mul_right, ProbabilityTheory.Occupancy.tsum_measure_singleton μ, one_mul]
          exact ENNReal.ofReal_ne_top)
      (ENNReal.tsum_le_tsum fun τ => by
        gcongr
        exact staleness_le_bound P cls R hF Q m (cls τ))
  have hreal : ∀ (μ : Measure T) [IsProbabilityMeasure μ] {e : ι → ℝ≥0∞},
      (∀ τ, μ {τ} = e (cls τ) * P {τ}) →
      (∑' τ, μ {τ} * staleness P cls R F Q m (cls τ)).toReal =
        ∑' τ, (μ {τ}).toReal * R.grad F m τ (Q {τ}).toReal := fun μ _ e he => by
    rw [tsum_toReal_mul_grad_eq P cls R hF Q m he,
      ENNReal.tsum_toReal_eq fun τ => ENNReal.mul_ne_top (measure_ne_top _ _) (hς τ)]
    simp only [ENNReal.toReal_mul]
  have hsg : ∀ (μ : Measure T) [IsProbabilityMeasure μ],
      Summable fun τ => (μ {τ}).toReal * R.grad F m τ (Q {τ}).toReal := fun μ _ =>
    ((R.summable_gradient_mul (isLawProfile_lawProfile hF) m Q μ).congr fun τ => by
      rw [mul_comm]; rfl)
  set S := ∑' τ, Q {τ} * staleness P cls R F Q m (cls τ) with hS
  set S' := ∑' τ, Q' {τ} * staleness P cls R F Q m (cls τ) with hS'
  have hdiff : ∑' τ, R.grad F m τ (Q {τ}).toReal * ((Q' {τ}).toReal - (Q {τ}).toReal) =
      S'.toReal - S.toReal := by
    rw [hreal Q hd, hreal Q' hd', ← (hsg Q').tsum_sub (hsg Q)]
    exact tsum_congr fun τ => by ring
  have hB0 := R.bregman_nonneg hF m Q Q'
  have hr := R.perDraw_ne_top (F := F) Q hm
  have hr' := R.perDraw_ne_top (F := F) Q' hm
  have key : R.perDraw F Q' m + S = R.perDraw F Q m + ENNReal.ofReal (R.bregman F m Q Q') + S' := by
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨hr', hfin Q⟩)
      (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hr, ENNReal.ofReal_ne_top⟩, hfin Q'⟩),
      ENNReal.toReal_add hr' (hfin Q), ENNReal.toReal_add (ENNReal.add_ne_top.2
        ⟨hr, ENNReal.ofReal_ne_top⟩) (hfin Q'), ENNReal.toReal_add hr ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hB0, R.toReal_perDraw_eq_add_bregman hF hm Q Q', hdiff]
    ring
  refine (ENNReal.add_left_inj (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := lam)) (hfin Q'))).1 ?_
  rw [lagrangian_eq, lagrangian_eq, ENNReal.ofReal_mul (NNReal.coe_nonneg lam),
    ENNReal.ofReal_coe_nnreal]
  calc InformationTheory.discreteRelEntropy Q' P + lam * R.perDraw F Q' m + lam * S'
      = (InformationTheory.discreteRelEntropy Q' P + lam * S') + lam * R.perDraw F Q' m := by ring
    _ = InformationTheory.discreteRelEntropy Q' Q + InformationTheory.discreteRelEntropy Q P + lam
        * (R.perDraw F Q' m + S) := by
        rw [hid]; ring
    _ = InformationTheory.discreteRelEntropy Q' Q + InformationTheory.discreteRelEntropy Q P +
          lam * (R.perDraw F Q m + ENNReal.ofReal (R.bregman F m Q Q') + S') := by rw [key]
    _ = _ := by ring

/-- **The Pythagorean inequality of the ramp**: the minimiser lies below every member of the family
by at least their relative entropy, `KL(Q' ‖ Q) + L_λ(Q) ≤ L_λ(Q')` for the minimiser `Q` and a
member `Q'`, `L_λ` the penalised objective at strength `λ`, over a probability base and a history of
probability laws at a stage of at least one draw. -/
theorem IsMinimizer.discreteRelEntropy_add_lagrangian_le
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) {Q : Measure T}
    (h : IsMinimizer P cls R F m lam Q) {Q' : Measure T} (hQ' : ClassInvariantLaw.IsMember P cls Q')
        :
    InformationTheory.discreteRelEntropy Q' Q + lagrangian P R F m lam Q ≤ lagrangian P R F m lam Q'
        := by
  rw [h.lagrangian_eq_add_bregman hF hm hQ']
  exact le_self_add

/-- **Moving the ramp by a bounded ratio costs little**: if a probability law `Q'` has
`e^{−t}·Q{τ} ≤ Q'{τ} ≤ e^t·Q{τ}` against the minimiser `Q`, then
`L_λ(Q') ≤ L_λ(Q) + t + 2λΛ(e^t − 1)`, `L_λ` the penalised objective at strength `λ` and `Λ` the
gradient bound of the stage, over a probability base and a history of probability laws at a stage of
at least one draw. The relative entropy moves by at most
`KL(Q' ‖ Q) + λΛ‖Q' − Q‖₁ ≤ t + λΛ(e^t − 1)` (the three-point identity, the staleness at most `Λ`)
and the per-draw reading by at most `Λ‖Q' − Q‖₁ ≤ Λ(e^t − 1)`. -/
theorem IsMinimizer.lagrangian_le_of_density_bounds
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) {Q : Measure T}
    (h : IsMinimizer P cls R F m lam Q) (Q' : Measure T) [IsProbabilityMeasure Q'] {t : ℝ}
    (hb : ∀ τ, ENNReal.ofReal (Real.exp (-t)) * Q {τ} ≤ Q' {τ} ∧
      Q' {τ} ≤ ENNReal.ofReal (Real.exp t) * Q {τ}) :
    lagrangian P R F m lam Q' ≤
      lagrangian P R F m lam Q + ENNReal.ofReal (t + 2 * lam * R.bound F m * (Real.exp t - 1)) := by
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure h.1)
  have ht : 0 ≤ t := InformationTheory.nonneg_of_le_mul_exp Q Q' fun τ => (hb τ).2
  have : Nonempty T := nonempty_of_isProbabilityMeasure Q'
  have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (isLawProfile_lawProfile hF) m
  have hid := h.discreteRelEntropy_add_pairing hF hm Q'
  have hr := R.perDraw_le_add_tsum_abs hF hm Q Q'
  set Λ' := ENNReal.ofReal (R.bound F m) with hΛ'
  set D := ∑' τ, ENNReal.ofReal |(Q' {τ}).toReal - (Q {τ}).toReal| with hDdef
  set S := ∑' τ, Q {τ} * staleness P cls R F Q m (cls τ) with hS
  set S' := ∑' τ, Q' {τ} * staleness P cls R F Q m (cls τ) with hS'
  have hS'fin : S' ≠ ⊤ :=
    ne_top_of_le_ne_top (b := ∑' τ, Q' {τ} * Λ')
      (by rw [ENNReal.tsum_mul_right, ProbabilityTheory.Occupancy.tsum_measure_singleton Q',
          one_mul]
          exact ENNReal.ofReal_ne_top)
      (ENNReal.tsum_le_tsum fun τ => by
        gcongr
        exact staleness_le_bound P cls R hF Q m (cls τ))
  have hD := InformationTheory.tsum_ofReal_abs_sub_le Q Q' hb
  have hSle : S ≤ S' + Λ' * D := by
    rw [hS, hS', hDdef, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    have h1 := InformationTheory.measure_singleton_mul_le_add (Q := Q) (Q' := Q') (g := 1) le_rfl τ
    simp only [mul_one] at h1
    have hsb := staleness_le_bound P cls R hF Q m (cls τ)
    calc Q {τ} * staleness P cls R F Q m (cls τ)
        ≤ (Q' {τ} + ENNReal.ofReal |(Q' {τ}).toReal - (Q {τ}).toReal|) *
            staleness P cls R F Q m (cls τ) := by gcongr
      _ = Q' {τ} * staleness P cls R F Q m (cls τ) +
            ENNReal.ofReal |(Q' {τ}).toReal - (Q {τ}).toReal| *
              staleness P cls R F Q m (cls τ) := add_mul _ _ _
      _ ≤ _ := by
          rw [mul_comm Λ']
          gcongr
  have hK := InformationTheory.discreteRelEntropy_le_of_le_mul_exp Q Q' (fun τ => (hb τ).2)
  have hKP : InformationTheory.discreteRelEntropy Q' P ≤
      ENNReal.ofReal t + InformationTheory.discreteRelEntropy Q P + lam * (Λ' * D) := by
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := lam)) hS'fin)).1 ?_
    calc InformationTheory.discreteRelEntropy Q' P + lam * S'
        = InformationTheory.discreteRelEntropy Q' Q + (InformationTheory.discreteRelEntropy Q P
            + lam * S) := hid
      _ ≤ ENNReal.ofReal t + (InformationTheory.discreteRelEntropy Q P + lam * (S' + Λ' * D)) := by
          gcongr
      _ = ENNReal.ofReal t + InformationTheory.discreteRelEntropy Q P + lam * (Λ' * D) + lam * S'
          := by ring
  have het : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have hsplit : ENNReal.ofReal (t + 2 * lam * R.bound F m * (Real.exp t - 1)) =
      ENNReal.ofReal t + 2 * lam * (Λ' * ENNReal.ofReal (Real.exp t - 1)) := by
    rw [ENNReal.ofReal_add ht (by positivity), show (2 : ℝ) * lam * R.bound F m *
      (Real.exp t - 1) = 2 * lam * (R.bound F m * (Real.exp t - 1)) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul hΛ]
  rw [hsplit, lagrangian_eq, lagrangian_eq]
  calc InformationTheory.discreteRelEntropy Q' P + lam * R.perDraw F Q' m
      ≤ (ENNReal.ofReal t + InformationTheory.discreteRelEntropy Q P + lam * (Λ' * D)) +
          lam * (R.perDraw F Q m + Λ' * D) := by gcongr
    _ = InformationTheory.discreteRelEntropy Q P + lam * R.perDraw F Q m +
          (ENNReal.ofReal t + 2 * lam * (Λ' * D)) := by ring
    _ ≤ InformationTheory.discreteRelEntropy Q P + lam * R.perDraw F Q m +
          (ENNReal.ofReal t + 2 * lam * (Λ' * ENNReal.ofReal (Real.exp t - 1))) := by gcongr

end Minimizer

end Ramp

end PricedGrammars
