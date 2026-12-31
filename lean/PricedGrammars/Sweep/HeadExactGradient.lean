/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.HeavyHeadMeasure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Sweep.Ramp.RampRepeatConvexity

/-!
# The per-derivation gradient of the head-exact reading

At a finite head `H` the head-exact total of a run scores an outcome `τ` of the head by its
expected repeats and an outcome off the head by its expected coinciding pairs
(`Ramp.headExactTotal`). This file names the per-derivation gradient of that total,
`ℛ′_τ`: the exact measure's gradient `Ramp.exactGradient` on the head and the collision
measure's `Ramp.collisionGradient` off it, read at the outcome's mass profile, the
stage's draws `m` and the candidate mass `q`. It proves that a stage adds `m Σ_τ ∫_0^{Q(τ)} ℛ′_τ`
to the total, and the shape conditions of the gradient.

## Main definitions

* `Ramp.headExactGradient` — the per-derivation gradient at a finite head.

## Main results

* `Ramp.headExactTotal_cons` — over a profile of probability laws `p` and a probability
  law `Q`, adding a stage of `m` draws from `Q` adds `m Σ_τ ∫_0^{Q(τ)} ℛ′_τ` to the head-exact
  total, at a fixed head.
* `Ramp.exists_repeatMeasure_gradient_eq` — for a fixed outcome, the gradient is the
  gradient of a repeat measure (the exact measure or the collision measure) on any countable
  type with measurable singletons.
* `Ramp.convexOn_integral_headExactGradient` — over masses at most one,
  `q ↦ ∫_0^q ℛ′_τ` is convex on `[0, 1]`.
* `Ramp.continuous_headExactGradient`, `monotoneOn_headExactGradient`, `headExactGradient_nonneg`,
  `headExactGradient_pos` (at least two draws, `q > 0`), `headExactGradient_le_max` (bound
  `max 1 (collisionGradBound p m)` over a profile of probability laws), `headExactGradient_zero_le`
  (at most the history's expected hits at `q = 0`), `headExactGradient_sub_le` (slope at most
  `m − 1`) — over masses at most one where stated.
* `Ramp.integral_headExactGradient_nonneg`, `tsum_integral_headExactGradient_nonneg` — the term of
  one outcome, over masses at most one, and the stage part at a head, over probability laws, are
  nonnegative.

## Modeling decisions

* **The head is an argument.** The gradient is defined at a fixed finite head; how a head is built
  along the stages (`Ramp.stageReadHead`) is not part of the definition.
* **Values.** Masses are in `ℝ≥0∞` as a measure's point masses are; the gradient, its integrals and
  the totals are in `ℝ`, as the repeat-measure gradients are.
* **The gradient does not depend on the outcome type.** It reads only a mass profile, so the
  shape conditions are obtained from the fields of `Ramp.exactMeasure` and
  `Ramp.collisionMeasure` at an auxiliary countable type.
* **Laws read as generated.** Every law here is an input; nothing in this file produces or edits a
  law.

## Scope

The head-exact reading is NOT shown to be a `RepeatMeasure`: the stage formula
`headExactTotal_cons` holds at a fixed head, while a head built from the stages depends on their
order. The gradient bound `max 1 (collisionGradBound p m)` is one-sided and not shown to be
sharp. The stage formula and the bounds hold over probability laws (masses at most one); no
statement is made for other measures.

## Tags

head-exact reading, exact measure, collision measure, per-derivation gradient, convexity
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

section SoftmaxVisitation

variable {T : Type*} [DecidableEq T]

/-- **The per-derivation gradient of the head-exact reading** at a finite head `H`: the exact
measure's gradient `exactGradient` on the head and the collision measure's `collisionGradient`
off it, read at the derivation's mass profile `h`, the stage's draws `m` and the candidate mass
`q`. -/
noncomputable def headExactGradient (H : Finset T) (τ : T) (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ)
    (q : ℝ) : ℝ :=
  if τ ∈ H then exactGradient h m q else collisionGradient h m q

variable (H : Finset T) (τ : T)

/-- **The head-exact per-derivation gradient is a repeat measure's gradient**: on any countable type
with measurable singletons, the exact measure's on the head and the collision measure's off it. -/
theorem exists_repeatMeasure_gradient_eq (S : Type*) [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S] :
    ∃ R : RepeatMeasure S, R.gradient = headExactGradient H τ := by
  by_cases hτ : τ ∈ H
  · exact ⟨exactMeasure, by funext h m q; simp [headExactGradient, hτ, exactMeasure]⟩
  · exact ⟨collisionMeasure, by funext h m q; simp [headExactGradient, hτ, collisionMeasure]⟩

/-- The head-exact per-derivation gradient is continuous in the candidate mass. -/
theorem continuous_headExactGradient (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) :
    Continuous (headExactGradient H τ h m) := by
  unfold headExactGradient
  by_cases hτ : τ ∈ H
  · simpa [hτ] using continuous_exactGradient h m
  · simpa [hτ] using continuous_collisionGradient h m

/-- The head-exact per-derivation gradient is nondecreasing on `[0, 1]`, over masses at most one. -/
theorem monotoneOn_headExactGradient {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) (m : ℕ) :
    MonotoneOn (headExactGradient H τ h m) (Set.Icc 0 1) := by
  obtain ⟨R, hR⟩ := exists_repeatMeasure_gradient_eq H τ ℕ
  rw [← hR]
  exact R.monotoneOn_gradient h m hh

/-- The head-exact per-derivation gradient is nonnegative on `[0, 1]`, over masses at most one. -/
theorem headExactGradient_nonneg {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) (m : ℕ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ headExactGradient H τ h m q := by
  obtain ⟨R, hR⟩ := exists_repeatMeasure_gradient_eq H τ ℕ
  rw [← hR]
  exact R.gradient_nonneg h m q hh hq0 hq1

/-- The head-exact per-derivation gradient is positive at a candidate mass in `(0, 1]` when the
stage has at least two draws, over masses at most one. -/
theorem headExactGradient_pos {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) {m : ℕ}
    (hm : 2 ≤ m) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) : 0 < headExactGradient H τ h m q := by
  obtain ⟨R, hR⟩ := exists_repeatMeasure_gradient_eq H τ ℕ
  rw [← hR]
  exact R.gradient_pos h m q hh hm hq0 hq1

/-- **The history's union bound**: at mass `0` the head-exact per-derivation gradient is at most the
history's expected hits, over masses at most one. -/
theorem headExactGradient_zero_le {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) (m : ℕ) :
    headExactGradient H τ h m 0 ≤ profileHits h := by
  obtain ⟨R, hR⟩ := exists_repeatMeasure_gradient_eq H τ ℕ
  rw [← hR]
  exact R.gradient_zero_le h m hh

/-- **Curvature**: the slope of the head-exact per-derivation gradient on `[0, 1]`, at a stage of
`m` draws, is at most `m − 1` (truncated), over masses at most one. -/
theorem headExactGradient_sub_le {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h) (m : ℕ)
    {q q' : ℝ} (hq0 : 0 ≤ q) (hqq' : q ≤ q') (hq'1 : q' ≤ 1) :
    headExactGradient H τ h m q' - headExactGradient H τ h m q ≤ ((m - 1 : ℕ) : ℝ) * (q' - q) := by
  obtain ⟨R, hR⟩ := exists_repeatMeasure_gradient_eq H τ ℕ
  rw [← hR]
  exact R.gradient_sub_le h m q q' hh hq0 hqq' hq'1

/-- The integral of the head-exact per-derivation gradient over `[0, q]`, `q ∈ [0, 1]`, is
nonnegative, over masses at most one. -/
theorem integral_headExactGradient_nonneg {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h)
    (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ ∫ u in (0 : ℝ)..q, headExactGradient H τ h m u :=
  intervalIntegral.integral_nonneg hq0 fun _ hu =>
    headExactGradient_nonneg H τ hh m hu.1 (hu.2.trans hq1)

/-- **The separable term is convex**: over masses at most one, `q ↦ ∫_0^q ℛ′_τ` is convex on
`[0, 1]`, `ℛ′_τ` the head-exact per-derivation gradient at the outcome `τ`. -/
theorem convexOn_integral_headExactGradient {h : Multiset (ℝ≥0∞ × ℕ)} (hh : IsMassProfile h)
    (m : ℕ) :
    ConvexOn ℝ (Set.Icc 0 1) fun q : ℝ => ∫ u in (0 : ℝ)..q, headExactGradient H τ h m u := by
  obtain ⟨R, hR⟩ := exists_repeatMeasure_gradient_eq H τ ℕ
  rw [← hR]
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have ha1 : a.toNNReal ≤ 1 := Real.toNNReal_le_one.2 (by linarith)
  have key := R.integral_gradient_mix_le hh m hx.1 hx.2 hy.1 hy.2 ha1
  have hb' : ((1 - a.toNNReal : ℝ≥0) : ℝ) = b := by
    rw [NNReal.coe_sub ha1, NNReal.coe_one, Real.coe_toNNReal a ha]
    linarith
  rw [hb', Real.coe_toNNReal a ha] at key
  simpa only [smul_eq_mul] using key

end SoftmaxVisitation

section Total

variable {T : Type*} [MeasurableSpace T] [DecidableEq T] (H : Finset T)

/-- **The gradient bound**: over a profile `p` of probability laws and at a stage of `m` draws, the
head-exact per-derivation gradient at the profile's mass profile is at most
`max 1 (collisionGradBound p m)` on `[0, 1]` (the exact gradient is at most one, the collision
gradient at most the run's other draws). -/
theorem headExactGradient_le_max {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (m : ℕ)
    (τ : T) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    headExactGradient H τ (massProfile p τ) m q ≤ max 1 (collisionGradBound p m) := by
  unfold headExactGradient
  split_ifs
  · exact (exactGradient_le_one _ m hq0 hq1).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h1 := profileHits_le (hp.isMassProfile τ)
    have hm : (massProfile p τ).map Prod.snd = p.map Prod.snd := by
      simp [massProfile, Multiset.map_map]
    rw [hm] at h1
    have := mul_le_mul_of_nonneg_left hq1 (Nat.cast_nonneg (m - 1) : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ))
    simp only [collisionGradient, collisionGradBound]
    linarith

/-- **The stage part at a head is nonnegative**: over a profile of probability laws and against a
probability law `Q`, `0 ≤ Σ_τ ∫_0^{Q(τ)} ℛ′_τ`, `ℛ′_τ` the head-exact per-derivation gradient at the
profile's masses on `τ`. -/
theorem tsum_integral_headExactGradient_nonneg {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p)
    (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ) :
    0 ≤ ∑' τ, ∫ u in (0 : ℝ)..(Q {τ}).toReal, headExactGradient H τ (massProfile p τ) m u :=
  tsum_nonneg fun τ => integral_headExactGradient_nonneg H τ (hp.isMassProfile τ) m
    ENNReal.toReal_nonneg (RepeatMeasure.toReal_measure_singleton_le_one Q τ)

variable [MeasurableSingletonClass T] [Countable T]

/-- **The separable form of a stage**: over a profile of probability laws `p`, adding a stage of `m`
draws from a probability law `Q` adds `m Σ_τ ∫_0^{Q(τ)} ℛ′_τ` to the head-exact total at a fixed
head, `ℛ′_τ` the head-exact per-derivation gradient at the mass profile of `p` at `τ`. -/
theorem headExactTotal_cons {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p)
    (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ) :
    headExactTotal H ((Q, m) ::ₘ p) =
      headExactTotal H p + m * ∑' τ, ∫ u in (0 : ℝ)..(Q {τ}).toReal,
        headExactGradient H τ (massProfile p τ) m u := by
  have hpt : ∀ τ, (if τ ∈ H then repeatMass (massProfile ((Q, m) ::ₘ p) τ)
      else pairMass (massProfile ((Q, m) ::ₘ p) τ)) =
      (if τ ∈ H then repeatMass (massProfile p τ) else pairMass (massProfile p τ)) +
        m * ∫ u in (0 : ℝ)..(Q {τ}).toReal, headExactGradient H τ (massProfile p τ) m u := by
    intro τ
    have hmp : massProfile ((Q, m) ::ₘ p) τ = (Q {τ}, m) ::ₘ massProfile p τ := by
      simp [massProfile]
    rw [hmp]
    by_cases hτ : τ ∈ H
    · simp only [headExactGradient, hτ, if_true]
      rw [natCast_mul_integral_exactGradient, repeatMass, repeatMass, profileHits_cons,
        profileMiss_cons, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      ring
    · simp only [headExactGradient, hτ, if_false]
      rw [integral_collisionGradient, pairMass_cons]
      linear_combination -((Q {τ}).toReal ^ 2 / 2) * natCast_mul_natCast_sub_one m
  have hs := (summable_headExactTerm H (hp.cons Q m)).sub (summable_headExactTerm H hp)
  have hs' : Summable fun τ => (m : ℝ) *
      ∫ u in (0 : ℝ)..(Q {τ}).toReal, headExactGradient H τ (massProfile p τ) m u :=
    hs.congr fun τ => by rw [hpt τ]; ring
  rw [headExactTotal_eq_tsum H (hp.cons Q m), headExactTotal_eq_tsum H hp, ← tsum_mul_left,
    ← Summable.tsum_add (summable_headExactTerm H hp) hs']
  exact tsum_congr hpt

end Total

end Ramp

end PricedGrammars
