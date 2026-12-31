/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.ExactRepeatMeasure
import PricedGrammars.Sweep.CollisionRepeatMeasure
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon

/-!
# The kept-draw measure: a repeat measure of gradient bound `Λ`

Let every draw of a run be kept with probability `1/Λ`, `Λ ≥ 1`, independently, and let the run be
charged `Λ²` times the expected repeats among the kept draws. This is a repeat measure: the
*kept-draw measure* at `Λ`. Its gradient is `Λ (1 − Π_i (1 − μ_i(τ)/Λ)^{n_i} (1 − q/Λ)^{m − 1})`:
near `Λ` for a derivation drawn many times, at least the exact measure's on `[0, 1]` over masses at
most one, and its gradient bound is `Λ`. A stage is charged for its heavy outcomes at the rate `Λ`,
where the exact measure charges them at the rate one.

## Main results

* `PricedGrammars.Ramp.keptDrawMeasure` — the repeat measure;
  `PricedGrammars.Ramp.bound_keptDrawMeasure` — its gradient bound is `Λ`.
* `PricedGrammars.Ramp.keptDrawMeasure_heavy_le_mul_stagePart` — a stage of `m` draws from a
  probability law `Q` is charged, for `X ≥ 0`, at least `Λ (m − Λ X) y`, `y` the mass `Q` puts on
  its outcomes heavier than `1/X`.
* `PricedGrammars.Ramp.exactGradient_le_keptDrawGradient` — on `[0, 1]`, over masses at most one,
  the exact gradient is at most the gradient here.

## Modeling decisions

* **The kept mass profile** `PricedGrammars.Ramp.keptProfile` multiplies every mass by `1/Λ`. The
  gradient is `Λ` times the exact gradient at the kept profile and the mass `q/Λ`, so its stage part
  is `Λ²` times an exact stage part.
* **The run total** is `Λ²` times the sum over the outcomes of `h − 1 + Π_i (1 − a_i/Λ)^{n_i}`, `h`
  the expected kept draws of the outcome and `a_i` its masses at the stages.

## Scope

The total is defined by its formula; no random choice of kept draws is constructed. Nothing is
claimed on a certified reading of this measure.

## Tags

repeat measure, expected repeats, gradient bound, heavy outcome, stage part
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open Occupancy

/-! ### The kept profile and gradient -/

/-- **The kept mass profile**: every mass times `1/Λ` (times `0` when `Λ ≤ 0`). -/
noncomputable def keptProfile (Λ : ℝ) (h : Multiset (ℝ≥0∞ × ℕ)) : Multiset (ℝ≥0∞ × ℕ) :=
  h.map fun x => (ENNReal.ofReal (1 / Λ) * x.1, x.2)

/-- **The kept-draw gradient** `Λ (1 − Π_i (1 − a_i/Λ)^{n_i} (1 − q/Λ)^{m − 1})` for `Λ > 0`, read
at a mass profile `(a_i, n_i)`, a stage of `m` draws and a candidate mass `q`; the differences
`1 − a_i/Λ` and `m − 1` are truncated at `0`. -/
noncomputable def keptDrawGradient (Λ : ℝ) (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) (q : ℝ) : ℝ :=
  Λ * exactGradient (keptProfile Λ h) m (q / Λ)

theorem keptProfile_cons (Λ : ℝ) (x : ℝ≥0∞ × ℕ) (h : Multiset (ℝ≥0∞ × ℕ)) :
    keptProfile Λ (x ::ₘ h) = (ENNReal.ofReal (1 / Λ) * x.1, x.2) ::ₘ keptProfile Λ h := by
  simp [keptProfile]

/-- For `Λ ≥ 1`, the kept profile of a mass profile of masses at most one has masses at most one. -/
theorem isMassProfile_keptProfile {Λ : ℝ} (hΛ : 1 ≤ Λ) {h : Multiset (ℝ≥0∞ × ℕ)}
    (hh : IsMassProfile h) : IsMassProfile (keptProfile Λ h) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  exact mul_le_one' (ENNReal.ofReal_le_one.2 (by rw [div_le_one (by linarith)]; exact hΛ)) (hh y hy)

/-- For `Λ ≥ 1`, the expected hits of the kept profile are those of the mass profile divided by `Λ`.
-/
theorem profileHits_keptProfile {Λ : ℝ} (hΛ : 1 ≤ Λ) (h : Multiset (ℝ≥0∞ × ℕ)) :
    profileHits (keptProfile Λ h) = profileHits h / Λ := by
  induction h using Multiset.induction_on with
  | empty => simp [keptProfile, profileHits]
  | cons x h ih =>
    rw [keptProfile_cons, profileHits_cons, profileHits_cons, ih, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    ring

/-- One step of the comparison of miss probabilities: for `Λ ≥ 0`, `A' ≤ A ≤ 1`, `A ≤ Λ A'`,
`B' ≥ 0` and `B ≤ Λ B'`, `1 − (1 − A)(1 − B) ≤ Λ (1 − (1 − A')(1 − B'))`. -/
theorem one_sub_mul_le_of_le {Λ A A' B B' : ℝ} (hA : A ≤ Λ * A') (hB : B ≤ Λ * B')
    (hA' : A' ≤ A) (hB'0 : 0 ≤ B') (hΛ : 0 ≤ Λ) (hA1 : A ≤ 1) :
    1 - (1 - A) * (1 - B) ≤ Λ * (1 - (1 - A') * (1 - B')) := by
  have h1 : (1 - A) * B ≤ (1 - A) * (Λ * B') := mul_le_mul_of_nonneg_left hB (by linarith)
  have h2 : (1 - A) * (Λ * B') ≤ (1 - A') * (Λ * B') :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

/-- The comparison for the powers of one stage: with `Λ ≥ 1`, `a ∈ [0, 1]` and `n` draws,
`1 − (1 − a/Λ)^n ≤ 1 − (1 − a)^n ≤ Λ (1 − (1 − a/Λ)^n)`. -/
theorem one_sub_pow_kept {Λ : ℝ} (hΛ : 1 ≤ Λ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    1 - (1 - a / Λ) ^ n ≤ 1 - (1 - a) ^ n ∧ 1 - (1 - a) ^ n ≤ Λ * (1 - (1 - a / Λ) ^ n) := by
  have hΛ0 : 0 < Λ := by linarith
  have h1 : a / Λ ≤ a := div_le_self ha0 hΛ
  have h0 : 0 ≤ a / Λ := by positivity
  refine ⟨sub_le_sub_left (pow_le_pow_left₀ (by linarith) (by linarith) n) 1, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := one_sub_mul_le_of_le (Λ := Λ) (A := a) (A' := a / Λ) (by field_simp; exact le_rfl)
      ih h1 (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))) hΛ0.le ha1
    simpa only [sub_sub_cancel, pow_succ'] using h2

/-- **The comparison of miss probabilities**: with `Λ ≥ 1` and masses at most one, the hit
probability at the kept profile is at most the hit probability, which is at most `Λ` times it. -/
theorem one_sub_profileMiss_kept {Λ : ℝ} (hΛ : 1 ≤ Λ) {h : Multiset (ℝ≥0∞ × ℕ)}
    (hh : IsMassProfile h) :
    1 - (profileMiss (keptProfile Λ h)).toReal ≤ 1 - (profileMiss h).toReal ∧
      1 - (profileMiss h).toReal ≤ Λ * (1 - (profileMiss (keptProfile Λ h)).toReal) := by
  have hΛ0 : 0 < Λ := by linarith
  induction h using Multiset.induction_on with
  | empty => simp [keptProfile, profileMiss]
  | cons x h ih =>
    obtain ⟨ih1, ih2⟩ := ih fun y hy => hh y (Multiset.mem_cons_of_mem hy)
    have hx : x.1 ≤ 1 := hh x (Multiset.mem_cons_self _ _)
    have ha0 : 0 ≤ x.1.toReal := ENNReal.toReal_nonneg
    have ha1 : x.1.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
    have hθ : ENNReal.ofReal (1 / Λ) * x.1 ≤ 1 :=
      mul_le_one' (ENNReal.ofReal_le_one.2 (by rw [div_le_one hΛ0]; exact hΛ)) hx
    obtain ⟨p1, p2⟩ := one_sub_pow_kept hΛ ha0 ha1 x.2
    have e1 : (profileMiss (x ::ₘ h)).toReal =
        (1 - x.1.toReal) ^ x.2 * (profileMiss h).toReal := by
      rw [profileMiss_cons, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_sub_of_le hx ENNReal.one_ne_top, ENNReal.toReal_one]
    have e2 : (profileMiss (keptProfile Λ (x ::ₘ h))).toReal =
        (1 - x.1.toReal / Λ) ^ x.2 * (profileMiss (keptProfile Λ h)).toReal := by
      rw [keptProfile_cons, profileMiss_cons, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_sub_of_le hθ ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), one_div_mul_eq_div]
    have hP0 : 0 ≤ (1 - x.1.toReal) ^ x.2 := pow_nonneg (by linarith) _
    have hM1 := toReal_profileMiss_le_one (keptProfile Λ h)
    have hM0 : 0 ≤ (profileMiss (keptProfile Λ h)).toReal := ENNReal.toReal_nonneg
    rw [e1, e2]
    constructor
    · refine sub_le_sub_left ?_ 1
      exact mul_le_mul (by linarith) (by linarith) ENNReal.toReal_nonneg (hP0.trans (by linarith))
    · have h2 := one_sub_mul_le_of_le p2 ih2 p1 (by linarith) hΛ0.le (by linarith)
      simpa only [sub_sub_cancel] using h2

/-- **The exact gradient is at most the kept-draw gradient** on `[0, 1]`, for `Λ ≥ 1` and over
masses at most one. -/
theorem exactGradient_le_keptDrawGradient {Λ : ℝ} (hΛ : 1 ≤ Λ) {h : Multiset (ℝ≥0∞ × ℕ)}
    (hh : IsMassProfile h) (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    exactGradient h m q ≤ keptDrawGradient Λ h m q := by
  obtain ⟨i1, i2⟩ := one_sub_profileMiss_kept hΛ hh
  obtain ⟨p1, p2⟩ := one_sub_pow_kept hΛ hq0 hq1 (m - 1)
  have hq' : q / Λ ≤ 1 := (div_le_self hq0 hΛ).trans hq1
  have hq0' : 0 ≤ q / Λ := by positivity
  have h2 := one_sub_mul_le_of_le i2 p2 i1
    (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))) (by linarith)
    (by have : 0 ≤ (profileMiss h).toReal := ENNReal.toReal_nonneg; linarith)
  simpa only [sub_sub_cancel, exactGradient, keptDrawGradient] using h2

theorem continuous_keptDrawGradient (Λ : ℝ) (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) :
    Continuous (keptDrawGradient Λ h m) :=
  continuous_const.mul ((continuous_exactGradient _ m).comp (continuous_id.div_const Λ))

/-- For `Λ ≥ 1`, the integral of the kept-draw gradient from `0` to `q` is `Λ²` times the integral
of the exact gradient of the kept profile from `0` to `q/Λ`. -/
theorem integral_keptDrawGradient {Λ : ℝ} (hΛ : 1 ≤ Λ) (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) (q : ℝ) :
    ∫ u in (0 : ℝ)..q, keptDrawGradient Λ h m u =
      Λ ^ 2 * ∫ u in (0 : ℝ)..(q / Λ), exactGradient (keptProfile Λ h) m u := by
  simp only [keptDrawGradient]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (f := fun u => exactGradient (keptProfile Λ h) m u)
      (by linarith : Λ ≠ 0), zero_div, smul_eq_mul]
  ring

/-- For `Λ ≥ 1`, the kept-draw gradient is nonnegative and at most `Λ` on `[0, 1]`. -/
theorem keptDrawGradient_mem {Λ : ℝ} (hΛ : 1 ≤ Λ) (h : Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ keptDrawGradient Λ h m q ∧ keptDrawGradient Λ h m q ≤ Λ := by
  have hq' : q / Λ ≤ 1 := (div_le_self hq0 hΛ).trans hq1
  have hq0' : 0 ≤ q / Λ := by positivity
  exact ⟨mul_nonneg (by linarith) (exactGradient_nonneg _ m hq0' hq'),
    mul_le_of_le_one_right (by linarith) (exactGradient_le_one _ m hq0' hq')⟩

/-! ### The run total -/

/-- The kept repeats at an outcome, `h − 1 + Π_i (1 − a_i/Λ)^{n_i}`, `h` its expected kept draws,
for `Λ > 0` and `n_i` draws of mass `a_i` at the stages (`1 − a_i/Λ` truncated at `0`). -/
noncomputable def keptRepeats (Λ : ℝ) (h : Multiset (ℝ≥0∞ × ℕ)) : ℝ :=
  profileHits (keptProfile Λ h) - (1 - (profileMiss (keptProfile Λ h)).toReal)

/-- For `Λ ≥ 1`, adding a stage of `m` draws of mass `a ≤ 1` to a mass profile adds to its kept
repeats `m` times the integral of the exact gradient of the kept profile up to `a/Λ`. -/
theorem keptRepeats_cons {Λ : ℝ} (hΛ : 1 ≤ Λ) {a : ℝ≥0∞} (ha : a ≤ 1) (m : ℕ)
    (h : Multiset (ℝ≥0∞ × ℕ)) :
    keptRepeats Λ ((a, m) ::ₘ h) = keptRepeats Λ h +
      m * ∫ u in (0 : ℝ)..(a.toReal / Λ), exactGradient (keptProfile Λ h) m u := by
  have hΛ0 : 0 < Λ := by linarith
  have hθ : ENNReal.ofReal (1 / Λ) * a ≤ 1 :=
    mul_le_one' (ENNReal.ofReal_le_one.2 (by rw [div_le_one hΛ0]; exact hΛ)) ha
  rw [natCast_mul_integral_exactGradient, keptRepeats, keptRepeats, keptProfile_cons,
    profileHits_cons, profileMiss_cons]
  dsimp only
  rw [ENNReal.toReal_mul (a := (1 - ENNReal.ofReal (1 / Λ) * a) ^ m), ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le hθ ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), one_div_mul_eq_div]
  ring

variable {T : Type*} [MeasurableSpace T]

/-- **The kept-draw run total**: `Λ²` times the kept repeats, summed over the outcomes (`0` if the
sum diverges). -/
noncomputable def keptDrawTotal (Λ : ℝ) (p : Multiset (Measure T × ℕ)) : ℝ :=
  Λ ^ 2 * ∑' τ, keptRepeats Λ (massProfile p τ)

variable [MeasurableSingletonClass T] [Countable T]

theorem summable_keptRepeats {Λ : ℝ} (hΛ : 1 ≤ Λ) {p : Multiset (Measure T × ℕ)}
    (hp : IsLawProfile p) : Summable fun τ => keptRepeats Λ (massProfile p τ) := by
  refine Summable.of_nonneg_of_le (fun τ => ?_) (fun τ => ?_)
    ((summable_profileHits hp).div_const Λ)
  · exact sub_nonneg.2 (one_sub_toReal_profileMiss_le
      (isMassProfile_keptProfile hΛ (hp.isMassProfile τ)))
  · rw [keptRepeats, profileHits_keptProfile hΛ]
    have := toReal_profileMiss_le_one (keptProfile Λ (massProfile p τ))
    linarith

theorem summable_integral_keptDrawGradient {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (g : T → Multiset (ℝ≥0∞ × ℕ)) (m : ℕ) (Q : Measure T) [IsProbabilityMeasure Q] :
    Summable fun τ => ∫ u in (0 : ℝ)..(Q {τ}).toReal, keptDrawGradient Λ (g τ) m u := by
  refine Summable.of_nonneg_of_le (fun τ => ?_) (fun τ => ?_)
    ((RepeatPenalty.hasSum_toReal_measure_singleton Q).summable.mul_left Λ)
  · exact intervalIntegral.integral_nonneg ENNReal.toReal_nonneg fun u hu =>
      (keptDrawGradient_mem hΛ _ m hu.1
        (hu.2.trans (RepeatMeasure.toReal_measure_singleton_le_one Q τ))).1
  · have := intervalIntegral.integral_mono_on (ENNReal.toReal_nonneg (a := Q {τ}))
      ((continuous_keptDrawGradient Λ (g τ) m).intervalIntegrable 0 _)
      (intervalIntegrable_const (μ := volume) (c := Λ)) fun u hu =>
        (keptDrawGradient_mem hΛ _ m hu.1
          (hu.2.trans (RepeatMeasure.toReal_measure_singleton_le_one Q τ))).2
    simpa [mul_comm] using this

/-- **Comparison of stage parts** through a pointwise comparison of continuous gradients: for
`Λ ≥ 1` and against a probability law, a continuous gradient whose stage part is a summable series,
and which at every outcome is on `[0, 1]` at most the kept-draw gradient, has a stage part at most
the kept-draw one. The two gradients may be read at different histories and draw counts. -/
theorem stagePartOf_le_stagePartOf_keptDrawGradient {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {g : Multiset (ℝ≥0∞ × ℕ) → ℕ → ℝ → ℝ}
    {p p' : Multiset (Measure T × ℕ)} {m m' : ℕ} (Q : Measure T) [IsProbabilityMeasure Q]
    (hg : ∀ h m, Continuous (g h m))
    (hs : Summable fun τ => ∫ u in (0 : ℝ)..(Q {τ}).toReal, g (massProfile p τ) m u)
    (hle : ∀ τ (u : ℝ), 0 ≤ u → u ≤ 1 →
      g (massProfile p τ) m u ≤ keptDrawGradient Λ (massProfile p' τ) m' u) :
    stagePartOf g p m Q ≤ stagePartOf (keptDrawGradient Λ) p' m' Q := by
  refine hs.tsum_le_tsum (fun τ => ?_) (summable_integral_keptDrawGradient hΛ _ m' Q)
  exact intervalIntegral.integral_mono_on ENNReal.toReal_nonneg
    ((hg _ m).intervalIntegrable _ _) ((continuous_keptDrawGradient _ _ m').intervalIntegrable _ _)
    fun u hu => hle τ u hu.1 (hu.2.trans (RepeatMeasure.toReal_measure_singleton_le_one Q τ))

/-- **Run consistency of the kept-draw total**: for `Λ ≥ 1`, adding a stage of `m` draws from a
probability law to a profile of probability laws adds `m` times the stage part of the kept-draw
gradient. -/
theorem keptDrawTotal_cons {Λ : ℝ} (hΛ : 1 ≤ Λ) {p : Multiset (Measure T × ℕ)}
    (hp : IsLawProfile p) (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ) :
    keptDrawTotal Λ ((Q, m) ::ₘ p) =
      keptDrawTotal Λ p + m * stagePartOf (keptDrawGradient Λ) p m Q := by
  have hs := (summable_integral_keptDrawGradient hΛ (fun τ => massProfile p τ) m Q).mul_left (m : ℝ)
  rw [keptDrawTotal, keptDrawTotal, stagePartOf, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_keptRepeats hΛ hp).mul_left (Λ ^ 2)).tsum_add hs]
  refine tsum_congr fun τ => ?_
  rw [massProfile, Multiset.map_cons, keptRepeats_cons hΛ prob_le_one,
    integral_keptDrawGradient hΛ, massProfile]
  ring

/-- For `Λ ≥ 1`, the expected repeats of a profile of probability laws are at most its kept-draw
total. -/
theorem profileRepeats_le_keptDrawTotal {Λ : ℝ} (hΛ : 1 ≤ Λ) {p : Multiset (Measure T × ℕ)}
    (hp : IsLawProfile p) : profileRepeats p ≤ keptDrawTotal Λ p := by
  induction p using Multiset.induction_on with
  | empty => simp [profileRepeats, keptDrawTotal, keptRepeats, massProfile, keptProfile,
      profileHits, profileMiss]
  | cons x p ih =>
    obtain ⟨Q, m⟩ := x
    have hQ : IsProbabilityMeasure Q := hp (Q, m) (Multiset.mem_cons_self _ _)
    have hp' : IsLawProfile p := fun y hy => hp y (Multiset.mem_cons_of_mem hy)
    rw [profileRepeats_cons hp' Q m, keptDrawTotal_cons hΛ hp' Q m]
    refine add_le_add (ih hp') (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact stagePartOf_le_stagePartOf_keptDrawGradient hΛ Q continuous_exactGradient
      (summable_integral_exactGradient _ m Q) fun τ u hu0 hu1 =>
        exactGradient_le_keptDrawGradient hΛ (hp'.isMassProfile τ) m hu0 hu1

/-! ### The repeat measure -/

/-- **The kept-draw measure at `Λ ≥ 1`**: every draw kept with probability `1/Λ`, the run charged
`Λ²` times the expected repeats among the kept draws. Its gradient is
`Λ (1 − Π_i (1 − μ_i(τ)/Λ)^{n_i} (1 − q/Λ)^{m − 1})` at a stage of `m` draws after `n_i` draws from
each law `μ_i` (`m − 1` truncated), its run total `keptDrawTotal` and its gradient bound `Λ`. -/
noncomputable def keptDrawMeasure (Λ : ℝ) (hΛ : 1 ≤ Λ) : RepeatMeasure T where
  gradient := keptDrawGradient Λ
  histTotal := keptDrawTotal Λ
  gradBound _ _ := Λ
  gradient_nonneg h m _ _ hq0 hq1 := (keptDrawGradient_mem hΛ h m hq0 hq1).1
  gradient_le_gradBound _ _ m _ _ hq0 hq1 := (keptDrawGradient_mem hΛ _ m hq0 hq1).2
  monotoneOn_gradient h m hh q hq q' hq' hqq' := by
    have hΛ0 : 0 < Λ := by linarith
    refine mul_le_mul_of_nonneg_left ((exactMeasure : RepeatMeasure T).monotoneOn_gradient _ m
      (isMassProfile_keptProfile hΛ hh) ?_ ?_ (div_le_div_of_nonneg_right hqq' hΛ0.le)) hΛ0.le
    · exact ⟨div_nonneg hq.1 hΛ0.le, (div_le_self hq.1 hΛ).trans hq.2⟩
    · exact ⟨div_nonneg hq'.1 hΛ0.le, (div_le_self hq'.1 hΛ).trans hq'.2⟩
  continuousOn_gradient h m := (continuous_keptDrawGradient Λ h m).continuousOn
  gradient_pos h m q hh hm hq0 hq1 :=
    ((exactMeasure : RepeatMeasure T).gradient_pos h m q hh hm hq0 hq1).trans_le
      (exactGradient_le_keptDrawGradient hΛ hh m hq0.le hq1)
  gradient_zero_le h m hh := by
    have hΛ0 : 0 < Λ := by linarith
    have h1 := (exactMeasure : RepeatMeasure T).gradient_zero_le _ m
      (isMassProfile_keptProfile hΛ hh)
    rw [profileHits_keptProfile hΛ, le_div_iff₀ hΛ0, mul_comm] at h1
    rw [keptDrawGradient, zero_div]
    exact h1
  gradient_sub_le h m q q' hh hq0 hqq' hq'1 := by
    have hΛ0 : 0 < Λ := by linarith
    have h1 := (exactMeasure : RepeatMeasure T).gradient_sub_le _ m (q / Λ) (q' / Λ)
      (isMassProfile_keptProfile hΛ hh) (div_nonneg hq0 hΛ0.le)
      (div_le_div_of_nonneg_right hqq' hΛ0.le)
      ((div_le_self (hq0.trans hqq') hΛ).trans hq'1)
    have h2 := mul_le_mul_of_nonneg_left h1 hΛ0.le
    have h3 : Λ * (((m - 1 : ℕ) : ℝ) * (q' / Λ - q / Λ)) = ((m - 1 : ℕ) : ℝ) * (q' - q) := by
      field_simp
    rw [h3, mul_sub] at h2
    exact h2
  histTotal_zero := by
    simp [keptDrawTotal, keptRepeats, massProfile, keptProfile, profileHits, profileMiss]
  histTotal_cons _ Q m hp _ := keptDrawTotal_cons hΛ hp Q m
  stagePart_le_cons p μ Q n m _ _ _ := by
    refine stagePartOf_le_stagePartOf_keptDrawGradient hΛ Q (continuous_keptDrawGradient Λ)
      (summable_integral_keptDrawGradient hΛ _ m Q) fun τ u hu0 hu1 => ?_
    have hu : u / Λ ≤ 1 := (div_le_self hu0 hΛ).trans hu1
    have hX : 0 ≤ (1 - u / Λ) ^ (m - 1) := pow_nonneg (by linarith) _
    have hD : (profileMiss (keptProfile Λ (massProfile ((μ, n) ::ₘ p) τ))).toReal ≤
        (profileMiss (keptProfile Λ (massProfile p τ))).toReal := by
      rw [massProfile, Multiset.map_cons, keptProfile_cons, profileMiss_cons, ENNReal.toReal_mul]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using pow_le_one₀ zero_le tsub_le_self))
    have := mul_le_mul_of_nonneg_right hD hX
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left this 1) (by linarith)
  stagePart_mono p Q m m' _ _ hmm' := by
    refine stagePartOf_le_stagePartOf_keptDrawGradient hΛ Q (continuous_keptDrawGradient Λ)
      (summable_integral_keptDrawGradient hΛ _ m Q) fun τ u hu0 hu1 => ?_
    have hu : u / Λ ≤ 1 := (div_le_self hu0 hΛ).trans hu1
    have hu' : 0 ≤ u / Λ := div_nonneg hu0 (by linarith)
    have h1 : (1 - u / Λ) ^ (m' - 1) ≤ (1 - u / Λ) ^ (m - 1) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    have := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := profileMiss
      (keptProfile Λ (massProfile p τ))))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left this 1) (by linarith)
  profileRepeats_le_histTotal _ hp := profileRepeats_le_keptDrawTotal hΛ hp

/-- **The gradient bound of the kept-draw measure at `Λ ≥ 1` is `Λ`.** -/
theorem bound_keptDrawMeasure {Λ : ℝ} (hΛ : 1 ≤ Λ) {κ : Type*} (F : DrawFamily T κ) (m : ℕ) :
    (keptDrawMeasure Λ hΛ : RepeatMeasure T).bound F m = Λ := rfl

/-- **The kept-draw measure charges heavy outcomes at the rate `Λ`.** For `Λ ≥ 1` and against any
history, a stage of `m` draws from a probability law `Q` has stage part times `m` at least
`Λ (m − Λ X) y`, `y` the mass `Q` puts on its outcomes heavier than `1/X`, `X ≥ 0`. -/
theorem keptDrawMeasure_heavy_le_mul_stagePart {Λ : ℝ} (hΛ : 1 ≤ Λ) {κ : Type*}
    (F : DrawFamily T κ) (m : ℕ) (Q : Measure T) [IsProbabilityMeasure Q] {X : ℝ} (hX0 : 0 ≤ X) :
    Λ * (m - Λ * X) * (Q {τ | 1 < ENNReal.ofReal X * Q {τ}}).toReal ≤
      m * (keptDrawMeasure Λ hΛ : RepeatMeasure T).stagePart F m Q := by
  classical
  have hΛ0 : 0 < Λ := by linarith
  set H : Set T := {τ | 1 < ENNReal.ofReal X * Q {τ}} with hH
  have hQs := RepeatPenalty.hasSum_toReal_measure_singleton Q
  have hind : HasSum (H.indicator fun τ => (Q {τ}).toReal) (Q H).toReal := by
    have h1 : Summable (H.indicator fun τ => (Q {τ}).toReal) := hQs.summable.indicator H
    have h2 : ∑' τ, H.indicator (fun τ => (Q {τ}).toReal) τ = (Q H).toReal := by
      rw [← Measure.tsum_indicator_apply_singleton Q H MeasurableSet.of_discrete,
        ENNReal.tsum_toReal_eq fun τ => ?_]
      · refine tsum_congr fun τ => ?_
        by_cases hτ : τ ∈ H <;> simp [hτ]
      · by_cases hτ : τ ∈ H <;> simp [hτ]
    exact h2 ▸ h1.hasSum
  have hs := (summable_integral_keptDrawGradient hΛ (fun τ => massProfile F.lawProfile τ) m
    Q).mul_left (m : ℝ)
  change _ ≤ m * ∑' τ, ∫ u in (0 : ℝ)..(Q {τ}).toReal,
    keptDrawGradient Λ (massProfile F.lawProfile τ) m u
  rw [← tsum_mul_left, ← (hind.mul_left (Λ * (m - Λ * X))).tsum_eq]
  refine (hind.mul_left _).summable.tsum_le_tsum (fun τ => ?_) hs
  set q := (Q {τ}).toReal with hq
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := RepeatMeasure.toReal_measure_singleton_le_one Q τ
  have hint0 : 0 ≤ ∫ u in (0 : ℝ)..q, keptDrawGradient Λ (massProfile F.lawProfile τ) m u :=
    intervalIntegral.integral_nonneg hq0 fun u hu =>
      (keptDrawGradient_mem hΛ _ m hu.1 (hu.2.trans hq1)).1
  by_cases hτ : τ ∈ H
  · rw [Set.indicator_of_mem hτ, integral_keptDrawGradient hΛ]
    have hXq : 1 ≤ X * q := by
      have h1 : 1 < ENNReal.ofReal X * Q {τ} := hτ
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q {τ}), ← ENNReal.ofReal_mul hX0,
        ← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).1 h1 |>.le
    have h2 := natCast_mul_integral_exactGradient (keptProfile Λ (massProfile F.lawProfile τ)) m
      (q / Λ)
    set I := ∫ u in (0 : ℝ)..(q / Λ), exactGradient (keptProfile Λ (massProfile F.lawProfile τ)) m u
    have hq' : q / Λ ≤ 1 := (div_le_self hq0 hΛ).trans hq1
    have h3 : (profileMiss (keptProfile Λ (massProfile F.lawProfile τ))).toReal *
        (1 - (1 - q / Λ) ^ m) ≤ 1 :=
      mul_le_one₀ (toReal_profileMiss_le_one _) (sub_nonneg.2 (pow_le_one₀ (by linarith)
        (by have := div_nonneg hq0 hΛ0.le; linarith)))
        (sub_le_self _ (pow_nonneg (by linarith) _))
    have h4 : (m : ℝ) * (q / Λ) - X * q ≤ m * I := by linarith
    calc Λ * (m - Λ * X) * q = Λ ^ 2 * (m * (q / Λ) - X * q) := by field_simp
      _ ≤ Λ ^ 2 * (m * I) := by gcongr
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hτ, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hint0

end Ramp

end PricedGrammars

end
