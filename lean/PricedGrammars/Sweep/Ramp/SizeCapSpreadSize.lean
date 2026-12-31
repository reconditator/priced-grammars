/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapContract
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.Sweep.Ramp.RampStageLogBounds
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.Ramp.SizeCapSizeFloor
import PricedGrammars.Sweep.Ramp.SizeCapWindowBound
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawCountBounds
import PricedGrammars.Sweep.StagePart

/-!
# The cost of the sweep at every base

The sweep draws in stages, and every stage law keeps the base's shares within every size. This file
reads the expected size of the stage laws, up to constants, from one number of the base. For a share
`h` and a count `X` let `sps_h(X)` be the infimum of the expected size over the laws that have a
strictly positive size factor against the base, so that the base's shares within every size are
kept, and put mass at most `h` on the derivations heavier than `1/X`. A derivation heavier than
`1/X` is one that `X` draws are expected to meet more than once.

From below: a stage of `m` draws whose repeats stay within the budget `δ` can put at most a little
more than `δ` on the derivations heavier than a constant over `m`, so its expected size is at least
`sps_{δ'}` at a constant times the count, for every `δ' > δ`. From above: a law that attains `sps_h`
up to one meets the budget, the heavy derivations charged in full and the others by the union bound,
and the stage law's relative entropy is at most its competitor's; an exponential moment of the size
turns that into a bound on the expected size.

At the edge, where the heavy share times the gradient bound equals the budget, the first bound has
no room left. A competitor that sends a share `δ/(4m)` of its draws to one size that the run has
hardly met gains the room, and the size can be as large as the count at a bounded price: the draws
sent there are about one, and the size is at most a constant times the count.

## Main results

* `PricedGrammars.CappedRamp.spreadSize` — the spread size `sps_h(X)`;
  `PricedGrammars.CappedRamp.spreadSize_mono`, `PricedGrammars.CappedRamp.spreadSize_le_of_size` —
  it is monotone, and at most a size at which the heavy outcomes carry at most the share `h`, up to
  the base's expected size.
* `PricedGrammars.CappedRamp.IsBudgetedSweep.eventually_spreadSize_le_lintegral_size` — the lower
  bound, at every repeat measure.
* `PricedGrammars.CappedRamp.IsBudgetedSweep.discreteRelEntropy_le_spreadSize` and
  `PricedGrammars.CappedRamp.IsBudgetedSweep.discreteRelEntropy_le_spreadSize_edge` — the upper
  bounds on the relative entropy of a stage law, at `h·Λ < δ` and at `h·Λ ≤ δ ≤ 1`, `Λ` a bound on
  the stage's gradient.
* `InformationTheory.discreteRelEntropy_le_mul_lintegral_size` — relative entropy at most the
  expected surprise, read through a bound of the surprise by the size.

## Modeling decisions

* **The number is read from the base alone.** `PricedGrammars.CappedRamp.spreadSize` takes the base
  law, the size, a share and a count; no stage, clock or repeat measure enters it. It is an infimum
  over the size family `ClassInvariantLaw.IsMember`, in `[0, ∞]`, and `∞` where no member qualifies.
* **Heavier than `1/X`** is `1 < X·Q{τ}`, read at the law `Q` itself, not at the base.

## Scope

* Outcomes of a countable set with a size; the statements on grammars are in
  `PricedGrammars.Sweep.Ramp.SizeCapSpreadSizeCost`.
* The upper bounds ask for a bound on the gradient of the stage. The exact measure has the bound `1`
  (`PricedGrammars.Ramp.bound_exactMeasure`); that of the collision measure grows with the draws
  (`PricedGrammars.Ramp.bound_collisionMeasure`).
* No bound on the least strength or on the frontier is stated. The constants are crude.

## Tags

budgeted sweep, repeat measure, expected size, relative entropy, competitor, heavy derivation,
logarithmic cost, ratio cap
-/

@[expose] public section

open Filter MeasureTheory

open scoped ENNReal NNReal Topology

namespace InformationTheory

/-- **Relative entropy at most the expected surprise.** If every outcome has `−ln P{τ} ≤ c·sz τ`,
then a law `Q` has relative entropy from `P` at most `c` times its expected size. Here `P` and `Q`
are probability laws, `P` charges every outcome and `c ≥ 0`. -/
theorem discreteRelEntropy_le_mul_lintegral_size {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P Q : Measure T) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (sz : T → ℕ) (hP : ∀ τ, P {τ} ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hfl : ∀ τ, -Real.log (P {τ}).toReal ≤ c * sz τ) :
    discreteRelEntropy Q P ≤ ENNReal.ofReal c * ∫⁻ τ, (sz τ : ℝ≥0∞) ∂Q := by
  have hpt : ∀ τ, klTerm (Q {τ}).toReal (P {τ}).toReal + Q {τ} ≤
      ENNReal.ofReal c * ((sz τ : ℝ≥0∞) * Q {τ}) + P {τ} := fun τ => by
    have hp0 : 0 < (P {τ}).toReal := ENNReal.toReal_pos (hP τ) (measure_ne_top _ _)
    rcases (ENNReal.toReal_nonneg (a := Q {τ})).eq_or_lt with h0 | hq
    · have hQ0 : Q {τ} = 0 := ((ENNReal.toReal_eq_zero_iff _).1 h0.symm).resolve_right
        (measure_ne_top _ _)
      rw [klTerm_of_nonpos h0.symm.le, hQ0, mul_zero, mul_zero, zero_add, add_zero,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · rw [klTerm_of_pos hq hp0]
      have hq1 : (Q {τ}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
        rw [ENNReal.ofReal_one]; exact prob_le_one)
      have hlog : (Q {τ}).toReal * Real.log ((Q {τ}).toReal / (P {τ}).toReal) ≤
          c * (sz τ * (Q {τ}).toReal) := by
        rw [Real.log_div hq.ne' hp0.ne']
        have h1 := Real.log_nonpos hq.le hq1
        have h2 := mul_le_mul_of_nonneg_left (hfl τ) hq.le
        nlinarith
      have h0 : 0 ≤ (Q {τ}).toReal * Real.log ((Q {τ}).toReal / (P {τ}).toReal) -
          (Q {τ}).toReal + (P {τ}).toReal := by
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hq hp0)
        rw [inv_div] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hq.le
        have h3 : (Q {τ}).toReal * (1 - (P {τ}).toReal / (Q {τ}).toReal) =
            (Q {τ}).toReal - (P {τ}).toReal := by field_simp
        linarith
      conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top Q {τ})]
      conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top Q {τ}),
        ← ENNReal.ofReal_toReal (measure_ne_top P {τ})]
      rw [ENNReal.toReal_ofReal hq.le, ← ENNReal.ofReal_add h0 hq.le, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hc,
        ← ENNReal.ofReal_add (by positivity) hp0.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsum := ENNReal.tsum_le_tsum hpt
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left,
    ProbabilityTheory.Occupancy.tsum_measure_singleton Q,
    ProbabilityTheory.Occupancy.tsum_measure_singleton P] at hsum
  rw [lintegral_countable']
  exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top hsum

end InformationTheory

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

/-! ### The number read from the base -/

/-- **The spread size** `sps_h(X)` of the base, the least expected size at a heavy share: the
infimum, over the laws `Q` that have a strictly positive size factor against the base (so its shares
within every size are kept) and put mass at most `h` on the outcomes heavier than `1/X` under `Q`
itself, of the expected size under `Q`. It is `∞` where no such law exists. A negative `h` counts as
`0`, and at `X ≤ 0` no outcome is heavy.
-/
noncomputable def spreadSize {T : Type*} [MeasurableSpace T] (P : Measure T) (sz : T → ℕ)
    (h X : ℝ) : ℝ≥0∞ :=
  ⨅ (Q : Measure T) (_ : IsMember P sz Q)
    (_ : Q {τ | 1 < ENNReal.ofReal X * Q {τ}} ≤ ENNReal.ofReal h), ∫⁻ τ, (sz τ : ℝ≥0∞) ∂Q

/-- The spread size `sps_h(X)` is at most the expected size of any law of the size family that puts
mass at most `h` on the outcomes heavier than `1/X` under it. -/
theorem spreadSize_le {T : Type*} [MeasurableSpace T] {P : Measure T} {sz : T → ℕ} {h X : ℝ}
    {Q : Measure T} (hQ : IsMember P sz Q)
    (hh : Q {τ | 1 < ENNReal.ofReal X * Q {τ}} ≤ ENNReal.ofReal h) :
    spreadSize P sz h X ≤ ∫⁻ τ, (sz τ : ℝ≥0∞) ∂Q :=
  iInf_le_of_le Q (iInf_le_of_le hQ (iInf_le_of_le hh le_rfl))

/-- The spread size `sps_h(X)` does not rise when the share `h` grows and does not fall when the
count `X` grows. -/
theorem spreadSize_mono {T : Type*} [MeasurableSpace T] (P : Measure T) (sz : T → ℕ)
    {h h' X X' : ℝ} (hh : h' ≤ h) (hX : X ≤ X') :
    spreadSize P sz h X ≤ spreadSize P sz h' X' := by
  refine le_iInf fun Q => le_iInf fun hQ => le_iInf fun hq => spreadSize_le hQ ?_
  refine (measure_mono fun τ hτ => ?_).trans (hq.trans (ENNReal.ofReal_le_ofReal hh))
  exact lt_of_lt_of_le (show 1 < ENNReal.ofReal X * Q {τ} from hτ)
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hX) le_rfl)

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **One size bounds the spread size.** Let the outcomes of size `n` heavier than `1/X` of the
size's mass carry at most the share `h` of it. Then the spread size at `h` and `X` is at most `n`
plus the base's expected size. Here the base is a probability law, the size `n` has positive base
mass and `X ≥ 1`. -/
theorem spreadSize_le_of_size (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ) {h X : ℝ}
    (hX : 1 ≤ X) {n : ℕ} (hn : P (sz ⁻¹' {n}) ≠ 0)
    (hh : P {τ | sz τ = n ∧ P (sz ⁻¹' {n}) < ENNReal.ofReal X * P {τ}} ≤
      ENNReal.ofReal h * P (sz ⁻¹' {n})) :
    spreadSize P sz h X ≤ n + ∫⁻ τ, (sz τ : ℝ≥0∞) ∂P := by
  classical
  set x : ℝ≥0∞ := ENNReal.ofReal X with hx
  have hx1 : 1 ≤ x := by rw [hx, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hX
  have hx0 : x ≠ 0 := (one_pos.trans_le hx1).ne'
  have hxt : x ≠ ⊤ := ENNReal.ofReal_ne_top
  set p : ℝ≥0∞ := P (sz ⁻¹' {n}) with hp
  have hpt : p ≠ ⊤ := measure_ne_top _ _
  set f : ℕ → ℝ≥0 := fun k => if k = n then p⁻¹.toNNReal else x⁻¹.toNNReal with hf
  have hfn : (f n : ℝ≥0∞) = p⁻¹ := by
    simp only [hf, if_true]; exact ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hn)
  have hfk : ∀ k, k ≠ n → (f k : ℝ≥0∞) = x⁻¹ := fun k hk => by
    simp only [hf, if_neg hk]; exact ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 hx0)
  have hfpos : ∀ k, 0 < f k := fun k => by
    rw [← ENNReal.coe_pos]
    by_cases hk : k = n
    · rw [hk, hfn]; exact ENNReal.inv_pos.2 hpt
    · rw [hfk k hk]; exact ENNReal.inv_pos.2 hxt
  have hclass : ∑' τ, (sz ⁻¹' {n}).indicator (fun τ => P {τ}) τ = p :=
    Measure.tsum_indicator_apply_singleton P _ MeasurableSet.of_discrete
  have hle : ∀ τ, (f (sz τ) : ℝ≥0∞) * P {τ} ≤
      p⁻¹ * (sz ⁻¹' {n}).indicator (fun τ => P {τ}) τ + P {τ} := fun τ => by
    by_cases hτ : sz τ = n
    · rw [Set.indicator_of_mem (show τ ∈ sz ⁻¹' {n} from hτ), hτ, hfn]
      exact le_self_add
    · rw [hfk _ hτ]
      exact (mul_le_of_le_one_left' (ENNReal.inv_le_one.2 hx1)).trans le_add_self
  have hone : p⁻¹ * p = 1 := ENNReal.inv_mul_cancel hn hpt
  set Z := classNormalizer P sz f with hZ
  have hZ1 : 1 ≤ Z := by
    rw [← hone, ← hclass, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    by_cases hτ : sz τ = n
    · rw [Set.indicator_of_mem (show τ ∈ sz ⁻¹' {n} from hτ), hτ, hfn, hclass]
    · rw [Set.indicator_of_notMem (show τ ∉ sz ⁻¹' {n} from hτ), mul_zero]; exact zero_le
  have hZt : Z ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := 1 + 1) (by simp) ((ENNReal.tsum_le_tsum hle).trans ?_)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hclass, hone,
      ProbabilityTheory.Occupancy.tsum_measure_singleton P]
  have hQle : ∀ τ, factorLaw P sz f {τ} ≤ (f (sz τ) : ℝ≥0∞) * P {τ} := fun τ => by
    rw [factorLaw_singleton]
    exact mul_le_of_le_one_left' (ENNReal.inv_le_one.2 hZ1)
  refine (spreadSize_le (Q := factorLaw P sz f) ⟨f, hfpos, hZt, rfl⟩ ?_).trans ?_
  · -- the heavy outcomes have size `n`
    set H : Set T := {τ | sz τ = n ∧ p < x * P {τ}} with hH
    have hsub : {τ | 1 < x * factorLaw P sz f {τ}} ⊆ H := fun τ hτ => by
      have h1 : 1 < x * ((f (sz τ) : ℝ≥0∞) * P {τ}) := by
        refine lt_of_lt_of_le hτ ?_
        gcongr
        exact hQle τ
      by_cases hs : sz τ = n
      · refine ⟨hs, ?_⟩
        rw [hs, hfn] at h1
        by_contra hlt
        rw [not_lt] at hlt
        refine absurd h1 (not_lt.2 ?_)
        calc x * (p⁻¹ * P {τ}) = p⁻¹ * (x * P {τ}) := by ring
          _ ≤ p⁻¹ * p := by gcongr
          _ = 1 := hone
      · exfalso
        rw [hfk _ hs, ← mul_assoc, ENNReal.mul_inv_cancel hx0 hxt, one_mul] at h1
        exact absurd h1 (not_lt.2 prob_le_one)
    refine (measure_mono hsub).trans ?_
    rw [← Measure.tsum_indicator_apply_singleton _ H MeasurableSet.of_discrete]
    calc ∑' τ, H.indicator (fun τ => factorLaw P sz f {τ}) τ
        ≤ ∑' τ, p⁻¹ * H.indicator (fun τ => P {τ}) τ := ENNReal.tsum_le_tsum fun τ => by
          by_cases hτ : τ ∈ H
          · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
            refine (hQle τ).trans (le_of_eq ?_)
            rw [hτ.1, hfn]
          · rw [Set.indicator_of_notMem hτ]; exact zero_le
      _ = p⁻¹ * P H := by
          rw [ENNReal.tsum_mul_left,
            Measure.tsum_indicator_apply_singleton _ H MeasurableSet.of_discrete]
      _ ≤ p⁻¹ * (ENNReal.ofReal h * p) := by gcongr
      _ = ENNReal.ofReal h := by rw [mul_left_comm, hone, mul_one]
  · rw [lintegral_countable', lintegral_countable']
    calc ∑' τ, (sz τ : ℝ≥0∞) * factorLaw P sz f {τ}
        ≤ ∑' τ, (n * (p⁻¹ * (sz ⁻¹' {n}).indicator (fun τ => P {τ}) τ) + sz τ * P {τ}) :=
          ENNReal.tsum_le_tsum fun τ => by
            by_cases hτ : sz τ = n
            · refine (mul_le_mul_right (hQle τ) _).trans ?_
              rw [Set.indicator_of_mem (show τ ∈ sz ⁻¹' {n} from hτ), hτ, hfn]
              exact le_self_add
            · refine (mul_le_mul_right (hQle τ) _).trans (le_trans ?_ le_add_self)
              gcongr
              rw [hfk _ hτ]
              exact mul_le_of_le_one_left' (ENNReal.inv_le_one.2 hx1)
      _ = _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hclass, hone,
            mul_one]

/-- A finite spread size `sps_h(X)` is nearly attained: some law of the size family that puts mass
at most `h` on the outcomes heavier than `1/X` under it has expected size at most one more. -/
theorem exists_isMember_of_spreadSize_ne_top {T : Type*} [MeasurableSpace T] {P : Measure T}
    {sz : T → ℕ} {h X : ℝ} (hK : spreadSize P sz h X ≠ ⊤) :
    ∃ Q, IsMember P sz Q ∧ Q {τ | 1 < ENNReal.ofReal X * Q {τ}} ≤ ENNReal.ofReal h ∧
      ∫⁻ τ, (sz τ : ℝ≥0∞) ∂Q ≤ spreadSize P sz h X + 1 := by
  have hlt : spreadSize P sz h X < spreadSize P sz h X + 1 :=
    ENNReal.lt_add_right hK one_ne_zero
  conv_lhs at hlt => rw [spreadSize]
  obtain ⟨Q, hQ⟩ := iInf_lt_iff.1 hlt
  obtain ⟨h1, hQ⟩ := iInf_lt_iff.1 hQ
  obtain ⟨h2, hQ⟩ := iInf_lt_iff.1 hQ
  exact ⟨Q, h1, h2, hQ.le⟩

/-! ### Reading a competitor -/

/-- **The stage part of a law close to another.** Let `Q'` have point masses at most `a·Q{τ}`, plus
`e` on a set `S`. At gradient bound `Λ` the stage part of `Q'` is at most `a` times the bound
charged to `Q`, the outcomes heavier than `1/X` at `Λ` and the others by the union bound, plus `e`
times the expected number of draws that the run and the stage's `m − 1` other draws put on `S`. Here
every law of the history and `Q'` are probability laws. -/
theorem ofReal_stagePart_le_of_le_add {κ : Type*} (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) (Q Q' : Measure T)
    [IsProbabilityMeasure Q'] {Λ : ℝ} (X : ℝ) (hΛ : R.bound F m ≤ Λ) {a e : ℝ≥0∞} {S : Set T}
    (hQ' : ∀ τ, Q' {τ} ≤ a * Q {τ} + S.indicator (fun _ => e) τ) :
    ENNReal.ofReal (R.stagePart F m Q') ≤
      a * (ENNReal.ofReal Λ * Q {τ | 1 < ENNReal.ofReal X * Q {τ}} +
        (ENNReal.ofReal X)⁻¹ * ((F.drawCount + (m - 1) : ℕ) : ℝ≥0∞)) +
      e * (∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k S + ((m - 1 : ℕ) : ℝ≥0∞) * Q' S) := by
  classical
  set H : Set T := {τ | 1 < ENNReal.ofReal X * Q {τ}} with hH
  set g : T → ℝ≥0∞ := fun τ => ENNReal.ofReal (R.grad F m τ (Q' {τ}).toReal) with hg
  have hgΛ : ∀ τ, g τ ≤ ENNReal.ofReal Λ := fun τ => ENNReal.ofReal_le_ofReal
    ((R.gradient_le_gradBound _ (Ramp.isLawProfile_lawProfile hF) m τ _ ENNReal.toReal_nonneg
      (RepeatMeasure.toReal_measure_singleton_le_one Q' τ)).trans hΛ)
  -- the outcomes that are not heavy
  have hlight : ∑' τ, Hᶜ.indicator g τ ≤ ((F.drawCount + (m - 1) : ℕ) : ℝ≥0∞) :=
    Ramp.tsum_indicator_grad_le hF Q' Hᶜ
  have hA : ∑' τ, Q {τ} * g τ ≤ ENNReal.ofReal Λ * Q H +
      (ENNReal.ofReal X)⁻¹ * ((F.drawCount + (m - 1) : ℕ) : ℝ≥0∞) := by
    calc ∑' τ, Q {τ} * g τ
        ≤ ∑' τ, (ENNReal.ofReal Λ * H.indicator (fun τ => Q {τ}) τ +
            (ENNReal.ofReal X)⁻¹ * Hᶜ.indicator g τ) := ENNReal.tsum_le_tsum fun τ => by
          by_cases hτ : τ ∈ H
          · rw [Set.indicator_of_mem hτ, Set.indicator_of_notMem (by simpa using hτ), mul_zero,
              add_zero, mul_comm]
            gcongr
            exact hgΛ τ
          · rw [Set.indicator_of_notMem hτ, Set.indicator_of_mem (by simpa using hτ), mul_zero,
              zero_add]
            gcongr
            rw [hH, Set.mem_ofPred_eq, not_lt] at hτ
            exact ENNReal.le_inv_iff_mul_le.2 (by rwa [mul_comm])
      _ ≤ _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            Measure.tsum_indicator_apply_singleton _ H MeasurableSet.of_discrete]
          gcongr
  -- the outcomes of `S`
  have hB : ∑' τ, S.indicator g τ ≤
      ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k S + ((m - 1 : ℕ) : ℝ≥0∞) * Q' S := by
    have hpt : ∀ τ, g τ ≤ ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} +
        ((m - 1 : ℕ) : ℝ≥0∞) * Q' {τ} := fun τ => by
      refine (ENNReal.ofReal_le_ofReal (R.grad_le hF m τ ENNReal.toReal_nonneg
        (RepeatMeasure.toReal_measure_singleton_le_one Q' τ))).trans_eq ?_
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => by positivity) (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have := hF k hk
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    calc ∑' τ, S.indicator g τ
        ≤ ∑' τ, (∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * S.indicator (fun τ => F.law k {τ}) τ +
            ((m - 1 : ℕ) : ℝ≥0∞) * S.indicator (fun τ => Q' {τ}) τ) :=
          ENNReal.tsum_le_tsum fun τ => by
            by_cases hτ : τ ∈ S
            · simp only [Set.indicator_of_mem hτ]; exact hpt τ
            · simp only [Set.indicator_of_notMem hτ]; exact zero_le
      _ = _ := by
          rw [ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
            ENNReal.tsum_mul_left,
            Measure.tsum_indicator_apply_singleton _ S MeasurableSet.of_discrete]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ENNReal.tsum_mul_left,
            Measure.tsum_indicator_apply_singleton _ S MeasurableSet.of_discrete]
  calc ENNReal.ofReal (R.stagePart F m Q') ≤ ∑' τ, Q' {τ} * g τ :=
        Ramp.ofReal_stagePart_le_tsum hF Q'
    _ ≤ ∑' τ, (a * (Q {τ} * g τ) + e * S.indicator g τ) := ENNReal.tsum_le_tsum fun τ => by
        refine (mul_le_mul' (hQ' τ) le_rfl).trans (le_of_eq ?_)
        by_cases hτ : τ ∈ S
        · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]; ring
        · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ]; ring
    _ ≤ _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        gcongr

/-- **Sending a share of the draws to one size.** For a member `Q` of the size family of a
probability law `P`, a size `n` of positive mass under `P` and `0 ≤ ε < 1`, the law
`(1 − ε)·Q + ε·P(· | sz = n)` is a member. -/
theorem exists_isMember_mix (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ) {Q : Measure T}
    (hQ : IsMember P sz Q) {n : ℕ} (hn : P (sz ⁻¹' {n}) ≠ 0) {ε : ℝ≥0∞} (hε1 : ε < 1) :
    ∃ Q', IsMember P sz Q' ∧ ∀ τ, Q' {τ} = (1 - ε) * Q {τ} +
      ε * ((P (sz ⁻¹' {n}))⁻¹ * (sz ⁻¹' {n}).indicator (fun τ => P {τ}) τ) := by
  classical
  have hQp := hQ.isProbabilityMeasure
  obtain ⟨f, hf, hZ, hQf⟩ := hQ
  set p := P (sz ⁻¹' {n}) with hp
  set Z := classNormalizer P sz f with hZd
  have hεt : ε ≠ ⊤ := hε1.ne_top
  have hε' : 1 - ε ≠ 0 := (tsub_pos_of_lt hε1).ne'
  have hZ0 : Z ≠ 0 := fun h0 => by
    have h1 := ProbabilityTheory.Occupancy.tsum_measure_singleton Q
    have h2 : ∀ τ, (f (sz τ) : ℝ≥0∞) * P {τ} = 0 := ENNReal.tsum_eq_zero.1 h0
    rw [hQf, tsum_congr fun τ => (factorLaw_singleton P sz f τ).trans (by rw [h2, mul_zero]),
      tsum_zero] at h1
    exact zero_ne_one h1
  have hpt : p ≠ ⊤ := measure_ne_top _ _
  set F : ℕ → ℝ≥0∞ := fun k => (1 - ε) * (Z⁻¹ * f k) + if k = n then ε * p⁻¹ else 0 with hFd
  have hFt : ∀ k, F k ≠ ⊤ := fun k => by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.2 hZ0) ENNReal.coe_ne_top), ?_⟩
    split_ifs
    · exact ENNReal.mul_ne_top hεt (ENNReal.inv_ne_top.2 hn)
    · simp
  have hF0 : ∀ k, 0 < F k := fun k => lt_of_lt_of_le (ENNReal.mul_pos hε'
    (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hZ) (ENNReal.coe_pos.2 (hf k)).ne').ne') le_self_add
  have hcoe : ∀ k, ((F k).toNNReal : ℝ≥0∞) = F k := fun k => ENNReal.coe_toNNReal (hFt k)
  have hterm : ∀ τ, F (sz τ) * P {τ} = (1 - ε) * Q {τ} +
      ε * (p⁻¹ * (sz ⁻¹' {n}).indicator (fun τ => P {τ}) τ) := fun τ => by
    rw [hQf, factorLaw_singleton]
    by_cases hτ : sz τ = n
    · rw [Set.indicator_of_mem (show τ ∈ sz ⁻¹' {n} from hτ)]
      simp only [hFd, if_pos hτ]
      ring
    · rw [Set.indicator_of_notMem (show τ ∉ sz ⁻¹' {n} from hτ)]
      simp only [hFd, if_neg hτ]
      ring
  have hnorm : classNormalizer P sz (fun k => (F k).toNNReal) = 1 := by
    rw [classNormalizer]
    simp_rw [hcoe, hterm]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
      ProbabilityTheory.Occupancy.tsum_measure_singleton Q,
      Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete,
      ENNReal.inv_mul_cancel hn hpt, mul_one, mul_one, tsub_add_cancel_of_le hε1.le]
  refine ⟨factorLaw P sz fun k => (F k).toNNReal, ⟨_, fun k => ?_, by rw [hnorm]; simp, rfl⟩,
    fun τ => ?_⟩
  · rw [← ENNReal.coe_pos, hcoe]; exact hF0 k
  · rw [factorLaw_singleton, hnorm, inv_one, one_mul, hcoe, hterm]

/-! ### The stage laws of a budgeted sweep -/

namespace IsBudgetedSweep

variable {C : RatioCap.{0} T} {P : ProbabilityMeasure T} {sz : T → ℕ} {R : RepeatMeasure T}
  {δ η : ℝ} {N : ℕ → ℕ} {law : ℕ → ProbabilityMeasure T}

omit [MeasurableSingletonClass T] [Countable T] in
/-- A law whose stage part is at most the budget meets the budget of the stage. Here the stage laws
are those of a budgeted sweep at a ratio cap on a slack clock, and the law read is a probability
law. -/
theorem reading_le_of_stagePart_le (hsw : IsBudgetedSweep C P sz R δ η N law) {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (j : ℕ) {Q : Measure T} [IsProbabilityMeasure Q]
    (hs : R.stagePart (earlierStages N law j) (stageDrawCount N (N (j + 1)) j) Q ≤ δ) :
    R.reading (earlierStages N law j) Q (stageDrawCount N (N (j + 1)) j) ≤ δ := by
  have hm : (0 : ℝ) < stageDrawCount N (N (j + 1)) j := by exact_mod_cast hN.stageDrawCount_pos j
  rw [R.reading_eq (fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i) Q,
    div_le_iff₀ (by positivity)]
  have h1 := hsw.total_le j
  have h2 := mul_le_mul_of_nonneg_left hs hm.le
  linarith

/-- **The relative entropy of a stage law below the edge.** Let the gradient bound of stage `j` be
at most `Λ`, and `h ≥ 0` a share with `h·Λ < δ`. Then the relative entropy of the law of stage `j`
from the base is at most `c·(sps_h(X) + 1) + η`, `sps` the spread size of the base, at the count
`X = N_{j+1}/(δ − h·Λ)`, where every outcome has surprise at most `c` times its size. Here the stage
laws are those of a budgeted sweep at a ratio cap on a slack clock, the base charges every outcome
and `c > 0`. -/
theorem discreteRelEntropy_le_spreadSize (hsw : IsBudgetedSweep C P sz R δ η N law)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) {σ : ℝ} (hN : IsSlackCheckpoints N σ) (j : ℕ) {c : ℝ}
    (hc : 0 < c) (hfl : ∀ τ, -Real.log ((P : Measure T) {τ}).toReal ≤ c * sz τ) {Λ h : ℝ}
    (hΛ : R.bound (earlierStages N law j) (stageDrawCount N (N (j + 1)) j) ≤ Λ) (hh : 0 ≤ h)
    (hhΛ : h * Λ < δ) :
    InformationTheory.discreteRelEntropy (law j : Measure T) (P : Measure T) ≤
      ENNReal.ofReal c * (spreadSize (P : Measure T) sz h (N (j + 1) / (δ - h * Λ)) + 1) +
        ENNReal.ofReal η := by
  set F := earlierStages N law j with hFd
  set m := stageDrawCount N (N (j + 1)) j with hmd
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hsum : m + F.drawCount = N (j + 1) := stageDrawCount_add_drawCount_earlierStages N law j
  have hN1 : (1 : ℝ) ≤ N (j + 1) := by exact_mod_cast hN.one_le (j + 1)
  have hd : 0 < δ - h * Λ := sub_pos.2 hhΛ
  set X : ℝ := N (j + 1) / (δ - h * Λ) with hXd
  have hX : 0 < X := by positivity
  rcases eq_or_ne (spreadSize (P : Measure T) sz h X) ⊤ with htop | hK
  · rw [htop, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', top_add]; exact le_top
  obtain ⟨Q, hQ, hheavy, hsize⟩ := exists_isMember_of_spreadSize_ne_top hK
  have := hQ.isProbabilityMeasure
  have : Nonempty T := nonempty_of_isProbabilityMeasure (P : Measure T)
  have hΛ0 : 0 ≤ Λ := (R.gradBound_nonneg (Ramp.isLawProfile_lawProfile hF) m).trans hΛ
  have hst := ofReal_stagePart_le_of_le_add R hF m Q Q X hΛ (a := 1) (e := 0) (S := ∅)
    fun τ => by simp
  rw [one_mul, zero_mul, add_zero] at hst
  have hread := hsw.reading_le_of_stagePart_le hN j (Q := Q) (by
    refine (ENNReal.ofReal_le_ofReal_iff (by nlinarith [mul_nonneg hh hΛ0])).1 (hst.trans ?_)
    calc ENNReal.ofReal Λ * Q {τ | 1 < ENNReal.ofReal X * Q {τ}} +
          (ENNReal.ofReal X)⁻¹ * ((F.drawCount + (m - 1) : ℕ) : ℝ≥0∞)
        ≤ ENNReal.ofReal Λ * ENNReal.ofReal h +
          (ENNReal.ofReal X)⁻¹ * ((N (j + 1) : ℕ) : ℝ≥0∞) := by
          gcongr
          omega
      _ = ENNReal.ofReal (h * Λ) + ENNReal.ofReal (δ - h * Λ) := by
          rw [← ENNReal.ofReal_mul hΛ0, mul_comm Λ, ← ENNReal.ofReal_inv_of_pos hX,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.2 hX.le), hXd, inv_div,
            div_mul_cancel₀ _ (by positivity)]
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (mul_nonneg hh hΛ0) hd.le, add_sub_cancel])
  refine (hsw.discreteRelEntropy_le_of_reading_le hP hN j hQ hread).trans ?_
  gcongr
  refine (InformationTheory.discreteRelEntropy_le_mul_lintegral_size (P : Measure T) Q sz hP hc.le
    hfl).trans ?_
  gcongr

/-- **A size the run has hardly met.** Let `δ > 0` and `ℓ > 0`. At every stage `j` of a run in
stages with any stage laws, some size `n₀ + k·ℓ` with `k ≤ 4 N_{j+1}/δ` is met at most `δ/4` times
in expectation, by the earlier stages and by a stage drawn from a probability law `Q` together. -/
theorem _root_.PricedGrammars.StageClock.exists_size_hardly_met {law : ℕ → ProbabilityMeasure T}
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ → ℕ) (sz : T → ℕ) (j : ℕ) (Q : Measure T) [IsProbabilityMeasure Q]
    (n₀ : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ k : ℕ, (k : ℝ) ≤ 4 * N (j + 1) / δ ∧
      ∑ i ∈ (earlierStages N law j).stages, ((earlierStages N law j).count i : ℝ≥0∞) *
          (earlierStages N law j).law i (sz ⁻¹' {n₀ + k * ℓ}) +
        (stageDrawCount N (N (j + 1)) j : ℝ≥0∞) * Q (sz ⁻¹' {n₀ + k * ℓ}) ≤
          ENNReal.ofReal (δ / 4) := by
  classical
  set F := earlierStages N law j with hFd
  set m := stageDrawCount N (N (j + 1)) j with hmd
  have hsum : m + F.drawCount = N (j + 1) := stageDrawCount_add_drawCount_earlierStages N law j
  by_contra hcon
  push Not at hcon
  set K : ℕ := ⌊4 * N (j + 1) / δ⌋₊ with hK
  have hle : ∀ k ∈ Finset.range (K + 1), (k : ℝ) ≤ 4 * N (j + 1) / δ := fun k hk =>
    (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans
      (Nat.floor_le (by positivity))
  have hμ : ∀ μ : Measure T, IsProbabilityMeasure μ →
      ∑ k ∈ Finset.range (K + 1), μ (sz ⁻¹' {n₀ + k * ℓ}) ≤ 1 := fun μ hμ => by
    rw [← measure_biUnion_finset (fun k _ k' _ hkk => ?_) fun k _ => MeasurableSet.of_discrete]
    · exact prob_le_one
    · refine Set.disjoint_left.2 fun τ h1 h2 => hkk ?_
      have h3 : n₀ + k * ℓ = n₀ + k' * ℓ := (show sz τ = _ from h1).symm.trans h2
      exact Nat.eq_of_mul_eq_mul_right hℓ (by omega)
  have hup : ∑ k ∈ Finset.range (K + 1), (∑ i ∈ F.stages, (F.count i : ℝ≥0∞) *
      F.law i (sz ⁻¹' {n₀ + k * ℓ}) + (m : ℝ≥0∞) * Q (sz ⁻¹' {n₀ + k * ℓ})) ≤
        (N (j + 1) : ℝ≥0∞) := by
    rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
    calc _ ≤ ∑ i ∈ F.stages, (F.count i : ℝ≥0∞) * 1 + (m : ℝ≥0∞) * 1 := by
          gcongr with i hi
          · rw [← Finset.mul_sum]
            gcongr
            exact hμ _ (RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i)
          · exact hμ Q inferInstance
      _ = _ := by
          rw [← hsum, DrawFamily.drawCount]
          push_cast
          simp only [mul_one]
          rw [add_comm]
  have hlow : ∑ _k ∈ Finset.range (K + 1), ENNReal.ofReal (δ / 4) ≤ (N (j + 1) : ℝ≥0∞) :=
    (Finset.sum_le_sum fun k hk => (hcon k (hle k hk)).le).trans hup
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hlow
  have h1 := Nat.lt_floor_add_one (4 * (N (j + 1) : ℝ) / δ)
  rw [← hK, div_lt_iff₀ hδ] at h1
  push_cast at hlow
  linarith

/-- **The relative entropy of a stage law at the edge.** Let the gradient bound of stage `j` be at
most `Λ`, and `h ≥ 0` a share with `h·Λ ≤ δ`, `0 < δ ≤ 1`; let the sizes `n₀ + k·ℓ` all have
positive base mass, `ℓ > 0`. Then the relative entropy of the law of stage `j` from the base is at
most `c·(sps_h(X) + 1 + n₀ + 2ℓ) + η`, `sps` the spread size of the base, at the count
`X = 8 (N_{j+1}/δ)²`, where every outcome has surprise at most `c` times its size. Here the stage
laws are those of a budgeted sweep at a ratio cap on a slack clock, the base charges every outcome
and `c > 0`. -/
theorem discreteRelEntropy_le_spreadSize_edge (hsw : IsBudgetedSweep C P sz R δ η N law)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) {σ : ℝ} (hN : IsSlackCheckpoints N σ) (j : ℕ) {c : ℝ}
    (hc : 0 < c) (hfl : ∀ τ, -Real.log ((P : Measure T) {τ}).toReal ≤ c * sz τ) {n₀ ℓ : ℕ}
    (hℓ : 0 < ℓ) (hsizes : ∀ k : ℕ, (P : Measure T) (sz ⁻¹' {n₀ + k * ℓ}) ≠ 0) {Λ h : ℝ}
    (hΛ : R.bound (earlierStages N law j) (stageDrawCount N (N (j + 1)) j) ≤ Λ) (hh : 0 ≤ h)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hhΛ : h * Λ ≤ δ) :
    InformationTheory.discreteRelEntropy (law j : Measure T) (P : Measure T) ≤
      ENNReal.ofReal c * (spreadSize (P : Measure T) sz h (8 * (N (j + 1) / δ) ^ 2) + 1 +
        (n₀ + 2 * ℓ : ℕ)) + ENNReal.ofReal η := by
  set F := earlierStages N law j with hFd
  set m := stageDrawCount N (N (j + 1)) j with hmd
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hsum : m + F.drawCount = N (j + 1) := stageDrawCount_add_drawCount_earlierStages N law j
  have hhalf : 2 * F.drawCount ≤ N (j + 1) :=
    RepeatPenalty.two_mul_drawCount_earlierStages_le hN law j
  have hm1 : 1 ≤ m := hN.stageDrawCount_pos j
  set M : ℝ := (N (j + 1) : ℝ) with hMd
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hMm : M ≤ 2 * m := by rw [hMd]; exact_mod_cast (by omega : N (j + 1) ≤ 2 * m)
  have hmM : (m : ℝ) ≤ M := by rw [hMd]; exact_mod_cast (by omega : m ≤ N (j + 1))
  have hM : 0 < M := by linarith
  set X : ℝ := 8 * (M / δ) ^ 2 with hXd
  have hX : 0 < X := by positivity
  rcases eq_or_ne (spreadSize (P : Measure T) sz h X) ⊤ with htop | hK
  · rw [htop, top_add, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', top_add]
    exact le_top
  obtain ⟨Q, hQ, hheavy, hsize⟩ := exists_isMember_of_spreadSize_ne_top hK
  have := hQ.isProbabilityMeasure
  have : Nonempty T := nonempty_of_isProbabilityMeasure (P : Measure T)
  have hΛ0 : 0 ≤ Λ := (R.gradBound_nonneg (Ramp.isLawProfile_lawProfile hF) m).trans hΛ
  -- the size that gets a share of the draws
  obtain ⟨k, hk, hmet⟩ := exists_size_hardly_met (law := law) hδ N sz j Q n₀ hℓ
  set n := n₀ + k * ℓ with hn
  set S : Set T := sz ⁻¹' {n} with hS
  set r : ℝ := δ / (4 * m) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; linarith
  have hrm : r * m = δ / 4 := by rw [hr]; field_simp
  have hε1 : ENNReal.ofReal r < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hr1
  have hpn : (P : Measure T) S ≠ 0 := hsizes k
  obtain ⟨Q', hQ', hpt⟩ := exists_isMember_mix (P : Measure T) sz hQ hpn hε1
  have := hQ'.isProbabilityMeasure
  have h1r : (1 : ℝ≥0∞) - ENNReal.ofReal r = ENNReal.ofReal (1 - r) := by
    rw [ENNReal.ofReal_sub 1 hr0.le, ENNReal.ofReal_one]
  have hcond : ∑' τ, ((P : Measure T) S)⁻¹ * S.indicator (fun τ => (P : Measure T) {τ}) τ = 1 := by
    rw [ENNReal.tsum_mul_left, Measure.tsum_indicator_apply_singleton _ S MeasurableSet.of_discrete,
      ENNReal.inv_mul_cancel hpn (measure_ne_top _ _)]
  have hle : ∀ τ, Q' {τ} ≤ ENNReal.ofReal (1 - r) * Q {τ} +
      S.indicator (fun _ => ENNReal.ofReal r) τ := fun τ => by
    rw [hpt τ, h1r]
    gcongr
    by_cases hτ : τ ∈ S
    · rw [Set.indicator_of_mem hτ (fun _ => ENNReal.ofReal r)]
      refine mul_le_of_le_one_right' ?_
      exact (ENNReal.le_tsum τ).trans hcond.le
    · rw [Set.indicator_of_notMem hτ, mul_zero, mul_zero]; exact zero_le
  have hQS : Q' S ≤ Q S + ENNReal.ofReal r := by
    rw [← Measure.tsum_indicator_apply_singleton Q' S MeasurableSet.of_discrete,
      ← Measure.tsum_indicator_apply_singleton Q S MeasurableSet.of_discrete]
    calc ∑' τ, S.indicator (fun τ => Q' {τ}) τ
        ≤ ∑' τ, (S.indicator (fun τ => Q {τ}) τ + ENNReal.ofReal r * (((P : Measure T) S)⁻¹ *
            S.indicator (fun τ => (P : Measure T) {τ}) τ)) := ENNReal.tsum_le_tsum fun τ => by
          by_cases hτ : τ ∈ S
          · rw [Set.indicator_of_mem hτ (fun τ => Q' {τ}), Set.indicator_of_mem hτ (fun τ => Q {τ}),
              hpt τ]
            exact add_le_add (mul_le_of_le_one_left' tsub_le_self) le_rfl
          · rw [Set.indicator_of_notMem hτ]; exact zero_le
      _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hcond, mul_one]
  have hSm : ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k S + ((m - 1 : ℕ) : ℝ≥0∞) * Q' S ≤
      ENNReal.ofReal (δ / 2) := by
    calc _ ≤ ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k S +
          (m : ℝ≥0∞) * (Q S + ENNReal.ofReal r) := by
          gcongr
          exact Nat.sub_le m 1
      _ = (∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k S + (m : ℝ≥0∞) * Q S) +
          ENNReal.ofReal (r * m) := by
          rw [ENNReal.ofReal_mul hr0.le, ENNReal.ofReal_natCast]; ring
      _ ≤ ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) := by
          rw [hrm]; gcongr
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hread := hsw.reading_le_of_stagePart_le hN j (Q := Q') (by
    refine (ENNReal.ofReal_le_ofReal_iff hδ.le).1
      ((ofReal_stagePart_le_of_le_add R hF m Q Q' X hΛ hle).trans ?_)
    have hXM : X⁻¹ * M = δ ^ 2 / (8 * M) := by rw [hXd]; field_simp
    calc _ ≤ ENNReal.ofReal (1 - r) * (ENNReal.ofReal Λ * ENNReal.ofReal h +
          (ENNReal.ofReal X)⁻¹ * ((N (j + 1) : ℕ) : ℝ≥0∞)) +
          ENNReal.ofReal r * ENNReal.ofReal (δ / 2) := by
          gcongr
          omega
      _ = ENNReal.ofReal ((1 - r) * (h * Λ + δ ^ 2 / (8 * M)) + r * (δ / 2)) := by
          have h1 : 0 ≤ h * Λ := mul_nonneg hh hΛ0
          have h2 : 0 ≤ 1 - r := by linarith
          rw [← ENNReal.ofReal_mul hΛ0, mul_comm Λ, ← ENNReal.ofReal_inv_of_pos hX,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.2 hX.le), ← hMd, hXM,
            ← ENNReal.ofReal_add h1 (by positivity), ← ENNReal.ofReal_mul h2,
            ← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal δ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : δ ^ 2 / (8 * M) ≤ r * (δ / 2) := by
            rw [hr, div_mul_div_comm, ← sq]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          have h2 : (1 - r) * (h * Λ) ≤ (1 - r) * δ :=
            mul_le_mul_of_nonneg_left hhΛ (by linarith)
          have h3 : (1 - r) * (δ ^ 2 / (8 * M)) ≤ δ ^ 2 / (8 * M) :=
            mul_le_of_le_one_left (by positivity) (by linarith)
          nlinarith)
  -- its size
  have hsize' : ∫⁻ τ, (sz τ : ℝ≥0∞) ∂Q' ≤
      spreadSize (P : Measure T) sz h X + 1 + (n₀ + 2 * ℓ : ℕ) := by
    have hrn : r * n ≤ (n₀ + 2 * ℓ : ℕ) := by
      have h1 : r * k ≤ 2 := by
        calc r * k ≤ r * (4 * M / δ) := by gcongr
          _ = M / m := by rw [hr]; field_simp
          _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; exact hMm
      have h2 : r * n₀ ≤ n₀ := mul_le_of_le_one_left (Nat.cast_nonneg _) hr1.le
      rw [hn]
      push_cast
      have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) ℓ)
      nlinarith
    rw [lintegral_countable'] at hsize ⊢
    calc ∑' τ, (sz τ : ℝ≥0∞) * Q' {τ}
        ≤ ∑' τ, ((sz τ : ℝ≥0∞) * Q {τ} + ENNReal.ofReal r * n * (((P : Measure T) S)⁻¹ *
            S.indicator (fun τ => (P : Measure T) {τ}) τ)) := ENNReal.tsum_le_tsum fun τ => by
          rw [hpt τ, mul_add]
          refine add_le_add (mul_le_mul' le_rfl (mul_le_of_le_one_left' tsub_le_self)) ?_
          by_cases hτ : τ ∈ S
          · rw [show sz τ = n from hτ]
            exact le_of_eq (by ring)
          · rw [Set.indicator_of_notMem hτ]; simp
      _ = ∑' τ, (sz τ : ℝ≥0∞) * Q {τ} + ENNReal.ofReal (r * n) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hcond, mul_one, ENNReal.ofReal_mul hr0.le,
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine add_le_add hsize ?_
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hrn
  refine (hsw.discreteRelEntropy_le_of_reading_le hP hN j hQ' hread).trans ?_
  gcongr
  refine (InformationTheory.discreteRelEntropy_le_mul_lintegral_size (P : Measure T) Q' sz hP hc.le
    hfl).trans ?_
  gcongr

/-- **The expected size of a stage law from below, at every base and every repeat measure.** For a
budgeted sweep on a slack clock at a budget `0 ≤ δ < 1`, against a base with an exponential moment
of the size and at most `e^{cK + d}` outcomes of size below each `K`: for every `δ' > δ`, the law of
the draw of index `i` has expected size at least `sps_{δ'}((δ' − δ) i/(2δ'))`, `sps` the spread size
of the base, for all large `i`. Once the stages spend their budget, a stage of `m` draws discovers
`(1 − δ)m` outcomes, and its heavy outcomes are few. -/
theorem eventually_spreadSize_le_lintegral_size (hsw : IsBudgetedSweep C P sz R δ η N law) {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {t M : ℝ} (ht : 0 < t)
    (hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂(P : Measure T) ≤ ENNReal.ofReal M)
    {c d : ℝ} (hcount : ∀ K : ℕ, ∑' τ, {τ | sz τ < K}.indicator (fun _ => (1 : ℝ≥0∞)) τ ≤
      ENNReal.ofReal (Real.exp (c * K + d))) {δ' : ℝ} (hδδ : δ < δ') :
    ∀ᶠ i : ℕ in atTop, spreadSize (P : Measure T) sz δ' ((δ' - δ) / (2 * δ') * i) ≤
      ∫⁻ τ, (sz τ : ℝ≥0∞) ∂(law (stageOf N i) : Measure T) := by
  classical
  obtain ⟨j₀, hj₀⟩ := hsw.eventually_stageStrength_pos hN hδ1 ht hM hcount
  refine (eventually_ge_atTop (N (j₀ + 1) + 1)).mono fun i hi => ?_
  obtain ⟨k, hk⟩ : ∃ k, stageOf N i = k + 1 := by
    refine ⟨stageOf N i - 1, ?_⟩
    have : stageOf N i ≠ 0 := fun h => by
      have := hN.stageOf_eq_zero_iff.1 h
      have : N 1 ≤ N (j₀ + 1) := hN.strictMono.monotone (by omega)
      omega
    omega
  obtain ⟨hki1, hki2⟩ := hN.stageOf_eq_succ_iff.1 hk
  have hkj : j₀ ≤ k := by
    by_contra hlt
    push Not at hlt
    have : N (k + 2) ≤ N (j₀ + 1) := hN.strictMono.monotone (by omega)
    omega
  rw [hk]
  have hT1 := (hsw.total_succ_facts hN k).2 (hj₀ k hkj)
  have hT2 := (hsw.total_succ_facts hN (k + 1)).1
  have hadd := Ramp.total_earlierStages_succ_eq_add hN R law (k + 1)
  obtain ⟨hmS, hm2, -⟩ := RepeatPenalty.stageDrawCount_succ_facts hN k
  set m : ℕ := stageDrawCount N (N (k + 1 + 1)) (k + 1) with hm
  set Q : Measure T := (law (k + 1) : Measure T) with hQd
  have hsp := R.sub_expectedDistinct_single_le_mul_stagePart
    (fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law (k + 1) i) Q m
  set ν : ℝ := (DrawFamily.single Q m).expectedDistinct.toReal with hν
  have hgain : (1 - δ) * m ≤ ν := by
    have : δ * (N (k + 1 + 1) : ℝ) = δ * N (k + 1) + δ * m := by rw [hmS]; ring
    linarith
  have hireal : (i : ℝ) < N (k + 1 + 1) := by exact_mod_cast hki2
  have hmi : (i : ℝ) < 2 * m := by linarith
  have hmpos : (0 : ℝ) < m := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hδ'0 : 0 < δ' := hδ0.trans_lt hδδ
  set X : ℝ := (δ' - δ) / (2 * δ') * i with hX
  have hX0 : 0 ≤ X := by have := sub_pos.2 hδδ; positivity
  have hXm : δ' * X ≤ (δ' - δ) * m := by
    have h1 : δ' * X = (δ' - δ) * (i / 2) := by rw [hX]; field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_pos.2 hδδ).le
  refine spreadSize_le (hsw.isMember (k + 1)).of_truncatedSize ?_
  set H : Set T := {τ | 1 < ENNReal.ofReal X * Q {τ}} with hH
  set y : ℝ := (Q H).toReal with hy
  have hy1 : y ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  -- there are at most `X·Q(H)` heavy outcomes
  have hfew : ∑' τ, {τ | τ ∉ Hᶜ ∧ (0 : ℕ) < 1}.indicator (fun _ => (1 : ℝ≥0∞)) τ ≤
      ENNReal.ofReal X * Q H := by
    rw [← Measure.tsum_indicator_apply_singleton Q H MeasurableSet.of_discrete,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    by_cases hτ : τ ∈ H
    · rw [Set.indicator_of_mem (by simpa using hτ), Set.indicator_of_mem hτ]
      exact (show 1 < ENNReal.ofReal X * Q {τ} from hτ).le
    · rw [Set.indicator_of_notMem (by simpa using hτ)]; exact zero_le
  have hνle : ν ≤ m * (1 - y) + X * y := by
    have h1 : (DrawFamily.single Q m).expectedDistinct ≤
        (m : ℝ≥0∞) * Q Hᶜ + ENNReal.ofReal X * Q H := by
      refine (RepeatPenalty.expectedDistinct_single_le_measure_add Q (fun _ => 0) m le_rfl
        Hᶜ).trans ?_
      simp only [Nat.cast_zero, lintegral_zero, mul_zero, ENNReal.zero_div, add_zero]
      gcongr
    have h2 : Q Hᶜ = ENNReal.ofReal (1 - y) := by
      rw [prob_compl_eq_one_sub MeasurableSet.of_discrete, ENNReal.ofReal_sub 1 hy0,
        ENNReal.ofReal_one, hy, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [h2, ← ENNReal.ofReal_toReal (measure_ne_top Q H), ← hy, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hX0,
      ← ENNReal.ofReal_add (by have := sub_nonneg.2 hy1; positivity) (by positivity)] at h1
    exact ENNReal.toReal_le_of_le_ofReal (by have := sub_nonneg.2 hy1; positivity) h1
  have hyle : y ≤ δ' := by
    by_contra hlt
    rw [not_le] at hlt
    -- `y (m - X) ≤ δ m` against `δ' X ≤ (δ' - δ) m`
    have h1 : y * (m - X) ≤ δ * m := by nlinarith
    have h2 : δ * m ≤ δ' * (m - X) := by nlinarith
    have h3 : 0 ≤ (m : ℝ) - X := by
      by_contra hneg
      rw [not_le] at hneg
      nlinarith [mul_nonneg hδ0 hmpos.le]
    rcases h3.eq_or_lt with h4 | h4
    · have : δ' * m ≤ (δ' - δ) * m := by rw [show X = m by linarith] at hXm; exact hXm
      have hδ00 : δ = 0 := by nlinarith
      have hXm' : X < m := by
        have : X * 2 = i := by rw [hX, hδ00]; field_simp; ring
        linarith
      linarith
    · nlinarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top Q H)]
  exact ENNReal.ofReal_le_ofReal hyle

end IsBudgetedSweep

end CappedRamp

end PricedGrammars

end
