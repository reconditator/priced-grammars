/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.ExactRepeatMeasure
public import PricedGrammars.Sweep.Ramp.SizeCapCertificate
public import PricedGrammars.Sweep.Ramp.SizeCapContract
public import PricedGrammars.Witness.SelfLoopTailWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Sweep.PointBrackets
import PricedGrammars.Sweep.Ramp.RampBudgetAttainability
import PricedGrammars.Sweep.Ramp.RampNormalizerBound
import PricedGrammars.Sweep.Ramp.SizeCapNestingFinite
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Witness.SelfLoopTailTwoClassWitness

/-!
# The strength of the sweep is not monotone: a dip on the grammar `s → a | ⟨A⟩`, `A → ⟨A⟩ | b`

The sweep chooses each stage's law as the ramp of the base's size family truncated at the stage's
frontier, at the least strength meeting the repeat budget. Its budgets only get harder along the
run, yet the strength itself can fall. On `s → a | ⟨A⟩`, `A → ⟨A⟩ | b` at the output rows
`(9/10, 1/10)` and `(1 − 10⁻³⁰, 10⁻³⁰)`, at the exact measure, budget `1/20`, tolerance `10⁻³` and
the geometric clock from `1` (`N₁ = 3`, `N₂ = 9`): stage `0` (three draws, empty history) and
stage `1` (six draws against the three of stage `0`) both have frontier `2`, and the strength
falls from above `8.23` to below `6.63`. The heavy derivation `s → a` must be pushed far down to
fade at stage `0`; at stage `1` the history has already made it stale, and a smaller strength
suffices.

## Main results

* `SelfLoopTailWitness.strength_dip` — the statement above, with the base named by its output rows
  and shown to be the chart image of a share vector at every positive charge.
* `SelfLoopTailWitness.stage_zero_lt_reading`, `stage_zero_reading_le`, `stage_zero_block_mem`,
  `stage_zero_base_lt_reading` — stage `0`: at every strength at most `8.232` the ramp at level `2`
  reads above `1/20`; at the strength `10` it reads at most `1/20`; at the budget its block mass
  lies in `(0.2328, 0.2329)`; the base reads above `1/20`. Each for a base with mass `9/10` on
  `s → a` and at most `10⁻³¹` elsewhere.
* `SelfLoopTailWitness.stage_one_reading_le`, `stage_one_base_lt_reading` — stage `1`: against a
  history of three draws with block mass in `[0.2328, 0.2329]` and at most `10⁻³⁰` elsewhere, the
  ramp at the strength `6.629` reads at most `1/20`, and the base reads above it.
* `SelfLoopTailWitness.isQualifyingLevel_two`, `not_isQualifyingLevel_one` — level `2` qualifies at
  every ratio cap once a strength `λ ≤ 10` meets the budget there (history density at most `10`
  beyond `s → a`, at most nine draws); level `1` does not when the base exceeds the budget.
* `SelfLoopTailWitness.collisionTail_two_le` — the base's order-two tail beyond size `1` is at most
  `10⁻³¹`.
* `SelfLoopTailWitness.exp_3388_lt`, `lt_exp_411`, `lt_exp_46496` — three rational exponential
  brackets.

## Modeling decisions

* **The objects are the sweep.** Frontier and strength are
  `CappedRamp.stageFrontier` and `CappedRamp.stageStrength` of
  `CappedRamp.stageLaws` at the size-bound cap `CappedRamp.RatioCap.size`, over
  `Ramp.exactMeasure`; the base law is the derivation measure of the rows. That a
  qualifying level below which none qualifies is the frontier is another module's lemma
  (`CappedRamp.truncationLevel_eq_of_isQualifyingLevel` of `SizeCapStages`), used here.
* **Pricing coordinates.** The base is named by its output rows and the statement proves it is
  `chart γ w` for a share vector `w` at every positive charge; each stage law is named by its
  extremal property.
* **Certified numerics.** Every comparison is a rational inequality or a truncated Taylor bracket
  of `exp`; the sea of long derivations contributes at most `N²·10⁻³⁰` to a reading.

## Scope

This module is a witness: a hand-built grammar showing that the strength of the sweep need not
be nondecreasing from one stage to the next; nothing here is a result about every admissible
grammar.

One witness grammar, one base, one repeat measure (the exact one), one budget, tolerance and
clock, and two stages. The qualification lemma reads any ratio cap only through its bound
`e^{λΛ}`. Whether the strength is eventually nondecreasing along a run is not addressed. The
bounds on the strengths are one-sided brackets, not their values.

## Tags

witness, sweep, strength, frontier, exact measure, repeat budget, non-monotone
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace SelfLoopTailWitness

open Skeleton DerivationLaw ClassInvariantLaw Occupancy Ramp

/-! ### Three exponential brackets -/

/-- `e^{3.388} < 9 (1 − q_a)/q_a` at `q_a = 2329/10⁴`. -/
lemma exp_3388_lt : Real.exp (3388 / 1000) < 9 * (1 - 2329 / 10 ^ 4) / (2329 / 10 ^ 4) := by
  have h := Real.exp_bound' (x := 847 / 1000) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : Real.exp (3388 / 1000) = Real.exp (847 / 1000) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  calc Real.exp (847 / 1000) ^ 4 ≤ (23331 / 10000) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    _ < _ := by norm_num

/-- `9 (1 − q_b)/q_b < e^{4.11}` at `q_b = 2328/10⁴`. -/
lemma lt_exp_411 : 9 * (1 - 2328 / 10 ^ 4) / (2328 / 10 ^ 4) < Real.exp (411 / 100) := by
  have h := Real.sum_le_exp_of_nonneg (x := 822 / 1000) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : Real.exp (411 / 100) = Real.exp (822 / 1000) ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  calc _ < (2252 / 1000 : ℝ) ^ 5 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 5

/-- `9 (1 − q_c)/q_c < e^{4.6496}` at `q_c = 794/10⁴`. -/
lemma lt_exp_46496 : 9 * (1 - 794 / 10 ^ 4) / (794 / 10 ^ 4) < Real.exp (46496 / 10000) := by
  have h := Real.sum_le_exp_of_nonneg (x := 2906 / 3125) (by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : Real.exp (46496 / 10000) = Real.exp (2906 / 3125) ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  calc _ < (25341 / 10000 : ℝ) ^ 5 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 5

/-- The stationarity relation solved for the ratio: `q e^{−λς} = 9(1 − q) e^{−λφ}` gives
`q e^{λ(φ − ς)} = 9 (1 − q)`. -/
lemma mul_exp_eq_of_rel {q l ς φ : ℝ}
    (h : q * Real.exp (-(l * ς)) = 9 * (1 - q) * Real.exp (-(l * φ))) :
    q * Real.exp (l * (φ - ς)) = 9 * (1 - q) := by
  have e : Real.exp (l * (φ - ς)) = Real.exp (-(l * ς)) * Real.exp (l * φ) := by
    rw [← Real.exp_add]; ring_nf
  rw [e, ← mul_assoc, h, mul_assoc, ← Real.exp_add]
  simp

/-! ### Stage `0`: three draws, no history -/

section Stages

variable {Pm : ProbabilityMeasure (skeleton.Derivation 0)}
  (hb : ((Pm : Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal = 9 / 10)
  (hsea : ∀ τ, τ ≠ tailDeriv 0 →
    ((Pm : Measure (skeleton.Derivation 0)) {τ}).toReal ≤ 1 / 10 ^ 31)
include hb hsea

/-- The ramp at level `2` puts at most `10⁻³⁰` on every derivation other than `s → a`. Here, on
`SelfLoopTailWitness.skeleton`, the base is a probability law giving `9/10` to `s → a` and at most
`10⁻³¹` to every other derivation, and the repeat measure is the exact one; every history law is a
probability law giving at most `10⁻³⁰` to each derivation other than `s → a`, and `m ≥ 1` is the
number of draws of the stage. -/
lemma truncatedProjection_two_le {κ : Type*} {F : DrawFamily (skeleton.Derivation 0) κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (hε : ∀ k ∈ F.stages, ∀ τ, τ ≠ tailDeriv 0 → (F.law k {τ}).toReal ≤ 1 / 10 ^ 30)
    (τ : skeleton.Derivation 0) (hτ : τ ≠ tailDeriv 0) :
    ((truncatedProjection Pm nodeCount 2 exactMeasure F m lam :
      Measure (skeleton.Derivation 0)) {τ}).toReal ≤ 1 / 10 ^ 30 := by
  obtain ⟨hpt, -⟩ := truncatedProjection_two_spec Pm hb hsea hF hm lam le_rfl hε
  rw [hpt τ hτ]
  have h1 := hsea τ hτ
  have hq0 : 0 ≤ ((truncatedProjection Pm nodeCount 2 exactMeasure F m lam :
      Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal := ENNReal.toReal_nonneg
  have hq1 : ((truncatedProjection Pm nodeCount 2 exactMeasure F m lam :
      Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have h0 := ENNReal.toReal_nonneg (a := (Pm : Measure (skeleton.Derivation 0)) {τ})
  nlinarith

/-- **Up to the strength `8.232` stage `0` exceeds the budget**: with no history and three draws,
the ramp at level `2` at any strength `λ ≤ 8.232` reads above `1/20`. Here, on
`SelfLoopTailWitness.skeleton`, the base is a probability law giving `9/10` to `s → a` and at most
`10⁻³¹` to every other derivation, and the repeat measure is the exact one. -/
theorem stage_zero_lt_reading {κ : Type*} {F : DrawFamily (skeleton.Derivation 0) κ}
    (hF0 : F.stages = ∅) (lam : ℝ≥0) (hlam : (lam : ℝ) ≤ 8232 / 1000) :
    1 / 20 < exactMeasure.reading F
      (truncatedProjection Pm nodeCount 2 exactMeasure F 3 lam :
        Measure (skeleton.Derivation 0)) 3 := by
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) := by simp [hF0]
  have hε : ∀ k ∈ F.stages, ∀ τ, τ ≠ tailDeriv 0 → (F.law k {τ}).toReal ≤ 1 / 10 ^ 30 := by
    simp [hF0]
  have hmiss : F.missProb (tailDeriv 0) = 1 := by simp [DrawFamily.missProb, hF0]
  have hdc : F.drawCount = 0 := by simp [DrawFamily.drawCount, hF0]
  obtain ⟨-, ς, hς0, -, hrel⟩ :=
    truncatedProjection_two_spec Pm hb hsea hF (m := 3) (by norm_num) lam le_rfl hε
  have hεQ := truncatedProjection_two_le hb hsea hF (m := 3) (by norm_num) lam hε
  obtain ⟨hlo, -⟩ := reading_exactMeasure_mem_of_point hF
    (truncatedProjection Pm nodeCount 2 exactMeasure F 3 lam :
      Measure (skeleton.Derivation 0)) (m := 3) (by norm_num) (tailDeriv 0)
    (by norm_num) hε hεQ (by rw [hdc]; norm_num)
  set q := ((truncatedProjection Pm nodeCount 2 exactMeasure F 3 lam :
    Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal with hq
  rw [hmiss, ENNReal.toReal_one, one_mul] at hrel
  simp only [hF0, hmiss, hdc, Finset.sum_empty, ENNReal.toReal_one, one_mul] at hlo
  norm_num at hrel hlo
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hqa : 2329 / 10 ^ 4 < q := by
    by_contra hcon'
    have hcon := not_lt.1 hcon'
    have hl0 := lam.coe_nonneg
    have hE : Real.exp (-(lam * ς)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hg0 : 0 ≤ 1 - (1 - q) ^ 2 := by nlinarith
    have hg1 : 1 - (1 - q) ^ 2 ≤ 1 - (1 - 2329 / 10 ^ 4) ^ 2 := by nlinarith
    have hg : (lam : ℝ) * (1 - (1 - q) ^ 2) ≤ 3388 / 1000 := by nlinarith
    set X := Real.exp (3388 / 1000) with hX
    have hXpos : 0 < X := Real.exp_pos _
    have hX1 : X * (2329 / 10 ^ 4) < 9 * (1 - 2329 / 10 ^ 4) := by
      have := exp_3388_lt
      rw [lt_div_iff₀ (by norm_num)] at this
      exact this
    have hE1 : 1 ≤ Real.exp (-(lam * (1 - (1 - q) ^ 2))) * X := by
      rw [hX, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hE1' := Real.exp_pos (-(lam * (1 - (1 - q) ^ 2)))
    have hlhs : q * Real.exp (-(lam * ς)) ≤ q := mul_le_of_le_one_right hq0 hE
    nlinarith [mul_le_mul_of_nonneg_left hE1 (by linarith : (0 : ℝ) ≤ 9 * (1 - q))]
  have hB : 1 / 20 < (3 * q - (1 - (1 - q) ^ 3)) / 3 := by
    have ha : (0 : ℝ) ≤ q - 2329 / 10 ^ 4 := by linarith
    nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - q), mul_nonneg ha hq0]
  linarith

/-- **At the strength `10` stage `0` meets the budget**: with no history and three draws, the ramp
at level `2` reads at most `1/20`. Here, on `SelfLoopTailWitness.skeleton`, the base is a
probability law giving `9/10` to `s → a` and at most `10⁻³¹` to every other derivation, and the
repeat measure is the exact one. -/
theorem stage_zero_reading_le {κ : Type*} {F : DrawFamily (skeleton.Derivation 0) κ}
    (hF0 : F.stages = ∅) :
    exactMeasure.reading F
      (truncatedProjection Pm nodeCount 2 exactMeasure F 3 10 :
        Measure (skeleton.Derivation 0)) 3 ≤ 1 / 20 := by
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) := by simp [hF0]
  have hε : ∀ k ∈ F.stages, ∀ τ, τ ≠ tailDeriv 0 → (F.law k {τ}).toReal ≤ 1 / 10 ^ 30 := by
    simp [hF0]
  have hmiss : F.missProb (tailDeriv 0) = 1 := by simp [DrawFamily.missProb, hF0]
  have hdc : F.drawCount = 0 := by simp [DrawFamily.drawCount, hF0]
  obtain ⟨-, ς, hς0, hς1, hrel⟩ :=
    truncatedProjection_two_spec Pm hb hsea hF (m := 3) (by norm_num) 10 le_rfl hε
  have hεQ := truncatedProjection_two_le hb hsea hF (m := 3) (by norm_num) 10 hε
  obtain ⟨-, hup⟩ := reading_exactMeasure_mem_of_point hF
    (truncatedProjection Pm nodeCount 2 exactMeasure F 3 10 :
      Measure (skeleton.Derivation 0)) (m := 3) (by norm_num) (tailDeriv 0)
    (by norm_num) hε hεQ (by rw [hdc]; norm_num)
  set q := ((truncatedProjection Pm nodeCount 2 exactMeasure F 3 10 :
    Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal with hq
  rw [hmiss, ENNReal.toReal_one, one_mul] at hrel
  simp only [hF0, hmiss, hdc, Finset.sum_empty, ENNReal.toReal_one, one_mul] at hup
  rw [hdc] at hς1
  have hrel' := mul_exp_eq_of_rel hrel
  norm_num at hrel' hup hς1
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hqb : q < 2328 / 10 ^ 4 := by
    by_contra hcon'
    have hcon := not_lt.1 hcon'
    have hg : 411 / 100 ≤ 10 * (1 - (1 - q) ^ 2 - ς) := by nlinarith
    have hE := Real.exp_le_exp.2 hg
    have hX := lt_exp_411
    rw [div_lt_iff₀ (by norm_num)] at hX
    have hXpos := Real.exp_pos (411 / 100)
    nlinarith [mul_le_mul_of_nonneg_left hE hq0]
  have hB : (3 * q - (1 - (1 - q) ^ 3)) / 3 + 3 * (1 / 10 ^ 30) ≤ 1 / 20 := by
    have ha : (0 : ℝ) ≤ 2328 / 10 ^ 4 - q := by linarith
    nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - q), mul_nonneg ha hq0]
  norm_num at hB
  linarith

/-- **The block mass at the budget, stage `0`**: if the ramp at level `2` reads exactly `1/20` with
no history and three draws, its mass on `s → a` lies in `(0.2328, 0.2329)`. Here, on
`SelfLoopTailWitness.skeleton`, the base is a probability law giving `9/10` to `s → a` and at most
`10⁻³¹` to every other derivation, and the repeat measure is the exact one. -/
theorem stage_zero_block_mem {κ : Type*} {F : DrawFamily (skeleton.Derivation 0) κ}
    (hF0 : F.stages = ∅) (lam : ℝ≥0)
    (h : exactMeasure.reading F (truncatedProjection Pm nodeCount 2 exactMeasure F 3 lam :
        Measure (skeleton.Derivation 0)) 3 = 1 / 20) :
    2328 / 10 ^ 4 < ((truncatedProjection Pm nodeCount 2 exactMeasure F 3 lam :
        Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal ∧
      ((truncatedProjection Pm nodeCount 2 exactMeasure F 3 lam :
        Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal < 2329 / 10 ^ 4 := by
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) := by simp [hF0]
  have hε : ∀ k ∈ F.stages, ∀ τ, τ ≠ tailDeriv 0 → (F.law k {τ}).toReal ≤ 1 / 10 ^ 30 := by
    simp [hF0]
  have hmiss : F.missProb (tailDeriv 0) = 1 := by simp [DrawFamily.missProb, hF0]
  have hdc : F.drawCount = 0 := by simp [DrawFamily.drawCount, hF0]
  have hεQ := truncatedProjection_two_le hb hsea hF (m := 3) (by norm_num) lam hε
  obtain ⟨hlo, hup⟩ := reading_exactMeasure_mem_of_point hF
    (truncatedProjection Pm nodeCount 2 exactMeasure F 3 lam :
      Measure (skeleton.Derivation 0)) (m := 3) (by norm_num) (tailDeriv 0)
    (by norm_num) hε hεQ (by rw [hdc]; norm_num)
  set q := ((truncatedProjection Pm nodeCount 2 exactMeasure F 3 lam :
    Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal with hq
  simp only [hF0, hmiss, hdc, Finset.sum_empty, ENNReal.toReal_one, one_mul] at hlo hup
  rw [h] at hlo hup
  norm_num at hlo hup
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  constructor
  · by_contra hcon'
    have hcon := not_lt.1 hcon'
    have ha : (0 : ℝ) ≤ 2328 / 10 ^ 4 - q := by linarith
    nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - q), mul_nonneg ha hq0]
  · by_contra hcon'
    have hcon := not_lt.1 hcon'
    have ha : (0 : ℝ) ≤ q - 2329 / 10 ^ 4 := by linarith
    nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - q), mul_nonneg ha hq0]

/-- **The base exceeds the budget at stage `0`**: three draws from the base, with no history, read
above `1/20`. Here, on `SelfLoopTailWitness.skeleton`, the base is a probability law giving `9/10`
to `s → a` and at most `10⁻³¹` to every other derivation, and the repeat measure is the exact one.
-/
theorem stage_zero_base_lt_reading {κ : Type*} {F : DrawFamily (skeleton.Derivation 0) κ}
    (hF0 : F.stages = ∅) :
    1 / 20 < exactMeasure.reading F (Pm : Measure (skeleton.Derivation 0)) 3 := by
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) := by simp [hF0]
  have hmiss : F.missProb (tailDeriv 0) = 1 := by simp [DrawFamily.missProb, hF0]
  have hdc : F.drawCount = 0 := by simp [DrawFamily.drawCount, hF0]
  obtain ⟨hlo, -⟩ := reading_exactMeasure_mem_of_point hF
    (Pm : Measure (skeleton.Derivation 0)) (m := 3) (by norm_num) (tailDeriv 0)
    (ε := 1 / 10 ^ 30) (by norm_num) (by simp [hF0])
    (fun τ hτ => (hsea τ hτ).trans (by norm_num)) (by rw [hdc]; norm_num)
  simp only [hF0, hmiss, hdc, Finset.sum_empty, ENNReal.toReal_one, one_mul, hb] at hlo
  norm_num at hlo
  linarith

/-! ### Stage `1`: six draws against three -/

/-- **At the strength `6.629` stage `1` meets the budget.** Against a history of three draws whose
laws put mass `q₀ ∈ [0.2328, 0.2329]` on `s → a` (total and miss probability as for three draws from
one law) and at most `10⁻³⁰` elsewhere, six draws from the ramp at level `2` at the strength `6.629`
read at most `1/20`. Here, on `SelfLoopTailWitness.skeleton`, the base is a probability law giving
`9/10` to `s → a` and at most `10⁻³¹` to every other derivation, and the repeat measure is the exact
one; every history law is a probability law. -/
theorem stage_one_reading_le {κ : Type*} {F : DrawFamily (skeleton.Derivation 0) κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hε : ∀ k ∈ F.stages, ∀ τ, τ ≠ tailDeriv 0 → (F.law k {τ}).toReal ≤ 1 / 10 ^ 30)
    {q₀ : ℝ} (hq₀ : 2328 / 10 ^ 4 ≤ q₀) (hq₀' : q₀ ≤ 2329 / 10 ^ 4) (hdc : F.drawCount = 3)
    (hsum : ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {tailDeriv 0}).toReal = 3 * q₀)
    (hmiss : (F.missProb (tailDeriv 0)).toReal = (1 - q₀) ^ 3) :
    exactMeasure.reading F
      (truncatedProjection Pm nodeCount 2 exactMeasure F 6 (6629 / 1000) :
        Measure (skeleton.Derivation 0)) 6 ≤ 1 / 20 := by
  obtain ⟨-, ς, hς0, hς1, hrel⟩ :=
    truncatedProjection_two_spec Pm hb hsea hF (m := 6) (by norm_num) (6629 / 1000) le_rfl hε
  have hεQ := truncatedProjection_two_le hb hsea hF (m := 6) (by norm_num) (6629 / 1000) hε
  obtain ⟨-, hup⟩ := reading_exactMeasure_mem_of_point hF
    (truncatedProjection Pm nodeCount 2 exactMeasure F 6 (6629 / 1000) :
      Measure (skeleton.Derivation 0)) (m := 6) (by norm_num) (tailDeriv 0)
    (by norm_num) hε hεQ (by rw [hdc]; norm_num)
  set q := ((truncatedProjection Pm nodeCount 2 exactMeasure F 6 (6629 / 1000) :
    Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal with hq
  rw [hmiss] at hrel
  rw [hsum, hmiss, hdc] at hup
  rw [hdc] at hς1
  have hrel' := mul_exp_eq_of_rel hrel
  norm_num at hrel' hup hς1
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hA0 : 0 ≤ (1 - q₀) ^ 3 := pow_nonneg (by linarith) _
  have hA1 : (1 - q₀) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hqc : q < 794 / 10 ^ 4 := by
    by_contra hcon'
    have hcon := not_lt.1 hcon'
    have hA : (1 - q₀) ^ 3 ≤ (1 - 2328 / 10 ^ 4) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hC : (1 - q) ^ 5 ≤ (1 - 794 / 10 ^ 4) ^ 5 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 5
    have hAC : (1 - q₀) ^ 3 * (1 - q) ^ 5 ≤ (1 - 2328 / 10 ^ 4) ^ 3 * (1 - 794 / 10 ^ 4) ^ 5 :=
      mul_le_mul hA hC (pow_nonneg (by linarith) _) (by norm_num)
    have hg : 46496 / 10000 ≤ 6629 / 1000 * (1 - (1 - q₀) ^ 3 * (1 - q) ^ 5 - ς) := by
      nlinarith
    have hE := Real.exp_le_exp.2 hg
    have hX := lt_exp_46496
    rw [div_lt_iff₀ (by norm_num)] at hX
    have hXpos := Real.exp_pos (46496 / 10000)
    nlinarith [mul_le_mul_of_nonneg_left hE hq0]
  -- the block excess is nondecreasing in both block masses
  have h6 := pow_sub_pow_le_natCast_mul (by linarith : (0 : ℝ) ≤ 1 - 794 / 10 ^ 4)
    (by linarith : 1 - 794 / 10 ^ 4 ≤ 1 - q) (by linarith) 6
  have h3 := pow_sub_pow_le_natCast_mul (by linarith : (0 : ℝ) ≤ 1 - 2329 / 10 ^ 4)
    (by linarith : 1 - 2329 / 10 ^ 4 ≤ 1 - q₀) (by linarith) 3
  have hC6 : (1 - (794 : ℝ) / 10 ^ 4) ^ 6 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hC0 : 0 ≤ (1 - (794 : ℝ) / 10 ^ 4) ^ 6 := pow_nonneg (by norm_num) _
  have hstep1 : 6 * q + (1 - q₀) ^ 3 * (1 - q) ^ 6 ≤
      6 * (794 / 10 ^ 4) + (1 - q₀) ^ 3 * (1 - 794 / 10 ^ 4) ^ 6 := by
    push_cast at h6
    nlinarith [mul_le_mul_of_nonneg_left h6 hA0]
  have hstep2 : 3 * q₀ + (1 - q₀) ^ 3 * (1 - 794 / 10 ^ 4) ^ 6 ≤
      3 * (2329 / 10 ^ 4) + (1 - 2329 / 10 ^ 4) ^ 3 * (1 - 794 / 10 ^ 4) ^ 6 := by
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_right h3 hC0]
  have hfin : (6 * (794 / 10 ^ 4) + 3 * (2329 / 10 ^ 4) - 1 +
      (1 - 2329 / 10 ^ 4) ^ 3 * (1 - 794 / 10 ^ 4) ^ 6 : ℝ) / 9 + 9 * (1 / 10 ^ 30) ≤
      1 / 20 := by norm_num
  linarith

/-- **The base exceeds the budget at stage `1`**: six draws from the base after the history read
above `1/20`. The base has mass `9/10` on the derivation `s → a` and at most `10⁻³¹` at every other
one; the history is three draws from laws that give every other derivation at most `10⁻³⁰`. -/
theorem stage_one_base_lt_reading {κ : Type*} {F : DrawFamily (skeleton.Derivation 0) κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hε : ∀ k ∈ F.stages, ∀ τ, τ ≠ tailDeriv 0 → (F.law k {τ}).toReal ≤ 1 / 10 ^ 30)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hq₀' : q₀ ≤ 1) (hdc : F.drawCount = 3)
    (hsum : ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {tailDeriv 0}).toReal = 3 * q₀)
    (hmiss : (F.missProb (tailDeriv 0)).toReal = (1 - q₀) ^ 3) :
    1 / 20 < exactMeasure.reading F (Pm : Measure (skeleton.Derivation 0)) 6 := by
  obtain ⟨hlo, -⟩ := reading_exactMeasure_mem_of_point hF
    (Pm : Measure (skeleton.Derivation 0)) (m := 6) (by norm_num) (tailDeriv 0)
    (ε := 1 / 10 ^ 30) (by norm_num) hε
    (fun τ hτ => (hsea τ hτ).trans (by norm_num)) (by rw [hdc]; norm_num)
  rw [hsum, hmiss, hdc, hb] at hlo
  norm_num at hlo
  have hA0 : 0 ≤ (1 - q₀) ^ 3 := pow_nonneg (by linarith) _
  nlinarith

/-! ### Level `2` qualifies, level `1` does not -/

omit hb in
/-- **The order-two tail at level `2` is at most `10⁻³¹`**. Here the base is a probability law
giving at most `10⁻³¹` to every derivation of `SelfLoopTailWitness.skeleton` other than `s → a`. -/
lemma collisionTail_two_le :
    collisionTail (Pm : Measure (skeleton.Derivation 0)) nodeCount 2 ≤
      ENNReal.ofReal (1 / 10 ^ 31) := by
  rw [collisionTail_eq_tsum]
  have hpt : ∀ τ, {τ : skeleton.Derivation 0 | 2 ≤ nodeCount τ}.indicator
      (fun τ => (Pm : Measure (skeleton.Derivation 0)) {τ} ^ 2) τ ≤
        ENNReal.ofReal (1 / 10 ^ 31) * (Pm : Measure (skeleton.Derivation 0)) {τ} := by
    intro τ
    by_cases hτ : 2 ≤ nodeCount τ
    · rw [Set.indicator_of_mem (show τ ∈ {τ : skeleton.Derivation 0 | 2 ≤ nodeCount τ}
        from hτ), sq]
      have hne : τ ≠ tailDeriv 0 := by
        rintro rfl
        rw [nodeCount_tailDeriv] at hτ
        omega
      have hle : (Pm : Measure (skeleton.Derivation 0)) {τ} ≤ ENNReal.ofReal (1 / 10 ^ 31) :=
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num)).2 (hsea τ hne)
      exact mul_le_mul_left hle _
    · rw [Set.indicator_of_notMem (show τ ∉ {τ : skeleton.Derivation 0 | 2 ≤ nodeCount τ}
        from hτ)]
      exact zero_le
  have hsum : ∑' τ, (Pm : Measure (skeleton.Derivation 0)) {τ} = 1 := by
    have := Measure.tsum_indicator_apply_singleton (Pm : Measure (skeleton.Derivation 0))
      Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at this
    rw [this, measure_univ]
  calc _ ≤ ∑' τ, ENNReal.ofReal (1 / 10 ^ 31) * (Pm : Measure (skeleton.Derivation 0)) {τ} :=
        ENNReal.tsum_le_tsum hpt
    _ = ENNReal.ofReal (1 / 10 ^ 31) := by rw [ENNReal.tsum_mul_left, hsum, mul_one]

omit hb in
/-- **Level `2` qualifies** when some strength `λ ≤ 10` meets the budget `1/20` there: at a stage of
`m` draws against a history whose laws have density at most `10` against the base beyond `s → a` and
with `N − 1 ≤ 8`, `N` the number of draws of the history and the stage together, at every ratio cap,
with tolerance `10⁻³`. Here, on `SelfLoopTailWitness.skeleton`, the base is a probability law giving
at most `10⁻³¹` to every derivation other than `s → a`, and the repeat measure is the exact one. -/
theorem isQualifyingLevel_two (C : CappedRamp.RatioCap.{0} (skeleton.Derivation 0))
    {κ : Type} {F : DrawFamily (skeleton.Derivation 0) κ}
    (hdens : ∀ k ∈ F.stages, ∀ τ, τ ≠ tailDeriv 0 →
      F.law k {τ} ≤ 10 * (Pm : Measure (skeleton.Derivation 0)) {τ})
    {m : ℕ} (hN : F.drawCount + m - 1 ≤ 8) {lam : ℝ≥0} (hlam : lam ≤ 10)
    (hread : exactMeasure.reading F (truncatedProjection Pm nodeCount 2 exactMeasure F m lam :
      Measure (skeleton.Derivation 0)) m ≤ 1 / 20) :
    CappedRamp.IsQualifyingLevel C Pm nodeCount exactMeasure (1 / 20) (1 / 1000) F m 2 := by
  have hle : leastStrength Pm nodeCount ((2 : ℕ) : ℕ∞) exactMeasure F m (1 / 20) ≤ lam :=
    leastStrength_le hread
  have hne : leastStrength Pm nodeCount ((2 : ℕ) : ℕ∞) exactMeasure F m (1 / 20) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  set L := (leastStrength Pm nodeCount ((2 : ℕ) : ℕ∞) exactMeasure F m (1 / 20)).toNNReal
    with hLdef
  have hL : (L : ℝ) ≤ 10 := by
    have : L ≤ lam := by
      rw [hLdef]
      exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe _)
    exact_mod_cast this.trans hlam
  have hK : ∀ k ∈ F.stages,
      tailDensityRatio (F.law k) (Pm : Measure (skeleton.Derivation 0)) nodeCount 2 ≤ 10 := by
    intro k hk
    refine iSup₂_le fun τ hτ => ?_
    have hne : τ ≠ tailDeriv 0 := by
      rintro rfl
      rw [nodeCount_tailDeriv] at hτ
      omega
    exact ENNReal.div_le_of_le_mul (hdens k hk τ hne)
  have hK' : ∀ k ∈ F.stages,
      tailDensityRatio (F.law k) (Pm : Measure (skeleton.Derivation 0)) nodeCount 2 ≠ ⊤ :=
    fun k hk => ne_top_of_le_ne_top (by norm_num) (hK k hk)
  refine ⟨by norm_num, ⟨_, isMember_minimizer Pm _ exactMeasure F m lam, hread⟩, hne,
    CappedRamp.sharpTailBound_ne_top C hK', ?_⟩
  -- the tail certificate is tiny
  have he10 : Real.exp 10 ≤ 60000 := by
    have h := Real.exp_one_lt_d9
    have he : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    calc Real.exp 1 ^ 10 ≤ (2.7182818286 : ℝ) ^ 10 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h.le 10
      _ ≤ 60000 := by norm_num
  have hD : CappedRamp.sharpDensityBound C Pm nodeCount exactMeasure F m L 2 ≤
      ENNReal.ofReal 60000 := by
    refine max_le ((C.le_exp Pm nodeCount exactMeasure F m L 2).trans
      (ENNReal.ofReal_le_ofReal ?_)) (Finset.sup_le fun k hk => (hK k hk).trans ?_)
    · rw [bound_exactMeasure, mul_one]
      exact (Real.exp_le_exp.2 hL).trans he10
    · rw [show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by simp]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hCT : collisionTail (Pm : Measure (skeleton.Derivation 0)) nodeCount 2 ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal (1 / 10 ^ 15) := by
    have h1 : collisionTail (Pm : Measure (skeleton.Derivation 0)) nodeCount 2 ≤
        ENNReal.ofReal ((1 / 10 ^ 15) ^ (2 : ℝ)) :=
      (collisionTail_two_le hsea).trans (ENNReal.ofReal_le_ofReal (by norm_num))
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul
      (by norm_num)]
    norm_num
  have hNc : ((F.drawCount + m - 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal 8 := by
    calc ((F.drawCount + m - 1 : ℕ) : ℝ≥0∞) ≤ ((8 : ℕ) : ℝ≥0∞) := by exact_mod_cast hN
      _ = ENNReal.ofReal 8 := by simp
  have hT : CappedRamp.sharpTailBound C Pm nodeCount exactMeasure F m L 2 ≤
      ENNReal.ofReal 8 * ENNReal.ofReal 60000 * ENNReal.ofReal (1 / 10 ^ 15) :=
    mul_le_mul' (mul_le_mul' hNc hD) hCT
  have ht : (CappedRamp.sharpTailBound C Pm nodeCount exactMeasure F m L 2).toReal ≤
      48 / 10 ^ 11 := by
    refine (ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) hT).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  set t := (CappedRamp.sharpTailBound C Pm nodeCount exactMeasure F m L 2).toReal
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  have hx : |2 * (L : ℝ) * t| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hexp := (abs_le.1 (Real.abs_exp_sub_one_le hx)).2
  rw [abs_of_nonneg (by positivity)] at hexp
  change sharpGap L (exactMeasure.bound F m) _ t ≤ 1 / 1000
  rw [bound_exactMeasure, sharpGap, ← hLdef]
  have hmin := min_le_left (2 * 1 * (Real.exp (2 * L * t) - 1))
    (CappedRamp.gapConstant C Pm nodeCount exactMeasure F m L 2 *
      (Real.exp (2 * L * t) - 1) ^ 2)
  have h0 := mul_le_mul_of_nonneg_left hmin hL0
  have h1 : (L : ℝ) * t ≤ 10 * (48 / 10 ^ 11) := mul_le_mul hL ht ht0 (by norm_num)
  have h2 : (L : ℝ) * ((L : ℝ) * t) ≤ 10 * (10 * (48 / 10 ^ 11)) :=
    mul_le_mul hL h1 (by positivity) (by norm_num)
  have h3 : (L : ℝ) * (2 * 1 * (Real.exp (2 * L * t) - 1)) ≤ (L : ℝ) * (8 * ((L : ℝ) * t)) :=
    mul_le_mul_of_nonneg_left (by linarith) hL0
  calc 2 * (L : ℝ) * t + (L : ℝ) * min (2 * 1 * (Real.exp (2 * L * t) - 1))
        (CappedRamp.gapConstant C Pm nodeCount exactMeasure F m L 2 *
          (Real.exp (2 * L * t) - 1) ^ 2)
      ≤ 2 * ((L : ℝ) * t) + 8 * ((L : ℝ) * ((L : ℝ) * t)) := by
        have e1 : 2 * (L : ℝ) * t = 2 * ((L : ℝ) * t) := by ring
        have e2 : (L : ℝ) * (8 * ((L : ℝ) * t)) = 8 * ((L : ℝ) * ((L : ℝ) * t)) := by ring
        linarith [h0.trans h3]
    _ ≤ 1 / 1000 := by linarith

omit hb hsea in
/-- **Level `1` does not qualify** when the base reads above the budget `1/20`: at level `1` the
family is the base alone. Here the base is a probability law, the grammar is
`SelfLoopTailWitness.skeleton`, and the repeat measure is the exact one. -/
theorem not_isQualifyingLevel_one (C : CappedRamp.RatioCap.{0} (skeleton.Derivation 0))
    {κ : Type} {F : DrawFamily (skeleton.Derivation 0) κ} {m : ℕ} {η : ℝ}
    (hP : 1 / 20 < exactMeasure.reading F (Pm : Measure (skeleton.Derivation 0)) m) :
    ¬ CappedRamp.IsQualifyingLevel C Pm nodeCount exactMeasure (1 / 20) η F m 1 := by
  rintro ⟨-, ⟨Q, hQ, hQr⟩, -⟩
  rw [Nat.cast_one] at hQ
  rw [eq_of_isMember_one hQ] at hQr
  linarith

/-- **Stage `0` of the sweep.** Under the base masses, at any ratio cap and checkpoints whose first
stage has three draws, stage `0` of the sweep over the exact measure at budget `1/20` and tolerance
`10⁻³` has frontier `2` and strength at least `8.232`; its law is the ramp truncated at level `2`
at that strength, and its mass on `s → a` lies in `(0.2328, 0.2329)`. -/
private lemma stage_zero_frontier_strength_mass
    (C : CappedRamp.RatioCap.{0} (skeleton.Derivation 0))
    {N : ℕ → ℕ} (hm0 : StageClock.stageDrawCount N (N (0 + 1)) 0 = 3)
    {law : ℕ → ProbabilityMeasure (skeleton.Derivation 0)}
    (hlaw : law = CappedRamp.stageLaws C Pm nodeCount exactMeasure (1 / 20) (1 / 1000) N) :
    CappedRamp.stageFrontier C Pm nodeCount exactMeasure (1 / 20) (1 / 1000) N law 0 = 2 ∧
    ((8232 / 1000 : ℝ≥0) : ℝ≥0∞) ≤
      CappedRamp.stageStrength C Pm nodeCount exactMeasure (1 / 20) (1 / 1000) N law 0 ∧
    law 0 = truncatedProjection Pm nodeCount 2 exactMeasure (StageClock.earlierStages N law 0) 3
      (CappedRamp.stageStrength C Pm nodeCount exactMeasure (1 / 20) (1 / 1000) N law 0).toNNReal ∧
    2328 / 10 ^ 4 < ((law 0 : Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal ∧
    ((law 0 : Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal < 2329 / 10 ^ 4 := by
  -- stage `0`
  set F0 := StageClock.earlierStages N law 0 with hF0def
  have hF0 : F0.stages = ∅ := Finset.univ_eq_empty
  have hq0 : CappedRamp.IsQualifyingLevel C Pm nodeCount exactMeasure (1 / 20) (1 / 1000)
      F0 3 2 :=
    isQualifyingLevel_two hsea C (by simp [hF0]) (by simp [DrawFamily.drawCount, hF0])
      (lam := 10) (by norm_num) (stage_zero_reading_le hb hsea hF0)
  have hJ0 : CappedRamp.truncationLevel C Pm nodeCount exactMeasure (1 / 20) (1 / 1000)
      F0 3 = 2 := by
    refine CappedRamp.truncationLevel_eq_of_isQualifyingLevel _ _ _ _ _ _ _ _ _ hq0
      fun J hJ => ?_
    interval_cases J
    · exact fun h => absurd h.1 (by norm_num)
    · exact not_isQualifyingLevel_one C (stage_zero_base_lt_reading hb hsea hF0)
  have hJ0' : CappedRamp.stageFrontier C Pm nodeCount exactMeasure (1 / 20) (1 / 1000) N
      law 0 = 2 := by
    unfold CappedRamp.stageFrontier
    rw [hm0]
    exact hJ0
  -- the strength of stage `0`
  set lam₀ := leastStrength Pm nodeCount ((2 : ℕ) : ℕ∞) exactMeasure F0 3 (1 / 20) with hlam₀
  have hlow0 : ((8232 / 1000 : ℝ≥0) : ℝ≥0∞) ≤ lam₀ := by
    rw [hlam₀, leastStrength_eq]
    refine le_iInf₂ fun lam hlam => ?_
    by_contra hcon
    rw [not_le, ENNReal.coe_lt_coe] at hcon
    have h := NNReal.coe_lt_coe.2 hcon
    norm_num at h
    exact absurd hlam (not_le.2 (stage_zero_lt_reading hb hsea hF0 lam (by norm_num; linarith)))
  have hne0 : lam₀ ≠ ⊤ := hq0.2.2.1
  have hpos0 : 0 < lam₀ := lt_of_lt_of_le (by simp) hlow0
  have hF0p : ∀ k ∈ F0.stages, IsProbabilityMeasure (F0.law k) := by simp [hF0]
  have hS0 : CappedRamp.stageStrength C Pm nodeCount exactMeasure (1 / 20) (1 / 1000) N
      law 0 = lam₀ := by
    unfold CappedRamp.stageStrength
    rw [hJ0', hm0]
  have hlaw0 : law 0 = truncatedProjection Pm nodeCount 2 exactMeasure F0 3 lam₀.toNNReal := by
    have h := CappedRamp.stageLaws_eq_of_exists C Pm nodeCount exactMeasure (δ := 1 / 20)
      (η := 1 / 1000) (N := N) 0 ⟨2, by rw [← hlaw, ← hF0def, hm0]; exact hq0⟩
    rw [← hlaw, ← hF0def, hm0, hJ0', hS0] at h
    exact h
  have hread0 : exactMeasure.reading F0 (law 0 : Measure (skeleton.Derivation 0)) 3 =
      1 / 20 := by
    rw [hlaw0]
    exact reading_truncatedProjection_eq_of_leastStrength_pos Pm nodeCount 2 exactMeasure hF0p
      (by norm_num) hne0 hpos0
  rw [hlaw0] at hread0
  obtain ⟨hqb, hqa⟩ := stage_zero_block_mem hb hsea hF0 lam₀.toNNReal hread0
  rw [← hlaw0] at hqb hqa
  rw [hS0]
  exact ⟨hJ0', hlow0, hlaw0, hqb, hqa⟩

end Stages

/-! ### The dip -/

/-- **The strength of the sweep dips** on the grammar `s → a | ⟨A⟩`, `A → ⟨A⟩ | b`.
The start reaches a cyclic component; every proper row assignment with output rows `(9/10, 1/10)` at
the start and `(1 − 10⁻³⁰, 10⁻³⁰)` at `A` is strictly positive, subcritical and, at every
positive charge, the chart image of a share vector; and for the sweep at the size-bound cap over
the exact measure, budget `1/20`, tolerance `10⁻³` and the geometric clock from `1`, the frontier
is `2` at stages `0` and `1` and the strength falls from above `8.23` to below `6.63`. -/
theorem strength_dip :
    ¬ Condensation.IsAcyclicBelow skeleton 0 ∧
    ∀ (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P),
      P 0 = ![9 / 10, 1 / 10] → P 1 = ![1 - 1 / 10 ^ 30, 1 / 10 ^ 30] →
      skeleton.IsPositiveLaw P ∧ skeleton.IsSubcriticalLaw P ∧
      (∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
        ∃ m' : skeleton.ProdFun, skeleton.IsShareVector m' ∧ skeleton.chart γ m' = P) ∧
      ∀ Pm : ProbabilityMeasure (skeleton.Derivation 0),
        (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0 →
        CappedRamp.stageFrontier CappedRamp.RatioCap.size Pm nodeCount exactMeasure
            (1 / 20) (1 / 1000) (StageClock.geometricCheckpoints 1)
            (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm nodeCount exactMeasure
              (1 / 20) (1 / 1000) (StageClock.geometricCheckpoints 1)) 0 = 2 ∧
        CappedRamp.stageFrontier CappedRamp.RatioCap.size Pm nodeCount exactMeasure
            (1 / 20) (1 / 1000) (StageClock.geometricCheckpoints 1)
            (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm nodeCount exactMeasure
              (1 / 20) (1 / 1000) (StageClock.geometricCheckpoints 1)) 1 = 2 ∧
        (823 / 100 : ℝ≥0∞) <
          CappedRamp.stageStrength CappedRamp.RatioCap.size Pm nodeCount exactMeasure
            (1 / 20) (1 / 1000) (StageClock.geometricCheckpoints 1)
            (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm nodeCount exactMeasure
              (1 / 20) (1 / 1000) (StageClock.geometricCheckpoints 1)) 0 ∧
        CappedRamp.stageStrength CappedRamp.RatioCap.size Pm nodeCount exactMeasure
            (1 / 20) (1 / 1000) (StageClock.geometricCheckpoints 1)
            (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm nodeCount exactMeasure
              (1 / 20) (1 / 1000) (StageClock.geometricCheckpoints 1)) 1 < 663 / 100 := by
  refine ⟨not_isAcyclicBelow_zero, fun P hPp hP0 hP1 => ?_⟩
  have hpos := isPositiveLaw_of_rows hP0 hP1
  have hsub := isSubcriticalLaw_of_isPositiveLaw P hPp hpos
  refine ⟨hpos, hsub, fun γ hγ => ⟨skeleton.chartInv γ P,
    ChargedChartBijection.isShareVector_chartInv hγ hPp hpos hsub,
    ChargedChartBijection.chart_chartInv hγ hPp hpos hsub⟩, fun Pm hPm => ?_⟩
  obtain ⟨hb, hsea⟩ := base_masses P hPp hP0 hP1 Pm hPm
  set C : CappedRamp.RatioCap.{0} (skeleton.Derivation 0) :=
    CappedRamp.RatioCap.size with hC
  set N := StageClock.geometricCheckpoints 1 with hNdef
  have hN := StageClock.isSlackCheckpoints_geometricCheckpoints_one
  have hN1 : N 1 = 3 := StageClock.geometricCheckpoints_one_one
  have hN2 : N 2 = 9 := StageClock.geometricCheckpoints_one_two
  set law := CappedRamp.stageLaws C Pm nodeCount exactMeasure (1 / 20) (1 / 1000) N
    with hlaw
  -- stage `0`
  have hm0 : StageClock.stageDrawCount N (N (0 + 1)) 0 = 3 := by
    rw [hN.stageDrawCount_zero le_rfl]
    exact hN1
  obtain ⟨hJ0', hlow0, hlaw0, hqb, hqa⟩ :=
    stage_zero_frontier_strength_mass hb hsea C hm0 hlaw
  set F0 := StageClock.earlierStages N law 0 with hF0def
  have hF0 : F0.stages = ∅ := Finset.univ_eq_empty
  set lam₀ := CappedRamp.stageStrength C Pm nodeCount exactMeasure (1 / 20) (1 / 1000) N law 0
    with hlam₀
  have hF0p : ∀ k ∈ F0.stages, IsProbabilityMeasure (F0.law k) := by simp [hF0]
  have hε0 : ∀ k ∈ F0.stages, ∀ τ, τ ≠ tailDeriv 0 → (F0.law k {τ}).toReal ≤ 1 / 10 ^ 30 := by
    simp [hF0]
  -- stage `1`
  set F1 := StageClock.earlierStages N law 1 with hF1def
  have hcount : StageClock.stageDrawCount N (N (1 + 1)) 0 = 3 := by
    rw [hN.stageDrawCount_zero (hN.strictMono.monotone (by norm_num))]
    exact hN1
  have hm1 : StageClock.stageDrawCount N (N (1 + 1)) 1 = 6 := by
    have h := hN.stageDrawCount_succ (k := 0) (M := N 2) le_rfl
    simp only [zero_add] at h
    change StageClock.stageDrawCount N (N 2) 1 = 6
    rw [h]
    change N 2 - N 1 = 6
    rw [hN1, hN2]
  have hF1law : ∀ k : Fin 1, F1.law k = (law 0 : Measure (skeleton.Derivation 0)) :=
    fun k => by rw [Subsingleton.elim k 0]; rfl
  have hF1count : ∀ k : Fin 1, F1.count k = 3 := fun k => by
    rw [Subsingleton.elim k 0]
    exact hcount
  have hF1p : ∀ k ∈ F1.stages, IsProbabilityMeasure (F1.law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law 1 i
  set q₀ := ((law 0 : Measure (skeleton.Derivation 0)) {tailDeriv 0}).toReal with hq₀
  have hstages1 : F1.stages = Finset.univ := rfl
  have hdc1 : F1.drawCount = 3 := by
    rw [DrawFamily.drawCount, hstages1, Fin.sum_univ_one, hF1count]
  have hsum1 : ∑ k ∈ F1.stages, (F1.count k : ℝ) * (F1.law k {tailDeriv 0}).toReal = 3 * q₀ := by
    rw [hstages1, Fin.sum_univ_one, hF1count, hF1law]
    push_cast
    rfl
  have hmiss1 : (F1.missProb (tailDeriv 0)).toReal = (1 - q₀) ^ 3 := by
    rw [DrawFamily.missProb, hstages1, Fin.prod_univ_one, hF1count, hF1law,
      ENNReal.toReal_pow, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have hε1 : ∀ k ∈ F1.stages, ∀ τ, τ ≠ tailDeriv 0 → (F1.law k {τ}).toReal ≤ 1 / 10 ^ 30 := by
    intro k _ τ hτ
    rw [hF1law, hlaw0]
    exact truncatedProjection_two_le hb hsea hF0p (by norm_num) _ hε0 τ hτ
  have hdens1 : ∀ k ∈ F1.stages, ∀ τ, τ ≠ tailDeriv 0 →
      F1.law k {τ} ≤ 10 * (Pm : Measure (skeleton.Derivation 0)) {τ} := by
    intro k _ τ hτ
    obtain ⟨hpt, -⟩ := truncatedProjection_two_spec Pm hb hsea hF0p (m := 3) (by norm_num)
      lam₀.toNNReal le_rfl hε0
    rw [hF1law, hlaw0]
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))).1 ?_
    rw [hpt τ hτ, ENNReal.toReal_mul]
    rw [← hlaw0] 
    have h1 : 0 ≤ q₀ := ENNReal.toReal_nonneg
    have h2 := ENNReal.toReal_nonneg (a := (Pm : Measure (skeleton.Derivation 0)) {τ})
    norm_num
    nlinarith
  have hread1 := stage_one_reading_le hb hsea hF1p hε1 hqb.le hqa.le hdc1 hsum1 hmiss1
  have hq1 : CappedRamp.IsQualifyingLevel C Pm nodeCount exactMeasure (1 / 20) (1 / 1000)
      F1 6 2 :=
    isQualifyingLevel_two hsea C hdens1 (by rw [hdc1]) (lam := 6629 / 1000)
      (by rw [div_le_iff₀ (by norm_num)]; norm_num) hread1
  have hJ1 : CappedRamp.truncationLevel C Pm nodeCount exactMeasure (1 / 20) (1 / 1000)
      F1 6 = 2 := by
    refine CappedRamp.truncationLevel_eq_of_isQualifyingLevel _ _ _ _ _ _ _ _ _ hq1
      fun J hJ => ?_
    interval_cases J
    · exact fun h => absurd h.1 (by norm_num)
    · exact not_isQualifyingLevel_one C (stage_one_base_lt_reading hb hsea hF1p hε1
        ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using prob_le_one)) hdc1 hsum1 hmiss1)
  have hJ1' : CappedRamp.stageFrontier C Pm nodeCount exactMeasure (1 / 20) (1 / 1000) N
      law 1 = 2 := by
    unfold CappedRamp.stageFrontier
    rw [hm1]
    exact hJ1
  have hS1 : CappedRamp.stageStrength C Pm nodeCount exactMeasure (1 / 20) (1 / 1000) N
      law 1 ≤ ((6629 / 1000 : ℝ≥0) : ℝ≥0∞) := by
    unfold CappedRamp.stageStrength
    rw [hJ1', hm1]
    exact leastStrength_le hread1
  refine ⟨hJ0', hJ1', ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ hlow0
    rw [show (823 / 100 : ℝ≥0∞) = ((823 / 100 : ℝ≥0) : ℝ≥0∞) by norm_num [ENNReal.coe_div]]
    exact_mod_cast (by norm_num : (823 / 100 : ℝ≥0) < 8232 / 1000)
  · refine lt_of_le_of_lt hS1 ?_
    rw [show (663 / 100 : ℝ≥0∞) = ((663 / 100 : ℝ≥0) : ℝ≥0∞) by norm_num [ENNReal.coe_div]]
    exact_mod_cast (by norm_num : (6629 / 1000 : ℝ≥0) < 663 / 100)

end SelfLoopTailWitness

end PricedGrammars
