/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Classical.Probability.CountingFunction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The stage clock: checkpoints with slack, stages, and the law of a staged run

A run draws in stages. Checkpoints `N_0 < N_1 < ⋯` with slack cut the draws into stages, and the
draws of stage `j` are independent draws of a stage law. This file names the checkpoints (with
rounded and geometric instances), the stage of a draw, the certified length of a
stage, the exponent of a counting function at a length, the counting function and the stage
exponent of a sequence of laws, and the product law of the run's draws for any sequence of stage
laws.

## Main definitions

* `StageClock.IsSlackCheckpoints N σ` — `N_0 ≥ 1`, `σ ≥ 1` and
  `e·N_j ≤ N_{j+1} ≤ e·N_j + σ` for every `j`.
* `StageClock.roundedCheckpoints`, `StageClock.geometricCheckpoints` — checkpoints
  `N_{j+1} = round ⌈e·N_j⌉`, and the geometric ones (`round = id`).
* `StageClock.stageOf N i`, `StageClock.certifiedLength N j` — the stage of the draw of
  index `i` (from `0`) and the certified length `M_j = ⌈e·N_j⌉ − N_j`.
* `StageClock.exponentAt ν M`, `StageClock.lawCountingFunction`,
  `StageClock.lawStageExponent` — `ln ν(M) / ln M`, the counting function of a law on a
  type of outcomes, and the stage exponent of a sequence of stage laws.
* `StageClock.stageLawAt`, `StageClock.sweepMeasure` — the law of the draw of index `i`
  and the product law of all draws.

## Main results

Definitional lemmas: unfolding of every object, the first and successor checkpoints, and the junk
values of the stage index and of the exponent at length one; and

* `StageClock.isSlackCheckpoints_geometricCheckpoints_one` — the geometric checkpoints from
  `N₀ = 1` have slack `1`: the one instance of `StageClock.IsSlackCheckpoints` proved here.
* `StageClock.geometricCheckpoints_one_one`, `StageClock.geometricCheckpoints_one_two` — the
  geometric clock from `1` reads `1, 3, 9`.
* `StageClock.isProbabilityMeasure_sweepMeasure` — the run's law is a probability measure
  (an instance).
* `StageClock.lintegral_comp_eval_sweepMeasure` — `∫⁻ f (ω i) ∂run = ∫⁻ f ∂(law of the stage
  of i)`, for a measurable `f`: the draw of index `i`, read alone, has the law of its stage.
* `StageClock.exponentAt_le_of_le_rpow_mul` — a ceiling `ν(M) ≤ (K M)^β Y` at `M ≥ 2`, with `K ≥ 1`,
  `β ≥ 0` and `Y ≥ 1`, gives `ln ν(M)/ln M ≤ β(1 + ln K/ln M) + ln Y/ln M`.
* `StageClock.eventually_le_of_tendsto_one` — for real sequences and `γ ≥ 0`, `ζ_j → 1` and
  `x_j ≥ 0` with `ζ_j ≤ β(1 + x_j) + r_β(j)`, `r_β(j) → 0`, at every order `β ∈ (γ, 1]` forces `x_j`
  to be eventually at least every `c < (1 − γ)/γ` when `γ > 0`, and `x_j → ∞` when `γ = 0`.

## Modeling decisions

* **Checkpoints are a predicate.** `IsSlackCheckpoints N σ` is the definition with a real slack
  `σ ≥ 1`. The rounded checkpoints are instances whose slack is a theorem; it is proved for the
  geometric checkpoints from `N₀ = 1` only, with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`).
* **Stages index draws from `0`.** The draws are indexed `0, 1, 2, …`; the draw of index `i`
  belongs to stage `j` when `N_j ≤ i < N_{j+1}` (the draws `N_j < i' ≤ N_{j+1}` counted from
  `1`). `stageOf N i` is the least `j` with `i < N_{j+1}`; the draws of index below `N_0` are
  therefore given stage `0`. JUNK VALUE: `0` when no such `j` exists (never for checkpoints with
  slack, which grow without bound; a theorem not proved here).
* **Certified length.** `certifiedLength N j = ⌈e·N_j⌉ − N_j` in `ℕ` (truncated subtraction,
  honest whenever `N_j ≤ ⌈e·N_j⌉`, in particular at every checkpoint with slack).
* **The exponent at a length.** `exponentAt ν M = ln ν(M) / ln M` with `Real.log`; it is `0` at
  `M = 1` (`ln 1 = 0`, `x / 0 = 0`) and also `0` at `M = 0` (junk).
* **Counting function of a law.** `lawCountingFunction μ x` is the `ProbabilityTheory.Occupancy.nu`
  of the point masses `τ ↦ (μ {τ}).toReal` — the reading of a law on a countable set of outcomes
  (for a derivation measure, the derivation probabilities, a theorem not proved here). A sequence
  of laws transported by a fixed map into one set of outcomes is supplied by the caller as the
  image laws.
* **The product law.** `sweepMeasure N law` is the infinite product (`Measure.infinitePi`) of
  `law (stageOf N i)` over the draw indices `i`, for any sequence of probability measures; the
  distinct count of its first draws is the `ProbabilityTheory.Occupancy.distinctCountUpto`.
* **The run is indexed by its draw count.** The law of a draw is read at its index alone
  (`stageLawAt`), so the run is a function of the draw count; the caller runs the generator.
* **Unbounded rounds.** Every object is defined at every stage index; nothing halts or stalls.

## Scope

Objects and definitional lemmas, the probability and one-draw marginals of the run's law, the
exponent at a length under a ceiling, and a limit lemma for real sequences. Nothing here proves
that the rounded checkpoints have slack, that the stages partition the draws, that the certified
length is positive or grows, any bound on the distinct count, or any limit of the stage
exponents.

## Tags

stage clock, checkpoints, certified length, stage exponent, distinct count
-/

@[expose] public section

open MeasureTheory Filter

open scoped Topology

namespace PricedGrammars

namespace StageClock

/-! ### Checkpoints with slack -/

/-- **Checkpoints with slack** `σ`: a first checkpoint of at least one draw, a slack of at least
one, and `e·N_j ≤ N_{j+1} ≤ e·N_j + σ` at every `j`. -/
structure IsSlackCheckpoints (N : ℕ → ℕ) (σ : ℝ) : Prop where
  /-- The first checkpoint is at least one draw. -/
  one_le_start : 1 ≤ N 0
  /-- The slack is at least one. -/
  one_le_slack : 1 ≤ σ
  /-- Each checkpoint is at least `e` times the previous one. -/
  exp_mul_le : ∀ j, Real.exp 1 * N j ≤ N (j + 1)
  /-- Each checkpoint exceeds `e` times the previous one by at most the slack. -/
  le_exp_mul_add : ∀ j, (N (j + 1) : ℝ) ≤ Real.exp 1 * N j + σ

/-- **Rounded checkpoints** from a first checkpoint `N₀` and a rounding map `round`:
`N_0 = N₀` and `N_{j+1} = round ⌈e·N_j⌉`. -/
noncomputable def roundedCheckpoints (N₀ : ℕ) (round : ℕ → ℕ) : ℕ → ℕ
  | 0 => N₀
  | j + 1 => round ⌈Real.exp 1 * (roundedCheckpoints N₀ round j : ℝ)⌉₊

/-- The first rounded checkpoint. -/
@[simp]
lemma roundedCheckpoints_zero (N₀ : ℕ) (round : ℕ → ℕ) : roundedCheckpoints N₀ round 0 = N₀ :=
  rfl

/-- The successor rounded checkpoint. -/
lemma roundedCheckpoints_succ (N₀ : ℕ) (round : ℕ → ℕ) (j : ℕ) :
    roundedCheckpoints N₀ round (j + 1) =
      round ⌈Real.exp 1 * (roundedCheckpoints N₀ round j : ℝ)⌉₊ := rfl

/-- **The geometric checkpoints** `N_{j+1} = ⌈e·N_j⌉` from `N₀`. -/
noncomputable def geometricCheckpoints (N₀ : ℕ) : ℕ → ℕ :=
  roundedCheckpoints N₀ id

/-- Unfolding the geometric checkpoints. -/
lemma geometricCheckpoints_eq (N₀ : ℕ) : geometricCheckpoints N₀ = roundedCheckpoints N₀ id :=
  rfl

/-- **The geometric clock from `1` has slack `1`**: `N_0 = 1` and `N_{j+1} = ⌈e·N_j⌉`. -/
lemma isSlackCheckpoints_geometricCheckpoints_one :
    IsSlackCheckpoints (geometricCheckpoints 1) 1 where
  one_le_start := le_rfl
  one_le_slack := le_rfl
  exp_mul_le j := by
    rw [geometricCheckpoints_eq, roundedCheckpoints_succ]
    exact Nat.le_ceil _
  le_exp_mul_add j := by
    rw [geometricCheckpoints_eq, roundedCheckpoints_succ, id]
    exact (Nat.ceil_lt_add_one (by positivity)).le

/-- The geometric clock from `1` has `N₁ = 3`. -/
lemma geometricCheckpoints_one_one : geometricCheckpoints 1 1 = 3 := by
  rw [geometricCheckpoints_eq, roundedCheckpoints_succ,
    roundedCheckpoints_zero, id, Nat.ceil_eq_iff (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  norm_num
  constructor <;> linarith

/-- The geometric clock from `1` has `N₂ = 9`. -/
lemma geometricCheckpoints_one_two : geometricCheckpoints 1 2 = 9 := by
  rw [geometricCheckpoints_eq, roundedCheckpoints_succ,
    ← geometricCheckpoints_eq, geometricCheckpoints_one_one, id,
    Nat.ceil_eq_iff (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  norm_num
  constructor <;> linarith

/-! ### Stages and certified lengths -/

/-- **The stage of the draw of index `i`** (draws indexed from `0`): the least `j` with
`i < N_{j+1}`. Draws of index below `N_0` get stage `0`. JUNK VALUE: `0` when `i ≥ N_{j+1}` for
every `j`. -/
noncomputable def stageOf (N : ℕ → ℕ) (i : ℕ) : ℕ :=
  sInf {j : ℕ | i < N (j + 1)}

/-- Unfolding the stage of a draw. -/
lemma stageOf_eq (N : ℕ → ℕ) (i : ℕ) : stageOf N i = sInf {j : ℕ | i < N (j + 1)} := rfl

/-- **The certified length** of stage `j`: `M_j = ⌈e·N_j⌉ − N_j` (truncated subtraction). -/
noncomputable def certifiedLength (N : ℕ → ℕ) (j : ℕ) : ℕ :=
  ⌈Real.exp 1 * (N j : ℝ)⌉₊ - N j

/-- Unfolding the certified length. -/
lemma certifiedLength_eq (N : ℕ → ℕ) (j : ℕ) :
    certifiedLength N j = ⌈Real.exp 1 * (N j : ℝ)⌉₊ - N j := rfl

/-! ### Exponents at a length -/

/-- **The exponent of a counting function at a length** `M`: `ln ν(M) / ln M`. It is `0` at
`M = 1`, and (junk) at `M = 0`. -/
noncomputable def exponentAt (ν : ℝ → ℕ) (M : ℕ) : ℝ :=
  Real.log (ν M) / Real.log M

/-- Unfolding the exponent at a length. -/
lemma exponentAt_eq (ν : ℝ → ℕ) (M : ℕ) : exponentAt ν M = Real.log (ν M) / Real.log M := rfl

/-- The exponent at length one is `0`. -/
@[simp]
lemma exponentAt_one (ν : ℝ → ℕ) : exponentAt ν 1 = 0 := by
  simp [exponentAt]

variable {T : Type*} [MeasurableSpace T]

/-- **The counting function of a law** `μ` on a type of outcomes: the
`ProbabilityTheory.Occupancy.nu` of the point masses `τ ↦ (μ {τ}).toReal`, the number of outcomes of
mass
at least `1/x`. JUNK VALUE of `nu`: `0` when that set is infinite. -/
noncomputable def lawCountingFunction (μ : Measure T) (x : ℝ) : ℕ :=
  ProbabilityTheory.Occupancy.nu (fun τ => (μ {τ}).toReal) x

/-- Unfolding the counting function of a law. -/
lemma lawCountingFunction_eq (μ : Measure T) (x : ℝ) :
    lawCountingFunction μ x = ProbabilityTheory.Occupancy.nu (fun τ => (μ {τ}).toReal) x := rfl

/-- **The stage exponent of a sequence of stage laws** at checkpoints `N`:
`ζ_j = ln ν_j(M_j) / ln M_j`, `ν_j` the counting function of `law j`. -/
noncomputable def lawStageExponent (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (j : ℕ) : ℝ :=
  exponentAt (lawCountingFunction (law j : Measure T)) (certifiedLength N j)

/-- Unfolding the stage exponent of a sequence of stage laws. -/
lemma lawStageExponent_eq (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (j : ℕ) :
    lawStageExponent N law j =
      exponentAt (lawCountingFunction (law j : Measure T)) (certifiedLength N j) := rfl

/-! ### The law of the sweep's draws -/

/-- **The law of the draw of index `i`**: the law of its stage. -/
noncomputable def stageLawAt (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (i : ℕ) :
    ProbabilityMeasure T :=
  law (stageOf N i)

/-- Unfolding the law of a draw. -/
lemma stageLawAt_eq (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (i : ℕ) :
    stageLawAt N law i = law (stageOf N i) := rfl

/-- **The sweep measure**: the draws `0, 1, 2, …` are independent, the draw of index `i`
distributed as the law of its stage (`Measure.infinitePi` on `ℕ → T`). -/
noncomputable def sweepMeasure (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) : Measure (ℕ → T) :=
  Measure.infinitePi fun i => (stageLawAt N law i : Measure T)

/-- Unfolding the sweep measure. -/
lemma sweepMeasure_eq (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) :
    sweepMeasure N law = Measure.infinitePi fun i => (stageLawAt N law i : Measure T) := rfl

open scoped ENNReal in
/-- **The run's law is a probability measure**: a product of probability measures. -/
instance isProbabilityMeasure_sweepMeasure {T : Type*} [MeasurableSpace T] (N : ℕ → ℕ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure T) : MeasureTheory.IsProbabilityMeasure
    (PricedGrammars.StageClock.sweepMeasure N law) := by
  rw [sweepMeasure_eq]
  infer_instance

open scoped ENNReal in
/-- **The one-draw marginal of the run**: the draw of index `i` has the law of its stage, so
`∫⁻ f (ω i) ∂run = ∫⁻ f ∂(law (stageOf N i))` for a measurable `f`. -/
theorem lintegral_comp_eval_sweepMeasure {T : Type*} [MeasurableSpace T] (N : ℕ → ℕ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure T) (i : ℕ) {f : T → ENNReal} (hf : Measurable f) :
    ∫⁻ (ω : ℕ → T), f (ω i) ∂PricedGrammars.StageClock.sweepMeasure N law = ∫⁻ (x : T),
    f x ∂(↑(law (PricedGrammars.StageClock.stageOf N i)) : MeasureTheory.Measure T) :=
    by
  rw [sweepMeasure_eq]
  have h := (measurePreserving_eval_infinitePi
    (fun i => (stageLawAt N law i : Measure T)) i).lintegral_comp hf
  rw [h, stageLawAt_eq]

open scoped ENNReal NNReal in
/-- **The exponent at a length under a ceiling.** If a counting function `ν` has `ν(M) ≤ (K M)^β Y`
at a length `M ≥ 2`, with `K ≥ 1`, `β ≥ 0` and `Y ≥ 1`, then
`ln ν(M)/ln M ≤ β(1 + ln K/ln M) + ln Y/ln M`. -/
theorem exponentAt_le_of_le_rpow_mul (ν : ℝ → ℕ) {M : ℕ} (hM : (2 : ℕ) ≤ M) {K β Y : ℝ}
    (hK : (1 : ℝ) ≤ K) (hβ : (0 : ℝ) ≤ β) (hY : (1 : ℝ) ≤ Y)
    (h : (↑(ν (↑M : ℝ)) : ℝ) ≤ (K * (↑M : ℝ)) ^ β * Y) :
    PricedGrammars.StageClock.exponentAt ν M ≤ β * ((1 : ℝ) + Real.log K / Real.log (↑M
    : ℝ)) + Real.log Y / Real.log (↑M : ℝ) := by
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hlogM : 0 < Real.log M := Real.log_pos hM1
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hrhs : β * (1 + Real.log K / Real.log M) + Real.log Y / Real.log M =
      (β * (Real.log K + Real.log M) + Real.log Y) / Real.log M := by
    field_simp
    ring
  rw [exponentAt_eq, hrhs, div_le_div_iff_of_pos_right hlogM]
  rcases Nat.eq_zero_or_pos (ν M) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  have hν : (0 : ℝ) < ν M := by exact_mod_cast hpos
  have hKM : 0 < K * M := mul_pos (by linarith) (by linarith)
  calc Real.log (ν M) ≤ Real.log ((K * M) ^ β * Y) := Real.log_le_log hν h
    _ = β * (Real.log K + Real.log M) + Real.log Y := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hKM β).ne' (by linarith), Real.log_rpow hKM,
        Real.log_mul (by linarith) (by linarith)]

open scoped ENNReal NNReal in
/-- **Exponent one forces the ratio up.** Let `ζ_j → 1`, `x_j ≥ 0`, `γ ≥ 0`, and suppose that at
every order `β ∈ (γ, 1]`, `ζ_j ≤ β(1 + x_j) + r_β(j)` with `r_β(j) → 0`. Then for every `c` with
`c < (1 − γ)/γ` (when `γ > 0`) eventually `c ≤ x_j`, and `x_j → ∞` when `γ = 0`. -/
theorem eventually_le_of_tendsto_one {ζ x : ℕ → ℝ} {γ : ℝ} (r : ℝ → ℕ → ℝ) (hγ : (0 : ℝ) ≤ γ)
    (hx : ∀ (j : ℕ), (0 : ℝ) ≤ x j) (hζ : Filter.Tendsto ζ Filter.atTop (nhds (1 : ℝ)))
    (hr : ∀ (β : ℝ), γ < β → β ≤ (1 : ℝ) → Filter.Tendsto (r β) Filter.atTop (nhds (0 : ℝ)))
    (hle : ∀ (β : ℝ), γ < β → β ≤ (1 : ℝ) → ∀ (j : ℕ), ζ j ≤ β * ((1 : ℝ) + x j) + r β j) :
    ((0 : ℝ) < γ → ∀ c < ((1 : ℝ) - γ) / γ, ∀ᶠ (j : ℕ) in Filter.atTop, c ≤ x j) ∧ (γ = (0 : ℝ) →
      Filter.Tendsto x Filter.atTop Filter.atTop) := by
  -- The core: an order `β ∈ (γ, 1]` with `β(1 + c) < 1` gives `c ≤ x_j` eventually.
  have core : ∀ c β : ℝ, γ < β → β ≤ 1 → β * (1 + c) < 1 → ∀ᶠ j in atTop, c ≤ x j := by
    intro c β hγβ hβ1 hβc
    have hβ : 0 < β := hγ.trans_lt hγβ
    set ε := (1 - β * (1 + c)) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    have h1 : ∀ᶠ j in atTop, 1 - ε < ζ j := hζ.eventually (lt_mem_nhds (by linarith))
    have h2 : ∀ᶠ j in atTop, r β j < ε := (hr β hγβ hβ1).eventually (gt_mem_nhds hεpos)
    filter_upwards [h1, h2] with j hj1 hj2
    have h3 := hle β hγβ hβ1 j
    by_contra hcon
    push Not at hcon
    have : β * (1 + x j) < β * (1 + c) := mul_lt_mul_of_pos_left (by linarith) hβ
    linarith
  refine ⟨fun hγpos c hc => ?_, fun hγ0 => ?_⟩
  · rcases lt_or_ge c 0 with hc0 | hc0
    · exact Eventually.of_forall fun j => hc0.le.trans (hx j)
    -- `γ < 1/(1 + c) ≤ 1`; take `β` halfway.
    have hc1 : 0 < 1 + c := by linarith
    have hγc : γ * (1 + c) < 1 := by
      rw [lt_div_iff₀ hγpos] at hc
      linarith
    have hγlt : γ < 1 / (1 + c) := by rw [lt_div_iff₀ hc1]; exact hγc
    have hle1 : 1 / (1 + c) ≤ 1 := by rw [div_le_one hc1]; linarith
    refine core c ((γ + 1 / (1 + c)) / 2) (by linarith) (by linarith) ?_
    have : (γ + 1 / (1 + c)) / 2 < 1 / (1 + c) := by linarith
    calc (γ + 1 / (1 + c)) / 2 * (1 + c) < 1 / (1 + c) * (1 + c) :=
          mul_lt_mul_of_pos_right this hc1
      _ = 1 := by field_simp
  · rw [tendsto_atTop]
    intro c
    have hc1 : 0 < 2 + |c| := by positivity
    refine core c (1 / (2 + |c|)) ?_ ?_ ?_
    · rw [hγ0]; positivity
    · rw [div_le_one hc1]; linarith [abs_nonneg c]
    · rw [one_div_mul_eq_div, div_lt_one hc1]
      linarith [le_abs_self c]

end StageClock

end PricedGrammars
