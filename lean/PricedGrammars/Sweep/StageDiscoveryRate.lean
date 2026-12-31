/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.RepeatDensityRatio
public import PricedGrammars.Sweep.RepeatMeasure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.KarlinAlmostSure
import PricedGrammars.Sweep.ExactRepeatMeasure
import PricedGrammars.Sweep.StageCheckpoints

/-!
# Law-generic facts for staged runs: the density ratio and the discovery rate

Facts about laws on a countable set, used when a run draws in stages against a base law.

**The density ratio is at least one.** With `RepeatPenalty.maxDensityRatio μ P` the largest
density ratio of a law `μ` against a base `P`, a probability law against a probability base that
charges every outcome has ratio at least `1`: `1 = Σ_τ μ{τ} ≤ K·Σ_τ P{τ} = K`.

**The rate `1 − δ`.** Every repeat measure reads a run at least as high as its expected repeat
fraction, so if the first `M ≥ 1` draws of a staged run read at most `δ` under some repeat
measure, the expected number of distinct derivations among them is at least `(1 − δ)·M`.

**From the checkpoints to every sample size.** Suppose a staged run on checkpoints with slack has,
for some `a > 0`, `𝔼 U(N_{j+1}) ≥ a·N_{j+1}` at every checkpoint, `U(n)` the distinct count of its
first `n` draws. The distinct count grows with the sample, and the next checkpoint is at most `e`
times the previous one plus the slack `σ`, so `𝔼 U(n) ≥ a(n − σ)/e` for every `n ≥ N_1`. The
distinct count has variance at most its mean; Chebyshev's inequality and Borel–Cantelli along the
checkpoints, which grow at least geometrically, give almost surely
`U(N_{j+1}) ≥ (1 − ε)·𝔼 U(N_{j+1})` from some stage on, for every `ε > 0`, and the slack carries
this to every sample size: almost surely `liminf_n U(n)/n ≥ a/e` and `ln U(n)/ln n → 1`.

## Main results

* `RepeatPenalty.one_le_maxDensityRatio` — a probability law against a probability base charging
  every outcome of a countable set has largest density ratio at least `1`.
* `StageClock.mul_le_integral_distinctCountUpto_of_runReading_le` — a run whose first `M ≥ 1`
  draws read at most `δ` under any repeat measure has `𝔼 U(M) ≥ (1 − δ)·M`.
* `StageClock.integral_distinctCountUpto_mono` — `𝔼 U(n)` is nondecreasing in `n`.
* `StageClock.mul_sub_div_le_integral_distinctCountUpto` — on checkpoints with slack `σ`, a floor
  `a·N_{j+1}`, `a ≥ 0`, on the expected distinct count at the checkpoints gives `a(n − σ)/e` at
  every `n ≥ N_1`; `StageClock.mul_sub_div_le_integral_distinctCountUpto_of_le` — a floor at one
  checkpoint gives it at every `n` with `N_{j+1} ≤ n ≤ N_{j+2}`.
* `StageClock.ae_eventually_mul_le_distinctCountUpto` — the floor gives almost surely
  `U(n) ≥ (1 − ε)²·(a/e)·n` eventually, for `a > 0` and every `ε ∈ (0, 1)`.
* `StageClock.ae_le_liminf_distinctCountUpto_div`,
  `StageClock.ae_tendsto_log_distinctCountUpto_of_floor` — the `liminf` and the log-ratio, for
  `a > 0`.

## Modeling decisions

* **Countable outcomes.** The facts are stated on a countable type with measurable singletons,
  so a law is determined by its point masses.
* **Every repeat measure.** The repeat measure `R` is an argument; the comparison with the exact
  reading is `Ramp.runReading_exactMeasure_le`.
* **Any stage laws.** The rate statements take arbitrary probability laws for the stages and a
  floor on the expected distinct count at the checkpoints as a hypothesis; the sweep supplies it
  (`CappedRamp.stageLaws_discovery_rate_of_derivations`).
* **The run is the product law.** `StageClock.sweepMeasure` of the stage laws; `U(M)`
  is `Occupancy.distinctCountUpto M`; `𝔼 U` is the integral under the run.
* **Laws named, not built.** The laws here are arbitrary probability laws given as arguments;
  nothing edits a probability or forms a law from another.

## Scope

* The density-ratio bound is one-sided (a lower bound) and needs the base to charge every
  outcome; no upper bound on the ratio is given.
* The rate statements are conditional on the floor at the checkpoints and on checkpoints with
  slack `σ` (`StageClock.IsSlackCheckpoints N σ`); the instance proved in this library is the
  geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`). Nothing here is
  said about the stage laws of a particular sweep, its exponents or its strengths.

## Tags

density ratio, repeat measure, repeat budget, distinct count, staged run, Chebyshev,
Borel–Cantelli, checkpoints with slack
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace PricedGrammars

/-! ### Two law-generic facts -/

namespace RepeatPenalty

/-- **A probability law has density ratio at least one** against a probability base charging every
outcome of a countable set: `1 = Σ_τ μ{τ} ≤ K·Σ_τ P{τ} = K`, with `μ` the law, `P` the base and `K`
the ratio. -/
theorem one_le_maxDensityRatio {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] (μ P : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (hP : ∀ τ, P {τ} ≠ 0) : 1 ≤ maxDensityRatio μ P :=
  calc (1 : ℝ≥0∞) = ∑' τ, μ {τ} := (ProbabilityTheory.Occupancy.tsum_measure_singleton μ).symm
    _ ≤ ∑' τ, maxDensityRatio μ P * P {τ} :=
        ENNReal.tsum_le_tsum fun τ =>
          measure_singleton_le_maxDensityRatio_mul μ P (hP τ) (measure_ne_top P _)
    _ = maxDensityRatio μ P := by
        rw [ENNReal.tsum_mul_left, ProbabilityTheory.Occupancy.tsum_measure_singleton P, mul_one]

end RepeatPenalty

namespace StageClock

/-- **A run read within the budget by any repeat measure discovers at the rate `1 − δ`**: if the
first `M ≥ 1` draws of a staged run read at most `δ` under a repeat measure, then `𝔼 U(M) ≥ (1 −
δ)·M` (every repeat measure reads a run at least as high as its expected repeat fraction). Here
`U(M)` is the distinct count of the first `M` draws of the staged run. -/
theorem mul_le_integral_distinctCountUpto_of_runReading_le {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (R : RepeatMeasure T) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (h : R.runReading (runDrawFamily N law M) ≤ δ) :
    (1 - δ) * M ≤ ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto M ω ∂sweepMeasure N law := by
  refine mul_le_integral_distinctCountUpto N law hM ?_
  rw [← Ramp.runReading_exactMeasure (by rw [drawCount_runDrawFamily]; omega)]
  exact (Ramp.runReading_exactMeasure_le R fun k _ => (law k).2).trans h

end StageClock

end PricedGrammars

section DiscoveryFloor

open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace StageClock

variable {T : Type*} [MeasurableSpace T]

/-! ### The floor of the mean distinct count along the checkpoints -/

variable [MeasurableSingletonClass T] [Countable T]

/-- **The mean distinct count grows with the sample**: `E U(n)` is nondecreasing in `n`. Here `U(n)`
is the distinct count of the first `n` draws of the staged run. -/
theorem integral_distinctCountUpto_mono (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) :
    Monotone fun n : ℕ =>
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂sweepMeasure N law := fun n m hnm =>
  integral_mono (integrable_distinctCountUpto N law n) (integrable_distinctCountUpto N law m)
    fun ω => ProbabilityTheory.Occupancy.monotone_distinctCountUpto ω hnm

/-- **A floor at the checkpoints is a floor everywhere**: on checkpoints with slack `σ`, if
`E U(N_{j+1}) ≥ a·N_{j+1}` at every checkpoint (`a ≥ 0`), then `E U(n) ≥ a(n − σ)/e` at every
`n ≥ N_1` (`n` lies in `[N_{j+1}, N_{j+2})` and `N_{j+2} ≤ e·N_{j+1} + σ`). Here `U(n)` is the
distinct count of the first `n` draws of the staged run. -/
theorem mul_sub_div_le_integral_distinctCountUpto {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure T) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ j : ℕ, a * N (j + 1) ≤
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂sweepMeasure N law)
    {n : ℕ} (hn : N 1 ≤ n) :
    a * ((n : ℝ) - σ) / Real.exp 1 ≤
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂sweepMeasure N law := by
  obtain ⟨j, -, hjn, hnj⟩ := hN.exists_between (j₀ := 0) hn
  have h1 : (n : ℝ) ≤ N (j + 2) := by exact_mod_cast hnj.le
  have h2 := hN.le_exp_mul_add (j + 1)
  have hle : ((n : ℝ) - σ) / Real.exp 1 ≤ N (j + 1) := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    linarith
  calc a * ((n : ℝ) - σ) / Real.exp 1 = a * (((n : ℝ) - σ) / Real.exp 1) := by ring
    _ ≤ a * N (j + 1) := mul_le_mul_of_nonneg_left hle ha
    _ ≤ _ := h j
    _ ≤ _ := integral_distinctCountUpto_mono N law hjn

/-! ### Almost-sure floors from the checkpoint floor -/

/-- **Borel–Cantelli along the checkpoints.** On checkpoints with slack, if
`E U(N_{j+1}) ≥ a·N_{j+1}` at every checkpoint (`a > 0`), then for every `ε ∈ (0, 1)` almost surely
`U(n) ≥ (1 − ε)²·(a/e)·n` for all large `n`. The distinct count has variance at most its mean and
the checkpoints grow at least like `e^j`, so the Chebyshev costs `1/(ε²·E U(N_{j+1}))` are summable;
the slack carries the checkpoint floor to every sample size. Here `U(n)` is the distinct count of
the first `n` draws of the staged run. -/
theorem ae_eventually_mul_le_distinctCountUpto {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure T) {a : ℝ} (ha : 0 < a)
    (h : ∀ j : ℕ, a * N (j + 1) ≤
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂sweepMeasure N law)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ ω ∂sweepMeasure N law, ∀ᶠ n : ℕ in atTop,
      (1 - ε) ^ 2 * (a / Real.exp 1) * n ≤ ProbabilityTheory.Occupancy.distinctCountUpto n ω := by
  set μ : ℕ → Measure T := fun i => (stageLawAt N law i : Measure T) with hμ
  have hsw : sweepMeasure N law = Measure.infinitePi μ := sweepMeasure_eq N law
  set Y : ℕ → (ℕ → T) → ℝ := fun k => ProbabilityTheory.Occupancy.distinctCountUpto (N (k + 1)) with
      hY
  have hmem : ∀ k, MemLp (Y k) 2 (Measure.infinitePi μ) := fun k =>
    ProbabilityTheory.Occupancy.memLp_distinctCountUpto μ _
  have hvar : ∀ k, ProbabilityTheory.variance (Y k) (Measure.infinitePi μ) ≤
      ∫ ω, Y k ω ∂Measure.infinitePi μ := fun k =>
    ProbabilityTheory.Occupancy.variance_distinctCountUpto_le μ _
  have hmean : ∀ k, a * N (k + 1) ≤ ∫ ω, Y k ω ∂Measure.infinitePi μ := fun k => by
    rw [← hsw]
    exact h k
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hgeo : ∀ k : ℕ, a * Real.exp 1 ^ k ≤ ∫ ω, Y k ω ∂Measure.infinitePi μ := fun k => by
    have h1 := hN.exp_mul_le_apply (k + 1)
    have h0 : (1 : ℝ) ≤ N 0 := by exact_mod_cast hN.one_le_start
    have h2 : Real.exp 1 ^ k ≤ Real.exp ((k + 1 : ℕ) : ℝ) * N 0 := by
      rw [← Real.exp_one_pow]
      have h3 : Real.exp 1 ^ k ≤ Real.exp 1 ^ (k + 1) :=
        pow_le_pow_right₀ he1.le (Nat.le_succ k)
      have h4 : (0 : ℝ) ≤ Real.exp 1 ^ (k + 1) := by positivity
      nlinarith
    calc a * Real.exp 1 ^ k ≤ a * N (k + 1) :=
          mul_le_mul_of_nonneg_left (h2.trans h1) ha.le
      _ ≤ _ := hmean k
  have hpos : ∀ k, 0 < ∫ ω, Y k ω ∂Measure.infinitePi μ := fun k =>
    lt_of_lt_of_le (by positivity) (hgeo k)
  have hsum := ProbabilityTheory.Occupancy.tsum_ofReal_inv_ne_top ha he1 hε hgeo
  have hBC := ProbabilityTheory.Occupancy.ae_eventually_abs_sub_lt hmem hvar hpos hε hsum
  rw [hsw]
  filter_upwards [hBC] with ω hω
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hω
  set k₂ : ℕ := ⌈σ / ε⌉₊ with hk₂
  refine eventually_atTop.2 ⟨N (max k₁ k₂ + 1), fun n hn => ?_⟩
  obtain ⟨j, hj, hjn, hnj⟩ := hN.exists_between hn
  have hk := hk₁ j (le_of_max_le_left hj)
  have hY1 : (1 - ε) * (a * N (j + 1)) < Y j ω := by
    have h1 := (abs_lt.1 hk).1
    have h2 := hmean j
    nlinarith
  have hσε : σ ≤ ε * N (j + 1) := by
    have h1 : σ / ε ≤ k₂ := Nat.le_ceil _
    have h2 : k₂ + 1 ≤ N (j + 1) :=
      (Nat.succ_le_succ (le_of_max_le_right hj)).trans (hN.strictMono.id_le _)
    have h3 : (k₂ : ℝ) ≤ N (j + 1) := by exact_mod_cast (Nat.le_succ k₂).trans h2
    rw [div_le_iff₀ hε] at h1
    nlinarith
  have hσ := hN.one_le_slack
  have hn1 : (n : ℝ) ≤ N (j + 2) := by exact_mod_cast hnj.le
  have hn2 := hN.le_exp_mul_add (j + 1)
  have hNj : (0 : ℝ) ≤ N (j + 1) := Nat.cast_nonneg _
  have hkey : (1 - ε) * n ≤ Real.exp 1 * N (j + 1) := by
    have h1 : (1 - ε) * n ≤ (1 - ε) * (Real.exp 1 * N (j + 1) + σ) :=
      mul_le_mul_of_nonneg_left (hn1.trans hn2) (by linarith)
    have h2 : ε * N (j + 1) ≤ Real.exp 1 * (ε * N (j + 1)) :=
      le_mul_of_one_le_left (by positivity) he1.le
    nlinarith
  have hU : Y j ω ≤ ProbabilityTheory.Occupancy.distinctCountUpto n ω :=
    ProbabilityTheory.Occupancy.monotone_distinctCountUpto ω hjn
  have he0 := Real.exp_pos 1
  calc (1 - ε) ^ 2 * (a / Real.exp 1) * n
      = (1 - ε) * (a / Real.exp 1) * ((1 - ε) * n) := by ring
    _ ≤ (1 - ε) * (a / Real.exp 1) * (Real.exp 1 * N (j + 1)) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = (1 - ε) * (a * N (j + 1)) := by field_simp
    _ ≤ Y j ω := hY1.le
    _ ≤ _ := hU

/-- **The almost-sure linear floor**: under the checkpoint floor `E U(N_{j+1}) ≥ a·N_{j+1}`
(`a > 0`) on checkpoints with slack, almost surely `liminf_n U(n)/n ≥ a/e`. Here `U(n)` is the
distinct count of the first `n` draws of the staged run. -/
theorem ae_le_liminf_distinctCountUpto_div {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure T) {a : ℝ} (ha : 0 < a)
    (h : ∀ j : ℕ, a * N (j + 1) ≤
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂sweepMeasure N law) :
    ∀ᵐ ω ∂sweepMeasure N law, a / Real.exp 1 ≤
      liminf (fun n : ℕ => ProbabilityTheory.Occupancy.distinctCountUpto n ω / n) atTop := by
  have hden : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 2) ∧ 1 / ((k : ℝ) + 2) < 1 := fun k => by
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  have hall : ∀ k : ℕ, ∀ᵐ ω ∂sweepMeasure N law, ∀ᶠ n : ℕ in atTop,
      (1 - 1 / ((k : ℝ) + 2)) ^ 2 * (a / Real.exp 1) * n ≤
        ProbabilityTheory.Occupancy.distinctCountUpto n ω := fun k =>
    ae_eventually_mul_le_distinctCountUpto hN law ha h (hden k).1 (hden k).2
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with ω hω
  have hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ => ProbabilityTheory.Occupancy.distinctCountUpto n ω / n) :=
    Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := 1)
      (Eventually.of_forall fun n =>
        div_le_one_of_le₀ (ProbabilityTheory.Occupancy.distinctCountUpto_le n ω) (Nat.cast_nonneg
            n))
  have hk : ∀ k : ℕ, (1 - 1 / ((k : ℝ) + 2)) ^ 2 * (a / Real.exp 1) ≤
      liminf (fun n : ℕ => ProbabilityTheory.Occupancy.distinctCountUpto n ω / n) atTop := fun k
          => by
    refine le_liminf_of_le hcob ?_
    filter_upwards [hω k, eventually_gt_atTop 0] with n hn hn0
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [le_div_iff₀ hnpos]
    exact hn
  have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have htend : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 2)) ^ 2 * (a / Real.exp 1)) atTop
      (𝓝 (a / Real.exp 1)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow 2 |>.mul_const (a / Real.exp 1)
    simpa using this
  exact le_of_tendsto' htend hk

/-- **The log-ratio tends to one**: under the checkpoint floor `E U(N_{j+1}) ≥ a·N_{j+1}` (`a > 0`)
on checkpoints with slack, almost surely `ln U(n)/ln n → 1`. Here `U(n)` is the distinct count of
the first `n` draws of the staged run. -/
theorem ae_tendsto_log_distinctCountUpto_of_floor {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure T) {a : ℝ} (ha : 0 < a)
    (h : ∀ j : ℕ, a * N (j + 1) ≤
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂sweepMeasure N law) :
    ∀ᵐ ω ∂sweepMeasure N law,
      Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log
          n)
        atTop (𝓝 1) := by
  filter_upwards [ae_eventually_mul_le_distinctCountUpto hN law ha h (ε := 1 / 2)
    (by norm_num) (by norm_num)] with ω hω
  have hle : ∀ᶠ n : ℕ in atTop,
      Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact ProbabilityTheory.Occupancy.log_div_log_le_one hn
      (ProbabilityTheory.Occupancy.distinctCountUpto_nonneg n ω)
      (ProbabilityTheory.Occupancy.distinctCountUpto_le n ω)
  have hlow : (1 : ℝ) ≤
      liminf (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log
          n)
        atTop := by
    refine ProbabilityTheory.Occupancy.le_liminf_log_div_log
      (a := (1 - 1 / 2) ^ 2 * (a / Real.exp 1)) (by positivity) ?_
      (Filter.isCoboundedUnder_ge_of_eventually_le atTop hle)
    filter_upwards [hω] with n hn
    rwa [Real.rpow_one]
  have hbdd : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log n) :=
    isBoundedUnder_of ⟨0, fun n =>
      div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)⟩
  refine tendsto_order.2 ⟨fun b hb => eventually_lt_of_lt_liminf (hb.trans_le hlow) hbdd,
    fun b hb => ?_⟩
  filter_upwards [hle] with n hn
  exact hn.trans_lt hb

end StageClock

/-- **A floor at one checkpoint holds through the next stage**: on checkpoints with slack `σ`, if
`E U(N_{j+1}) ≥ a·N_{j+1}` (`a ≥ 0`), then `E U(n) ≥ a(n − σ)/e` at every `n` with
`N_{j+1} ≤ n ≤ N_{j+2}`. Here `U(n)` is the distinct count of the first `n` draws of the staged run.
-/
theorem StageClock.mul_sub_div_le_integral_distinctCountUpto_of_le {T : Type*}
    [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {N : ℕ → ℕ} {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure T) {a : ℝ} (ha : (0 : ℝ) ≤ a) {j : ℕ}
    (h : a * (↑(N (j + (1 : ℕ))) : ℝ) ≤
      ∫ (ω : ℕ → T),
        ProbabilityTheory.Occupancy.distinctCountUpto (N (j + (1 : ℕ))) ω
        ∂PricedGrammars.StageClock.sweepMeasure N law)
    {n : ℕ} (hjn : N (j + (1 : ℕ)) ≤ n) (hnj : n ≤ N (j + (2 : ℕ))) : a * ((↑n : ℝ) - σ) / Real.exp
    (1 : ℝ) ≤ ∫ (ω : ℕ → T), ProbabilityTheory.Occupancy.distinctCountUpto n ω
    ∂PricedGrammars.StageClock.sweepMeasure N law := by
  have h1 : (n : ℝ) ≤ N (j + 2) := by exact_mod_cast hnj
  have h2 := hN.le_exp_mul_add (j + 1)
  have hle : ((n : ℝ) - σ) / Real.exp 1 ≤ N (j + 1) := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    linarith
  calc a * ((n : ℝ) - σ) / Real.exp 1 = a * (((n : ℝ) - σ) / Real.exp 1) := by ring
    _ ≤ a * N (j + 1) := mul_le_mul_of_nonneg_left hle ha
    _ ≤ _ := h
    _ ≤ _ := integral_distinctCountUpto_mono N law hjn

end PricedGrammars

end DiscoveryFloor
