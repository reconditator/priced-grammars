/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.OrderOneGap
public import PricedGrammars.Sweep.CollisionRepeatMeasure
public import PricedGrammars.Sweep.Ramp.SizeCapContract
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.InformationTheory.BoundedDensityRatio
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Sweep.Ramp.BudgetedSweepNodeCount
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.SizeCutDiscovery
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawCountBounds
import PricedGrammars.Sweep.StagePart

/-!
# Floors on the expected size of the stage laws of a budgeted sweep at any ratio cap

A run draws in stages at checkpoints `N_0 < N_1 < ⋯`; a repeat measure `ℛ`
(`RepeatMeasure`) reads its repeats, and at a ratio cap `C`
(`CappedRamp.RatioCap`) each stage law is chosen under a budget `δ` on the reading (the
contract `CappedRamp.IsBudgetedSweep C`). This file proves two lower bounds on the expected
size of the stage laws, at every repeat measure and every ratio cap, and a third where few outcomes
are small.

**The logarithmic floor.** Write `T_j` for the run total of the first `N_j` draws (`N_j·ℛ`). A
stage of `m` draws from `Q` adds `m` times its stage part, which is at least the stage's own
expected repeats per draw, `1 − E U_Q(m)/m`, `U_Q(m)` the distinct outcomes of the `m` draws
taken alone. The budget keeps `T_{j+1} ≤ δ N_{j+1}`, with equality at a positive strength. A stage
of zero strength draws from the base, which against an exponential moment and at most `e^{cK + d}`
outcomes of size below each `K` discovers `o(m)` outcomes; so the slack `δ N_{j+1} − T_{j+1}`
falls at such a stage by a positive fraction of `m`, and from some stage on every strength is
positive. After a stage of positive strength the next stage's own draws discover at least
`(1 − δ) m` outcomes, which forces expected size at least `c' ln m`.

**The heavy floor.** The own draws of stage `j` discover at least `n_j − δ N_{j+1}` outcomes
(from the bound `δ` on the expected repeat fraction of the history extended by the stage), with
`n_j ≥ (1 − 1/e) N_{j+1}`. If at every attainable size the base puts within-size mass at least
`ε` on derivations each carrying at least `θ` of their size, and `δ < ε(e − 1)/(8e)`, the stage
law has expected size at least `θ(1 − 1/e) N_{j+1}/16`.

**The floor from few small outcomes.** Once the strengths are positive, a stage's own draws discover
`(1 − δ)m` outcomes. If every stage law keeps mass at most `1 − π` on a set `B` and only `D K^q`
outcomes outside `B` have size below `K`, at least half of the `(π − δ)m` discoveries outside `B`
are of size `((π − δ)m/(2D))^{1/q}` or more: the size grows as the power `1/q` of the count. With a
heavy derivation at every size (`q = 1`) it is linear, at every budget below the heavy mass `ε`.

## Main results

* `CappedRamp.IsBudgetedSweep.eventually_stageStrength_pos` — for every budgeted sweep at a
  ratio cap `C` on a slack clock at `δ < 1`, against a base with an exponential moment
  `∫ e^{t·sz} dP ≤ M` (`t > 0`) and at most `e^{cK + d}` outcomes of size below each `K`: from
  some stage on every strength is positive.
* `CappedRamp.IsBudgetedSweep.eventually_log_le_lintegral_size` — under the same hypotheses
  with `c > 0`: there is `c' > 0`, chosen before the clock, such that for every slack clock and
  every budgeted sweep at `C` on it the law of the draw of index `i` has expected size at least
  `c' ln i` for all large `i`.
* `Skeleton.ratioCap_sweep_log_lower` — at a proper, strictly positive, subcritical base of
  a productive grammar with a cyclic component reachable from the start, at every repeat
  measure, every ratio cap `C`, `δ ∈ (0, 1)`, `η > 0`: the stage law of the sweep
  `CappedRamp.stageLaws C` in force at the draw of index `n` has expected size at least
  `c ln n` for all large `n`. No order-one gap is assumed.
* `Skeleton.ratioCap_heavy_size_floor_of_isBudgetedSweep` — at a proper, subcritical base of a
  grammar, for every budgeted sweep at any ratio cap on a slack clock with the node count as the
  size: if every attainable size has heavy mass `H_n(θ) ≥ ε` (`θ, ε > 0`) and `δ < ε(e − 1)/(8e)`,
  stage `j`'s law has expected size at least `θ(1 − 1/e) N_{j+1}/16`.
* `Skeleton.ratioCap_stageLaws_heavy_size_floor` — the same for the sweep `CappedRamp.stageLaws C`
  at a strictly positive base of a productive grammar with a cyclic component reachable from the
  start, at every repeat measure, every ratio cap `C`, `δ > 0`, `η > 0`.
* `CappedRamp.IsBudgetedSweep.eventually_rpow_le_lintegral_size_of_card_le` — for a budgeted sweep
  under the hypotheses of the first item, if every stage law puts mass at most `1 − π` on a set `B`
  and at most `D K^q` outcomes outside `B` have size below `K` (`D > 0`, `q ≥ 1`), at `δ < π ≤ 1`
  the law of the draw of index `i`, the draw `i + 1` counted from one, has expected size at least
  `((π − δ)/4)·((π − δ)(i + 1)/(4D))^{1/q}` for all large `i`;
  `CappedRamp.IsBudgetedSweep.eventually_linear_le_lintegral_size` is the case `D = q = 1`.
* `Skeleton.ratioCap_stageLaws_heavy_size_linear` — on derivations (here and in the next two items:
  of a productive grammar, at a proper, strictly positive, subcritical base with a cyclic component
  reachable from the start, for the sweep `CappedRamp.stageLaws C` on a slack clock): heavy mass
  `H_n(θ) ≥ ε` (`θ > 0`) at every attainable size makes the expected size at least
  `θ(ε − δ)² (n + 1)/16` at the draw of index `n`, for all large `n`, at every budget `0 < δ < ε`.
* `Skeleton.ratioCap_stageLaws_size_floor_of_card_le` — on derivations: if at most `D K^q` of them
  have size below every `K` (`D > 0`, `q ≥ 1`), the expected size at the draw of index `n` is at
  least `((1 − δ)/4)·((1 − δ)(n + 1)/(4D))^{1/q}` for all large `n`, at every `δ ∈ (0, 1)`.
* `Skeleton.collisionMeasure_stageLaws_heavy_size_floor` — on derivations, over the collision
  measure: if every attainable size has a derivation carrying at least `θ` of it, stage `j`'s law
  has expected size at least `θ² N_{j+1}/(192 δ)`, at every budget `δ > 0`.

## Modeling decisions

* **Through the contract at a cap.** The law-generic results read a sequence of stage laws only
  through `CappedRamp.IsBudgetedSweep C`: the stage readings (`stageReading_le`, and
  `stageReading_eq` at a positive strength), the identity of the stage law (`law_eq`, the base at
  strength zero), its membership in the size-invariant family (`isMember`) and the bound on the
  expected repeat fraction of the history extended by the stage (`stageRepeatFraction_le`). The
  cap enters only through the frontier and the strength these fields name, so every statement
  holds at every ratio cap. The sweep `CappedRamp.stageLaws C` meets the contract by
  `Skeleton.ratioCap_isBudgetedSweep_of_derivations`.
* **Cap-free steps by name.** The stage part against the stage's own repeats
  (`RepeatMeasure.sub_expectedDistinct_single_le_mul_stagePart`), the run totals
  along a staged run (`Ramp.total_earlierStages_succ_eq` and its additive form) and the
  own discovery of a stage
  (`StageClock.sub_le_expectedDistinct_single_of_repeatFraction_le`) read no cap; they are
  those of `StagePart`.
* **The floor is read at the draw.** "The stage law in force at count `n`" is the law of the draw of
  index `n`, `law (stageOf N n)`; the draws are indexed from zero, so the draw of index `n` is the
  draw `n + 1` counted from one, and the power floors are read at `n + 1`; the constant `c'` is
  chosen before the clock, the threshold in `n` may depend on it.
* **Every repeat measure.** Only the fields of `RepeatMeasure` enter: run consistency,
  the monotonicity of the stage part in the history, and domination of the expected repeats.
* **Laws named, not built.** Only stage laws named by the contract appear.

## Scope

* Lower bounds only. The logarithmic floor is asymptotic in the index of the draw and needs
  `δ < 1`, the exponential moment and the count bound (on derivations: a proper, strictly positive,
  subcritical base of a productive grammar with a cyclic component reachable from the
  start).
* The heavy floors are sufficient conditions for a linear cost: they assume the heavy mass at every
  attainable size, at every stage under `δ < ε(e − 1)/(8e)` and from some draw on under `δ < ε`.
  Nothing here decides the cases where the heavy mass vanishes along some sizes, nor the budget `δ =
  ε`, and the constants are not optimised. At the collision measure one derivation of share `θ` at
  every size is enough, at every budget.
* The floor from few small outcomes needs the count of outcomes outside the set `B` below every size
  to be at most polynomial.
* Nothing here bounds the strength or the frontier from below by a rate, and no upper bound on the
  expected size is proved here, and nothing here compares the stage laws of sweeps at two
  different caps.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

repeat measure, budgeted sweep, ratio cap, least strength, expected size, distinct count,
logarithmic floor, heavy derivation
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T]

/-! ### Eventually every stage spends its budget -/

namespace IsBudgetedSweep

variable [MeasurableSingletonClass T] [Countable T] {C : RatioCap.{0} T} {P : ProbabilityMeasure T}
  {sz : T → ℕ} {R : RepeatMeasure T} {δ η : ℝ} {N : ℕ → ℕ}
  {law : ℕ → ProbabilityMeasure T}

omit [MeasurableSingletonClass T] [Countable T] in
/-- At stage `j`, the history of stage `j + 1` has run total at most `δ N_{j+1}`, exactly
`δ N_{j+1}` at a positive strength. Here the stage laws are those of a budgeted sweep at a ratio cap
on a slack clock. -/
lemma total_succ_facts (hsw : IsBudgetedSweep C P sz R δ η N law) {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    R.total (earlierStages N law (j + 1)) ≤ δ * N (j + 1) ∧
      (0 < stageStrength C P sz R δ η N law j →
        R.total (earlierStages N law (j + 1)) = δ * N (j + 1)) := by
  rw [Ramp.total_earlierStages_succ_eq hN R law j]
  have hNpos : (0 : ℝ) ≤ N (j + 1) := Nat.cast_nonneg _
  refine ⟨?_, fun h => ?_⟩
  · rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hsw.stageReading_le j) hNpos
  · rw [hsw.stageReading_eq j h, mul_comm]

/-- At a stage of zero strength the stage law is the base. Here the stage laws are those of a
budgeted sweep at a ratio cap on a slack clock. -/
lemma law_eq_of_stageStrength_eq_zero (hsw : IsBudgetedSweep C P sz R δ η N law) {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) {j : ℕ} (h0 : stageStrength C P sz R δ η N law j = 0) :
    (law j : Measure T) = P := by
  rw [hsw.law_eq j, h0, ENNReal.toNNReal_zero]
  exact Ramp.truncatedProjection_zero P R sz _
    (fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i)
    (hN.stageDrawCount_pos j)

/-- **Eventually every stage spends its budget, at every ratio cap.** For every budgeted sweep at
a ratio cap `C` on a slack clock at a budget `δ < 1`, against a base with an exponential moment
`∫ e^{t·sz} dP ≤ M` (`t > 0`) and at most `e^{cK + d}` outcomes of size below each `K`: from some
stage on, every strength is positive.
A stage of zero strength draws from the base and adds `o(m)` distinct outcomes, so the slack of
the run total below the budget falls by a positive fraction of its draws. -/
theorem eventually_stageStrength_pos (hsw : IsBudgetedSweep C P sz R δ η N law) {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (hδ1 : δ < 1) {t M : ℝ} (ht : 0 < t)
    (hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂(P : Measure T) ≤ ENNReal.ofReal M)
    {c d : ℝ} (hcount : ∀ K : ℕ,
      ∑' τ, {τ | sz τ < K}.indicator (fun _ => (1 : ℝ≥0∞)) τ ≤
        ENNReal.ofReal (Real.exp (c * K + d))) :
    ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → 0 < stageStrength C P sz R δ η N law j := by
  have hM0 : 0 ≤ M := InformationTheory.nonneg_of_lintegral_exp_size_le _ sz ht hM
  obtain ⟨Tt, hTt⟩ : ∃ Tt : ℕ → ℝ, ∀ j, Tt j = R.total (earlierStages N law j) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ → ℝ, ∀ j, ν j = (DrawFamily.single (law j : Measure T)
      (stageDrawCount N (N (j + 1)) j)).expectedDistinct.toReal := ⟨_, fun _ => rfl⟩
  obtain ⟨mm, hmm⟩ : ∃ mm : ℕ → ℝ, ∀ j, mm j = (stageDrawCount N (N (j + 1)) j : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ j, S j = δ * N (j + 1) - Tt (j + 1) := ⟨_, fun _ => rfl⟩
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ1
  -- the base's expected size and the cut
  have hLP : ∫⁻ τ, (sz τ : ℝ≥0∞) ∂(P : Measure T) ≤ ENNReal.ofReal (2 * M / t) := by
    have := InformationTheory.lintegral_size_le_of_le_mul_exp (P : Measure T) (P : Measure T) sz ht
      le_rfl hM0 (fun τ => by simp) hM
    simpa using this
  set K0 : ℕ := ⌈8 * M / (t * (1 - δ))⌉₊ + 1 with hK0
  have hK01 : 1 ≤ K0 := by omega
  have hK0r : 2 * M / t ≤ (1 - δ) / 4 * K0 := by
    have h1 : 8 * M / (t * (1 - δ)) ≤ (K0 : ℝ) := by
      rw [hK0]; push_cast; linarith [Nat.le_ceil (8 * M / (t * (1 - δ)))]
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ ht]
    nlinarith
  set D0 : ℝ := Real.exp (c * K0 + d) with hD0
  have hD0pos : 0 ≤ D0 := (Real.exp_pos _).le
  -- the facts of the stages
  have hA : ∀ j, 0 ≤ S j := fun j => by
    rw [hS, hTt]; linarith [(hsw.total_succ_facts hN j).1]
  have hB : ∀ j, 0 < stageStrength C P sz R δ η N law j → S j = 0 := fun j h => by
    rw [hS, hTt, (hsw.total_succ_facts hN j).2 h, sub_self]
  have hC : ∀ i, mm (i + 1) - ν (i + 1) ≤ Tt (i + 1 + 1) - Tt (i + 1) := fun i => by
    rw [hTt, hTt, Ramp.total_earlierStages_succ_eq_add hN R law (i + 1), hmm, hν]
    have := R.sub_expectedDistinct_single_le_mul_stagePart
      (fun k _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law (i + 1) k)
      (law (i + 1) : Measure T) (stageDrawCount N (N (i + 1 + 1)) (i + 1))
    linarith
  have hD : ∀ j, stageStrength C P sz R δ η N law j = 0 → ν j ≤ D0 + mm j * ((1 - δ) / 4) :=
    fun j h => by
      rw [hν, hmm, hsw.law_eq_of_stageStrength_eq_zero hN h]
      have := RepeatPenalty.toReal_expectedDistinct_single_le (P : Measure T) sz
        (stageDrawCount N (N (j + 1)) j) hK01 hD0pos (by positivity) (hcount K0) hLP
      refine this.trans ?_
      have hmm0 : (0 : ℝ) ≤ stageDrawCount N (N (j + 1)) j := Nat.cast_nonneg _
      have hK0pos : (0 : ℝ) < K0 := by exact_mod_cast hK01
      have : (stageDrawCount N (N (j + 1)) j : ℝ) * (2 * M / t) / K0 ≤
          (stageDrawCount N (N (j + 1)) j : ℝ) * ((1 - δ) / 4) := by
        rw [div_le_iff₀ hK0pos]
        nlinarith
      linarith
  have hSle : ∀ j, S j ≤ N (j + 1) := fun j => by
    rw [hS, hTt]
    have h0 := R.total_nonneg (fun i _ =>
      RepeatPenalty.isProbabilityMeasure_earlierStages_law N law (j + 1) i)
    have : δ * (N (j + 1) : ℝ) ≤ N (j + 1) := by
      have hN0 : (0 : ℝ) ≤ N (j + 1) := Nat.cast_nonneg _
      nlinarith
    linarith
  have hmS : ∀ i, mm (i + 1) = N (i + 1 + 1) - N (i + 1) ∧ ((i : ℝ) + 2) / 2 ≤ mm (i + 1) :=
    fun i => by
      rw [hmm]
      exact ⟨(RepeatPenalty.stageDrawCount_succ_facts hN i).1,
        (RepeatPenalty.stageDrawCount_succ_facts hN i).2.2⟩
  -- the slack at a stage of zero strength
  have hx : ∀ i, stageStrength C P sz R δ η N law (i + 1) = 0 →
      S (i + 1) ≤ S i + D0 - 3 / 4 * (1 - δ) * mm (i + 1) := fun i h => by
    have h1 := hC i
    have h2 := hD (i + 1) h
    have h3 := (hmS i).1
    rw [hS, hS]
    have : δ * (N (i + 1 + 1) : ℝ) = δ * N (i + 1) + δ * mm (i + 1) := by
      rw [h3]; ring
    nlinarith
  set b : ℕ := ⌈8 * D0 / (1 - δ)⌉₊ with hb
  have hbig : ∀ i, b ≤ i → D0 ≤ (1 - δ) / 4 * mm (i + 1) := fun i hi => by
    have h1 : 8 * D0 / (1 - δ) ≤ (i : ℝ) := by
      calc 8 * D0 / (1 - δ) ≤ (b : ℝ) := Nat.le_ceil _
        _ ≤ i := by exact_mod_cast hi
    rw [div_le_iff₀ hδ'] at h1
    have h2 := (hmS i).2
    nlinarith
  have hbound : ∀ k, S (b + k) ≤ N (b + 1) := by
    intro k
    induction k with
    | zero => simpa using hSle b
    | succ k ih =>
      rcases eq_or_ne (stageStrength C P sz R δ η N law (b + k + 1)) 0 with h0 | h0
      · have h1 := hx (b + k) h0
        have h2 := hbig (b + k) (by omega)
        have h3 : 0 ≤ mm (b + k + 1) := by rw [hmm]; exact Nat.cast_nonneg _
        rw [show b + (k + 1) = b + k + 1 by ring]
        nlinarith
      · rw [show b + (k + 1) = b + k + 1 by ring, hB _ (pos_iff_ne_zero.2 h0)]
        exact Nat.cast_nonneg _
  refine ⟨b + 1 + ⌈4 * N (b + 1) / (1 - δ)⌉₊, fun j hj => pos_iff_ne_zero.2 fun h0 => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, i = b + k := ⟨i - b, by omega⟩
  have h1 := hx i h0
  have h2 := hbig i (by omega)
  have h3 := hbound k
  rw [← hk] at h3
  have h4 := hA (i + 1)
  have h5 := (hmS i).2
  have h6 : 4 * (N (b + 1) : ℝ) / (1 - δ) < (i : ℝ) + 2 := by
    have := Nat.le_ceil (4 * (N (b + 1) : ℝ) / (1 - δ))
    have hi : ((b + 1 + ⌈4 * (N (b + 1) : ℝ) / (1 - δ)⌉₊ : ℕ) : ℝ) ≤ i + 1 := by
      exact_mod_cast hj
    push_cast at hi
    linarith
  rw [div_lt_iff₀ hδ'] at h6
  nlinarith

/-- **The expected size of the stage laws grows logarithmically, at every ratio cap.** Against a
base with an exponential moment `∫ e^{t·sz} dP ≤ M` (`t > 0`) and at most `e^{cK + d}` outcomes of
size below each `K` (`c > 0`), at a ratio cap `C` and a budget `δ < 1`: there is `c' > 0` such that
for every slack clock and every budgeted sweep at `C` on it, the law of the draw of index `i` has
expected size at least `c' ln i` for all large `i`. After a stage of positive strength the next
stage's own draws must discover `(1 − δ)m` outcomes with its `m` draws; at most `e^{cK + d}` of
them have size below `K`, and the draws of size at least `K` number at most `m·E[sz]/K`. -/
theorem eventually_log_le_lintegral_size (hδ1 : δ < 1) {t M : ℝ} (ht : 0 < t)
    (hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂(P : Measure T) ≤ ENNReal.ofReal M)
    {c d : ℝ} (hc : 0 < c) (hcount : ∀ K : ℕ,
      ∑' τ, {τ | sz τ < K}.indicator (fun _ => (1 : ℝ≥0∞)) τ ≤
        ENNReal.ofReal (Real.exp (c * K + d))) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ law : ℕ → ProbabilityMeasure T, IsBudgetedSweep C P sz R δ η N law →
      ∀ᶠ i : ℕ in atTop, ENNReal.ofReal (c' * Real.log i) ≤
        ∫⁻ τ, (sz τ : ℝ≥0∞) ∂(law (stageOf N i) : Measure T) := by
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ1
  refine ⟨(1 - δ) / (4 * c), by positivity, fun N σ hN law hsw => ?_⟩
  obtain ⟨j₀, hj₀⟩ := hsw.eventually_stageStrength_pos hN hδ1 ht hM hcount
  set θ : ℝ := max 0 (2 * (c + d - Real.log ((1 - δ) / 4))) with hθ
  refine (eventually_ge_atTop (N (j₀ + 1) + ⌈Real.exp θ⌉₊ + 1)).mono fun i hi => ?_
  -- the stage of the draw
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
  -- the previous stage spends its budget, so this stage discovers
  have hT1 := (hsw.total_succ_facts hN k).2 (hj₀ k hkj)
  have hT2 := (hsw.total_succ_facts hN (k + 1)).1
  have hadd := Ramp.total_earlierStages_succ_eq_add hN R law (k + 1)
  obtain ⟨hmS, hm2, -⟩ := RepeatPenalty.stageDrawCount_succ_facts hN k
  set m : ℕ := stageDrawCount N (N (k + 1 + 1)) (k + 1) with hm
  have hsp := R.sub_expectedDistinct_single_le_mul_stagePart
    (fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law (k + 1) i)
    (law (k + 1) : Measure T) m
  set ν : ℝ := (DrawFamily.single (law (k + 1) : Measure T) m).expectedDistinct.toReal with hν
  have hgain : (1 - δ) * m ≤ ν := by
    have : δ * (N (k + 1 + 1) : ℝ) = δ * N (k + 1) + δ * m := by
      rw [hmS]; ring
    linarith
  -- the expected size
  set L := ∫⁻ τ, (sz τ : ℝ≥0∞) ∂(law (k + 1) : Measure T) with hL
  rcases eq_or_ne L ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hL0 : 0 ≤ L.toReal := ENNReal.toReal_nonneg
  -- the index is large
  have hireal : (i : ℝ) < N (k + 1 + 1) := by exact_mod_cast hki2
  have hθi : Real.exp θ ≤ i := by
    have := Nat.le_ceil (Real.exp θ)
    have : ((⌈Real.exp θ⌉₊ : ℕ) : ℝ) ≤ i := by exact_mod_cast (by omega : ⌈Real.exp θ⌉₊ ≤ i)
    linarith
  have hipos : (0 : ℝ) < i := lt_of_lt_of_le (Real.exp_pos θ) hθi
  have hlogi : θ ≤ Real.log i := by
    rw [← Real.log_exp θ]; exact Real.log_le_log (Real.exp_pos θ) hθi
  have hmpos : (0 : ℝ) < m := by linarith
  -- the cut
  set y : ℝ := (Real.log ((1 - δ) * m / 2) - d) / c with hy
  have hlogm : Real.log i + Real.log ((1 - δ) / 4) ≤ Real.log ((1 - δ) * m / 2) := by
    rw [← Real.log_mul hipos.ne' (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have him : (i : ℝ) ≤ 2 * m := by linarith
    have := mul_le_mul_of_nonneg_left him hδ'.le
    linarith
  have hy1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ hc]
    have := le_max_right 0 (2 * (c + d - Real.log ((1 - δ) / 4)))
    have := le_max_left 0 (2 * (c + d - Real.log ((1 - δ) / 4)))
    rw [← hθ] at *
    linarith
  set K : ℕ := ⌊y⌋₊ with hK
  have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hy1)
  have hKy : (K : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyK : y < K + 1 := Nat.lt_floor_add_one y
  have hDK : Real.exp (c * K + d) ≤ (1 - δ) * m / 2 := by
    have : c * K + d ≤ Real.log ((1 - δ) * m / 2) := by
      have := mul_le_mul_of_nonneg_left hKy hc.le
      rw [hy, mul_div_cancel₀ _ hc.ne'] at this
      linarith
    calc Real.exp (c * K + d) ≤ Real.exp (Real.log ((1 - δ) * m / 2)) := Real.exp_le_exp.2 this
      _ = (1 - δ) * m / 2 := Real.exp_log (by positivity)
  have hνle := RepeatPenalty.toReal_expectedDistinct_single_le (law (k + 1) : Measure T)
    sz m hK1 (Real.exp_pos _).le hL0 (hcount K)
    (ENNReal.le_ofReal_iff_toReal_le htop hL0 |>.2 le_rfl)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hLK : (1 - δ) * K / 2 ≤ L.toReal := by
    have h1 : (1 - δ) * m / 2 ≤ m * L.toReal / K := by linarith
    rw [le_div_iff₀ hK0] at h1
    have h2 : (m : ℝ) * ((1 - δ) * K / 2) ≤ m * L.toReal := by linarith
    exact le_of_mul_le_mul_left h2 hmpos
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ?_
  have hθ2 := le_max_right 0 (2 * (c + d - Real.log ((1 - δ) / 4)))
  rw [← hθ] at hθ2
  have hyl : (Real.log i + Real.log ((1 - δ) / 4) - d) / c ≤ y := by
    rw [hy]; exact div_le_div_of_nonneg_right (by linarith) hc.le
  have hcy : c * ((Real.log i + Real.log ((1 - δ) / 4) - d) / c) ≤ c * y :=
    mul_le_mul_of_nonneg_left hyl hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at hcy
  have h1 : Real.log i / 2 ≤ c * (y - 1) := by linarith
  have hc4 : (1 - δ) / (4 * c) * Real.log i ≤ (1 - δ) / 2 * (y - 1) := by
    rw [show (1 - δ) / (4 * c) * Real.log i = (1 - δ) / 2 * (Real.log i / 2 / c) by
      field_simp; ring]
    gcongr
    rw [div_le_iff₀ hc]
    linarith
  have h2 : (1 - δ) / 2 * (y - 1) ≤ (1 - δ) * K / 2 := by
    have : y - 1 ≤ K := by linarith
    have := mul_le_mul_of_nonneg_left this hδ'.le
    linarith
  linarith

end IsBudgetedSweep

end CappedRamp

/-- A sum over `ℕ` cut at a level `L`, of a sequence vanishing at `0`, is at most the sum of its
terms that are at least `c`, plus `L · c`. -/
private theorem tsum_ite_le_le_tsum_ite_add_mul {q : ℕ → ℝ≥0∞} (hq0 : q 0 = 0) (L : ℕ)
    (c : ℝ≥0∞) :
    ∑' n, (if n ≤ L then q n else 0) ≤ (∑' n, if c ≤ q n then q n else 0) + L * c := by
  have hLc : ∑' n : ℕ, (if 1 ≤ n ∧ n ≤ L then c else 0) = L * c := by
    rw [tsum_eq_sum (s := Finset.Icc 1 L) fun n hn => if_neg (by simpa using hn)]
    rw [Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_Icc.1 hn), Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  rw [← hLc, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases hnL : n ≤ L
  · rw [if_pos hnL]
    by_cases hcn : c ≤ q n
    · rw [if_pos hcn]
      exact le_self_add
    · rw [if_neg hcn, zero_add]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, hq0]
        exact zero_le
      · rw [if_pos ⟨h0, hnL⟩]
        exact (not_le.1 hcn).le
  · rw [if_neg hnL]
    exact zero_le

/-! ### On the derivations -/

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The sweep over every repeat measure: the expected size grows at least logarithmically.**
On a productive grammar, at proper, strictly positive, subcritical rows with a
cyclic component reachable from `s`, at every repeat measure, a budget `δ ∈ (0, 1)` and a tolerance
`η > 0`, and at every ratio cap `C`, there is `c > 0` such that on every slack clock the law of
the draw of index `n` of the sweep `CappedRamp.stageLaws C` has expected size at least
`c ln n` for all large `n`. No order-one gap is assumed. -/
theorem ratioCap_sweep_log_lower (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * Real.log n) ≤
          ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N n) :
              Measure (G.Derivation s)) := by
  obtain ⟨t, ht, hfin⟩ := exists_pos_lintegral_exp_nodeCount_ne_top P hPp hPsub
  have hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * DerivationLaw.nodeCount τ))
      ∂(Pm : Measure (G.Derivation s)) ≤ ENNReal.ofReal (∫⁻ τ, ENNReal.ofReal
        (Real.exp (t * DerivationLaw.nodeCount τ)) ∂(Pm : Measure (G.Derivation s))).toReal
      := by
    rw [ENNReal.ofReal_toReal (hPm ▸ hfin s)]
  obtain ⟨c, d, hc, hcount⟩ := tsum_indicator_nodeCount_lt_le_exp hPp hPpos hPsub s
  obtain ⟨c', hc', h⟩ := CappedRamp.IsBudgetedSweep.eventually_log_le_lintegral_size
    (C := C) (R := R) (η := η) hδ1 ht hM hc hcount
  exact ⟨c', hc', fun N σ hN => h N σ hN _
    (ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη)⟩

omit [DecidableEq V] in
/-- If `f` is `w` times the derivation probability at every derivation of size `n`, then the sum of
`f` over the derivations of size `n` is `w` times the size-law mass of `n`. -/
private theorem tsum_nodeCount_eq_mul_strataSum {s : V} {Q : G.ProdFun} {n : ℕ}
    {f : G.Derivation s → ℝ≥0∞} {w : ℝ≥0∞}
    (hf : ∀ τ, DerivationLaw.nodeCount τ = n → f τ = w * ENNReal.ofReal (τ.prob Q)) :
    (∑' τ, if DerivationLaw.nodeCount τ = n then f τ else 0) = w * G.strataSum Q s n 1 := by
  rw [strataSum_one_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  split_ifs with h
  · exact hf τ h
  · rw [mul_zero]

omit [DecidableEq V] in
/-- **The heavy derivations of one size carry their share.** Let `f` be `w` times the derivation
probability at every derivation of size `n`, let the size `n`, if it has positive size-law mass,
have heavy mass at least `ε` at `θ`, and let `S` contain every derivation `τ` of size `n` of
within-size probability at least `θ` with `θ` times the total of `f` at size `n` at most `f τ`.
Then the sum of `f` over the derivations of size `n` in `S` is at least `ε` times that total. -/
private theorem ofReal_mul_tsum_size_le_tsum_indicator_heavy {s : V} {Q : G.ProdFun} {n : ℕ}
    {θ ε : ℝ} (hheavy : 0 < G.strataSum Q s n 1 → ENNReal.ofReal ε ≤ G.heavyMass Q s n θ)
    {f : G.Derivation s → ℝ≥0∞} {w : ℝ≥0∞}
    (hf : ∀ τ, DerivationLaw.nodeCount τ = n → f τ = w * ENNReal.ofReal (τ.prob Q))
    {S : Set (G.Derivation s)}
    (hS : ∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal θ ≤ G.withinSizeProb Q s n τ →
      ENNReal.ofReal θ * (∑' τ, if DerivationLaw.nodeCount τ = n then f τ else 0) ≤ f τ →
      τ ∈ S) :
    ENNReal.ofReal ε * (∑' τ, if DerivationLaw.nodeCount τ = n then f τ else 0) ≤
      ∑' τ, if DerivationLaw.nodeCount τ = n then S.indicator f τ else 0 := by
  have hq := tsum_nodeCount_eq_mul_strataSum hf
  have hle : ∀ (c : ℝ≥0∞) (τ : G.Derivation s), DerivationLaw.nodeCount τ = n →
      c ≤ G.withinSizeProb Q s n τ →
      c * (∑' τ, if DerivationLaw.nodeCount τ = n then f τ else 0) ≤ f τ := fun c τ hτ hc => by
    rw [hq, hf τ hτ, mul_left_comm]
    exact mul_le_mul_right (ENNReal.mul_le_of_le_div hc) _
  rcases eq_or_ne (G.strataSum Q s n 1) 0 with h0 | h0
  · rw [hq, h0, mul_zero, mul_zero]
    exact zero_le
  have hh := hheavy (pos_iff_ne_zero.2 h0)
  rw [heavyMass_eq] at hh
  refine (mul_le_mul' hh le_rfl).trans ?_
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  split_ifs with h1 h2 h2
  · rw [Set.indicator_of_mem (hS τ h1.1 h1.2 (hle _ τ h1.1 h1.2))]
    exact hle _ τ h1.1 le_rfl
  · exact absurd h1.1 h2
  · rw [zero_mul]
    exact zero_le
  · rw [zero_mul]

/-- **A persistent heavy derivation makes every budgeted sweep linear.** At proper,
subcritical rows: if for some `θ, ε > 0` every size of positive size-law
mass has heavy mass `H_n(θ) ≥ ε`, then for every repeat measure and every ratio cap `C`, every
budgeted sweep at `C` with the node count as the size on a slack clock at a budget
`δ < ε(e − 1)/(8e)`, the law of stage `j` has expected size at least `θ (1 − 1/e) N_{j+1} / 16`.
A stage's own draws discover at least
`n_j − δ N_{j+1}` outcomes, which bounds the mass the stage law puts on derivations drawn twice in
expectation; the heavy derivations of the small sizes are such. -/
theorem ratioCap_heavy_size_floor_of_isBudgetedSweep {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    {C : CappedRamp.RatioCap.{0} (G.Derivation s)}
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    {R : RepeatMeasure (G.Derivation s)} {δ η : ℝ} {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) {law : ℕ → ProbabilityMeasure (G.Derivation s)}
    (hsw : CappedRamp.IsBudgetedSweep C Pm DerivationLaw.nodeCount R δ η N law)
    {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hheavy : ∀ n : ℕ, 0 < G.strataSum P s n 1 → ENNReal.ofReal ε ≤ G.heavyMass P s n θ)
    (hδε : δ < ε * (Real.exp 1 - 1) / (8 * Real.exp 1)) (j : ℕ) :
    ENNReal.ofReal (θ * (1 - Real.exp (-1)) * N (j + 1) / 16) ≤
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(law j : Measure (G.Derivation s)) := by
  classical
  set sz : G.Derivation s → ℕ := DerivationLaw.nodeCount with hsz
  have hszτ : ∀ τ, sz τ = DerivationLaw.nodeCount τ := fun _ => rfl
  obtain ⟨hgain, hm⟩ := sub_le_expectedDistinct_single_of_repeatFraction_le hN law j
    (hsw.stageRepeatFraction_le j)
  set Q : Measure (G.Derivation s) := (law j : Measure (G.Derivation s)) with hQdef
  set m := stageDrawCount N (N (j + 1)) j with hmdef
  have hA := RepeatPenalty.single_expectedDistinct_add_heavy_le Q m
  have hm1 : 1 ≤ m := hN.stageDrawCount_pos j
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  -- the stage law agrees with the base within every size
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ≥0∞, ∀ τ, Q {τ} = W (sz τ) * (Pm : Measure _) {τ} :=
    hsw.exists_singleton_eq_mul j
  -- the size law of the stage
  set q : ℕ → ℝ≥0∞ := fun n => ∑' τ, if sz τ = n then Q {τ} else 0 with hqdef
  have hsing : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob P) = (Pm : Measure _) {τ} :=
    fun τ => by rw [hPm, RootConditioning.derivationMeasure_singleton G hPp hPsub τ]
  have hq0 : q 0 = 0 := by
    simp only [hqdef]
    refine ENNReal.tsum_eq_zero.2 fun τ => if_neg ?_
    exact BranchingGap.nodeCount_ne_zero τ
  -- the derivations drawn twice in expectation
  set H : Set (G.Derivation s) := {τ | 2 ≤ (m : ℝ≥0∞) * Q {τ}} with hHdef
  set c : ℝ≥0∞ := ENNReal.ofReal (2 / (m * θ)) with hcdef
  have hheavyH : ∀ n, c ≤ q n → ENNReal.ofReal ε * q n ≤
      ∑' τ, if sz τ = n then H.indicator (fun τ => Q {τ}) τ else 0 := by
    intro n hcn
    refine ofReal_mul_tsum_size_le_tsum_indicator_heavy (hheavy n) (w := W n)
      (fun τ h => by rw [hW, hsing, show sz τ = n from h]) fun τ _ _ hle => ?_
    change 2 ≤ (m : ℝ≥0∞) * Q {τ}
    calc (2 : ℝ≥0∞) = (m : ℝ≥0∞) * (ENNReal.ofReal θ * c) := by
          rw [hcdef, ← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          rw [show (m : ℝ) * (θ * (2 / (m * θ))) = 2 by field_simp]
          simp
      _ ≤ (m : ℝ≥0∞) * Q {τ} := mul_le_mul' le_rfl ((mul_le_mul' le_rfl hcn).trans hle)
  set L : ℕ := ⌊(m : ℝ) * θ / 8⌋₊ with hLdef
  set a : ℝ≥0∞ := ∑' n : ℕ, if c ≤ q n then q n else 0 with hadef
  set b : ℝ≥0∞ := ∑' τ, H.indicator (fun τ => Q {τ}) τ with hbdef
  have hab : ENNReal.ofReal ε * a ≤ b := by
    rw [hadef, ← ENNReal.tsum_mul_left, hbdef, tsum_eq_tsum_nodeCount_fiber]
    refine ENNReal.tsum_le_tsum fun n => ?_
    split_ifs with h
    · exact hheavyH n h
    · rw [mul_zero]
      exact zero_le
  set Sle : ℝ≥0∞ := ∑' τ, if sz τ ≤ L then Q {τ} else 0 with hSle
  set Sgt : ℝ≥0∞ := ∑' τ, if L < sz τ then Q {τ} else 0 with hSgt
  have hsum : Sle + Sgt = 1 := by
    rw [hSle, hSgt, ← ENNReal.tsum_add, ← ProbabilityTheory.Occupancy.tsum_measure_singleton Q]
    refine tsum_congr fun τ => ?_
    by_cases h : sz τ ≤ L
    · rw [if_pos h, if_neg (not_lt.2 h), add_zero]
    · rw [if_neg h, if_pos (not_le.1 h), zero_add]
  have hSle_le : Sle ≤ a + L * c := by
    have hfib : Sle = ∑' n : ℕ, if n ≤ L then q n else 0 := by
      rw [hSle, tsum_eq_tsum_nodeCount_fiber]
      refine tsum_congr fun n => ?_
      split_ifs with hn
      · exact tsum_congr fun τ => by
          split_ifs with h1 h2 <;> first | rfl | (simp only [hszτ] at *; omega)
      · exact ENNReal.tsum_eq_zero.2 fun τ => by
          split_ifs with h1 h2 <;> first | rfl | (simp only [hszτ] at *; omega)
    rw [hfib, hadef]
    exact tsum_ite_le_le_tsum_ite_add_mul hq0 L c
  have hint : (L + 1 : ℝ≥0∞) * Sgt ≤ ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂Q := by
    rw [lintegral_countable', hSgt, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    split_ifs with h
    · refine mul_le_mul' ?_ le_rfl
      exact_mod_cast (Nat.succ_le_of_lt h)
    · rw [mul_zero]
      exact zero_le
  -- real arithmetic
  set ν := (DrawFamily.single Q m).expectedDistinct with hνdef
  have hνfin : ν ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (le_trans le_self_add hA)
  have hbfin : b ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' τ, Q {τ}) ?_ ?_
    · rw [ProbabilityTheory.Occupancy.tsum_measure_singleton]
      exact ENNReal.one_ne_top
    · refine ENNReal.tsum_le_tsum fun τ => ?_
      exact Set.indicator_le_self _ _ τ
  have hafin : a ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' n, q n) ?_ ?_
    · rw [hqdef, ← tsum_eq_tsum_nodeCount_fiber (fun τ => Q {τ}),
        ProbabilityTheory.Occupancy.tsum_measure_singleton]
      exact ENNReal.one_ne_top
    · refine ENNReal.tsum_le_tsum fun n => ?_
      split_ifs <;> simp
  have hSlefin : Sle ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_self_add)
  have hSgtfin : Sgt ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_add_self)
  have hA' : ν.toReal + (m : ℝ) / 2 * b.toReal ≤ m := by
    have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top m) hA
    rwa [ENNReal.toReal_add hνfin (ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp))
      hbfin), ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat] at h
  have hab' : ε * a.toReal ≤ b.toReal := by
    have h := ENNReal.toReal_mono hbfin hab
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] at h
  have hSle' : Sle.toReal ≤ a.toReal + L * (2 / (m * θ)) := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hafin, ENNReal.mul_ne_top (by simp)
      ENNReal.ofReal_ne_top⟩) hSle_le
    rwa [ENNReal.toReal_add hafin (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at h
  have hsum' : Sle.toReal + Sgt.toReal = 1 := by
    have h := congrArg ENNReal.toReal hsum
    rwa [ENNReal.toReal_add hSlefin hSgtfin, ENNReal.toReal_one] at h
  have he1 : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    linarith
  have hNN : (0 : ℝ) < N (j + 1) := by exact_mod_cast hN.one_le (j + 1)
  have hδ' : δ < ε * (1 - Real.exp (-1)) / 8 := by
    have hee : (Real.exp 1 - 1) / Real.exp 1 = 1 - Real.exp (-1) := by
      rw [Real.exp_neg]
      field_simp
    calc δ < ε * (Real.exp 1 - 1) / (8 * Real.exp 1) := hδε
      _ = ε * ((Real.exp 1 - 1) / Real.exp 1) / 8 := by ring
      _ = ε * (1 - Real.exp (-1)) / 8 := by rw [hee]
  have hb' : (m : ℝ) / 2 * b.toReal ≤ δ * N (j + 1) := by linarith
  have hb'' : b.toReal * (1 - Real.exp (-1)) ≤ 2 * δ := by
    have h1 : b.toReal * ((1 - Real.exp (-1)) * N (j + 1)) ≤ b.toReal * m :=
      mul_le_mul_of_nonneg_left hm ENNReal.toReal_nonneg
    nlinarith
  have ha' : a.toReal < 1 / 4 := by
    have h1 : ε * a.toReal * (1 - Real.exp (-1)) ≤ 2 * δ :=
      le_trans (mul_le_mul_of_nonneg_right hab' he1.le) hb''
    have hk : 0 < ε * (1 - Real.exp (-1)) := mul_pos hε he1
    have h2 : ε * (1 - Real.exp (-1)) * a.toReal < ε * (1 - Real.exp (-1)) * (1 / 4) := by
      linarith
    exact lt_of_mul_lt_mul_left h2 hk.le
  have hL1 : (L : ℝ) ≤ m * θ / 8 := Nat.floor_le (by positivity)
  have hL2 : (m : ℝ) * θ / 8 < L + 1 := Nat.lt_floor_add_one _
  have hLc' : (L : ℝ) * (2 / (m * θ)) ≤ 1 / 4 := by
    have hmθ : 0 < (m : ℝ) * θ := by positivity
    rw [mul_div_assoc', div_le_iff₀ hmθ]
    linarith
  have hSgt' : 1 / 2 ≤ Sgt.toReal := by linarith
  calc ENNReal.ofReal (θ * (1 - Real.exp (-1)) * N (j + 1) / 16)
      ≤ ENNReal.ofReal ((L + 1 : ℝ) * Sgt.toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : θ * (1 - Real.exp (-1)) * N (j + 1) ≤ θ * m :=
          by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm hθ.le
        have h2 : (m : ℝ) * θ / 16 ≤ (L + 1 : ℝ) * Sgt.toReal := by nlinarith
        nlinarith
    _ = (L + 1 : ℝ≥0∞) * Sgt := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hSgtfin]
        congr 1
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
    _ ≤ _ := hint

/-- **A persistent heavy derivation makes the sweep linear, at every repeat measure.** On a
productive grammar, at proper, strictly positive, subcritical rows with a cyclic
component reachable from `s`: if for some `θ, ε > 0` every size of positive size-law mass has
heavy mass `H_n(θ) ≥ ε`, then at every repeat measure, a budget `0 < δ < ε(e − 1)/(8e)`, a
tolerance `η > 0`, every ratio cap `C` and on every slack clock, the law of stage `j` of the sweep
`CappedRamp.stageLaws C` has expected size at least `θ (1 − 1/e) N_{j+1} / 16`. -/
theorem ratioCap_stageLaws_heavy_size_floor (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hheavy : ∀ n : ℕ, 0 < G.strataSum P s n 1 → ENNReal.ofReal ε ≤ G.heavyMass P s n θ)
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε * (Real.exp 1 - 1) / (8 * Real.exp 1))
    {η : ℝ} (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    ENNReal.ofReal (θ * (1 - Real.exp (-1)) * N (j + 1) / 16) ≤
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
          Measure (G.Derivation s)) :=
  ratioCap_heavy_size_floor_of_isBudgetedSweep hPp hPsub Pm hPm hN
    (ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη)
    hθ hε hheavy hδε j

end Skeleton

open PricedGrammars.StageClock PricedGrammars.Occupancy in
/-- **Few outcomes outside a set force large sizes.** For a budgeted sweep at a ratio cap on a slack
clock, against a base with an exponential moment of the size and at most `e^{cK
+ d}` outcomes of size below each `K`: if every stage law puts mass at most `1 − π` on a set `B`, at
most `D K^q` outcomes outside `B` have size below `K` (for every `K`; `D > 0`, `q ≥ 1`), and `δ < π
≤ 1`, then the law of the draw of index `i` has expected size at least `((π − δ)/4)·((π − δ)
(i + 1)/(4D))^{1/q}` for all large `i`. Once the stages spend their budget, a stage of `m` draws
discovers `(1 − δ)m` outcomes, of which at most `(1 − π)m` lie in `B`. -/
theorem CappedRamp.IsBudgetedSweep.eventually_rpow_le_lintegral_size_of_card_le {T : Type*}
    [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
    {C : PricedGrammars.CappedRamp.RatioCap T} {P : MeasureTheory.ProbabilityMeasure T}
    {sz : T → ℕ} {R : PricedGrammars.RepeatMeasure T} {δ η : ℝ} {N : ℕ → ℕ}
    {law : ℕ → MeasureTheory.ProbabilityMeasure T}
    (hsw : PricedGrammars.CappedRamp.IsBudgetedSweep C P sz R δ η N law) {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ)
    {t M : ℝ} (ht : (0 : ℝ) < t)
    (hM : ∫⁻ (τ : T), ENNReal.ofReal (Real.exp (t * (↑(sz τ) : ℝ))) ∂(↑P : MeasureTheory.Measure T)
      ≤ ENNReal.ofReal M)
    {c d : ℝ}
    (hcount : ∀ (K : ℕ), ∑' (τ : T), {τ | sz τ < K}.indicator (fun _ ↦ (1 : ENNReal)) τ
      ≤ ENNReal.ofReal (Real.exp (c * (↑K : ℝ) + d)))
    {π : ℝ} (hδπ : δ < π) (hπ1 : π ≤ (1 : ℝ)) (B : Set T)
    (hB : ∀ (j : ℕ), ((↑(law j) : MeasureTheory.Measure T) : Set T → ENNReal) B
      ≤ ENNReal.ofReal ((1 : ℝ) - π))
    {D : ℝ} (hD : 0 < D) {q : ℕ} (hq : q ≠ 0)
    (hfew : ∀ (K : ℕ), ∑' (τ : T), {τ | τ ∉ B ∧ sz τ < K}.indicator (fun _ ↦ (1 : ENNReal)) τ
      ≤ ENNReal.ofReal (D * (K : ℝ) ^ q)) :
    ∀ᶠ (i : ℕ) in Filter.atTop,
      ENNReal.ofReal ((π - δ) / 4 * ((π - δ) * ((↑i : ℝ) + 1) / (4 * D)) ^ (1 / (q : ℝ))) ≤
      ∫⁻ (τ : T), (↑(sz τ) : ENNReal) ∂(↑(law (PricedGrammars.StageClock.stageOf N i)) :
        MeasureTheory.Measure T) := by
  set ε : ℝ := π - δ with hε
  have hε0 : 0 < ε := sub_pos.2 hδπ
  obtain ⟨j₀, hj₀⟩ := hsw.eventually_stageStrength_pos hN (hδπ.trans_le hπ1) ht hM hcount
  refine (eventually_ge_atTop (N (j₀ + 1) + ⌈4 * 2 ^ q * D / ε⌉₊ + 1)).mono fun i hi => ?_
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
  have hsp := R.sub_expectedDistinct_single_le_mul_stagePart
    (fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law (k + 1) i)
    (law (k + 1) : Measure T) m
  set ν : ℝ := (DrawFamily.single (law (k + 1) : Measure T) m).expectedDistinct.toReal with hν
  have hgain : (1 - δ) * m ≤ ν := by
    have : δ * (N (k + 1 + 1) : ℝ) = δ * N (k + 1) + δ * m := by
      rw [hmS]; ring
    linarith
  set L := ∫⁻ τ, (sz τ : ℝ≥0∞) ∂(law (k + 1) : Measure T) with hL
  rcases eq_or_ne L ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hL0 : 0 ≤ L.toReal := ENNReal.toReal_nonneg
  have hireal : (i : ℝ) + 1 ≤ N (k + 1 + 1) := by exact_mod_cast hki2
  have hi8 : 4 * 2 ^ q * D / ε ≤ i := by
    have := Nat.le_ceil (4 * 2 ^ q * D / ε)
    have : ((⌈4 * 2 ^ q * D / ε⌉₊ : ℕ) : ℝ) ≤ i := by
      exact_mod_cast (by omega : ⌈4 * 2 ^ q * D / ε⌉₊ ≤ i)
    linarith
  have hεi : 4 * 2 ^ q * D ≤ ε * i := by rwa [div_le_iff₀ hε0, mul_comm _ ε] at hi8
  have hmi : (i : ℝ) + 1 ≤ 2 * m := by linarith
  have hi0 : (0 : ℝ) < i := by
    by_contra h0
    have : (i : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg i)
    rw [this, mul_zero] at hεi
    have : 0 < 4 * 2 ^ q * D := by positivity
    linarith
  have hmpos : (0 : ℝ) < m := by linarith
  have hεm4 : 2 * 2 ^ q * D < ε * m := by
    have : ε * i < ε * (2 * m) := by gcongr; linarith
    linarith
  -- the cut
  have hq0 : (0 : ℝ) < 1 / q := by
    have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
    positivity
  set x : ℝ := ε * m / (2 * D) with hx
  have hx0 : 0 ≤ x := by positivity
  set y : ℝ := x ^ (1 / (q : ℝ)) with hy
  have hyq : y ^ q = x := by rw [hy, one_div]; exact Real.rpow_inv_natCast_pow hx0 hq
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hy2 : 2 < y := by
    have h2 : (2 : ℝ) ^ q < y ^ q := by
      rw [hyq, hx, lt_div_iff₀ (by positivity)]; linarith
    exact lt_of_pow_lt_pow_left₀ q hy0 h2
  set K : ℕ := ⌊y⌋₊ with hK
  have hKle : (K : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hKgt : y < K + 1 := Nat.lt_floor_add_one _
  have hK1 : 1 ≤ K := Nat.le_floor (by push_cast; linarith)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hKD : D * (K : ℝ) ^ q ≤ ε * m / 2 := by
    calc D * (K : ℝ) ^ q ≤ D * y ^ q := by gcongr
      _ = ε * m / 2 := by rw [hyq, hx]; field_simp
  have hνle : ν ≤ m * (1 - π) + D * (K : ℝ) ^ q + m * L.toReal / K := by
    have h : (DrawFamily.single (law (k + 1) : Measure T) m).expectedDistinct ≤
        (m : ℝ≥0∞) * ENNReal.ofReal (1 - π) + ENNReal.ofReal (D * (K : ℝ) ^ q) +
          (m : ℝ≥0∞) * ENNReal.ofReal L.toReal / K := by
      refine (RepeatPenalty.expectedDistinct_single_le_measure_add (law (k + 1) : Measure T) sz
        m hK1 B).trans ?_
      gcongr
      · exact hB (k + 1)
      · exact hfew K
      · exact ENNReal.le_ofReal_iff_toReal_le htop hL0 |>.2 le_rfl
    have heq : (m : ℝ≥0∞) * ENNReal.ofReal (1 - π) + ENNReal.ofReal (D * (K : ℝ) ^ q) +
        (m : ℝ≥0∞) * ENNReal.ofReal L.toReal / K
        = ENNReal.ofReal (m * (1 - π) + D * (K : ℝ) ^ q + m * L.toReal / K) := by
      have := sub_nonneg.2 hπ1
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos hK0,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [heq] at h
    exact ENNReal.toReal_le_of_le_ofReal (by have := sub_nonneg.2 hπ1; positivity) h
  have hLK : ε * K / 2 ≤ L.toReal := by
    have hεm : ε * m = π * m - δ * m := by rw [hε]; ring
    have h1 : ε * m / 2 ≤ m * L.toReal / K := by nlinarith
    rw [le_div_iff₀ hK0] at h1
    have h2 : m * (ε * K / 2) ≤ m * L.toReal := by linarith
    exact le_of_mul_le_mul_left h2 hmpos
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hLK)
  have hKy : y / 2 ≤ K := by linarith
  have h3 : (ε * (i + 1) / (4 * D)) ^ (1 / (q : ℝ)) ≤ y := by
    refine Real.rpow_le_rpow (by positivity) ?_ hq0.le
    rw [hx, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ε * (i + 1) ≤ ε * (2 * m) := by gcongr
    nlinarith
  calc ε / 4 * (ε * (i + 1) / (4 * D)) ^ (1 / (q : ℝ)) ≤ ε / 4 * y := by gcongr
    _ = ε * (y / 2) / 2 := by ring
    _ ≤ ε * K / 2 := by gcongr

open PricedGrammars.StageClock PricedGrammars.Occupancy in
/-- **A share that keeps repeating forces linear size.** For a budgeted sweep at a ratio cap on
a slack clock, against a base with an exponential moment of the size and at
most `e^{cK + d}` outcomes of size below each `K`: if every stage law puts mass at most `1 − π`
on a set `B`, at most `K` outcomes outside `B` have size below `K` (for every `K`), and
`δ < π ≤ 1`, then the law of the draw of index `i` has expected size at least
`(π − δ)² (i + 1) / 16` for all large `i`. Once the stages spend their budget, a stage of `m` draws
discovers `(1 − δ)m` outcomes, of which at most `(1 − π)m` lie in `B`. -/
theorem CappedRamp.IsBudgetedSweep.eventually_linear_le_lintegral_size {T : Type*}
    [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
    {C : PricedGrammars.CappedRamp.RatioCap T} {P : MeasureTheory.ProbabilityMeasure T}
    {sz : T → ℕ} {R : PricedGrammars.RepeatMeasure T} {δ η : ℝ} {N : ℕ → ℕ}
    {law : ℕ → MeasureTheory.ProbabilityMeasure T}
    (hsw : PricedGrammars.CappedRamp.IsBudgetedSweep C P sz R δ η N law) {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ)
    {t M : ℝ} (ht : (0 : ℝ) < t)
    (hM : ∫⁻ (τ : T), ENNReal.ofReal (Real.exp (t * (↑(sz τ) : ℝ))) ∂(↑P : MeasureTheory.Measure T)
      ≤ ENNReal.ofReal M)
    {c d : ℝ}
    (hcount : ∀ (K : ℕ), ∑' (τ : T), {τ | sz τ < K}.indicator (fun _ ↦ (1 : ENNReal)) τ
      ≤ ENNReal.ofReal (Real.exp (c * (↑K : ℝ) + d)))
    {π : ℝ} (hδπ : δ < π) (hπ1 : π ≤ (1 : ℝ)) (B : Set T)
    (hB : ∀ (j : ℕ), ((↑(law j) : MeasureTheory.Measure T) : Set T → ENNReal) B
      ≤ ENNReal.ofReal ((1 : ℝ) - π))
    (hfew : ∀ (K : ℕ), ∑' (τ : T), {τ | τ ∉ B ∧ sz τ < K}.indicator (fun _ ↦ (1 : ENNReal)) τ
      ≤ (↑K : ENNReal)) :
    ∀ᶠ (i : ℕ) in Filter.atTop, ENNReal.ofReal ((π - δ) ^ (2 : ℕ) / (16 : ℝ) * ((↑i : ℝ) + 1)) ≤
      ∫⁻ (τ : T), (↑(sz τ) : ENNReal) ∂(↑(law (PricedGrammars.StageClock.stageOf N i)) :
        MeasureTheory.Measure T) := by
  have key := hsw.eventually_rpow_le_lintegral_size_of_card_le hN ht hM hcount hδπ hπ1 B hB
    (D := 1) one_pos (q := 1) one_ne_zero fun K => (hfew K).trans (by simp)
  refine key.mono fun n hn => le_trans (le_of_eq ?_) hn
  congr 1
  rw [Nat.cast_one, div_one, Real.rpow_one]
  ring

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A persistent heavy derivation makes the sweep linear at every budget below its mass.** On a
productive grammar, at proper, strictly positive, subcritical rows with a cyclic component reachable
from `s`: if for some `θ > 0` and `ε` every size of positive size-law mass has heavy mass `H_n(θ) ≥
ε`, then at every repeat measure, every budget `0 < δ < ε`, every tolerance `η > 0`, every ratio cap
`C` and on every slack clock, the law of the draw of index `n` of the sweep `CappedRamp.stageLaws C`
has expected size at least `θ (ε − δ)² (n + 1)/16` for all large `n`. -/
theorem ratioCap_stageLaws_heavy_size_linear (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {θ ε : ℝ} (hθ : 0 < θ)
    (hheavy : ∀ n : ℕ, 0 < G.strataSum P s n 1 → ENNReal.ofReal ε ≤ G.heavyMass P s n θ)
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    {η : ℝ} (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (θ * (ε - δ) ^ 2 / 16 * (n + 1)) ≤
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N n) :
          Measure (G.Derivation s)) := by
  classical
  set sz : G.Derivation s → ℕ := DerivationLaw.nodeCount with hsz
  have hε : 0 < ε := hδ.trans hδε
  have hsw := ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη
  set law := CappedRamp.stageLaws C Pm sz R δ η N with hlaw
  set p : ℕ → ℝ≥0∞ := fun n => ∑' τ, if sz τ = n then (Pm : Measure _) {τ} else 0 with hpdef
  have hsing : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob P) = (Pm : Measure _) {τ} :=
    fun τ => by rw [hPm, RootConditioning.derivationMeasure_singleton G hPp hPsub τ]
  have hp : ∀ n, G.strataSum P s n 1 = p n := fun n => by
    rw [strataSum_one_eq]
    exact tsum_congr fun τ => by rw [hsing]
  have hPne : ∀ τ : G.Derivation s, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ => by
    rw [hPm]; exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have hpne : ∀ τ : G.Derivation s, p (sz τ) ≠ 0 := fun τ h0 => by
    have h1 := ENNReal.tsum_eq_zero.1 h0 τ
    rw [if_pos rfl] at h1
    exact hPne τ h1
  -- the light derivations
  set B : Set (G.Derivation s) :=
    {τ | ¬ ENNReal.ofReal θ ≤ G.withinSizeProb P s (sz τ) τ} with hBdef
  have hε1 : ε ≤ 1 := by
    obtain ⟨τ⟩ : Nonempty (G.Derivation s) := G.nonempty_derivation_of_isProductive (hG s)
    have h1 := hheavy (sz τ) (by rw [hp]; exact pos_iff_ne_zero.2 (hpne τ))
    rw [heavyMass_eq] at h1
    refine (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 ?_
    rw [ENNReal.ofReal_one]
    refine h1.trans (le_trans (ENNReal.tsum_le_tsum fun τ' => ?_)
      (tsum_withinSizeProb_nodeCount_le_one P s (sz τ)))
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd h2.1 h3
    · exact zero_le
    · exact zero_le
  have hBle : ∀ j, (law j : Measure (G.Derivation s)) B ≤ ENNReal.ofReal (1 - ε) := by
    intro j
    set Q : Measure (G.Derivation s) := (law j : Measure (G.Derivation s)) with hQdef
    obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ≥0∞, ∀ τ, Q {τ} = W (sz τ) * (Pm : Measure _) {τ} :=
      hsw.exists_singleton_eq_mul j
    have hcompl : ENNReal.ofReal ε ≤ Q Bᶜ := by
      have h1 : Q Bᶜ = ∑' τ, Bᶜ.indicator (fun τ => Q {τ}) τ := by
        rw [← Measure.tsum_indicator_apply_singleton Q Bᶜ (Set.to_countable _).measurableSet]
      have h2 : ENNReal.ofReal ε = ∑' n, ENNReal.ofReal ε *
          ∑' τ, (if sz τ = n then Q {τ} else 0) := by
        rw [ENNReal.tsum_mul_left, ← tsum_eq_tsum_nodeCount_fiber (fun τ => Q {τ}),
          ProbabilityTheory.Occupancy.tsum_measure_singleton, mul_one]
      rw [h1, h2, tsum_eq_tsum_nodeCount_fiber]
      refine ENNReal.tsum_le_tsum fun n => ?_
      exact ofReal_mul_tsum_size_le_tsum_indicator_heavy (hheavy n) (w := W n)
        (fun τ h => by rw [hW, hsing, show sz τ = n from h])
        fun τ h hθτ _ => not_not.2 ((show sz τ = n from h) ▸ hθτ)
    have hsum : Q B + Q Bᶜ = 1 := by
      rw [measure_add_measure_compl (Set.to_countable _).measurableSet, measure_univ]
    have h3 : Q B ≤ 1 - ENNReal.ofReal ε := by
      refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
      rw [← hsum]
      gcongr
    refine h3.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
  have hfew : ∀ K : ℕ, ∑' τ, {τ | τ ∉ B ∧ sz τ < K}.indicator (fun _ => (1 : ℝ≥0∞)) τ ≤
      ENNReal.ofReal (1 / θ * K) := by
    intro K
    have hsub : {τ | τ ∉ B ∧ sz τ < K} ⊆ {τ | ENNReal.ofReal θ ≤
        G.withinSizeProb P s (DerivationLaw.nodeCount τ) τ ∧ DerivationLaw.nodeCount τ < K} :=
      fun τ hτ => ⟨not_not.1 hτ.1, hτ.2⟩
    exact (ENNReal.tsum_le_tsum fun τ =>
      Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le) τ).trans
        (tsum_indicator_heavy_size_lt_le P s hθ K)
  obtain ⟨t, ht, hfin⟩ := exists_pos_lintegral_exp_nodeCount_ne_top P hPp hPsub
  have hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂(Pm : Measure (G.Derivation s)) ≤
      ENNReal.ofReal (∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ))
        ∂(Pm : Measure (G.Derivation s))).toReal := by
    rw [ENNReal.ofReal_toReal (hPm ▸ hfin s)]
  obtain ⟨c, d, -, hcount⟩ := tsum_indicator_nodeCount_lt_le_exp hPp hPpos hPsub s
  have key := hsw.eventually_rpow_le_lintegral_size_of_card_le hN ht
    hM hcount hδε hε1 B hBle (D := 1 / θ) (by positivity) (q := 1)
    one_ne_zero (fun K => by simpa only [pow_one] using hfew K)
  refine key.mono fun n hn => le_trans (le_of_eq ?_) hn
  congr 1
  rw [Nat.cast_one, div_one, Real.rpow_one]
  field_simp
  ring

/-- **Few derivations make the sweep polynomial or worse.** On a productive grammar, at proper,
strictly positive, subcritical rows with a cyclic component reachable from `s`: if at most `D K^q`
derivations from `s` have size below `K`, for every `K` (`D > 0`, `q ≥ 1`), then at every repeat
measure, `δ ∈ (0, 1)`, `η > 0`, every ratio cap `C` and on every slack clock, the law of the draw of
index `n` of the sweep has expected size at least `((1 − δ)/4)·((1 − δ)(n + 1)/(4D))^{1/q}` for all
large `n`. -/
theorem ratioCap_stageLaws_size_floor_of_card_le (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {D : ℝ} (hD : 0 < D) {q : ℕ} (hq : q ≠ 0)
    (hfew : ∀ K : ℕ, ((Nat.card {τ : G.Derivation s // DerivationLaw.nodeCount τ < K} : ℕ) : ℝ) ≤
      D * (K : ℝ) ^ q)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {η : ℝ} (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((1 - δ) / 4 * ((1 - δ) * (n + 1) / (4 * D)) ^ (1 / (q : ℝ))) ≤
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N n) :
          Measure (G.Derivation s)) := by
  have hsw := ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη
  obtain ⟨t, ht, hfin⟩ := exists_pos_lintegral_exp_nodeCount_ne_top P hPp hPsub
  have hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * DerivationLaw.nodeCount τ))
      ∂(Pm : Measure (G.Derivation s)) ≤
      ENNReal.ofReal (∫⁻ τ, ENNReal.ofReal (Real.exp (t * DerivationLaw.nodeCount τ))
        ∂(Pm : Measure (G.Derivation s))).toReal := by
    rw [ENNReal.ofReal_toReal (hPm ▸ hfin s)]
  obtain ⟨c, d, -, hcount⟩ := tsum_indicator_nodeCount_lt_le_exp hPp hPpos hPsub s
  refine hsw.eventually_rpow_le_lintegral_size_of_card_le hN ht hM
    hcount hδ1 le_rfl ∅ (fun j => by rw [measure_empty]; exact zero_le) hD hq fun K => ?_
  have hset : {τ : G.Derivation s | τ ∉ (∅ : Set (G.Derivation s)) ∧
      DerivationLaw.nodeCount τ < K} = {τ | DerivationLaw.nodeCount τ < K} := by
    ext τ; simp
  have hfinK : {τ : G.Derivation s | DerivationLaw.nodeCount τ < K}.Finite := by
    by_contra hinf
    have h1 := hcount K
    rw [← tsum_subtype, ENNReal.tsum_set_one, Set.encard_eq_top hinf] at h1
    exact absurd h1 (not_le.2 ENNReal.ofReal_lt_top)
  rw [hset, ← tsum_subtype, ENNReal.tsum_set_one, hfinK.encard_eq_coe_toFinset_card]
  have h2 := hfew K
  rw [← Set.coe_ofPred, Nat.card_eq_card_finite_toFinset hfinK] at h2
  have h3 := ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_natCast] at h3
  exact_mod_cast h3

/-- **At the collision measure a heavy derivation at every size makes the sweep linear at every
budget.** On a productive grammar, at proper, strictly positive, subcritical rows with a cyclic
component reachable from `s`: if for some `θ ≥ 0` every size of positive size-law mass has a
derivation carrying at least `θ` of it (`H_n(θ) > 0`), then along the sweep over the collision
measure, at every budget `δ > 0`, every tolerance `η > 0`, every ratio cap `C` and on every slack
clock, stage `j`'s law has expected size at least `θ² N_{j+1}/(192 δ)`, at every stage. -/
theorem collisionMeasure_stageLaws_heavy_size_floor (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hheavy : ∀ n : ℕ, 0 < G.strataSum P s n 1 → 0 < G.heavyMass P s n θ)
    {δ : ℝ} (hδ : 0 < δ)
    {η : ℝ} (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    ENNReal.ofReal (1 / 192 * θ ^ 2 * N (j + 1) / δ) ≤
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount Ramp.collisionMeasure δ η N j :
          Measure (G.Derivation s)) := by
  classical
  have hsw := ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm
    Ramp.collisionMeasure hcyc hN hδ hη
  refine hsw.collision_size_floor hN hδ hθ (fun j n => ?_)
    (fun j => one_le_lintegral_nodeCount _) j
  set Q : Measure (G.Derivation s) := (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount
    Ramp.collisionMeasure δ η N j : Measure (G.Derivation s)) with hQdef
  have hsing : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob P) = (Pm : Measure _) {τ} :=
    fun τ => by rw [hPm, RootConditioning.derivationMeasure_singleton G hPp hPsub τ]
  -- the stage law is the base times a factor of the size
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ≥0∞,
      ∀ τ, Q {τ} = W (DerivationLaw.nodeCount τ) * (Pm : Measure _) {τ} :=
    hsw.exists_singleton_eq_mul j
  have hcl : Q (DerivationLaw.nodeCount ⁻¹' {n}) = W n * G.strataSum P s n 1 := by
    rw [← tsum_nodeCount_eq_mul_strataSum (f := fun τ => Q {τ}) (fun τ h => by rw [hW, h, hsing]),
      ← Measure.tsum_indicator_apply_singleton Q _ (Set.to_countable _).measurableSet]
    refine tsum_congr fun τ => ?_
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  rw [hcl]
  rcases eq_or_ne (G.strataSum P s n 1) 0 with h0 | h0
  · rw [h0, mul_zero, mul_zero, zero_pow two_ne_zero]
    exact zero_le
  obtain ⟨τ₀, h1⟩ : ∃ τ₀ : G.Derivation s, (if DerivationLaw.nodeCount τ₀ = n ∧
      ENNReal.ofReal θ ≤ G.withinSizeProb P s n τ₀ then G.withinSizeProb P s n τ₀ else 0) ≠ 0 := by
    by_contra! h
    exact (hheavy n (pos_iff_ne_zero.2 h0)).ne'
      ((G.heavyMass_eq P s n θ).trans (ENNReal.tsum_eq_zero.2 h))
  have h2 : DerivationLaw.nodeCount τ₀ = n ∧ ENNReal.ofReal θ ≤ G.withinSizeProb P s n τ₀ := by
    by_contra h
    exact h1 (if_neg h)
  have h3 : ENNReal.ofReal θ * (W n * G.strataSum P s n 1) ≤ Q {τ₀} := by
    rw [hW, h2.1, ← hsing]
    calc ENNReal.ofReal θ * (W n * G.strataSum P s n 1)
        = W n * (ENNReal.ofReal θ * G.strataSum P s n 1) := by ring
      _ ≤ W n * ENNReal.ofReal (τ₀.prob P) := by
          gcongr
          exact ENNReal.mul_le_of_le_div h2.2
  refine (pow_le_pow_left' h3 2).trans (le_trans (le_of_eq ?_) (ENNReal.le_tsum τ₀))
  rw [Set.indicator_of_mem (show τ₀ ∈ DerivationLaw.nodeCount ⁻¹' {n} from h2.1)]

end Skeleton

end PricedGrammars
