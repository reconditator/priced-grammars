/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Sweep.ExactRepeatMeasure
public import PricedGrammars.Sweep.Ramp.SizeCapStages
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.PricedDiscoveryLaw
import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Sweep.Ramp.RampDensityRatio
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.SizeCapInvariant
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDiscoveryRate
import PricedGrammars.Sweep.StageDrawCountBounds
import PricedGrammars.Sweep.StageTransfer

/-!
# The exponent, the discovery rate and the stage exponent of the sweep at any ratio cap

A run draws in stages at checkpoints with slack; a repeat measure `ℛ` (`RepeatMeasure`) reads
the run's repeats, and at a ratio cap `C` (`CappedRamp.RatioCap`) the law `μ_j` of stage `j` is
chosen against the earlier stages under a budget `δ` on the reading (`CappedRamp.stageLaws C`). With
unbounded sizes of positive base mass (on the derivations: a cyclic component reachable from the
start), every stage has a qualifying level at `C` (`CappedRamp.stageLaws_exists_isQualifyingLevel`),
so `μ_j` is the ramp of the family truncated at the frontier, at the least strength `λ_j` meeting
the budget; its point masses lie between `e^{−λ_j Λ_j}` and `e^{λ_j Λ_j}` times the base's, `Λ_j`
the stage's gradient bound. This file reads four consequences off that sandwich and off the budget,
at every ratio cap.

**Every stage keeps the base's exponent.** Two laws whose point masses are within two positive
finite multiples of each other have finite powered sums at exactly the same orders, so the
critical order of `μ_j` is the base's discovery exponent `β*(P)`.

**The rate `1 − δ`.** The run reads at most `δ` at the end of every stage, and every repeat measure
reads a run at least as high as its expected repeat fraction, so `𝔼 U(N_{j+1}) ≥ (1 − δ)·N_{j+1}` at
every checkpoint. At `δ < 1` the floor carries to every sample size, `𝔼 U(n) ≥ (1 − δ)(n − σ)/e` for
`n ≥ N_1`, and almost surely `liminf U(n)/n ≥ (1 − δ)/e` and `ln U(n)/ln n → 1`. Every stage gains
at least `n_j − δ N_{j+1}` and `(1 − δe/(e − 1))·n_j` new derivations in expectation,
`n_j = N_{j+1} − N_j`.

**The stage exponent against the density ratio.** With `e^{D_∞(μ_j‖P)}` the largest density ratio of
the stage law against the base (at least `1`, finite, and at most `e^{λ_j Λ_j}`),
the counting ceiling of the base gives `ζ_j ≤ β(1 + D_∞(μ_j‖P)/ln n̲_j) + ln Y_β(P)/ln n̲_j` at
every order `β ∈ (β*(P), 1]`, `n̲_j` the certified length. Since `ln n̲_j → ∞`, `ζ_j → 1` forces
`liminf D_∞(μ_j‖P)/ln n̲_j ≥ (1 − β*)/β*` when `β* > 0` and `D_∞(μ_j‖P)/ln n̲_j → ∞` when `β* = 0`.
At the exact measure `Λ_j = 1`, so `D_∞(μ_j‖P) ≤ λ_j` and the same holds with `λ_j` in place of
`D_∞(μ_j‖P)`.

## Main results

All at every ratio cap `C`, over every repeat measure `R` unless the exact measure is named, on
checkpoints with slack, at a budget `δ > 0` and a tolerance `η > 0`; the statements ending in
`_of_derivations` are on the derivations of a productive grammar with a proper, strictly positive,
subcritical base and a cyclic component reachable from the start.

* `CappedRamp.stageLaws_density_bounds` — against a base charging every outcome, with
  unbounded sizes of positive base mass, on a slack clock, at `δ > 0` and `η > 0`: the stage law's
  point masses lie between `e^{∓λ_j Λ_j}` times the base's (`λ_j` read through `toReal`).
* `CappedRamp.stageLaws_density_bounds_of_derivations`,
  `CappedRamp.maxDensityRatio_stageLaws_le_of_derivations`,
  `CappedRamp.stageLaws_maxDensityRatio_bounds_of_derivations`,
  `CappedRamp.stageLaws_floor_of_derivations` — on the derivations of a productive grammar
  with a proper, strictly positive, subcritical base and a cyclic component reachable from the
  start: the density sandwich, the largest density ratio at most `e^{λ_j Λ_j}`, finite and at least
  `1`, and the floor `(1 − δ)·N_{j+1}`.
* `CappedRamp.lawCriticalOrder_stageLaws_of_derivations` — every stage law has critical
  order `β*(P)`.
* `CappedRamp.stageLaws_discovery_rate_of_derivations` — the rate `1 − δ` along the sweep,
  `δ < 1`.
* `CappedRamp.stageLaws_stage_gain_of_derivations` — the expected gain of every stage.
* `CappedRamp.lawStageExponent_stageLaws_le_of_derivations`,
  `CappedRamp.maxDensityRatio_of_tendsto_lawStageExponent_of_derivations` — the
  exponent–density-ratio bound at every stage and order `β ∈ (β*, 1]`, and its consequence under
  `ζ_j → 1`.
* `CappedRamp.maxDensityRatio_stageLaws_exactMeasure_le_of_derivations`,
  `CappedRamp.lawStageExponent_stageLaws_exactMeasure_le_of_derivations`,
  `CappedRamp.strength_of_tendsto_lawStageExponent_exactMeasure_of_derivations` — at the
  exact measure: `e^{D_∞(μ_j‖P)} ≤ e^{λ_j}`, the bound with `λ_j` for `D_∞(μ_j‖P)`, and its
  consequence.

## Modeling decisions

* **The cap through the interface only.** The cap enters through the stage laws and the frontier of
  `SizeCapStages` and the qualification of every stage
  (`CappedRamp.stageLaws_exists_isQualifyingLevel`); no particular cap is read. The density sandwich
  `e^{±λ_j Λ_j}` is the ramp's own (`Ramp.IsMinimizer.density_bounds`) and does not read the cap.
* **Cap-free facts by name.** The density ratio of a probability law against a base charging every
  outcome is at least `1` (`RepeatPenalty.one_le_maxDensityRatio`), and a run read within the
  budget discovers at the rate `1 − δ`
  (`StageClock.mul_le_integral_distinctCountUpto_of_runReading_le`); both are reused from
  `StageDiscoveryRate`.
* **Every repeat measure.** The repeat measure `R` is an argument of every sweep statement; only
  the three `exactMeasure` statements fix it, to `Ramp.exactMeasure`, whose gradient
  bound is `1`.
* **The run is the product law.** `StageClock.sweepMeasure` of the stage laws, stage
  `0` absorbing the draws below `N 0`; `U(n)` is `Occupancy.distinctCountUpto n`; `𝔼 U`
  is the integral under the run.
* **The strength through `toReal`.** The stage's strength is `Ramp.leastStrength` at the
  frontier `CappedRamp.truncationLevel C`, in `[0, ∞]`; the ramp is drawn at its `toNNReal`,
  whose real value is its `toReal`. Along the sweep with a cyclic reach a level qualifies, so the
  strength is finite and the reading is not a junk `0`.
* **The density ratio through `toReal`.** `e^{D_∞(μ_j‖P)}` is `RepeatPenalty.maxDensityRatio` of the
  stage law against the base, in `[0, ∞]`; along the sweep it is finite and at least `1`, so
  `D_∞(μ_j‖P)` read through `toReal` is its true logarithm, nonnegative.
* **The stage exponent is the one.** `StageClock.lawStageExponent` at the certified
  length `StageClock.certifiedLength N j ≥ 2`; `Y_β(P)` is `Skeleton.poweredSum`, read
  through `toReal` (finite above the critical order); `β*(P)` is `Skeleton.discoveryExponent`.
* **The liminf in eventual form.** `liminf_j x_j ≥ (1 − β*)/β*` is stated as: every `c` below the
  bound is eventually at most `x_j`, free of the junk of a real `liminf` of an unbounded sequence.
* **Laws named, not built.** Every law here is the base, a stage law named by its extremal
  property, or the run of the stage laws; nothing edits a probability or forms a law from another.
  A stage law is drawn from the draw law of the node counter's conditional rows at its
  frontier (`Skeleton.stage_drawLaw_theory`); the door share vector pricing it is not formed.

## Scope

* Every sweep statement assumes unbounded sizes of positive base mass (on the derivations, a cyclic
  component reachable from the start; with bounded sizes no level need qualify, and where none does
  the stage law is the least-reading projection, or the base if there is none, about which nothing
  here is said), and on the derivations a productive grammar and a proper, strictly positive,
  subcritical base.
* The density bounds `e^{±λ_j Λ_j}` and the exponent bounds are one-sided bounds, not attained
  values. No bound of a stage law's point masses by the cap is proved here. Nothing here bounds
  the strength, the cap or the density ratio from above in terms of the clock, shows that a stage
  exponent tends to one, or bounds the frontier; the stage-exponent bounds are stated with
  `D_∞(μ_j‖P)` (or `λ_j`), not with the cap.
* The consequences of `ζ_j → 1` are necessary conditions only; whether `ζ_j → 1` holds along a
  given sweep is not decided here.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

sweep, ratio cap, repeat measure, repeat budget, critical order, discovery exponent, distinct
count, stage gain, density ratio, counting function, stage exponent, strength
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal NNReal Topology

universe u

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

/-! ### The density of a stage law at a ratio cap -/

section Generic

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  {N : ℕ → ℕ} {σ : ℝ}

/-- **The stage law's point masses lie within `e^{±λ_j Λ_j}` of the base's, at a ratio cap.**
Against a base charging every outcome, with unbounded sizes of positive base mass, on checkpoints
with slack, at a budget `δ > 0` and a tolerance `η > 0`: at every stage `j` of the sweep at the cap
`C`, with `μ_j` the stage law, `P` the base, `λ_j` the least strength at the frontier (read through
`toReal`) and `Λ_j` the stage's gradient bound, `e^{−λ_j Λ_j}·P(τ) ≤ μ_j(τ) ≤ e^{λ_j Λ_j}·P(τ)`. -/
theorem stageLaws_density_bounds (C : RatioCap.{0} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (hunb : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T)
    (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (j : ℕ) (τ : T) :
    ENNReal.ofReal (Real.exp (-((Ramp.leastStrength P sz
          (truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
            (stageDrawCount N (N (j + 1)) j) : ℕ∞) R
          (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j)
          δ).toReal *
        R.bound (earlierStages N (stageLaws C P sz R δ η N) j)
          (stageDrawCount N (N (j + 1)) j)))) * (P : Measure T) {τ} ≤
        (stageLaws C P sz R δ η N j : Measure T) {τ} ∧
      (stageLaws C P sz R δ η N j : Measure T) {τ} ≤
        ENNReal.ofReal (Real.exp ((Ramp.leastStrength P sz
          (truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
            (stageDrawCount N (N (j + 1)) j) : ℕ∞) R
          (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j)
          δ).toReal *
        R.bound (earlierStages N (stageLaws C P sz R δ η N) j)
          (stageDrawCount N (N (j + 1)) j))) * (P : Measure T) {τ} := by
  have hq := stageLaws_exists_isQualifyingLevel C P hP sz hunb R hN hδ hη j
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) j i
  have hm := hN.stageDrawCount_pos j
  rw [(stageLaws_eq C P sz R δ η N j).trans (stageLawStep_of_exists C P sz R δ η _ _ hq)]
  exact (Ramp.isMinimizer_truncatedProjection P R sz _ hF hm _).density_bounds hF hm τ

end Generic

/-! ### The sweep at a ratio cap on the derivations -/

section Derivations

open DerivationLaw (nodeCount)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The stage law's density on the derivations, at a ratio cap.** On a productive grammar with a
proper, strictly positive, subcritical base and a cyclic component reachable from the start, for
every repeat measure and every ratio cap `C`, on checkpoints with slack, at a budget `δ > 0` and a
tolerance `η > 0`: at every stage `j`, with `λ_j` the least strength at the frontier (read through
`toReal`) and `Λ_j` the stage's gradient bound, the point masses of the stage law at `C` lie between
`e^{−λ_j Λ_j}` and `e^{λ_j Λ_j}` times the base's. -/
theorem stageLaws_density_bounds_of_derivations (hG : G.Productive) {s : V} {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (j : ℕ) (τ : G.Derivation s) :
    ENNReal.ofReal (Real.exp (-((Ramp.leastStrength Pm nodeCount
          (truncationLevel C Pm nodeCount R δ η
            (earlierStages N (stageLaws C Pm nodeCount R δ η N) j)
            (stageDrawCount N (N (j + 1)) j) : ℕ∞) R
          (earlierStages N (stageLaws C Pm nodeCount R δ η N) j)
          (stageDrawCount N (N (j + 1)) j) δ).toReal *
        R.bound (earlierStages N (stageLaws C Pm nodeCount R δ η N) j)
          (stageDrawCount N (N (j + 1)) j)))) * (Pm : Measure (G.Derivation s)) {τ} ≤
        (stageLaws C Pm nodeCount R δ η N j : Measure (G.Derivation s)) {τ} ∧
      (stageLaws C Pm nodeCount R δ η N j : Measure (G.Derivation s)) {τ} ≤
        ENNReal.ofReal (Real.exp ((Ramp.leastStrength Pm nodeCount
          (truncationLevel C Pm nodeCount R δ η
            (earlierStages N (stageLaws C Pm nodeCount R δ η N) j)
            (stageDrawCount N (N (j + 1)) j) : ℕ∞) R
          (earlierStages N (stageLaws C Pm nodeCount R δ η N) j)
          (stageDrawCount N (N (j + 1)) j) δ).toReal *
        R.bound (earlierStages N (stageLaws C Pm nodeCount R δ η N) j)
          (stageDrawCount N (N (j + 1)) j))) * (Pm : Measure (G.Derivation s)) {τ} := by
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ => by
    rw [hPm]
    exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have hunb : {n | (Pm : Measure (G.Derivation s)) (nodeCount ⁻¹' {n}) ≠ 0}.Infinite := by
    rw [hPm]
    exact G.infinite_setOf_measure_nodeCount_ne_zero hG hcyc hPp hPpos hPsub
  exact stageLaws_density_bounds C Pm hP nodeCount hunb R hN hδ hη j τ

/-- **The stage law's largest density ratio is at most `e^{λ_j Λ_j}`** along the sweep on the
derivations of a productive grammar with a proper, strictly positive, subcritical base and a cyclic
component reachable from the start, for every repeat measure and every ratio cap, on checkpoints
with slack, at a budget `δ > 0` and a tolerance `η > 0`, with `λ_j` the least strength at the
frontier (read through `toReal`) and `Λ_j` the stage's gradient bound. -/
theorem maxDensityRatio_stageLaws_le_of_derivations (hG : G.Productive) {s : V} {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (j : ℕ) :
    RepeatPenalty.maxDensityRatio
        (stageLaws C Pm nodeCount R δ η N j : Measure (G.Derivation s))
        (Pm : Measure (G.Derivation s)) ≤
      ENNReal.ofReal (Real.exp ((Ramp.leastStrength Pm nodeCount
          (truncationLevel C Pm nodeCount R δ η
            (earlierStages N (stageLaws C Pm nodeCount R δ η N) j)
            (stageDrawCount N (N (j + 1)) j) : ℕ∞) R
          (earlierStages N (stageLaws C Pm nodeCount R δ η N) j)
          (stageDrawCount N (N (j + 1)) j) δ).toReal *
        R.bound (earlierStages N (stageLaws C Pm nodeCount R δ η N) j)
          (stageDrawCount N (N (j + 1)) j))) :=
  RepeatPenalty.maxDensityRatio_le_of_le_mul fun τ =>
    (stageLaws_density_bounds_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη j τ).2

/-- **The stage law's largest density ratio is finite and at least one** along the sweep on the
derivations of a productive grammar with a proper, strictly positive, subcritical base and a cyclic
component reachable from the start, for every repeat measure and every ratio cap, on checkpoints
with slack, at a budget `δ > 0` and a tolerance `η > 0`. -/
theorem stageLaws_maxDensityRatio_bounds_of_derivations (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (j : ℕ) :
    RepeatPenalty.maxDensityRatio
        (stageLaws C Pm nodeCount R δ η N j : Measure (G.Derivation s))
        (Pm : Measure (G.Derivation s)) ≠ ⊤ ∧
      1 ≤ (RepeatPenalty.maxDensityRatio
        (stageLaws C Pm nodeCount R δ η N j : Measure (G.Derivation s))
        (Pm : Measure (G.Derivation s))).toReal := by
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ => by
    rw [hPm]
    exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have htop := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (maxDensityRatio_stageLaws_le_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη j)
  refine ⟨htop, ?_⟩
  have h := ENNReal.toReal_mono htop (RepeatPenalty.one_le_maxDensityRatio
    (stageLaws C Pm nodeCount R δ η N j : Measure (G.Derivation s)) _ hP)
  simpa using h

/-- **The floor at every checkpoint along the sweep on the derivations, at a ratio cap**: on a
productive grammar with a proper, strictly positive, subcritical base and a cyclic component
reachable from the start, for every repeat measure and every ratio cap `C`, on checkpoints with
slack, at `δ > 0` and `η > 0`, `𝔼 U(N_{j+1}) ≥ (1 − δ)·N_{j+1}` under the run of the stage laws at
`C`, `U(n)` the number of distinct derivations among the first `n` draws. -/
theorem stageLaws_floor_of_derivations (hG : G.Productive) {s : V} {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (j : ℕ) :
    (1 - δ) * N (j + 1) ≤
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂sweepMeasure N
        (stageLaws C Pm nodeCount R δ η N) :=
  mul_le_integral_distinctCountUpto_of_runReading_le N _ R (hN.one_le (j + 1))
    (((Skeleton.ratioCap_budget_sweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hN
      (stageLaws C Pm nodeCount R δ η N) 0 _ rfl _ rfl hδ).2 η hη hcyc j).1)

/-- **Every stage keeps the base's exponent, over any repeat measure and at any ratio cap.** On a
productive grammar with a proper, strictly positive, subcritical base and a cyclic component
reachable from the start, for every repeat measure and every ratio cap `C`, on checkpoints with
slack, at a budget `δ > 0` and a tolerance `η > 0`: the critical order of every stage law at `C` is
the base's discovery exponent. The stage law's point masses are within `e^{±λ_j Λ_j}` of the base's
(`stageLaws_density_bounds_of_derivations`), `λ_j` the stage's least strength and `Λ_j` its gradient
bound.
-/
theorem lawCriticalOrder_stageLaws_of_derivations (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (j : ℕ) :
    lawCriticalOrder (stageLaws C Pm nodeCount R δ η N j :
        Measure (G.Derivation s)) = (G.discoveryExponent P s : EReal) := by
  have hb := stageLaws_density_bounds_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη j
  rw [lawCriticalOrder_eq_of_le_mul (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top (fun τ => (hb τ).1) (fun τ => (hb τ).2), hPm,
    Skeleton.lawCriticalOrder_derivationMeasure hPp hPsub s]
  exact BatchCollision.criticalOrder_eq_discoveryExponent
    (Skeleton.isDrawnRows_of_laws hPp hPpos hPsub) hcyc

/-- **The rate `1 − δ` along the sweep, over any repeat measure and at any ratio cap.** On a
productive grammar with a proper, strictly positive, subcritical base and a cyclic component
reachable from the start, for every repeat measure and every ratio cap `C`, on checkpoints with
slack, at a budget `δ ∈ (0, 1)` and a tolerance `η > 0`, the run of the stage laws at `C` has
`𝔼 U(N_{j+1}) ≥ (1 − δ)·N_{j+1}` at every checkpoint, `𝔼 U(n) ≥ (1 − δ)(n − σ)/e` at every
`n ≥ N_1`, and almost surely `liminf_n U(n)/n ≥ (1 − δ)/e` and `ln U(n)/ln n → 1`. -/
theorem stageLaws_discovery_rate_of_derivations (hG : G.Productive) {s : V} {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hη : 0 < η) :
    (∀ j : ℕ, (1 - δ) * N (j + 1) ≤
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂sweepMeasure N
        (stageLaws C Pm nodeCount R δ η N)) ∧
    (∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂sweepMeasure N
        (stageLaws C Pm nodeCount R δ η N)) ∧
    (∀ᵐ ω ∂sweepMeasure N (stageLaws C Pm nodeCount R δ η N),
      (1 - δ) / Real.exp 1 ≤
        liminf (fun n : ℕ => ProbabilityTheory.Occupancy.distinctCountUpto n ω / n) atTop) ∧
    ∀ᵐ ω ∂sweepMeasure N (stageLaws C Pm nodeCount R δ η N),
      Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log
          n)
        atTop (𝓝 1) := by
  have hfloor := stageLaws_floor_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη
  have ha : 0 < 1 - δ := sub_pos.2 hδ1
  exact ⟨hfloor, fun n hn => mul_sub_div_le_integral_distinctCountUpto hN _ ha.le hfloor hn,
    ae_le_liminf_distinctCountUpto_div hN _ ha hfloor,
    ae_tendsto_log_distinctCountUpto_of_floor hN _ ha hfloor⟩

/-- **The gain of every stage, over any repeat measure and at any ratio cap.** On a productive
grammar with a proper, strictly positive, subcritical base and a cyclic component reachable from the
start, for every repeat measure and every ratio cap `C`, on checkpoints with slack, at a budget
`δ > 0` and a tolerance `η > 0`: at every stage `j`, the expected number of new distinct derivations
`𝔼 U(N_{j+1}) − 𝔼 U(N_j)` is at least `n_j − δ·N_{j+1}` and at least `(1 − δe/(e − 1))·n_j`,
`n_j = N_{j+1} − N_j`, `U(n)` the number of distinct derivations among the first `n` draws. -/
theorem stageLaws_stage_gain_of_derivations (hG : G.Productive) {s : V} {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (j : ℕ) :
    (N (j + 1) : ℝ) - N j - δ * N (j + 1) ≤
        (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂sweepMeasure N
            (stageLaws C Pm nodeCount R δ η N)) -
          ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N j) ω ∂sweepMeasure N
            (stageLaws C Pm nodeCount R δ η N) ∧
      (1 - δ * Real.exp 1 / (Real.exp 1 - 1)) * ((N (j + 1) : ℝ) - N j) ≤
        (∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N (j + 1)) ω ∂sweepMeasure N
            (stageLaws C Pm nodeCount R δ η N)) -
          ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (N j) ω ∂sweepMeasure N
            (stageLaws C Pm nodeCount R δ η N) :=
  sub_le_integral_sub_distinctCountUpto hN _ hδ.le j
    (stageLaws_floor_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη j)

/-- **The exponent–density-ratio bound at every stage, over any repeat measure and at any ratio
cap.** On a productive grammar with a proper, strictly positive, subcritical base and a cyclic
component reachable from the start, for every repeat measure and every ratio cap `C`, on checkpoints
with slack, at `δ > 0` and `η > 0`: with `e^{D_∞(μ_j‖P)}` the stage law's largest density ratio
against the base, `n̲_j` the certified length, `ζ_j` the stage exponent, `β*(P)` the base's
discovery exponent and `Y_β(P)` its powered sum at the order `β`, at every order `β` with
`β*(P) < β ≤ 1`, `ζ_j ≤ β(1 + D_∞(μ_j‖P)/ln n̲_j) + ln Y_β(P)/ln n̲_j`. By the counting ceiling of
the base. -/
theorem lawStageExponent_stageLaws_le_of_derivations (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (j : ℕ) (β : ℝ) (hγβ : G.discoveryExponent P s < β) (hβ1 : β ≤ 1) :
    lawStageExponent N (stageLaws C Pm nodeCount R δ η N) j ≤
      β * (1 + Real.log (RepeatPenalty.maxDensityRatio
            (stageLaws C Pm nodeCount R δ η N j : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s))).toReal /
          Real.log (certifiedLength N j)) +
        Real.log (G.poweredSum P β s).toReal / Real.log (certifiedLength N j) := by
  set μ : Measure (G.Derivation s) :=
    (stageLaws C Pm nodeCount R δ η N j : Measure (G.Derivation s)) with hμ
  set K := (RepeatPenalty.maxDensityRatio μ (Pm : Measure (G.Derivation s))).toReal with hK
  have hdr : Skeleton.IsDrawnRows G P :=
    Skeleton.isDrawnRows_of_laws hPp hPpos hPsub
  obtain ⟨htop, hK1⟩ :=
    stageLaws_maxDensityRatio_bounds_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη j
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hK1
  have hdom : ∀ τ, μ {τ} ≤ ENNReal.ofReal K * (Pm : Measure (G.Derivation s)) {τ} := fun τ => by
    have hne : (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := by
      rw [hPm]; exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
    rw [hK, ENNReal.ofReal_toReal htop]
    exact RepeatPenalty.measure_singleton_le_maxDensityRatio_mul μ _ hne (measure_ne_top _ _)
  -- Lengths and orders.
  have hM2 := hN.two_le_certifiedLength j
  have hMpos : (0 : ℝ) < certifiedLength N j := by exact_mod_cast (show 0 < _ by omega)
  have hγ0 := PricedDiscoveryLaw.discoveryExponent_nonneg hdr s
  have hβ : 0 ≤ β := hγ0.trans hγβ.le
  have hcrit : G.criticalOrder P s < (β : EReal) := by
    rw [BatchCollision.criticalOrder_eq_discoveryExponent hdr hcyc]
    exact_mod_cast hγβ
  have hYtop : G.poweredSum P β s ≠ ⊤ :=
    BatchCollision.poweredSum_ne_top_of_criticalOrder_lt hPp hcrit
  have hY1 : (1 : ℝ) ≤ (G.poweredSum P β s).toReal := by
    have h := PoweredDivergence.one_le_poweredSum hdr hβ1 s
    simpa using ENNReal.toReal_mono hYtop h
  -- The counting function of the stage law against the base's, and the counting ceiling.
  have hν1 : lawCountingFunction μ (certifiedLength N j) ≤
      lawCountingFunction (Pm : Measure (G.Derivation s)) (K * certifiedLength N j) :=
    lawCountingFunction_le_of_le_mul μ _ hKpos hdom hMpos
  have hKM : 0 < K * certifiedLength N j := mul_pos hKpos hMpos
  have hceil := PricedDiscoveryLaw.countingFunction_le_rpow_mul_poweredSum hdr s hβ hKM
  rw [← Skeleton.lawCountingFunction_derivationMeasure G hPp hPsub, ← hPm] at hceil
  have hceilR : (lawCountingFunction (Pm : Measure (G.Derivation s))
      (K * certifiedLength N j) : ℝ) ≤
      (K * certifiedLength N j) ^ β * (G.poweredSum P β s).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hβ ENNReal.ofReal_ne_top) hYtop) hceil
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hKM.le] at h
  have hbound : ((lawCountingFunction μ) (certifiedLength N j) : ℝ) ≤
      (K * certifiedLength N j) ^ β * (G.poweredSum P β s).toReal :=
    (Nat.cast_le.mpr hν1).trans hceilR
  exact exponentAt_le_of_le_rpow_mul (lawCountingFunction μ) hM2 hK1 hβ hY1 hbound

/-- **Exponent one along the sweep forces the density ratio up, over any repeat measure and at any
ratio cap.** On a productive grammar with a proper, strictly positive, subcritical base and a cyclic
component reachable from the start, for every repeat measure and every ratio cap `C`, on checkpoints
with slack, at a budget `δ > 0` and a tolerance `η > 0`: if the stage exponents tend to one, then,
with `x_j = D_∞(μ_j‖P)/ln n̲_j`, `e^{D_∞(μ_j‖P)}` the stage law's largest density ratio against the
base, `n̲_j` the certified length and `β*` the base's discovery exponent, for every
`c < (1 − β*)/β*` eventually `c ≤ x_j` when `β* > 0`, and `x_j → ∞` when `β* = 0`. -/
theorem maxDensityRatio_of_tendsto_lawStageExponent_of_derivations
    (hG : G.Productive) {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hζ : Tendsto (lawStageExponent N (stageLaws C Pm nodeCount R δ η N))
      atTop (𝓝 1)) :
    (0 < G.discoveryExponent P s →
      ∀ c : ℝ, c < (1 - G.discoveryExponent P s) / G.discoveryExponent P s →
        ∀ᶠ j : ℕ in atTop, c ≤ Real.log (RepeatPenalty.maxDensityRatio
            (stageLaws C Pm nodeCount R δ η N j : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s))).toReal /
          Real.log (certifiedLength N j)) ∧
    (G.discoveryExponent P s = 0 →
      Tendsto (fun j : ℕ => Real.log (RepeatPenalty.maxDensityRatio
            (stageLaws C Pm nodeCount R δ η N j : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s))).toReal /
          Real.log (certifiedLength N j)) atTop atTop) := by
  have hdr : Skeleton.IsDrawnRows G P :=
    Skeleton.isDrawnRows_of_laws hPp hPpos hPsub
  have hlog : Tendsto (fun j => Real.log (certifiedLength N j)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN.tendsto_certifiedLength)
  refine eventually_le_of_tendsto_one
    (fun β j => Real.log (G.poweredSum P β s).toReal / Real.log (certifiedLength N j))
    (PricedDiscoveryLaw.discoveryExponent_nonneg hdr s) (fun j => ?_) hζ
    (fun β _ _ => tendsto_const_nhds.div_atTop hlog)
    (fun β hγβ hβ1 j => lawStageExponent_stageLaws_le_of_derivations hG hPp hPpos hPsub C Pm
      hPm R hcyc hN hδ hη j β hγβ hβ1)
  have hM2 := hN.two_le_certifiedLength j
  have hM1 : (1 : ℝ) < certifiedLength N j := by exact_mod_cast (show 1 < _ by omega)
  exact div_nonneg (Real.log_nonneg
    (stageLaws_maxDensityRatio_bounds_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη
      j).2)
    (Real.log_pos hM1).le

/-! ### At the exact measure -/

/-- **At the exact measure the stage law's largest density ratio is at most `e^{λ_j}`** (the exact
measure's gradient bound is `1`), on a productive grammar with a proper, strictly positive,
subcritical base and a cyclic component reachable from the start, at every ratio cap `C`, on
checkpoints with slack, at a budget `δ > 0` and a tolerance `η > 0`, with `λ_j` the least strength
of stage `j` at its frontier (read through `toReal`). -/
theorem maxDensityRatio_stageLaws_exactMeasure_le_of_derivations (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (j : ℕ) :
    RepeatPenalty.maxDensityRatio
        (stageLaws C Pm nodeCount Ramp.exactMeasure δ η N j :
          Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
      ENNReal.ofReal (Real.exp (Ramp.leastStrength Pm nodeCount
          (truncationLevel C Pm nodeCount Ramp.exactMeasure δ η
            (earlierStages N (stageLaws C Pm nodeCount Ramp.exactMeasure δ η N) j)
            (stageDrawCount N (N (j + 1)) j) : ℕ∞) Ramp.exactMeasure
          (earlierStages N (stageLaws C Pm nodeCount Ramp.exactMeasure δ η N) j)
          (stageDrawCount N (N (j + 1)) j) δ).toReal) := by
  have h := maxDensityRatio_stageLaws_le_of_derivations hG hPp hPpos hPsub C Pm hPm
    Ramp.exactMeasure hcyc hN hδ hη j
  rwa [Ramp.bound_exactMeasure, mul_one] at h

/-- **The exponent–strength bound at the exact measure.** On a productive grammar with a proper,
strictly positive, subcritical base and a cyclic component reachable from the start, at the exact
measure and at every ratio cap `C`, on checkpoints with slack, at a budget `δ > 0` and a tolerance
`η > 0`, with `λ_j` the strength of stage `j` (read through `toReal`), `ζ_j` its stage exponent,
`n̲_j` its certified length, `β*(P)` the base's discovery exponent and `Y_β(P)` its powered sum at
the order `β`: `ζ_j ≤ β(1 + λ_j/ln n̲_j) + ln Y_β(P)/ln n̲_j` at every order `β ∈ (β*(P), 1]`, since
the stage law's largest density ratio against the base is at most `e^{λ_j}`. -/
theorem lawStageExponent_stageLaws_exactMeasure_le_of_derivations
    (hG : G.Productive) {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (j : ℕ) (β : ℝ) (hγβ : G.discoveryExponent P s < β) (hβ1 : β ≤ 1) :
    lawStageExponent N (stageLaws C Pm nodeCount Ramp.exactMeasure δ η N) j ≤
      β * (1 + (Ramp.leastStrength Pm nodeCount
          (truncationLevel C Pm nodeCount Ramp.exactMeasure δ η
            (earlierStages N (stageLaws C Pm nodeCount Ramp.exactMeasure δ η N) j)
            (stageDrawCount N (N (j + 1)) j) : ℕ∞) Ramp.exactMeasure
          (earlierStages N (stageLaws C Pm nodeCount Ramp.exactMeasure δ η N) j)
          (stageDrawCount N (N (j + 1)) j) δ).toReal /
          Real.log (certifiedLength N j)) +
        Real.log (G.poweredSum P β s).toReal / Real.log (certifiedLength N j) := by
  have hdr : Skeleton.IsDrawnRows G P :=
    Skeleton.isDrawnRows_of_laws hPp hPpos hPsub
  have hK := lawStageExponent_stageLaws_le_of_derivations hG hPp hPpos hPsub C Pm hPm
    Ramp.exactMeasure hcyc hN hδ hη j β hγβ hβ1
  obtain ⟨htop, hK1⟩ := stageLaws_maxDensityRatio_bounds_of_derivations hG hPp hPpos hPsub C Pm
    hPm Ramp.exactMeasure hcyc hN hδ hη j
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (maxDensityRatio_stageLaws_exactMeasure_le_of_derivations hG hPp hPpos hPsub C Pm hPm hcyc hN
      hδ hη j)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle
  have hlog := Real.log_le_log (lt_of_lt_of_le one_pos hK1) hle
  rw [Real.log_exp] at hlog
  have hM2 := hN.two_le_certifiedLength j
  have hM1 : (1 : ℝ) < certifiedLength N j := by exact_mod_cast (show 1 < _ by omega)
  have hβ : 0 ≤ β := (PricedDiscoveryLaw.discoveryExponent_nonneg hdr s).trans hγβ.le
  refine hK.trans ?_
  gcongr

/-- **Exponent one along the sweep forces the strength up, at the exact measure and at any ratio
cap.** On a productive grammar with a proper, strictly positive, subcritical base and a cyclic
component reachable from the start, at the exact measure and at every ratio cap `C`, on checkpoints
with slack, at a budget `δ > 0` and a tolerance `η > 0`: if the stage exponents tend to one, then,
with `x_j = λ_j/ln n̲_j`, `λ_j` the strength of stage `j` (read through `toReal`), `n̲_j` its
certified length and `β*` the base's discovery exponent, for every `c < (1 − β*)/β*` eventually
`c ≤ x_j` when `β* > 0`, and `x_j → ∞` when `β* = 0`. -/
theorem strength_of_tendsto_lawStageExponent_exactMeasure_of_derivations
    (hG : G.Productive) {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hζ : Tendsto (lawStageExponent N
      (stageLaws C Pm nodeCount Ramp.exactMeasure δ η N)) atTop (𝓝 1)) :
    (0 < G.discoveryExponent P s →
      ∀ c : ℝ, c < (1 - G.discoveryExponent P s) / G.discoveryExponent P s →
        ∀ᶠ j : ℕ in atTop, c ≤ (Ramp.leastStrength Pm nodeCount
          (truncationLevel C Pm nodeCount Ramp.exactMeasure δ η
            (earlierStages N (stageLaws C Pm nodeCount Ramp.exactMeasure δ η N) j)
            (stageDrawCount N (N (j + 1)) j) : ℕ∞) Ramp.exactMeasure
          (earlierStages N (stageLaws C Pm nodeCount Ramp.exactMeasure δ η N) j)
          (stageDrawCount N (N (j + 1)) j) δ).toReal / Real.log (certifiedLength N j)) ∧
    (G.discoveryExponent P s = 0 →
      Tendsto (fun j : ℕ => (Ramp.leastStrength Pm nodeCount
          (truncationLevel C Pm nodeCount Ramp.exactMeasure δ η
            (earlierStages N (stageLaws C Pm nodeCount Ramp.exactMeasure δ η N) j)
            (stageDrawCount N (N (j + 1)) j) : ℕ∞) Ramp.exactMeasure
          (earlierStages N (stageLaws C Pm nodeCount Ramp.exactMeasure δ η N) j)
          (stageDrawCount N (N (j + 1)) j) δ).toReal / Real.log (certifiedLength N j))
        atTop atTop) := by
  have hdr : Skeleton.IsDrawnRows G P :=
    Skeleton.isDrawnRows_of_laws hPp hPpos hPsub
  have hlog : Tendsto (fun j => Real.log (certifiedLength N j)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN.tendsto_certifiedLength)
  refine eventually_le_of_tendsto_one
    (fun β j => Real.log (G.poweredSum P β s).toReal / Real.log (certifiedLength N j))
    (PricedDiscoveryLaw.discoveryExponent_nonneg hdr s) (fun j => ?_) hζ
    (fun β _ _ => tendsto_const_nhds.div_atTop hlog)
    (fun β hγβ hβ1 j => lawStageExponent_stageLaws_exactMeasure_le_of_derivations hG hPp hPpos
      hPsub C Pm hPm hcyc hN hδ hη j β hγβ hβ1)
  have hM2 := hN.two_le_certifiedLength j
  have hM1 : (1 : ℝ) < certifiedLength N j := by exact_mod_cast (show 1 < _ by omega)
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos hM1).le

end Derivations

end CappedRamp

end PricedGrammars
