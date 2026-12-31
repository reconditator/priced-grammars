/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Sweep.StageClock
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.DerivationLaw.BranchingProcess.PointFloor
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.FlatBaseLaws
import PricedGrammars.Sweep.Ramp.BoltzmannSweepBase
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawRepeats

/-!
# The base hypotheses of the sweep's cost bounds, on derivations

The sweep over a repeat measure `ℛ` (`Ramp.stageLaws`, on the node count) has law-generic
logarithmic bounds (`RampStageLogBounds`, `StagePart`) whose hypotheses concern the base: it charges
every derivation, has unbounded sizes of positive mass, a point floor `P(τ) ≥ p_min^{|τ|}`, an
exponential moment of the size, and for the upper bounds is *spread* (for every `X ≥ 1` some size `n
≤ a ln X + b` of positive mass has each derivation carrying at most `1/X` of it). This file proves
these hypotheses on derivations: the first four at proper, strictly positive, subcritical rows of a
productive grammar with a cyclic component reachable from the start, and spreadness at the
flat base (the pricing output of the Boltzmann share vector at the unit charge) when a non-rigid
cyclic component is reachable. It also turns an affine bound in the log of a checkpoint into a
bound in the log of the count.

## Main results

* `StageClock.eventually_affine_log_checkpoint_le` — on a slack clock, `A ln N_{j+1} + B` at the
  stage of every draw below `n` is at most `(2|A| + |B| + 1) ln n` for all large `n`.
* The point floor `ln(1/P(τ)) ≤ c·|τ|` at proper, strictly positive, subcritical rows of a
  grammar, `Skeleton.exists_neg_log_measure_singleton_le_mul_nodeCount`, is in
  `PricedGrammars.DerivationLaw.BranchingProcess.PointFloor`; it is read here.
* `Skeleton.ramp_sweep_base_facts` — the base hypotheses of the law-generic bounds (every derivation
  charged, infinitely many sizes of positive mass, the point floor, an exponential moment of the
  size), on derivations at proper, strictly positive, subcritical rows of a productive grammar with
  a cyclic component reachable.
* `Skeleton.ramp_flatBase_facts` — the flat base, on a productive grammar
  preconditioned at `s` with a non-rigid cyclic component reachable, is a proper, strictly
  positive, subcritical, spread base with a cyclic component reachable.

## Modeling decisions

* **Admissible grammars and bases.** Productive (preconditioned at `s` where the
  flat base is read); the base's rows are proper, strictly positive and subcritical, its law the
  derivation measure `Pm`. At the flat base these three properties are derived, not assumed
  (`laws_of_eq_chart_boltzmannShares`), and the proof of properness is existentially quantified,
  the measure not depending on it.
* **Counts and clocks.** "For all large `n`" in `eventually_affine_log_checkpoint_le` has a
  threshold that may depend on the clock; the stage of draw `i` is `stageOf N i`.
* **Laws named, not built.** The base is the pricing output of a share vector or any base given by
  its rows.

## Scope

* This file proves the hypotheses of the cost bounds, not the cost bounds themselves: no bound on
  the strengths, relative entropies, expected sizes, frontier or expected node count of the
  sweep is stated here.
* Spreadness is proved at the flat base with a non-rigid cyclic component reachable only; at
  other bases, and on a rigid reach, nothing here establishes it.
* The constants are existential and not optimised.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

repeat measure, sweep, flat base, spread base, point floor, exponential moment, node count
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace StageClock

/-- **An affine bound in the log of the checkpoint becomes a bound in the log of the count.** On a
slack clock, for all large `n` and every `i < n`,
`A ln N_{j+1} + B ≤ (2|A| + |B| + 1) ln n`, `j` the stage of draw `i`. -/
theorem eventually_affine_log_checkpoint_le {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (A B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n,
      A * Real.log (N (stageOf N i + 1)) + B ≤ (2 * |A| + |B| + 1) * Real.log n := by
  filter_upwards [eventually_log_checkpoint_le hN, eventually_ge_atTop 3] with n hn hn3 i hi
  have hlogn : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := Real.exp_one_lt_three
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hN0 : 0 ≤ Real.log (N (stageOf N i + 1)) :=
    Real.log_nonneg (by exact_mod_cast hN.one_le _)
  have e1 : A * Real.log (N (stageOf N i + 1)) ≤ |A| * Real.log (N (stageOf N i + 1)) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) hN0
  have e2 : |A| * Real.log (N (stageOf N i + 1)) ≤ |A| * (2 * Real.log n) :=
    mul_le_mul_of_nonneg_left (hn i hi) (abs_nonneg A)
  have e3 : B ≤ |B| * Real.log n := by
    have := mul_le_mul_of_nonneg_left hlogn (abs_nonneg B)
    linarith [le_abs_self B]
  nlinarith

end StageClock

namespace Skeleton

open Occupancy StageClock Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The hypotheses of the logarithmic bounds hold on derivations.** At proper, strictly positive,
subcritical rows of a productive grammar with a cyclic component reachable from `s`,
the derivation law `Pm` charges every derivation, has infinitely many sizes of positive mass, obeys
a point floor `ln(1/Pm(τ)) ≤ c·|τ|` (`c ≥ 0`) and has an exponential moment of the size. -/
theorem ramp_sweep_base_facts (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) :
    (∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0) ∧
    {n | (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0}.Infinite ∧
    (∃ c : ℝ, 0 ≤ c ∧ ∀ τ, -Real.log ((Pm : Measure (G.Derivation s)) {τ}).toReal ≤
      c * DerivationLaw.nodeCount τ + 0) ∧
    ∃ t M : ℝ, 0 < t ∧ 0 ≤ M ∧ ∫⁻ τ, ENNReal.ofReal (Real.exp
      (t * DerivationLaw.nodeCount τ)) ∂(Pm : Measure (G.Derivation s)) ≤
        ENNReal.ofReal M := by
  obtain ⟨c, hc, hfl⟩ := exists_neg_log_measure_singleton_le_mul_nodeCount s hPp hPpos hPsub
  obtain ⟨t, ht, hfin⟩ := exists_pos_lintegral_exp_nodeCount_ne_top P hPp hPsub
  refine ⟨fun τ => hPm ▸ G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ,
    hPm ▸ G.infinite_setOf_measure_nodeCount_ne_zero hG hcyc hPp hPpos hPsub,
    ⟨c, hc, fun τ => by rw [hPm, add_zero]; exact hfl τ⟩, t, (∫⁻ τ, ENNReal.ofReal (Real.exp
      (t * DerivationLaw.nodeCount τ)) ∂(Pm : Measure (G.Derivation s))).toReal, ht,
      ENNReal.toReal_nonneg, ?_⟩
  rw [ENNReal.ofReal_toReal (hPm ▸ hfin s)]

/-! ### The flat base -/

/-- **The flat base is a spread base.** On a productive grammar preconditioned at `s`
with a non-rigid cyclic component reachable from `s`, rows `P` equal to the pricing output of the
Boltzmann share vector at the unit charge, whose derivation law is `Pm` under some proof that they
are proper: the rows are proper, strictly positive and subcritical with law `Pm`, a cyclic component
is reachable from `s`, and `Pm` is spread (for every `X ≥ 1` some size `n ≤ a ln X + b` of
positive mass has each derivation carrying at most `1/X` of it). -/
theorem ramp_flatBase_facts (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s)
    (hnr : ∃ C ∈ cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) ∧ ¬ IsRigid G C)
    (P : G.ProdFun) (hflat : P = G.chart G.unitCharge (G.boltzmannShares s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw P,
      (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s) :
    ∃ hPp : G.IsProperLaw P, (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s ∧
      G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P ∧ ¬ IsAcyclicBelow G s ∧
      ∃ a b : ℝ, 0 ≤ a ∧ ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b := by
  obtain ⟨C, hC, hreach, hnrig⟩ := hnr
  obtain ⟨-, hPpos, hPsub⟩ := laws_of_eq_chart_boltzmannShares hG hpre hflat
  obtain ⟨hPp, hPm⟩ := hPm
  obtain ⟨hcyc, -, -, ⟨a, b, ha, hsp⟩, -⟩ :=
    boltzmannBase_sweep_hypotheses hG hpre ⟨C, hC, hreach, hnrig⟩ hflat hPp hPpos hPsub Pm hPm
  exact ⟨hPp, hPm, hPpos, hPsub, hcyc, a, b, ha, fun X hX =>
    (hsp X hX).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

end Skeleton

end PricedGrammars
