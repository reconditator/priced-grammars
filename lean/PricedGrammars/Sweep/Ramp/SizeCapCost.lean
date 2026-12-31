/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.OrderOneGap
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Sweep.Ramp.SizeCapCertificate
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.Sweep.Ramp.RampStageLogBounds
import PricedGrammars.Sweep.Ramp.RampSweepBaseFacts
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.Ramp.SizeCapExponent
import PricedGrammars.Sweep.Ramp.SizeCapLogBounds
import PricedGrammars.Sweep.Ramp.SizeCapSizeFloor
import PricedGrammars.Sweep.StagePart
import PricedGrammars.Sweep.SweepMeasureBasics

/-!
# The cost of the sweep at a ratio cap, at every repeat measure, at a spread base

The sweep at a ratio cap `C` over a repeat measure `ℛ` (`CappedRamp.stageLaws C`, on the node count)
chooses at each stage the ramp of the size family truncated at the frontier, at the least strength
whose run reads at most the budget `δ`. This file reads the law-generic bounds of `SizeCapLogBounds`
(with its frontier bounds), `SizeCapSizeFloor` and `SizeCapExponent` on derivations, at a *spread*
base (for some reals `a` and `b`, for every `X ≥ 1` some size `n ≤ a ln X + b` of positive mass has
each derivation carrying at most `1/X` of it). Two kinds of base are spread: the flat base (the
pricing output of the Boltzmann share vector at the unit charge) when a non-rigid cyclic component
is reachable, and every base with a positive order-one gap.

Then, at every repeat measure, along the sweep at `C` on every clock with slack: every stage law
used by the draws below `n` has least strength at its frontier, relative entropy from the base and
expected size at most `C₀ ln n` at EVERY ratio cap (stated at a spread base); when the cap is at
most the size bound `κ°_J(λ)` (`CappedRamp.sizeRatioBound`) at every history, strength and
level — in particular at `CappedRamp.RatioCap.size` (stated at the flat base and at a base
with a positive order-one gap) — the frontier is at most `C₀ ln n` too, with one constant for the
four numbers and no hypothesis on the repeat measure. At every ratio cap, the expected number
of production applications of the first `n` draws is `Θ(n ln n)` while the expected number of
distinct derivations is at least `(1 − δ)(n − σ)/e`; at the flat base the expected size of the
draw of index `n` is at least `c ln n`.

## Main results

The bounds along the sweep are on a productive grammar at proper, strictly positive, subcritical
rows, at a budget `δ ∈ (0, 1)` and a tolerance `η > 0`, on every slack clock; those in `ln n` hold
for all large `n`.

* `Skeleton.ratioCap_sweep_log_upper_of_spread`,
  `Skeleton.ratioCap_sweep_log_upper_of_spread_of_cap_le`, `Skeleton.ratioCap_sweep_nodes_of_spread`
  — at a spread base with a cyclic component reachable, at every repeat measure: strength, relative
  entropy and expected size `O(ln n)` at every ratio cap; the four bounds together (frontier
  included) at a cap below the size bound; `Θ(n ln n)` expected nodes at every ratio cap.
* `Skeleton.ratioCap_sweep_cost_of_spread` — the same in one statement, at a cap below the size
  bound, with the cyclic component proved from the spread
  (`Skeleton.not_isAcyclicBelow_of_heavySpread`).
* `Skeleton.ratioCap_sweep_cost_of_heavySpread` — at a base spread outside a set `H` that keeps at
  most the share `h` of the sizes read, at every repeat measure whose gradient bound is at most `Λ`,
  every ratio cap and every `δ ∈ (0, 1)` with `h·Λ < δ`: strength, relative entropy and expected
  size `O(ln n)`, and `Θ(n ln n)` expected nodes.
* `Skeleton.ratioCap_sweep_nodes_of_log_upper` — `Θ(n ln n)` expected nodes wherever a cyclic
  component is reachable and the expected size of the stage laws is `O(ln n)`;
  `RepeatMeasure.one_le_of_forall_bound_le` — a bound on the gradient bound of every history and
  stage is at least `1`.
* `Skeleton.ratioCap_flatBase_sweep_log_upper_of_cap_le`, `Skeleton.size_flatBase_sweep_log_upper`,
  `Skeleton.ratioCap_flatBase_sweep_log_lower`, `Skeleton.ratioCap_flatBase_sweep_nodes` — at the
  flat base of a grammar preconditioned at the start, with a non-rigid cyclic component reachable,
  at every repeat measure: the four bounds together at a cap below the size bound and at
  `CappedRamp.RatioCap.size`; `Θ(n ln n)` expected nodes and the logarithmic floor on the expected
  size at every ratio cap.
* `Skeleton.ratioCap_orderOneGap_sweep_log_upper_of_cap_le`,
  `Skeleton.size_orderOneGap_sweep_log_upper`,
  `Skeleton.ratioCap_orderOneGap_sweep_nodes` — at a base with a positive
  order-one gap, at every repeat measure: the four bounds together at a cap below the
  size bound and at `CappedRamp.RatioCap.size`; `Θ(n ln n)` expected nodes at every ratio
  cap.

## Modeling decisions

* **Admissible grammars and bases.** Productive (preconditioned at `s` where the
  flat base is read); the base's rows are proper, strictly positive and subcritical, its law the
  derivation measure `Pm`. At the flat base these three properties are derived
  (`Skeleton.ramp_flatBase_facts`), and the proof of properness is existentially
  quantified, the measure not depending on it.
* **The ratio cap.** `C` is an arbitrary `CappedRamp.RatioCap` in every result except the
  four-number bounds, which take the hypothesis `hC` that the cap is at most the size bound at
  every history, strength and level (`…_of_cap_le`), and their instances at
  `CappedRamp.RatioCap.size` (`Skeleton.size_flatBase_sweep_log_upper`,
  `Skeleton.size_orderOneGap_sweep_log_upper`), where `hC` is
  `CappedRamp.RatioCap.size_cap_le_sizeRatioBound`. The spread-base strength, relative
  entropy and expected-size bound, and the node and floor bounds, need no such hypothesis.
* **Every repeat measure.** The repeat measure `R` is arbitrary in every result but
  `Skeleton.ratioCap_sweep_cost_of_heavySpread`, which reads a bound `Λ` on its gradient bound at
  every history and stage (at the exact measure `Λ = 1`; at the collision measure there is none).
* **Counts and clocks.** Constants are chosen after the grammar, the base, the cap, `R`, `δ` and
  `η`, before the clock; "for all large `n`" has a threshold that may depend on the clock. The
  stage laws used by the draws below `n` are `stageLaws C … (stageOf N i)`, `i < n`; the expected
  size is the lower integral of the node count; the expected nodes of the first `n` draws are
  the lower integral of their summed node counts under the run `sweepMeasure`.
* **Laws named, not built.** The base is the pricing output of a share vector or a base given by
  its rows; the stage laws are those of `SizeCapStages`.

## Scope

* The upper bounds assume a base that is spread, or spread outside a heavy set. The first is proved
  at the flat base with a non-rigid cyclic component reachable and at a base with a positive
  order-one gap; a base with a zero gap may be spread too (`ZeroGapCostWitness`). On the rigid reach
  of the witness `S → a⟨S⟩ | b` the frontier grows linearly in the count at every cap
  (`SizeCapChainWitness`), so the hypothesis of a non-rigid reachable component cannot be dropped at
  the flat base. At a base that is not spread outside a set of small enough share nothing here
  bounds the cost; `SizeCapWindowBound` bounds the expected size where a window of sizes is spread.
* At the flat base and at a base with a positive order-one gap the strength, relative-entropy
  and expected-size bounds are stated only together with the frontier, at a cap below the
  size bound; the every-cap form is stated at a spread base, and that these two bases are
  spread is not stated here.
* The frontier is bounded only at a cap below the size bound; at a cap not known to be (for instance
  `CappedRamp.RatioCap.ramp`) nothing here bounds the frontier.
* The logarithmic floor on the expected size at every base with a cyclic component reachable is
  `Skeleton.ratioCap_sweep_log_lower`; here it is restated at the flat base only. The
  constants throughout are crude and not optimised.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

ratio cap, size bound, repeat measure, sweep, flat base, order-one gap, spread base, expected
size, node count, logarithmic cost
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

open Occupancy in
/-- **A bound on the gradient of a repeat measure is at least one.** If the gradient bound is at
most `Λ` at every history and stage, then `1 ≤ Λ`: a stage of `m` draws from one outcome repeats `m
− 1` times, and its stage part is at most `Λ`. -/
theorem RepeatMeasure.one_le_of_forall_bound_le {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] [Nonempty T] (R : RepeatMeasure T) {Λ : ℝ}
    (hΛ : ∀ {ι : Type} (F : DrawFamily T ι) (m : ℕ), R.bound F m ≤ Λ) : 1 ≤ Λ := by
  obtain ⟨τ₀⟩ := ‹Nonempty T›
  set Q : Measure T := Measure.dirac τ₀ with hQ
  set F : DrawFamily T Unit := DrawFamily.single Q 0 with hFd
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) := fun k _ =>
    (inferInstance : IsProbabilityMeasure Q)
  have hst : ∀ m : ℕ, R.stagePart F m Q ≤ Λ := fun m => by
    have hΛ0 : 0 ≤ Λ := (R.gradBound_nonneg (Ramp.isLawProfile_lawProfile hF) m).trans (hΛ F m)
    refine (ENNReal.ofReal_le_ofReal_iff hΛ0).1 ?_
    refine (Ramp.ofReal_stagePart_le_tsum hF Q).trans ?_
    calc ∑' τ, Q {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)
        ≤ ∑' τ, Q {τ} * ENNReal.ofReal Λ := ENNReal.tsum_le_tsum fun τ => by
          gcongr
          exact (R.gradient_le_gradBound _ (Ramp.isLawProfile_lawProfile hF) m τ _
            ENNReal.toReal_nonneg
            (RepeatMeasure.toReal_measure_singleton_le_one Q τ)).trans (hΛ F m)
      _ = ENNReal.ofReal Λ := by
          rw [ENNReal.tsum_mul_right, ProbabilityTheory.Occupancy.tsum_measure_singleton, one_mul]
  have hall : ∀ m : ℕ, (m : ℝ) - 1 ≤ m * Λ := fun m => by
    have h1 := R.sub_expectedDistinct_single_le_mul_stagePart hF Q m
    have h2 : (DrawFamily.single Q m).expectedDistinct.toReal ≤ 1 := by
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      refine (RepeatPenalty.expectedDistinct_single_le_measure_add Q
        (fun _ => 0) m le_rfl {τ | τ ≠ τ₀}).trans ?_
      have hB : Q {τ | τ ≠ τ₀} = 0 := by
        rw [hQ, Measure.dirac_apply]; simp
      have hs : ∑' τ : T, {τ | τ ∉ {τ | τ ≠ τ₀} ∧ 0 < 1}.indicator
          (fun _ => (1 : ℝ≥0∞)) τ = 1 := by
        rw [tsum_eq_single τ₀ fun τ hτ => Set.indicator_of_notMem (by simp [hτ]) _]
        simp
      rw [hB, hs]
      simp
    have h3 := mul_le_mul_of_nonneg_left (hst m) (Nat.cast_nonneg (α := ℝ) m)
    linarith
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - Λ))
  rw [div_lt_iff₀ (by linarith)] at hm
  have := hall m
  nlinarith

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### At a spread base -/

/-- **Logarithmic strength, relative entropy and expected size at a spread base, at every ratio cap
and every repeat measure.** At proper, strictly positive, subcritical rows of a productive grammar
with a cyclic component reachable from `s`, whose derivation law `Pm` is spread (for some reals
`a ≥ 0` and `b`, for every `X ≥ 1` some size `n ≤ a ln X + b` of positive mass has each derivation
carrying at most `1/X` of it), at every ratio cap `C`, every repeat measure `R`, `δ ∈ (0, 1)` and
`η > 0`: there is `C₀ > 0`, chosen before the clock, such that on every slack clock, for all large
`n`, every stage law of the sweep at `C` used by the draws below `n` has least strength at its
frontier, relative entropy from the base and expected size at most `C₀ ln n`. -/
theorem ratioCap_sweep_log_upper_of_spread (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (hsp : ∃ a b : ℝ, 0 ≤ a ∧ ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        Ramp.leastStrength Pm DerivationLaw.nodeCount
            (CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
              (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
                (stageOf N i))
              (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i))) R
            (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) δ ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) := by
  obtain ⟨hP, hunb, ⟨c, hc, hfl⟩, t, M, ht, -, hM⟩ :=
    ramp_sweep_base_facts hG hPp hPpos hPsub Pm hPm hcyc
  obtain ⟨a, b, ha, hsp⟩ := hsp
  have hsp' : ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ, (∃ τ, DerivationLaw.nodeCount τ = n) ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b := fun X hX => by
    obtain ⟨n, hn0, hspr, hle⟩ := hsp X hX
    refine ⟨n, ?_, hspr, hle⟩
    by_contra hne
    have hemp : DerivationLaw.nodeCount ⁻¹' {n} = (∅ : Set (G.Derivation s)) :=
      Set.eq_empty_of_forall_notMem fun τ hτ => not_exists.1 hne τ hτ
    exact hn0 (by rw [hemp, measure_empty])
  obtain ⟨A, B, hAB⟩ := CappedRamp.stageLaws_log_bounds C Pm hP DerivationLaw.nodeCount
    hunb R hδ hδ1 hη ha hc hsp' hfl ht hM
  refine ⟨2 * |A| + |B| + 1, by positivity, fun N σ hN => ?_⟩
  filter_upwards [eventually_affine_log_checkpoint_le hN A B] with n hn i hi
  obtain ⟨h1, h2, h3⟩ := hAB N σ hN (stageOf N i)
  have key := ENNReal.ofReal_le_ofReal (hn i hi)
  exact ⟨h1.trans key, h2.trans key, h3.trans key⟩

/-- **All four numbers logarithmic at a spread base, at every repeat measure, at a cap below the
size bound.** At proper, strictly positive, subcritical rows of a productive grammar with a cyclic
component reachable from `s`, whose derivation law is spread (for some reals `a ≥ 0` and `b`, for
every `X ≥ 1` some size `n ≤ a ln X + b` of positive mass has each derivation carrying at most `1/X`
of it), at every repeat measure, `δ ∈ (0, 1)` and `η > 0`, and at a ratio cap `C` at most the size
bound at every history, strength and level: there is `C₀ > 0`, chosen before the clock, such that on
every slack clock, for all large `n`, every stage law of the sweep at `C` used by the draws below
`n` has least strength at its frontier, relative entropy from the base, frontier and expected size
at most `C₀ ln n`. -/
theorem ratioCap_sweep_log_upper_of_spread_of_cap_le (hG : G.Productive)
    {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (hC : ∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ) (lam : ℝ≥0) (J : ℕ),
      C.cap Pm DerivationLaw.nodeCount R F m lam J ≤
        CappedRamp.sizeRatioBound Pm DerivationLaw.nodeCount R F m lam J)
    (hsp : ∃ a b : ℝ, 0 ≤ a ∧ ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        Ramp.leastStrength Pm DerivationLaw.nodeCount
            (CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
              (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
                (stageOf N i))
              (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i))) R
            (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) δ ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        (CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
            (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) : ℝ) ≤ C₀ * Real.log n ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    ratioCap_sweep_log_upper_of_spread hG hPp hPpos hPsub Pm hPm hcyc C R hsp hδ hδ1 hη
  obtain ⟨C₂, hC₂, h₂⟩ :=
    ratioCap_sweep_frontier_of_spread hG hPp hPpos hPsub Pm hPm hcyc C R hC hsp hδ hδ1 hη
  refine ⟨C₁ + C₂, by positivity, fun N σ hN => ?_⟩
  filter_upwards [h₁ N σ hN, h₂ N σ hN, eventually_ge_atTop 1] with n hn₁ hn₂ hn i hi
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hle₁ : C₁ * Real.log n ≤ (C₁ + C₂) * Real.log n := by nlinarith
  have hle₂ : C₂ * Real.log n ≤ (C₁ + C₂) * Real.log n := by nlinarith
  obtain ⟨a₁, a₂, a₃⟩ := hn₁ i hi
  have key := ENNReal.ofReal_le_ofReal hle₁
  exact ⟨a₁.trans key, a₂.trans key, (hn₂ i hi).trans hle₂, a₃.trans key⟩

/-- **`Θ(n ln n)` expected nodes from a logarithmic expected size.** At proper, strictly positive,
subcritical rows of a productive grammar with a cyclic component reachable from `s`, at every ratio
cap `C`, every repeat measure, `δ ∈ (0, 1)` and `η > 0`: if along every slack clock the stage laws
used by the draws below `n` have expected size at most a constant times `ln n` for all large `n`,
there are `c, C₀ > 0`, chosen before the clock, such that on every clock `N` with slack `σ` the
expected number of production applications of the first `n` draws lies in `[c·n ln n, C₀·n ln n]`
for all large `n`, while the expected number of distinct derivations among them is at least
`(1 − δ)(n − σ)/e` at every `n ≥ N 1`. -/
theorem ratioCap_sweep_nodes_of_log_upper (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η)
    (hup : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n)) :
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (DerivationLaw.nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (DerivationLaw.nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ≤
            ENNReal.ofReal (C₀ * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂sweepMeasure N
          (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) := by
  obtain ⟨C₀, hC₀, hup⟩ := hup
  obtain ⟨c, hc, hlow⟩ :=
    ratioCap_sweep_log_lower hG hPp hPpos hPsub C Pm hPm R hcyc hδ hδ1 hη
  refine ⟨c / 4, C₀, by positivity, hC₀, fun N σ hN => ⟨?_, fun n hn =>
    (CappedRamp.stageLaws_discovery_rate_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc
      hN hδ hδ1 hη).2.1 n hn⟩⟩
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hlow N σ hN)
  filter_upwards [hup N σ hN, eventually_ge_atTop (2 * i₀ + 16)] with n hn hn16
  rw [lintegral_ofReal_sum_size_sweepMeasure]
  constructor
  · have hn0 : (16 : ℝ) ≤ n := by exact_mod_cast (by omega : 16 ≤ n)
    have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have hmem : ∀ i ∈ Finset.Ico (n / 2) n, ENNReal.ofReal (c / 2 * Real.log n) ≤
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
            Measure (G.Derivation s)) := by
      intro i hi
      obtain ⟨hi1, -⟩ := Finset.mem_Ico.1 hi
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hi₀ i (by omega))
      have hi4 : (n : ℝ) / 4 ≤ i := by
        have : n ≤ 2 * i + 1 := by omega
        have : (n : ℝ) ≤ 2 * i + 1 := by exact_mod_cast this
        linarith
      have hlog16 : 2 * Real.log 4 ≤ Real.log n := by
        have : 2 * Real.log 4 = Real.log ((4 : ℝ) ^ 2) := by
          rw [Real.log_pow]; push_cast; ring
        rw [this]
        exact Real.log_le_log (by norm_num) (by norm_num; linarith)
      have hlogi : Real.log n - Real.log 4 ≤ Real.log i := by
        rw [← Real.log_div (by linarith) (by norm_num)]
        exact Real.log_le_log (by positivity) hi4
      have := mul_le_mul_of_nonneg_left (show Real.log n / 2 ≤ Real.log i by linarith) hc.le
      linarith
    have hcard : (n : ℝ) / 2 ≤ ((Finset.Ico (n / 2) n).card : ℕ) := by
      rw [Nat.card_Ico]
      have : ((n - n / 2 : ℕ) : ℝ) = (n : ℝ) - (n / 2 : ℕ) := by
        rw [Nat.cast_sub (Nat.div_le_self n 2)]
      rw [this]
      have : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast (Nat.div_mul_le_self n 2)
      linarith
    calc ENNReal.ofReal (c / 4 * n * Real.log n)
        ≤ ENNReal.ofReal (((Finset.Ico (n / 2) n).card : ℕ) * (c / 2 * Real.log n)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ c / 2 * Real.log n)
          nlinarith
      _ = ∑ _i ∈ Finset.Ico (n / 2) n, ENNReal.ofReal (c / 2 * Real.log n) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ∑ i ∈ Finset.Ico (n / 2) n, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
            Measure (G.Derivation s)) := Finset.sum_le_sum hmem
      _ ≤ _ := Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.2
          (Finset.mem_Ico.1 hi).2)
  · calc ∑ i ∈ Finset.range n, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
            Measure (G.Derivation s))
        ≤ ∑ _i ∈ Finset.range n, ENNReal.ofReal (C₀ * Real.log n) :=
          Finset.sum_le_sum fun i hi => hn i (Finset.mem_range.1 hi)
      _ = ENNReal.ofReal (C₀ * n * Real.log n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          ring_nf

/-- **`Θ(n ln n)` expected nodes at a spread base, at every ratio cap and every repeat measure.** At
proper, strictly positive, subcritical rows of a productive grammar with a cyclic component
reachable from `s`, whose derivation law is spread (for some reals `a ≥ 0` and `b`, for every
`X ≥ 1` some size `n ≤ a ln X + b` of positive mass has each derivation carrying at most `1/X` of
it), at every ratio cap `C`, every repeat measure, `δ ∈ (0, 1)` and `η > 0`: there are `c, C₀ > 0`,
chosen before the clock, such that on every clock `N` with slack `σ` the expected number of
production applications of the first `n` draws of the sweep at `C` lies in `[c·n ln n, C₀·n ln n]`
for all large `n`, while the expected number of distinct derivations among them is at least
`(1 − δ)(n − σ)/e` at every `n ≥ N 1`. -/
theorem ratioCap_sweep_nodes_of_spread (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (hsp : ∃ a b : ℝ, 0 ≤ a ∧ ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (DerivationLaw.nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (DerivationLaw.nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ≤
            ENNReal.ofReal (C₀ * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂sweepMeasure N
          (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) := by
  obtain ⟨C₀, hC₀, hup⟩ :=
    ratioCap_sweep_log_upper_of_spread hG hPp hPpos hPsub Pm hPm hcyc C R hsp hδ hδ1 hη
  exact ratioCap_sweep_nodes_of_log_upper hG hPp hPpos hPsub Pm hPm hcyc C R hδ hδ1 hη
    ⟨C₀, hC₀, fun N σ hN => (hup N σ hN).mono fun n hn i hi => (hn i hi).2.2⟩

/-- **A spread base has a cyclic component reachable.** Let a law charge every derivation from `s`,
and let a set `H` and a share `h < 1` be such that for every `X ≥ 1` some size `n` of positive mass
has its derivations in `H` carrying at most the share `h` of it and each other derivation at most
`1/X` of it. Then the rules reachable from `s` do not all lie in acyclic components: with finitely
many derivations their least mass would bound `1/X` from below. -/
theorem not_isAcyclicBelow_of_heavySpread {s : V}
    {Pm : ProbabilityMeasure (G.Derivation s)}
    (hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0) {H : Set (G.Derivation s)} {h : ℝ}
    (hh1 : h < 1)
    (hsp : ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n} ∩ H) ≤
        ENNReal.ofReal h * (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ∧
      ∀ τ, DerivationLaw.nodeCount τ = n → τ ∉ H → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) :
    ¬ IsAcyclicBelow G s := by
  intro hac
  have hfin : Finite (G.Derivation s) :=
    DerivationCount.finite_derivation_of_acyclicBelow fun S hS =>
      hac S ((Condensation.mem_downClosure G s S).2
        ((Skeleton.mem_downClosure_singleton_iff G s S).1 hS))
  have hlight : ∀ X : ℝ, 1 ≤ X →
      ∃ τ, ENNReal.ofReal X * (Pm : Measure (G.Derivation s)) {τ} ≤ 1 := by
    intro X hX
    obtain ⟨n, hn0, hH, hout⟩ := hsp X hX
    by_contra hno
    push Not at hno
    have hsub : (DerivationLaw.nodeCount ⁻¹' {n} : Set (G.Derivation s)) ⊆ H := fun τ hτ => by
      by_contra hτH
      exact absurd ((hout τ hτ hτH).trans prob_le_one) (not_le.2 (hno τ))
    rw [Set.inter_eq_left.2 hsub] at hH
    have hlt : ENNReal.ofReal h *
        (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) <
        1 * (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) :=
      (ENNReal.mul_lt_mul_iff_left hn0 (measure_ne_top _ _)).2 (by
        rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hh1)
    rw [one_mul] at hlt
    exact absurd hH (not_le.2 hlt)
  obtain ⟨τ₁, -⟩ := hlight 1 le_rfl
  have : Nonempty (G.Derivation s) := ⟨τ₁⟩
  obtain ⟨τ₀, hτ₀⟩ := Finite.exists_min fun τ => (Pm : Measure (G.Derivation s)) {τ}
  set q : ℝ := ((Pm : Measure (G.Derivation s)) {τ₀}).toReal with hq
  have hq0 : 0 < q := ENNReal.toReal_pos (hP τ₀) (measure_ne_top _ _)
  have hq1 : q ≤ 1 := RepeatMeasure.toReal_measure_singleton_le_one _ _
  obtain ⟨τ, hτ⟩ := hlight (2 / q) (by rw [le_div_iff₀ hq0]; linarith)
  have h2 := (mul_le_mul' (le_refl (ENNReal.ofReal (2 / q))) (hτ₀ τ)).trans hτ
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Pm : Measure (G.Derivation s)) {τ₀}), ← hq,
    ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hq0.ne', ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at h2
  norm_num at h2

/-- **The cost of the sweep at a spread base, whatever the order-one gap.** At proper, strictly
positive, subcritical rows of a productive grammar whose derivation law `Pm` from `s` is spread (for
some reals `a` and `b`, for every `X ≥ 1` some size `n ≤ a ln X + b` of positive mass has each
derivation carrying at most `1/X` of it), at a ratio cap `C` at most the size bound at every
history, strength and level, at every repeat measure, `δ ∈ (0, 1)` and `η > 0`: there are constants
`c, C₀ > 0`, chosen before the clock, such that on every clock `N` with slack `σ` every stage law
used by the draws below `n` has least strength at its frontier, relative entropy from the base,
frontier and expected size at most `C₀ ln n` for all large `n`; and the expected number of
production applications of the first `n` draws is between `c·n ln n` and `C₀·n ln n` for all large
`n`, for at least `(1 − δ)(n − σ)/e` expected distinct derivations at every `n ≥ N 1`. A cyclic
component reachable from `s` is not assumed; the spread gives it
(`not_isAcyclicBelow_of_heavySpread`). -/
theorem ratioCap_sweep_cost_of_spread (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (hC : ∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ) (lam : ℝ≥0) (J : ℕ),
      C.cap Pm DerivationLaw.nodeCount R F m lam J ≤
        CappedRamp.sizeRatioBound Pm DerivationLaw.nodeCount R F m lam J)
    (hsp : ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        Ramp.leastStrength Pm DerivationLaw.nodeCount
            (CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
              (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
                (stageOf N i))
              (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i))) R
            (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) δ ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        (CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
            (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) : ℝ) ≤ C₀ * Real.log n ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n)) ∧
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (DerivationLaw.nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (DerivationLaw.nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ≤
            ENNReal.ofReal (C₀ * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂sweepMeasure N
          (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) := by
  obtain ⟨a, b, hsp⟩ := hsp
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ =>
    hPm ▸ G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have hcyc : ¬ IsAcyclicBelow G s :=
    not_isAcyclicBelow_of_heavySpread hP (H := ∅) (h := 0) one_pos fun X hX => by
      obtain ⟨n, h0, h1, -⟩ := hsp X hX
      exact ⟨n, h0, by rw [Set.inter_empty, measure_empty]; exact zero_le, fun τ hτ _ => h1 τ hτ⟩
  have hup := ratioCap_sweep_log_upper_of_spread_of_cap_le hG hPp hPpos hPsub Pm hPm hcyc C R hC
    ⟨|a|, b, abs_nonneg a, fun X hX => by
      obtain ⟨n, h0, h1, h3⟩ := hsp X hX
      exact ⟨n, h0, h1, h3.trans (by gcongr; exacts [Real.log_nonneg hX, le_abs_self a])⟩⟩ hδ hδ1 hη
  refine ⟨hup, ratioCap_sweep_nodes_of_log_upper hG hPp hPpos hPsub Pm hPm hcyc C R hδ hδ1 hη ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := hup
  exact ⟨C₀, hC₀, fun N σ hN => (h N σ hN).mono fun n hn i hi => (hn i hi).2.2.2⟩

/-- **The cost of the sweep at a base spread outside a heavy set.** At proper, strictly positive,
subcritical rows of a productive grammar, with their derivation law from `s`, at every ratio cap
`C`, a repeat measure whose gradient bound is at most `Λ` at every history and stage, `δ ∈ (0, 1)`
and `η > 0`: let a set `H` of derivations and a share `h` with `h·Λ < δ` be such that, for some
reals `a` and `b`, for every `X ≥ 1` some size `n ≤ a ln X + b` of positive mass has its derivations
in `H` carrying at most the share `h` of it and each other derivation at most `1/X` of it. Then
there are constants `c, C₀ > 0`, chosen before the clock, such that on every clock `N` with slack
`σ` every stage law used by the draws below `n` has least strength at its frontier, relative entropy
from the base and expected size at most `C₀ ln n` for all large `n`; and the expected number of
production applications of the first `n` draws is between `c·n ln n` and `C₀·n ln n` for all large
`n`, for at least `(1 − δ)(n − σ)/e` expected distinct derivations at every `n ≥ N 1`. A cyclic
component reachable from `s` is not assumed: `Λ ≥ 1` (`RepeatMeasure.one_le_of_forall_bound_le`), so
the share is below one, and the spread gives it.
-/
theorem ratioCap_sweep_cost_of_heavySpread (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) {Λ : ℝ}
    (hΛ : ∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ Λ)
    {H : Set (G.Derivation s)} {h : ℝ}
    (hsp : ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n} ∩ H) ≤
        ENNReal.ofReal h *
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ∧
      (∀ τ, DerivationLaw.nodeCount τ = n → τ ∉ H → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hhΛ : h * Λ < δ) {η : ℝ} (hη : 0 < η) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        Ramp.leastStrength Pm DerivationLaw.nodeCount
            (CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
              (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
                (stageOf N i))
              (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i))) R
            (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) δ ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n)) ∧
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (DerivationLaw.nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (DerivationLaw.nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ≤
            ENNReal.ofReal (C₀ * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂sweepMeasure N
          (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) := by
  obtain ⟨a, b, hsp⟩ := hsp
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ =>
    hPm ▸ G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have : Nonempty (G.Derivation s) := G.nonempty_derivation_of_isProductive (hG s)
  have hΛ1 : 1 ≤ Λ := R.one_le_of_forall_bound_le hΛ
  -- a negative share reads as zero
  have hmax : max h 0 * Λ < δ := by
    rcases le_total h 0 with h0 | h0
    · rwa [max_eq_right h0, zero_mul]
    · rwa [max_eq_left h0]
  have hof : ENNReal.ofReal (max h 0) = ENNReal.ofReal h := by
    rcases le_total h 0 with h0 | h0
    · rw [max_eq_right h0, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h0]
    · rw [max_eq_left h0]
  have hh1 : max h 0 < 1 := by nlinarith [le_max_right h 0]
  have hcyc : ¬ IsAcyclicBelow G s :=
    not_isAcyclicBelow_of_heavySpread hP (H := H) hh1 fun X hX => by
      obtain ⟨n, h0, h1, h2, -⟩ := hsp X hX
      exact ⟨n, h0, by rwa [hof], h2⟩
  have hup := ratioCap_sweep_log_upper_of_heavySpread hG hPp hPpos hPsub Pm hPm hcyc C R hΛ
    (le_max_right h 0) ⟨|a|, b, abs_nonneg a, fun X hX => by
      obtain ⟨n, h0, h1, h2, h3⟩ := hsp X hX
      exact ⟨n, h0, by rwa [hof], h2,
        h3.trans (by gcongr; exacts [Real.log_nonneg hX, le_abs_self a])⟩⟩ hδ hmax hη
  refine ⟨hup, ratioCap_sweep_nodes_of_log_upper hG hPp hPpos hPsub Pm hPm hcyc C R hδ hδ1 hη ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := hup
  exact ⟨C₀, hC₀, fun N σ hN => (h N σ hN).mono fun n hn i hi => (hn i hi).2.2⟩

/-! ### The flat base -/

/-- **The sweep at the flat base: all four numbers are `O(ln n)` at every repeat measure, at a
cap below the size bound.** At the flat base (the pricing output of the Boltzmann share vector
at the unit charge) of a productive grammar, preconditioned at `s`, with a non-rigid
cyclic component reachable from `s`, at every repeat measure, `δ ∈ (0, 1)` and `η > 0`, and at a
ratio cap `C` at most the size bound at every history, strength and level: there is `C₀ > 0`,
chosen before the clock, such that on every slack clock, for all large `n`, every stage law of the
sweep at `C` used by the draws below `n` has least strength at its frontier, relative entropy from
the base, frontier and expected size at most `C₀ ln n`. -/
theorem ratioCap_flatBase_sweep_log_upper_of_cap_le (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s)
    (hnr : ∃ C ∈ cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) ∧ ¬ IsRigid G C)
    (P : G.ProdFun) (hflat : P = G.chart G.unitCharge (G.boltzmannShares s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw P, (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (hC : ∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ) (lam : ℝ≥0) (J : ℕ),
      C.cap Pm DerivationLaw.nodeCount R F m lam J ≤
        CappedRamp.sizeRatioBound Pm DerivationLaw.nodeCount R F m lam J)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        Ramp.leastStrength Pm DerivationLaw.nodeCount
            (CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
              (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
                (stageOf N i))
              (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i))) R
            (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) δ ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        (CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
            (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) : ℝ) ≤ C₀ * Real.log n ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) := by
  obtain ⟨hPp, hPm, hPpos, hPsub, hcyc, hsp⟩ :=
    ramp_flatBase_facts hG hpre hnr P hflat Pm hPm
  exact ratioCap_sweep_log_upper_of_spread_of_cap_le hG hPp hPpos hPsub Pm hPm hcyc C R hC
    hsp hδ hδ1 hη

/-- **The sweep at the flat base: all four numbers are `O(ln n)` at every repeat measure, at the
size-bound cap**: the instance of `ratioCap_flatBase_sweep_log_upper_of_cap_le` at
`CappedRamp.RatioCap.size`. Here `G` is productive and preconditioned at `s`, some cyclic component
below `s` is not rigid, `0 < δ < 1` and `η > 0`. -/
theorem size_flatBase_sweep_log_upper (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s)
    (hnr : ∃ C ∈ cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) ∧ ¬ IsRigid G C)
    (P : G.ProdFun) (hflat : P = G.chart G.unitCharge (G.boltzmannShares s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw P, (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        Ramp.leastStrength Pm DerivationLaw.nodeCount
            (CappedRamp.truncationLevel CappedRamp.RatioCap.size Pm
              DerivationLaw.nodeCount R δ η
              (earlierStages N (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
                DerivationLaw.nodeCount R δ η N) (stageOf N i))
              (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i))) R
            (earlierStages N (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
              DerivationLaw.nodeCount R δ η N) (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) δ ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
              DerivationLaw.nodeCount R δ η N (stageOf N i) : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        (CappedRamp.truncationLevel CappedRamp.RatioCap.size Pm
            DerivationLaw.nodeCount R δ η
            (earlierStages N (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
              DerivationLaw.nodeCount R δ η N) (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) : ℝ) ≤ C₀ * Real.log n ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
              DerivationLaw.nodeCount R δ η N (stageOf N i) : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) :=
  ratioCap_flatBase_sweep_log_upper_of_cap_le hG hpre hnr P hflat Pm hPm
    CappedRamp.RatioCap.size R
    (fun F m lam J => CappedRamp.RatioCap.size_cap_le_sizeRatioBound Pm _ R F m lam J)
    hδ hδ1 hη

/-- **The sweep at the flat base: the expected size grows at least logarithmically, at every
ratio cap and every repeat measure.** At the flat base (the pricing output of the Boltzmann share
vector at the unit charge) of a productive grammar, preconditioned at `s`, with a
non-rigid cyclic component reachable from `s`, at every ratio cap `C`, every repeat measure,
`δ ∈ (0, 1)` and `η > 0`: there is `c > 0`, chosen before the clock, such that on every slack
clock the law of the draw of index `n` of the sweep at `C` has expected size at least `c ln n`
for all large `n`. -/
theorem ratioCap_flatBase_sweep_log_lower (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s)
    (hnr : ∃ C ∈ cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) ∧ ¬ IsRigid G C)
    (P : G.ProdFun) (hflat : P = G.chart G.unitCharge (G.boltzmannShares s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw P, (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * Real.log n) ≤
          ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N n) :
              Measure (G.Derivation s)) := by
  obtain ⟨hPp, hPm, hPpos, hPsub, hcyc, -⟩ :=
    ramp_flatBase_facts hG hpre hnr P hflat Pm hPm
  exact ratioCap_sweep_log_lower hG hPp hPpos hPsub C Pm hPm R hcyc hδ hδ1 hη

/-- **The sweep at the flat base: `Θ(n ln n)` expected nodes for `Θ(n)` new derivations, at every
ratio cap and every repeat measure.** At the flat base (the pricing output of the Boltzmann share
vector at the unit charge) of a productive grammar, preconditioned at `s`, with a non-rigid cyclic
component reachable from `s`, at every ratio cap `C`, every repeat measure, `δ ∈ (0, 1)` and
`η > 0`: there are `c, C₀ > 0`, chosen before the clock, such that on every clock `N` with slack `σ`
the expected number of production applications of the first `n` draws of the sweep at `C` lies in
`[c·n ln n, C₀·n ln n]` for all large `n`, while the expected number of distinct derivations among
them is at least `(1 − δ)(n − σ)/e` at every `n ≥ N 1`. -/
theorem ratioCap_flatBase_sweep_nodes (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s)
    (hnr : ∃ C ∈ cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) ∧ ¬ IsRigid G C)
    (P : G.ProdFun) (hflat : P = G.chart G.unitCharge (G.boltzmannShares s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : ∃ hPp : G.IsProperLaw P, (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (DerivationLaw.nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (DerivationLaw.nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ≤
            ENNReal.ofReal (C₀ * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂sweepMeasure N
          (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) := by
  obtain ⟨hPp, hPm, hPpos, hPsub, hcyc, hsp⟩ :=
    ramp_flatBase_facts hG hpre hnr P hflat Pm hPm
  exact ratioCap_sweep_nodes_of_spread hG hPp hPpos hPsub Pm hPm hcyc C R hsp hδ hδ1 hη

/-! ### A base with a positive order-one gap -/

/-- **The sweep at a base with a positive order-one gap: all four numbers are `O(ln n)` at every
repeat measure, at a cap below the size bound.** At proper, strictly positive, subcritical rows of a
productive grammar with a positive order-one gap from `s`, at every repeat measure, `δ ∈ (0, 1)` and
`η > 0`, and at a ratio cap `C` at most the size bound at every history, strength and level: there
is `C₀ > 0`, chosen before the clock, such that on every slack clock, for all large `n`, every stage
law of the sweep at `C` used by the draws below `n` has least strength at its frontier, relative
entropy from the base, frontier and expected size at most `C₀ ln n`. -/
theorem ratioCap_orderOneGap_sweep_log_upper_of_cap_le (hG : G.Productive)
    {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hgap : 0 < G.orderOneGap P s)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (hC : ∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ) (lam : ℝ≥0) (J : ℕ),
      C.cap Pm DerivationLaw.nodeCount R F m lam J ≤
        CappedRamp.sizeRatioBound Pm DerivationLaw.nodeCount R F m lam J)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        Ramp.leastStrength Pm DerivationLaw.nodeCount
            (CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
              (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
                (stageOf N i))
              (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i))) R
            (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) δ ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        (CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
            (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) : ℝ) ≤ C₀ * Real.log n ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) := by
  obtain ⟨a, b, ha, hsp⟩ :=
    exists_spread_of_orderOneGap_pos hG hPp hPpos hPsub hgap Pm hPm
  have hcyc := not_isAcyclicBelow_of_orderOneGap_pos hG hPp hPpos hPsub hgap
  exact ratioCap_sweep_log_upper_of_spread_of_cap_le hG hPp hPpos hPsub Pm hPm hcyc C R hC
    ⟨a, b, ha, fun X hX => (hsp X hX).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩ hδ hδ1 hη

/-- **The sweep at a base with a positive order-one gap: all four numbers are `O(ln n)` at every
repeat measure, at the size-bound cap**: the instance of
`ratioCap_orderOneGap_sweep_log_upper_of_cap_le` at `CappedRamp.RatioCap.size`. Here `G` is
productive, `P` is proper, strictly positive and subcritical, `0 < δ < 1` and `η > 0`. -/
theorem size_orderOneGap_sweep_log_upper (hG : G.Productive)
    {s : V} {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hgap : 0 < G.orderOneGap P s)
    (R : RepeatMeasure (G.Derivation s))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        Ramp.leastStrength Pm DerivationLaw.nodeCount
            (CappedRamp.truncationLevel CappedRamp.RatioCap.size Pm
              DerivationLaw.nodeCount R δ η
              (earlierStages N (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
                DerivationLaw.nodeCount R δ η N) (stageOf N i))
              (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i))) R
            (earlierStages N (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
              DerivationLaw.nodeCount R δ η N) (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) δ ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
              DerivationLaw.nodeCount R δ η N (stageOf N i) : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        (CappedRamp.truncationLevel CappedRamp.RatioCap.size Pm
            DerivationLaw.nodeCount R δ η
            (earlierStages N (CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
              DerivationLaw.nodeCount R δ η N) (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) : ℝ) ≤ C₀ * Real.log n ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws CappedRamp.RatioCap.size Pm
              DerivationLaw.nodeCount R δ η N (stageOf N i) : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * Real.log n) :=
  ratioCap_orderOneGap_sweep_log_upper_of_cap_le hG hPp hPpos hPsub Pm hPm hgap
    CappedRamp.RatioCap.size R
    (fun F m lam J => CappedRamp.RatioCap.size_cap_le_sizeRatioBound Pm _ R F m lam J)
    hδ hδ1 hη

/-- **The sweep at a base with a positive order-one gap: `Θ(n ln n)` expected nodes for `Θ(n)` new
derivations, at every ratio cap and every repeat measure.** At proper, strictly positive,
subcritical rows of a productive grammar with a positive order-one gap from `s`, at every ratio cap
`C`, every repeat measure, `δ ∈ (0, 1)` and `η > 0`: there are `c, C₀ > 0`, chosen before the clock,
such that on every clock `N` with slack `σ` the expected number of production applications of the
first `n` draws of the sweep at `C` lies in `[c·n ln n, C₀·n ln n]` for all large `n`, while the
expected number of distinct derivations among them is at least `(1 − δ)(n − σ)/e` at every `n ≥ N
1`. -/
theorem ratioCap_orderOneGap_sweep_nodes (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hgap : 0 < G.orderOneGap P s)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (DerivationLaw.nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (DerivationLaw.nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ≤
            ENNReal.ofReal (C₀ * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂sweepMeasure N
          (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) := by
  obtain ⟨a, b, ha, hsp⟩ :=
    exists_spread_of_orderOneGap_pos hG hPp hPpos hPsub hgap Pm hPm
  have hcyc := not_isAcyclicBelow_of_orderOneGap_pos hG hPp hPpos hPsub hgap
  exact ratioCap_sweep_nodes_of_spread hG hPp hPpos hPsub Pm hPm hcyc C R
    ⟨a, b, ha, fun X hX => (hsp X hX).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩ hδ hδ1 hη

end Skeleton

end PricedGrammars
