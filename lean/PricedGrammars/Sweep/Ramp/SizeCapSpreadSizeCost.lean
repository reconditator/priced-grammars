/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapSpreadSize
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.Sweep.Ramp.RampSweepBaseFacts
import PricedGrammars.Sweep.Ramp.RepeatProjectionPumping
import PricedGrammars.Sweep.Ramp.SizeCapCost
import PricedGrammars.Sweep.Ramp.SizeCapWindowBound
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.SweepMeasureBasics

/-!
# The cost of the sweep at every base of a grammar

The number `sps_h(X)` of `PricedGrammars.CappedRamp.spreadSize` is read from the base alone: the
infimum of the expected size over the laws that have a strictly positive size factor against the
base, so that the base's shares within every size are kept, and put mass at most `h` on the
derivations heavier than `1/X`. On a productive grammar with a cyclic component reachable, the sweep
at a budget `δ` costs `sps` per draw. At every repeat measure the expected size of the stage law at
draw `n` is at least `sps_{δ'}` at a constant times `n`, for every `δ' > δ`; at a repeat measure
with gradient bound `Λ` it is at most a constant times `1 + sps_h` at a constant times `n`, for
every share `h` with `h·Λ < δ`. With `h·Λ = δ` allowed, the count is replaced by its square, which a
logarithm does not see: a base at which the heavy derivations keep exactly the budgeted share still
costs a logarithm.

## Main results

* `PricedGrammars.Skeleton.ratioCap_stageLaws_size_ge_spreadSize`,
  `PricedGrammars.Skeleton.ratioCap_stageLaws_size_le_spreadSize` — the two bounds on the expected
  size of a stage law.
* `PricedGrammars.Skeleton.ratioCap_stageLaws_size_le_spreadSize_zero` — an upper bound at every
  repeat measure, at the share zero.
* `PricedGrammars.Skeleton.ratioCap_stageLaws_size_le_spreadSize_edge` — the upper bound at
  `h·Λ ≤ δ ≤ 1`, at the count `8 (N_{j+1}/δ)²`.
* `PricedGrammars.Skeleton.ratioCap_sweep_nodes_spreadSize` — the expected nodes of the first `n`
  draws, between `(n/2)·sps_{δ'}` and `C₀·n·(1 + sps_h)` at counts of the order of `n`.
* `PricedGrammars.Skeleton.ratioCap_sweep_cost_of_spreadSize_le_log` — a logarithmic `sps_h` with
  `h·Λ ≤ δ` gives logarithmic expected size and `Θ(n ln n)` expected nodes;
  `PricedGrammars.Skeleton.spreadSize_le_log_of_eventually` — a logarithmic expected size at `δ`
  gives a logarithmic `sps_{δ'}` for every `δ' > δ`.
* `PricedGrammars.Skeleton.ratioCap_sweep_cost_of_heavyShare` — logarithmic cost where, for every
  `X`, some size of logarithmic length has its derivations heavier than `1/X` of the size carrying
  at most the share `h`, `h·Λ ≤ δ`.
* `PricedGrammars.Skeleton.exists_size_progression` — sizes in arithmetic progression;
  `PricedGrammars.Skeleton.not_isAcyclicBelow_of_heavyShare`,
  `PricedGrammars.StageClock.eventually_checkpoint_le`,
  `InformationTheory.entropy_and_size_le` — supporting facts.

## Modeling decisions

* **Admissible grammars and bases.** The grammar is productive; the base's rows are proper, strictly
  positive and subcritical, its law the derivation measure `Pm`.
* **The gradient bound** `Λ` is a hypothesis at every history and stage. The exact measure has
  `Λ = 1`; the collision measure has none, and of the bounds here only the lower bound on a stage
  law, its reading back on the base (`PricedGrammars.Skeleton.spreadSize_le_log_of_eventually`) and
  the upper bound at the share zero apply to it.
* **Constants.** In the upper bounds on a stage law the constant depends on the grammar, the start,
  the base and `η` only; elsewhere it is chosen before the clock.

## Scope

* The lower bound reads `sps` at shares above the budget and the upper bound at shares `h` with
  `h·Λ` below it, at counts a constant factor apart. Where `sps_h` jumps in `h` at the budget
  itself, the two bounds differ by the jump, and `ratioCap_stageLaws_size_le_spreadSize_edge` is the
  bound at the budget.
* No bound on the least strength or on the frontier is stated.
* The constants are crude.

## Tags

budgeted sweep, repeat measure, expected size, expected nodes, heavy derivation, logarithmic cost,
ratio cap
-/

@[expose] public section

open Filter MeasureTheory

open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace StageClock

/-- **The checkpoint after a draw is at most four times the count**, for all large counts, on
checkpoints with slack. -/
theorem eventually_checkpoint_le {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n, (N (stageOf N i + 1) : ℝ) ≤ 4 * n := by
  filter_upwards [eventually_ge_atTop (N 1), eventually_ge_atTop ⌈σ⌉₊] with n h1 h2 i hi
  have hσ : σ ≤ n := (Nat.le_ceil σ).trans (by exact_mod_cast h2)
  rcases Nat.eq_zero_or_pos (stageOf N i) with h0 | h0
  · rw [h0]
    have : (N 1 : ℝ) ≤ n := by exact_mod_cast h1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [zero_add]
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, stageOf N i = k + 1 := ⟨stageOf N i - 1, by omega⟩
    obtain ⟨h3, -⟩ := hN.stageOf_eq_succ_iff.1 hk
    have h4 := hN.le_exp_mul_add (k + 1)
    have h5 : (N (k + 1) : ℝ) ≤ n := by exact_mod_cast h3.trans hi.le
    have h6 : Real.exp 1 * N (k + 1) ≤ 3 * n :=
      mul_le_mul (le_of_lt Real.exp_one_lt_three) h5 (Nat.cast_nonneg _) (by norm_num)
    rw [hk]
    linarith

end StageClock

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock CappedRamp Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Sizes in arithmetic progression.** On a productive grammar with a cyclic component reachable
from `s`, some `n₀ + k·ℓ`, `ℓ > 0`, are all sizes of derivations from `s`. -/
theorem exists_size_progression (hG : G.Productive) {s : V} (hcyc : ¬ IsAcyclicBelow G s) :
    ∃ n₀ ℓ : ℕ, 0 < ℓ ∧ ∀ k : ℕ, ∃ τ : G.Derivation s,
      DerivationLaw.nodeCount τ = n₀ + k * ℓ := by
  obtain ⟨S, hS, hSc⟩ : ∃ S ∈ Condensation.downClosure G s, ¬ IsAcyclicComponent G S := by
    simpa [IsAcyclicBelow] using hcyc
  have hreach : Relation.ReflTransGen (Refs G) s S := by
    rcases (mem_downClosure G s S).1 hS with rfl | h
    · exact Relation.ReflTransGen.refl
    · exact h.to_reflTransGen
  obtain ⟨τ₀, x, hx⟩ := exists_node_rule_eq_of_reflTransGen
    (fun S => (G.nonempty_derivation_of_isProductive (hG S)).some) hreach
  have hxc : Condensation.ReachByStep G x.rule x.rule :=
    hx ▸ not_not.1 fun h => hSc ((isAcyclicComponent_iff_not_reach_self G _).2 h)
  obtain ⟨ρ, hρ, hk⟩ := exists_pump_at_node hG τ₀ x hxc
  exact ⟨DerivationLaw.nodeCount τ₀, ρ.size, hρ, fun k => (hk k).imp fun _ h => h.1⟩

section

variable {s : V} {P : G.ProdFun}

/-- **The expected size of the sweep from below, at every base and every repeat measure.** On a
productive grammar, at proper, strictly positive, subcritical rows with a cyclic component reachable
from `s`: at every ratio cap, every repeat measure, every budget `0 < δ < 1`, every tolerance
`η > 0`, every `δ' > δ` and on every slack clock, the law of the draw of index `i` has expected size
at least `sps_{δ'}((δ' − δ) i/(2δ'))`, `sps` the spread size of the base, for all large `i`. -/
theorem ratioCap_stageLaws_size_ge_spreadSize (hG : G.Productive)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) {δ δ' : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδδ : δ < δ')
    {η : ℝ} (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) :
    ∀ᶠ i : ℕ in atTop,
      spreadSize (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount δ'
          ((δ' - δ) / (2 * δ') * i) ≤
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
            Measure (G.Derivation s)) := by
  obtain ⟨-, -, -, t, M, ht, -, hM⟩ := ramp_sweep_base_facts hG hPp hPpos hPsub Pm hPm hcyc
  obtain ⟨c, d, -, hcount⟩ := tsum_indicator_nodeCount_lt_le_exp hPp hPpos hPsub s
  exact (ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ
    hη).eventually_spreadSize_le_lintegral_size hN hδ.le hδ1 ht hM hcount hδδ

omit [Fintype V] [DecidableEq V] in
/-- **From a bound on the relative entropy to one on the expected size**: for `E, I, K` in `[0, ∞]`,
if `E ≤ c·(K + b) + η` and `t·I ≤ E + M` with `t > 0` and `M, c, b, η ≥ 0`, then `E` and `I` are
both at most `(B + (B + M)/t)·(1 + K)`, `B = c + c·b + η`. -/
theorem _root_.InformationTheory.entropy_and_size_le {E I K : ℝ≥0∞} {t M c b η : ℝ} (ht : 0 < t)
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hE : E ≤ ENNReal.ofReal c * (K + ENNReal.ofReal b) + ENNReal.ofReal η)
    (hI : ENNReal.ofReal t * I ≤ E + ENNReal.ofReal M) :
    E ≤ ENNReal.ofReal ((c + c * b + η) + ((c + c * b + η) + M) / t) * (1 + K) ∧
      I ≤ ENNReal.ofReal ((c + c * b + η) + ((c + c * b + η) + M) / t) * (1 + K) := by
  set d : ℝ := c + c * b + η with hd
  have hd0 : 0 ≤ d := by positivity
  have hEd : E ≤ ENNReal.ofReal d * (1 + K) := by
    refine hE.trans ?_
    have h1 : ENNReal.ofReal d = ENNReal.ofReal c + ENNReal.ofReal c * ENNReal.ofReal b +
        ENNReal.ofReal η := by
      rw [hd, ENNReal.ofReal_add (by positivity) hη, ENNReal.ofReal_add hc (by positivity),
        ENNReal.ofReal_mul hc]
    have h2 : ENNReal.ofReal d * 1 + ENNReal.ofReal c * K ≤ ENNReal.ofReal d * (1 + K) := by
      rw [mul_add]
      gcongr
      rw [hd]
      nlinarith [mul_nonneg hc hb]
    refine le_trans ?_ h2
    rw [h1, mul_one, mul_add]
    calc ENNReal.ofReal c * K + ENNReal.ofReal c * ENNReal.ofReal b + ENNReal.ofReal η
        ≤ ENNReal.ofReal c + (ENNReal.ofReal c * K + ENNReal.ofReal c * ENNReal.ofReal b +
            ENNReal.ofReal η) := le_add_self
      _ = _ := by ring
  refine ⟨hEd.trans ?_, ?_⟩
  · gcongr
    have : 0 ≤ (d + M) / t := by positivity
    linarith
  · have h1 : ENNReal.ofReal t * I ≤ ENNReal.ofReal (d + M) * (1 + K) := by
      refine hI.trans ?_
      rw [ENNReal.ofReal_add hd0 hM, add_mul]
      exact add_le_add hEd (le_mul_of_one_le_right' le_self_add)
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ht).ne')
      (Or.inl ENNReal.ofReal_ne_top), ENNReal.mul_div_right_comm,
      ← ENNReal.ofReal_div_of_pos ht] at h1
    refine h1.trans ?_
    gcongr
    linarith

/-- **The expected size of the sweep from above, below the edge.** On a productive grammar, at
proper, strictly positive, subcritical rows with a cyclic component reachable from `s`, for every
tolerance `η > 0` there is one constant `C₀` such that at every ratio cap, every repeat measure
whose gradient bound is at most `Λ` at every history and stage, every budget `δ > 0`, every share
`h ≥ 0` with `h·Λ < δ` and on every slack clock, the law of stage `j` has relative entropy from the
base and expected size at most `C₀·(1 + sps_h(N_{j+1}/(δ − h·Λ)))`, `sps` the spread size of the
base. -/
theorem ratioCap_stageLaws_size_le_spreadSize (hG : G.Productive)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (C : CappedRamp.RatioCap.{0} (G.Derivation s))
      (R : RepeatMeasure (G.Derivation s)) (Λ : ℝ),
      (∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ Λ) →
      ∀ δ h : ℝ, 0 < δ → 0 ≤ h → h * Λ < δ →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ j : ℕ,
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
              Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal C₀ * (1 + spreadSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount h (N (j + 1) / (δ - h * Λ))) ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal C₀ * (1 + spreadSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount h (N (j + 1) / (δ - h * Λ))) := by
  obtain ⟨hP, -, ⟨c, hc, hfl⟩, t, M, ht, hM0, hM⟩ :=
    ramp_sweep_base_facts hG hPp hPpos hPsub Pm hPm hcyc
  have hfl' : ∀ τ, -Real.log ((Pm : Measure (G.Derivation s)) {τ}).toReal ≤
      (c + 1) * DerivationLaw.nodeCount τ := fun τ => by
    have := hfl τ
    have h0 : (0 : ℝ) ≤ DerivationLaw.nodeCount τ := Nat.cast_nonneg _
    linarith
  refine ⟨_, ?_, fun C R Λ hΛ δ h hδ hh hhΛ N σ hN j => InformationTheory.entropy_and_size_le
    (c := c + 1) (b := 1) ht hM0 (by positivity) zero_le_one hη.le ?_
    (InformationTheory.ofReal_mul_lintegral_size_le (Pm : Measure (G.Derivation s)) _
      DerivationLaw.nodeCount ht hM)⟩
  · positivity
  · rw [ENNReal.ofReal_one]
    exact (ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ
      hη).discreteRelEntropy_le_spreadSize hP hN j (by positivity) hfl' (hΛ _ _) hh hhΛ

/-- **The expected size of the sweep from above, at every repeat measure.** On a productive grammar,
at proper, strictly positive, subcritical rows with a cyclic component reachable from `s`, for every
tolerance `η > 0` there is one constant `C₀` such that at every ratio cap, every repeat measure,
with no hypothesis on its gradient bound, every budget `δ > 0` and on every slack clock, the
relative entropy from the base and the expected size of the law of stage `j` are at most
`C₀·(1 + sps_0(N_{j+1}/δ))`, `sps_0(X)` the spread size of the base at the share zero, the least
expected size of a law of the size family none of whose derivations is heavier than `1/X`. -/
theorem ratioCap_stageLaws_size_le_spreadSize_zero (hG : G.Productive)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (C : CappedRamp.RatioCap.{0} (G.Derivation s))
      (R : RepeatMeasure (G.Derivation s)) (δ : ℝ), 0 < δ →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ j : ℕ,
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
              Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal C₀ * (1 + spreadSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount 0 (N (j + 1) / δ)) ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal C₀ * (1 + spreadSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount 0 (N (j + 1) / δ)) := by
  obtain ⟨hP, -, ⟨c, hc, hfl⟩, t, M, ht, hM0, hM⟩ :=
    ramp_sweep_base_facts hG hPp hPpos hPsub Pm hPm hcyc
  have hfl' : ∀ τ, -Real.log ((Pm : Measure (G.Derivation s)) {τ}).toReal ≤
      (c + 1) * DerivationLaw.nodeCount τ := fun τ => by
    have := hfl τ
    have h0 : (0 : ℝ) ≤ DerivationLaw.nodeCount τ := Nat.cast_nonneg _
    linarith
  refine ⟨_, ?_, fun C R δ hδ N σ hN j => InformationTheory.entropy_and_size_le
    (c := c + 1) (b := 1) ht hM0 (by positivity) zero_le_one hη.le ?_
    (InformationTheory.ofReal_mul_lintegral_size_le (Pm : Measure (G.Derivation s)) _
      DerivationLaw.nodeCount ht hM)⟩
  · positivity
  · have h := (ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ
      hη).discreteRelEntropy_le_spreadSize hP hN j (by positivity) hfl' le_rfl le_rfl
        (by rwa [zero_mul])
    rwa [zero_mul, sub_zero, ← ENNReal.ofReal_one] at h

/-- **The expected size of the sweep from above, the edge included.** On a productive grammar, at
proper, strictly positive, subcritical rows with a cyclic component reachable from `s`, for every
tolerance `η > 0` there is one constant `C₀` such that at every ratio cap, every repeat measure
whose gradient bound is at most `Λ` at every history and stage, every budget `0 < δ ≤ 1`, every
share `h ≥ 0` with `h·Λ ≤ δ` and on every slack clock, the relative entropy from the base and the
expected size of the law of stage `j` are at most `C₀·(1 + sps_h(8 (N_{j+1}/δ)²))`, `sps` the spread
size of the base. -/
theorem ratioCap_stageLaws_size_le_spreadSize_edge (hG : G.Productive)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (C : CappedRamp.RatioCap.{0} (G.Derivation s))
      (R : RepeatMeasure (G.Derivation s)) (Λ : ℝ),
      (∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ Λ) →
      ∀ δ h : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ h → h * Λ ≤ δ →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ j : ℕ,
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
              Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal C₀ * (1 + spreadSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount h (8 * (N (j + 1) / δ) ^ 2)) ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal C₀ * (1 + spreadSize (Pm : Measure (G.Derivation s))
            DerivationLaw.nodeCount h (8 * (N (j + 1) / δ) ^ 2)) := by
  obtain ⟨hP, -, ⟨c, hc, hfl⟩, t, M, ht, hM0, hM⟩ :=
    ramp_sweep_base_facts hG hPp hPpos hPsub Pm hPm hcyc
  obtain ⟨n₀, ℓ, hℓ, hsizes⟩ := exists_size_progression hG hcyc
  have hsz : ∀ k : ℕ, (Pm : Measure (G.Derivation s))
      (DerivationLaw.nodeCount ⁻¹' {n₀ + k * ℓ}) ≠ 0 := fun k => by
    obtain ⟨τ, hτ⟩ := hsizes k
    exact fun h0 => hP τ (measure_mono_null (Set.singleton_subset_iff.2 hτ) h0)
  have hfl' : ∀ τ, -Real.log ((Pm : Measure (G.Derivation s)) {τ}).toReal ≤
      (c + 1) * DerivationLaw.nodeCount τ := fun τ => by
    have := hfl τ
    have h0 : (0 : ℝ) ≤ DerivationLaw.nodeCount τ := Nat.cast_nonneg _
    linarith
  refine ⟨_, ?_, fun C R Λ hΛ δ h hδ hδ1 hh hhΛ N σ hN j => InformationTheory.entropy_and_size_le
    (c := c + 1) (b := 1 + (n₀ + 2 * ℓ : ℕ)) ht hM0 (by positivity) (by positivity) hη.le ?_
    (InformationTheory.ofReal_mul_lintegral_size_le (Pm : Measure (G.Derivation s)) _
      DerivationLaw.nodeCount ht hM)⟩
  · positivity
  · rw [ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _), ENNReal.ofReal_one,
      ENNReal.ofReal_natCast, ← add_assoc]
    exact (ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ
      hη).discreteRelEntropy_le_spreadSize_edge hP hN j (by positivity) hfl' hℓ hsz (hΛ _ _) hh hδ
        hδ1 hhΛ

/-- **The expected nodes of the sweep, at every base.** On a productive grammar, at proper, strictly
positive, subcritical rows with a cyclic component reachable from `s`, at every ratio cap, a repeat
measure whose gradient bound is at most `Λ` at every history and stage, a budget `δ ∈ (0, 1)` and a
tolerance `η > 0`: for `δ' > δ` and a share `h ≥ 0` with `h·Λ < δ`, there is `C₀ > 0`, chosen before
the clock, such that on every slack clock the expected number of production applications of the
first `n` draws lies, for all large `n`, between `(n/2)·sps_{δ'}((δ' − δ) n/(4δ') − 1)` and
`C₀·n·(1 + sps_h(4n/(δ − h·Λ)))`, `sps` the spread size of the base. For the law of a single draw
the lower bound holds at every repeat measure (`ratioCap_stageLaws_size_ge_spreadSize`). -/
theorem ratioCap_sweep_nodes_spreadSize (hG : G.Productive)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) {Λ : ℝ}
    (hΛ : ∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ Λ)
    {δ δ' h : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδδ : δ < δ') (hh : 0 ≤ h) (hhΛ : h * Λ < δ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (n / 2) * spreadSize (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount δ'
          ((δ' - δ) / (4 * δ') * n - 1) ≤
        ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n, (DerivationLaw.nodeCount (ω i) : ℝ))
          ∂sweepMeasure N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ∧
      ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n, (DerivationLaw.nodeCount (ω i) : ℝ))
          ∂sweepMeasure N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) ≤
        ENNReal.ofReal (C₀ * n) * (1 + spreadSize (Pm : Measure (G.Derivation s))
          DerivationLaw.nodeCount h (4 * n / (δ - h * Λ))) := by
  obtain ⟨C₀, hC₀, hup⟩ :=
    ratioCap_stageLaws_size_le_spreadSize hG hPp hPpos hPsub Pm hPm hcyc hη
  refine ⟨C₀, hC₀, fun N σ hN => ?_⟩
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (ratioCap_stageLaws_size_ge_spreadSize hG hPp hPpos hPsub
    Pm hPm hcyc C R hδ hδ1 hδδ hη hN)
  have hd : 0 < δ - h * Λ := sub_pos.2 hhΛ
  have hδ' : 0 < δ' := hδ.trans hδδ
  filter_upwards [eventually_checkpoint_le hN, eventually_ge_atTop (2 * i₀ + 2)] with n hn hn0
  rw [lintegral_ofReal_sum_size_sweepMeasure]
  constructor
  · have hcard : (n : ℝ) / 2 ≤ ((Finset.Ico (n / 2) n).card : ℕ) := by
      rw [Nat.card_Ico, Nat.cast_sub (Nat.div_le_self n 2)]
      have : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast (Nat.div_mul_le_self n 2)
      linarith
    calc _ ≤ ∑ _i ∈ Finset.Ico (n / 2) n, spreadSize (Pm : Measure (G.Derivation s))
          DerivationLaw.nodeCount δ' ((δ' - δ) / (4 * δ') * n - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
          gcongr
      _ ≤ ∑ i ∈ Finset.Ico (n / 2) n, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
            Measure (G.Derivation s)) := Finset.sum_le_sum fun i hi => by
          obtain ⟨hi1, -⟩ := Finset.mem_Ico.1 hi
          refine (spreadSize_mono _ _ le_rfl ?_).trans (hi₀ i (by omega))
          have h1 : (n : ℝ) ≤ 2 * i + 1 := by exact_mod_cast (by omega : n ≤ 2 * i + 1)
          have h2 : 0 ≤ (δ' - δ) / (4 * δ') := by have := sub_pos.2 hδδ; positivity
          have h3 : (δ' - δ) / (4 * δ') ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          have h4 : (δ' - δ) / (2 * δ') * i = (δ' - δ) / (4 * δ') * (2 * i) := by
            field_simp; ring
          have h5 := mul_le_mul_of_nonneg_left h1 h2
          linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset fun i hi =>
          Finset.mem_range.2 (Finset.mem_Ico.1 hi).2
  · calc _ ≤ ∑ _i ∈ Finset.range n, ENNReal.ofReal C₀ * (1 + spreadSize
          (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount h (4 * n / (δ - h * Λ))) :=
          Finset.sum_le_sum fun i hi => by
            refine (hup C R Λ hΛ δ h hδ hh hhΛ N σ hN (stageOf N i)).2.trans ?_
            gcongr
            refine spreadSize_mono _ _ le_rfl ?_
            have := hn i (Finset.mem_range.1 hi)
            gcongr
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul hC₀.le,
            ENNReal.ofReal_natCast]
          ring

/-- **Logarithmic cost up to the edge.** On a productive grammar, at proper, strictly positive,
subcritical rows with a cyclic component reachable from `s`, at every ratio cap, a repeat measure
whose gradient bound is at most `Λ` at every history and stage, a budget `δ ∈ (0, 1)`, a tolerance
`η > 0` and a share `h ≥ 0` with `h·Λ ≤ δ`: if the spread size `sps_h(X)` of the base is at most
`a ln X + b` for some `a`, `b` and every `X ≥ 1`, there are `c, C₀ > 0`, chosen before the clock,
such that on every clock `N` with slack `σ` every stage law used by the draws below `n` has relative
entropy from the base and expected size at most `C₀ ln n` for all large `n`; and the expected number
of production applications of the first `n` draws is between `c·n ln n` and `C₀·n ln n` for all
large `n`, for at least `(1 − δ)(n − σ)/e` expected distinct derivations at every `n ≥ N 1`. -/
theorem ratioCap_sweep_cost_of_spreadSize_le_log (hG : G.Productive)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) {Λ : ℝ}
    (hΛ : ∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ Λ)
    {δ h : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hhΛ : h * Λ ≤ δ) {η : ℝ} (hη : 0 < η)
    (hlog : ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → spreadSize (Pm : Measure (G.Derivation s))
      DerivationLaw.nodeCount h X ≤ ENNReal.ofReal (a * Real.log X + b)) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤ ENNReal.ofReal (C₀ * Real.log n) ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) ≤ ENNReal.ofReal (C₀ * Real.log n)) ∧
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
  obtain ⟨a, b, hab⟩ := hlog
  obtain ⟨C₀, hC₀, hup⟩ :=
    ratioCap_stageLaws_size_le_spreadSize_edge hG hPp hPpos hPsub Pm hPm hcyc hη
  set A : ℝ := C₀ * (2 * a) with hA
  set B : ℝ := C₀ * (1 + |a * Real.log (8 / δ ^ 2) + b|) with hB
  have hmain : ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ j : ℕ,
      ENNReal.ofReal C₀ * (1 + spreadSize (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount h
        (8 * (N (j + 1) / δ) ^ 2)) ≤
        ENNReal.ofReal (|A| * Real.log (N (j + 1)) + B) := fun N σ hN j => by
    have hN1 : (1 : ℝ) ≤ N (j + 1) := by exact_mod_cast hN.one_le (j + 1)
    have hNδ : 1 ≤ N (j + 1) / δ := by rw [le_div_iff₀ hδ]; linarith
    have hX1 : 1 ≤ 8 * (N (j + 1) / δ) ^ 2 := by nlinarith
    have hlogN : 0 ≤ Real.log (N (j + 1)) := Real.log_nonneg hN1
    have hlogX : a * Real.log (8 * (N (j + 1) / δ) ^ 2) + b =
        2 * a * Real.log (N (j + 1)) + (a * Real.log (8 / δ ^ 2) + b) := by
      rw [show 8 * ((N (j + 1) : ℝ) / δ) ^ 2 = (N (j + 1) : ℝ) ^ 2 * (8 / δ ^ 2) by
        field_simp, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    have h1 : a * Real.log (8 * (N (j + 1) / δ) ^ 2) + b ≤
        |2 * a| * Real.log (N (j + 1)) + |a * Real.log (8 / δ ^ 2) + b| := by
      rw [hlogX]
      gcongr
      · exact le_abs_self _
      · exact le_abs_self _
    calc _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal 1 + ENNReal.ofReal
          (|2 * a| * Real.log (N (j + 1)) + |a * Real.log (8 / δ ^ 2) + b|)) := by
          rw [ENNReal.ofReal_one]
          gcongr
          exact (hab _ hX1).trans (ENNReal.ofReal_le_ofReal h1)
      _ = _ := by
          rw [← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul hC₀.le, hA, hB,
            abs_mul C₀, abs_of_pos hC₀]
          ring_nf
  have hfirst : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤ ENNReal.ofReal (C₁ * Real.log n) ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) ≤ ENNReal.ofReal (C₁ * Real.log n) := by
    refine ⟨2 * |(|A|)| + |B| + 1, by positivity, fun N σ hN => ?_⟩
    filter_upwards [eventually_affine_log_checkpoint_le hN |A| B] with n hn i hi
    obtain ⟨h1, h2⟩ := hup C R Λ hΛ δ h hδ hδ1.le hh hhΛ N σ hN (stageOf N i)
    have key := (hmain N σ hN (stageOf N i)).trans (ENNReal.ofReal_le_ofReal (hn i hi))
    exact ⟨h1.trans key, h2.trans key⟩
  refine ⟨hfirst, ratioCap_sweep_nodes_of_log_upper hG hPp hPpos hPsub Pm hPm hcyc C R hδ hδ1 hη ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := hfirst
  exact ⟨C₁, hC₁, fun N σ hN => (h1 N σ hN).mono fun n hn i hi => (hn i hi).2⟩

/-- **A logarithmic cost reads back on the base.** On a productive grammar, at proper, strictly
positive, subcritical rows with a cyclic component reachable from `s`, at any ratio cap, any repeat
measure, a budget `δ ∈ (0, 1)`, a tolerance `η > 0` and one slack clock: if the law of the draw of
index `i` has expected size at most `A ln i` for all large `i`, then at every share `δ' > δ` there
are `a`, `b` such that the spread size `sps_{δ'}(X)` of the base is at most `a ln X + b` for every
`X ≥ 1`. -/
theorem spreadSize_le_log_of_eventually (hG : G.Productive)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) {δ δ' : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδδ : δ < δ')
    {η : ℝ} (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {A : ℝ}
    (hlog : ∀ᶠ i : ℕ in atTop, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
      ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
        Measure (G.Derivation s)) ≤ ENNReal.ofReal (A * Real.log i)) :
    ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → spreadSize (Pm : Measure (G.Derivation s))
      DerivationLaw.nodeCount δ' X ≤ ENNReal.ofReal (a * Real.log X + b) := by
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hlog.and (ratioCap_stageLaws_size_ge_spreadSize hG hPp
    hPpos hPsub Pm hPm hcyc C R hδ hδ1 hδδ hη hN))
  set c : ℝ := (δ' - δ) / (2 * δ') with hc
  have hc0 : 0 < c := by have := sub_pos.2 hδδ; have := hδ.trans hδδ; positivity
  refine ⟨|A|, |A| * Real.log (1 / c + 1 + i₀ + 1), fun X hX => ?_⟩
  set i : ℕ := ⌈X / c⌉₊ + i₀ + 1 with hi
  obtain ⟨h1, h2⟩ := hi₀ i (by omega)
  have hiX : X ≤ c * i := by
    have h3 := Nat.le_ceil (X / c)
    rw [div_le_iff₀ hc0] at h3
    have h4 : ((⌈X / c⌉₊ : ℕ) : ℝ) ≤ i := by exact_mod_cast (by omega : ⌈X / c⌉₊ ≤ i)
    nlinarith
  refine (spreadSize_mono _ _ le_rfl hiX).trans (h2.trans (h1.trans (ENNReal.ofReal_le_ofReal ?_)))
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  have hile : (i : ℝ) ≤ X * (1 / c + 1 + i₀ + 1) := by
    have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ X / c)).le
    have h5 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    rw [hi]
    push_cast
    calc (⌈X / c⌉₊ : ℝ) + i₀ + 1 ≤ X / c + 1 + i₀ + 1 := by linarith
      _ ≤ X * (1 / c) + X * 1 + X * i₀ + X * 1 := by
          rw [mul_one_div]
          nlinarith
      _ = _ := by ring
  calc A * Real.log i ≤ |A| * Real.log i :=
        mul_le_mul_of_nonneg_right (le_abs_self A) (Real.log_nonneg hi1)
    _ ≤ |A| * Real.log (X * (1 / c + 1 + i₀ + 1)) := by gcongr
    _ = _ := by rw [Real.log_mul (by positivity) (by positivity)]; ring

/-- **Sizes whose heavy derivations keep at most a share below one give a cyclic component.** Let a
law charge every derivation from `s`, and let `h < 1` be such that for every `X ≥ 1` some size of
positive mass has its derivations heavier than `1/X` of the size's mass carrying at most the share
`h` of it. Then the rules reachable from `s` do not all lie in acyclic components. -/
theorem not_isAcyclicBelow_of_heavyShare {Pm : ProbabilityMeasure (G.Derivation s)}
    (hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0) {h : ℝ} (hh1 : h < 1)
    (hsp : ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n ∧
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) <
            ENNReal.ofReal X * (Pm : Measure (G.Derivation s)) {τ}} ≤
        ENNReal.ofReal h * (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n})) :
    ¬ IsAcyclicBelow G s := by
  intro hac
  have hfin : Finite (G.Derivation s) :=
    DerivationCount.finite_derivation_of_acyclicBelow fun S hS =>
      hac S ((Condensation.mem_downClosure G s S).2
        ((Skeleton.mem_downClosure_singleton_iff G s S).1 hS))
  have : Nonempty (G.Derivation s) :=
    nonempty_of_isProbabilityMeasure (Pm : Measure (G.Derivation s))
  obtain ⟨τ₀, hτ₀⟩ := Finite.exists_min fun τ => (Pm : Measure (G.Derivation s)) {τ}
  set q : ℝ := ((Pm : Measure (G.Derivation s)) {τ₀}).toReal with hq
  have hq0 : 0 < q := ENNReal.toReal_pos (hP τ₀) (measure_ne_top _ _)
  have hq1 : q ≤ 1 := RepeatMeasure.toReal_measure_singleton_le_one _ _
  obtain ⟨n, hn0, hH⟩ := hsp (2 / q) (by rw [le_div_iff₀ hq0]; linarith)
  have hall : {τ : G.Derivation s | DerivationLaw.nodeCount τ = n ∧
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) <
        ENNReal.ofReal (2 / q) * (Pm : Measure (G.Derivation s)) {τ}} =
      DerivationLaw.nodeCount ⁻¹' {n} := by
    ext τ
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    calc (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≤ 1 := prob_le_one
      _ < ENNReal.ofReal 2 := by simp
      _ = ENNReal.ofReal (2 / q) * (Pm : Measure (G.Derivation s)) {τ₀} := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (Pm : Measure (G.Derivation s)) {τ₀}), ← hq,
            ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hq0.ne']
      _ ≤ _ := mul_le_mul' le_rfl (hτ₀ τ)
  rw [hall] at hH
  refine absurd hH (not_le.2 ?_)
  calc _ < 1 * (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) :=
        (ENNReal.mul_lt_mul_iff_left hn0 (measure_ne_top _ _)).2 (by
          rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hh1)
    _ = _ := one_mul _

/-- **Logarithmic cost read from single sizes, the edge included.** On a productive grammar, at
proper, strictly positive, subcritical rows, at every ratio cap, a repeat measure whose gradient
bound is at most `Λ` at every history and stage, a budget `δ ∈ (0, 1)`, a tolerance `η > 0` and a
share `h ≥ 0` with `h·Λ ≤ δ`: if, for some `a` and `b`, for every `X ≥ 1` some size `n ≤ a ln X + b`
of positive mass has its derivations heavier than `1/X` of the size's mass carrying at most the
share `h` of it, then there are `c, C₀ > 0`, chosen before the clock, such that on every clock `N`
with slack `σ` every stage law used by the draws below `n` has relative entropy from the base and
expected size at most `C₀ ln n` for all large `n`; and the expected number of production
applications of the first `n` draws is between `c·n ln n` and `C₀·n ln n` for all large `n`, for at
least `(1 − δ)(n − σ)/e` expected distinct derivations at every `n ≥ N 1`. The heavy derivations may
change with `X`. -/
theorem ratioCap_sweep_cost_of_heavyShare (hG : G.Productive)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s)) {Λ : ℝ}
    (hΛ : ∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ Λ)
    {δ h : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hh : 0 ≤ h) (hhΛ : h * Λ ≤ δ) {η : ℝ} (hη : 0 < η)
    (hsp : ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
      (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n ∧
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) <
            ENNReal.ofReal X * (Pm : Measure (G.Derivation s)) {τ}} ≤
        ENNReal.ofReal h * (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ∧
      (n : ℝ) ≤ a * Real.log X + b) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤ ENNReal.ofReal (C₀ * Real.log n) ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) ≤ ENNReal.ofReal (C₀ * Real.log n)) ∧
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
  have hcyc : ¬ IsAcyclicBelow G s :=
    not_isAcyclicBelow_of_heavyShare hP (h := h) (by nlinarith) fun X hX => by
      obtain ⟨n, h1, h2, -⟩ := hsp X hX
      exact ⟨n, h1, h2⟩
  obtain ⟨-, -, -, t, M, ht, hM0, hM⟩ := ramp_sweep_base_facts hG hPp hPpos hPsub Pm hPm hcyc
  -- the base's expected size is finite
  have hE : ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(Pm : Measure (G.Derivation s)) ≠ ⊤ := by
    have h1 := (InformationTheory.ofReal_mul_lintegral_size_le (Pm : Measure (G.Derivation s))
      (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount ht hM)
    rw [InformationTheory.discreteRelEntropy, InformationTheory.discDiv_self_eq_zero, zero_add,
      mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ht).ne')
        (Or.inl ENNReal.ofReal_ne_top)] at h1
    exact ne_top_of_le_ne_top (ENNReal.div_ne_top ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.2 ht).ne') h1
  set E := ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(Pm : Measure (G.Derivation s)) with hEd
  refine ratioCap_sweep_cost_of_spreadSize_le_log hG hPp hPpos hPsub Pm hPm hcyc C R hΛ hδ hδ1 hh
    hhΛ hη ⟨a, b + E.toReal, fun X hX => ?_⟩
  obtain ⟨n, h1, h2, h3⟩ := hsp X hX
  refine (spreadSize_le_of_size (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount hX h1
    h2).trans ?_
  rw [← hEd, ← ENNReal.ofReal_toReal hE, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_add (Nat.cast_nonneg _) ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end

end Skeleton

end PricedGrammars

end
