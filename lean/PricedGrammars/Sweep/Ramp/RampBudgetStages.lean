/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.RampRepeatPenalty
public import PricedGrammars.Sweep.Ramp.RepeatDensityRatio
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The repeat budget of a stage over a repeat measure, and the ingredients of its certificate

A run draws in stages at checkpoints `N_0 < N_1 < ⋯`; stage `j` ends at the count `N (j + 1)`. A
repeat measure `ℛ` (`RepeatMeasure`) reads the run's repeats. Given a base law `P` on a countable
set of outcomes, a size map `sz` (for derivations, the node count), a repeat budget `δ` and a
truncation tolerance `η`, each stage's law is chosen against the stages before it: in the family of
`P` truncated at a level `J` (factors constant from size `J` on), the least strength `λ(J)` at which
the ramp over `ℛ` keeps the reading `ℛ(N; ·)` of the run within `δ`. The *frontier* is the least
`J ≥ 1` at which the budget is attainable, the least strength and the sharp certificate there are
finite, and the truncation gap `g_J(λ(J), ς^c_J(λ(J)))` read at the sharp tail-staleness certificate
`ς^c_J` is within `η`; when no level qualifies, the least-reading projection onto the closure of the
family.

This module defines the ingredients; the sharp certificate, the gap of a stage, the qualifying
levels, the frontier and the stage laws are defined once at any ratio cap, and named at the cap
`κ^cap_J` of this module, in `PricedGrammars.Sweep.Ramp.SizeCapStages`.

The sharp certificate is built from the base's strata at orders one and two (`p_n = P(|τ| = n)`,
`S_n(2) = Σ_{|τ| = n} P(τ)²`), the history's staleness at mass zero (`h_n`), the size law of the
truncated ramp below the level, and the history's density ratios at or beyond the level.

## Main definitions

* `Ramp.IsBudgetAttainable P sz J R F m δ` — some member of the family truncated at `J`
  has reading at most `δ`.
* `Ramp.truncatedProjection P sz J R F m λ` — the ramp `Q_{λ,J}` over the family
  truncated at `J`.
* `Ramp.leastStrength P sz J R F m δ` — the least strength `λ(J)` meeting the budget, in
  `ℝ≥0∞` (`⊤` when no finite strength does).
* `Ramp.sizeCollision`, `collisionTail`, `sizeCollisionRate` — `S_n(2)`,
  `Σ_{n ≥ J} S_n(2)` and `π_n = S_n(2)/p_n`.
* `Ramp.historyStaleness` — `h_n`, the history's staleness of the size `n` at mass `0`.
* `Ramp.belowLevelLaw`, `belowLevelEntropy` — the size law `q′` of the truncated ramp
  conditioned below the level, and `KL(q′ ‖ P) = Σ_{n<J} q′_n ln(q′_n/p_n)`.
* `Ramp.rampRatioBound` — `κ_J(λ)`, the supremum of a feasible set of ratios;
  `Ramp.rampRatioCap` — `κ^cap_J(λ) = min(e^{λΛ}, κ_J(λ))`.
* `Ramp.tailDensityRatio` — `sup_{|τ| ≥ J} μ(τ)/P(τ)`.
* `Ramp.crudeTailBound` — the crude tail bound
  `(N − 1)·max(e^{λΛ}, max_k K(μ_k))·(1 − Σ_{n<J} p_n)`.
* `Ramp.sharpGap` — `2λt + λ·min(2Λ(e^{2λt} − 1), c(e^{2λt} − 1)²)`.
* `Ramp.stalenessRoot` — the root of `s = h + a e^{−λ s}`;
  `Ramp.rootPotential` — `Ψ_J(λ, x)` from upper brackets of `h_n` and `π_n`.

## Main results

* `Ramp.leastStrength_eq`, `Ramp.leastStrength_le` — the least strength unfolded, and at most every
  strength meeting the budget.
* `Ramp.reading_earlierStages_eq_runReading` — at checkpoints with slack, the reading a
  stage law is chosen by is the run's reading `ℛ(N (j + 1))` of its first `N (j + 1)` draws.
* `Ramp.sizeCollision_le`, `Ramp.sizeCollisionRate_le_one`,
  `Ramp.collisionTail_le_one` — for a probability base on countable outcomes,
  `S_n(2) ≤ p_n`, `π_n ≤ 1` and `Σ_{n ≥ J} S_n(2) ≤ 1`.
* `Ramp.historyStaleness_le_bound` — `h_n ≤ Λ` (finite base, probability laws in the
  history, countable outcomes).
* `Ramp.belowLevelLaw_nonneg`, `Ramp.sum_belowLevelLaw` — `q′_n ≥ 0`, and
  `Σ_{n<J} q′_n = 1` when the truncated ramp charges the sizes below `J`.
* `Ramp.rampRatioBound_of_eq_zero`, `Ramp.rampRatioCap_le` — `κ_J(λ) = ⊤` when
  the truncated ramp gives the sizes below `J` no mass, and `κ^cap_J(λ) ≤ e^{λΛ}`.
* `Ramp.tailDensityRatio_le_maxDensityRatio` — the density ratio at or beyond the level is at most
  the largest density ratio.
* `Ramp.crudeTailBound_ne_top` — the crude tail bound is finite when the history's laws
  have finite largest density ratios.
* `Ramp.sharpGap_zero_left`, `Ramp.sharpGap_zero_right`, `Ramp.sharpGap_nonneg`,
  `Ramp.sharpGap_arms_mono`, `Ramp.monotoneOn_sharpGap`, `Ramp.sharpGap_le_of_le` — the gap vanishes
  at zero strength or zero staleness, and at nonnegative `λ`, `Λ`, `c` and nonnegative staleness it
  is nonnegative, nondecreasing in the staleness and nondecreasing in the strength.

## Modeling decisions

* **Generic in the repeat measure.** Every object takes the repeat measure `R` as an argument;
  the budget is read on the measure's reading `ℛ(N; Q)` (`RepeatMeasure.reading`), the ramp is
  `Ramp.minimizer` over the truncated family, the gradient bound `Λ` of a stage is
  `RepeatMeasure.bound`, and the fallback is `Ramp.leastReadingProjection`.
* **The crude bound qualifies nothing.** The levels qualify by the sharp certificate; the coarser
  `crudeTailBound` is named only for comparison.
* **Histories at or beyond the level through density ratios.** The sharp certificate reads, for each
  history law, `sup_{|τ| ≥ J} μ(τ)/P(τ)` (`tailDensityRatio`); for a history law in the size family
  this is the largest factor over the sizes `≥ J` that occur, divided by the normaliser.
* **`κ_J` as a supremum.** `rampRatioBound` is the supremum, in `ℝ≥0∞`, of the `x ≥ 1` admitting
  reals `s_n ∈ [0, h_n + (m − 1)π_n x e^{−λ s_n}]` (`n < J`) with
  `ln x ≤ KL(q′ ‖ P) + λ Σ_{n<J} q′_n s_n`; it is `⊤` when the truncated ramp gives no mass to
  the sizes below `J` (for a member of the family, exactly when the base gives none), and `⊤`
  also when the feasible set is unbounded. `κ^cap_J = min(e^{λΛ}, κ_J)` is always finite.
* **The history's staleness at mass zero.** `historyStaleness` is `Ramp.staleness` at
  the zero candidate law, so each outcome's gradient is read at mass `0`.
* **Values.** Masses, strata, ratios and tail bounds are in `ℝ≥0∞`; the conditioned law, the
  entropy, the gap and the root are real. JUNK VALUES: `belowLevelLaw` is `0` when the truncated
  ramp gives no mass below the level; `sizeCollisionRate` is `0` on a size of zero base mass;
  `stalenessRoot h a λ` is `0` when its defining set is empty or unbounded below (it is not, for
  `h, a, λ ≥ 0`).
* **The strength in `ℝ≥0∞`.** `leastStrength` is an infimum in `ℝ≥0∞`, so an unattainable budget
  gives `⊤`, never the strength `0`.
* **Stages read the clock.** The history of stage `j` is
  `StageClock.earlierStages N law j`, the stage's own draws are
  `StageClock.stageDrawCount N (N (j + 1)) j`; stage `0` has the empty history.
* **Laws named by properties, drawn from draw laws.** No object here edits a probability,
  reweights or tilts a row or a derivation law, or steers a generator by one. Each stage law is
  NAMED by its extremal property; a generator draws it from the draw law of the node counter's
  conditional rows at the frontier (`Skeleton.stage_drawLaw_theory`; the least-reading
  projection is read on the counter skeleton masked to the classes of positive mass,
  `Skeleton.maskedCounterLaw_theory_of_measure`); no share vector is formed.

## Scope

Objects, definitional lemmas and elementary bounds only. Nothing here proves that the budget is
attainable, that the least strength is attained, that a level qualifies, that the minimisers or
the least-reading projection exist, that `κ^cap_J(λ)` bounds the ramp's density ratio, that the
truncation gap bounds the loss of truncating, that `stalenessRoot` solves its
equation, or that `rootPotential` certifies `κ_J`: these are theorems about the certificate, not
proved here. The identity between a stage's reading and the run's is
proved at checkpoints with slack only: the repeat-measure interface does not make a stage with no
draw invisible to the gradient, so for arbitrary checkpoints the two readings are not identified.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

repeat measure, repeat budget, penalised projection, truncation, frontier certificate, stage clock
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] {κ : Type*}

/-! ### The budget and the least strength -/

/-- **The repeat budget `δ` is attainable in the family truncated at `J`**: some member `Q` of the
class-invariant family of `P` over `truncatedSize sz J`, drawn `m` times after the history `F`,
gives the run a reading `ℛ(N; Q)` at most `δ`. -/
def IsBudgetAttainable (P : Measure T) (sz : T → ℕ) (J : ℕ∞) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (δ : ℝ) : Prop :=
  ∃ Q, ClassInvariantLaw.IsMember P (truncatedSize sz J) Q ∧ R.reading F Q m ≤ δ

/-- **The truncated ramp `Q_{λ,J}`**: the chosen minimiser of `KL(· ‖ P) + λ·r` over the family of
the base `P` truncated at the level `J`, `r` the per-draw reading of the stage and `λ` the strength
(`Ramp.minimizer` over the class map `truncatedSize sz J`; JUNK VALUE: the base). -/
noncomputable def truncatedProjection (P : ProbabilityMeasure T) (sz : T → ℕ) (J : ℕ∞)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) : ProbabilityMeasure T :=
  minimizer P (truncatedSize sz J) R F m lam

/-- **The least strength `λ(J)` meeting the budget** in the family truncated at `J`: the
infimum, in `ℝ≥0∞`, of the strengths `λ ≥ 0` at which the truncated ramp has reading at most
`δ`. Its value is `⊤` when no finite strength meets the budget (an infimum over the empty set),
so an unattainable budget never reads as the strength `0`. That the
infimum is attained is a theorem, not proved here. -/
noncomputable def leastStrength (P : ProbabilityMeasure T) (sz : T → ℕ) (J : ℕ∞)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (lam : ℝ≥0) (_ : R.reading F (truncatedProjection P sz J R F m lam) m ≤ δ), (lam : ℝ≥0∞)

/-- Unfolding the least strength. -/
lemma leastStrength_eq (P : ProbabilityMeasure T) (sz : T → ℕ) (J : ℕ∞) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (δ : ℝ) :
    leastStrength P sz J R F m δ =
      ⨅ (lam : ℝ≥0) (_ : R.reading F (truncatedProjection P sz J R F m lam) m ≤ δ),
        (lam : ℝ≥0∞) := rfl

/-- A strength meeting the budget bounds the least strength from above. -/
lemma leastStrength_le {P : ProbabilityMeasure T} {sz : T → ℕ} {J : ℕ∞} {R : RepeatMeasure T}
    {F : DrawFamily T κ} {m : ℕ} {δ : ℝ} {lam : ℝ≥0}
    (h : R.reading F (truncatedProjection P sz J R F m lam) m ≤ δ) :
    leastStrength P sz J R F m δ ≤ lam :=
  iInf₂_le lam h

/-! ### The base's strata at order two -/

/-- **The base's stratum at order two** of the size `n`, `S_n(2) = Σ_{sz τ = n} P(τ)²`. -/
noncomputable def sizeCollision (P : Measure T) (sz : T → ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∑' τ, (sz ⁻¹' {n}).indicator (fun τ => P {τ} ^ 2) τ

/-- **The order-two tail at or beyond `J`**, `Σ_{n ≥ J} S_n(2)`, computed as `Y_2 − Σ_{n<J} S_n(2)`
with `Y_2 = Σ_τ P(τ)²` and `S_n(2)` the base's stratum at order two of the size `n`. The subtraction
is that of `ℝ≥0∞`; for a probability base on countable outcomes it gives the sum of `P(τ)²` over the
sizes from `J` on (`Ramp.collisionTail_eq_tsum`). -/
noncomputable def collisionTail (P : Measure T) (sz : T → ℕ) (J : ℕ) : ℝ≥0∞ :=
  (∑' τ, P {τ} ^ 2) - ∑ n ∈ Finset.range J, sizeCollision P sz n

/-- **The collision rate of the size `n`**, `π_n = S_n(2)/p_n = Σ_{sz τ = n} P(τ | n)·P(τ)`,
`S_n(2)` the base's stratum at order two and `p_n` its mass of the size: the chance that a draw from
the base's within-size law meets a given independent draw from the base. JUNK VALUE: `0` on a size
of zero base mass. -/
noncomputable def sizeCollisionRate (P : Measure T) (sz : T → ℕ) (n : ℕ) : ℝ≥0∞ :=
  (P (sz ⁻¹' {n}))⁻¹ * sizeCollision P sz n

/-- **`S_n(2) ≤ p_n`**: the stratum at order two of the size `n` is at most the mass of that size,
for a probability base on countable outcomes. -/
lemma sizeCollision_le [MeasurableSingletonClass T] [Countable T] (P : Measure T)
    [IsProbabilityMeasure P] (sz : T → ℕ) (n : ℕ) : sizeCollision P sz n ≤ P (sz ⁻¹' {n}) := by
  rw [sizeCollision, ← Measure.tsum_indicator_apply_singleton P _ MeasurableSet.of_discrete]
  refine ENNReal.tsum_le_tsum fun τ => Set.indicator_le_indicator ?_
  calc P {τ} ^ 2 = P {τ} * P {τ} := sq _
    _ ≤ P {τ} * 1 := mul_le_mul_right prob_le_one _
    _ = P {τ} := mul_one _

/-- **`π_n ≤ 1`**: the collision rate of the size `n` is at most one, for a probability base on
countable outcomes. -/
lemma sizeCollisionRate_le_one [MeasurableSingletonClass T] [Countable T] (P : Measure T)
    [IsProbabilityMeasure P] (sz : T → ℕ) (n : ℕ) : sizeCollisionRate P sz n ≤ 1 :=
  (mul_le_mul_right (sizeCollision_le P sz n) _).trans (ENNReal.inv_mul_le_one _)

/-- **`Σ_{n ≥ J} S_n(2) ≤ 1`**: the order-two tail at or beyond `J` is at most one, for a
probability base on countable outcomes. -/
lemma collisionTail_le_one [MeasurableSingletonClass T] [Countable T] (P : Measure T)
    [IsProbabilityMeasure P] (sz : T → ℕ) (J : ℕ) : collisionTail P sz J ≤ 1 := by
  have h := sizeCollision_le P sz 0
  have hsum : ∑' τ, P {τ} ^ 2 ≤ 1 := by
    have h1 : ∑' τ, P {τ} = 1 := by
      have := Measure.tsum_indicator_apply_singleton P Set.univ MeasurableSet.univ
      simp only [Set.indicator_univ] at this
      rw [this, measure_univ]
    rw [← h1]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    calc P {τ} ^ 2 = P {τ} * P {τ} := sq _
      _ ≤ P {τ} * 1 := mul_le_mul_right prob_le_one _
      _ = P {τ} := mul_one _
  exact tsub_le_self.trans hsum

/-! ### The history's staleness and the ramp's size law below the level -/

/-- **The history's staleness of the size `n`**, `h_n = Σ_{sz τ = n} P(τ | n)·φ_τ(0)`, `φ_τ` the
repeat measure's gradient at `τ`: the staleness of the size class at the zero candidate law, each
outcome's gradient read at mass `0`. -/
noncomputable def historyStaleness (P : Measure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m n : ℕ) : ℝ≥0∞ :=
  staleness P sz R F 0 m n

/-- **`h_n ≤ Λ`**: the history's staleness of the size `n` is at most the stage's gradient bound,
against a finite base, with probability laws in the history, on countable outcomes. -/
lemma historyStaleness_le_bound [MeasurableSingletonClass T] [Countable T] (P : Measure T)
    [IsFiniteMeasure P] (sz : T → ℕ) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m n : ℕ) :
    historyStaleness P sz R F m n ≤ ENNReal.ofReal (R.bound F m) := by
  have hpt : ∀ τ, ENNReal.ofReal (R.grad F m τ ((0 : Measure T) {τ}).toReal) ≤
      ENNReal.ofReal (R.bound F m) := fun τ =>
    ENNReal.ofReal_le_ofReal (R.gradient_le_gradBound _ (isLawProfile_lawProfile hF) m τ _
      (by simp) (by simp))
  have hsum : ∑' τ, (sz ⁻¹' {n}).indicator
      (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ ((0 : Measure T) {τ}).toReal)) τ ≤
        P (sz ⁻¹' {n}) * ENNReal.ofReal (R.bound F m) := by
    calc ∑' τ, (sz ⁻¹' {n}).indicator
          (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ ((0 : Measure T) {τ}).toReal)) τ
        ≤ ∑' τ, (sz ⁻¹' {n}).indicator (fun τ => P {τ}) τ * ENNReal.ofReal (R.bound F m) := by
          refine ENNReal.tsum_le_tsum fun τ => ?_
          by_cases hτ : τ ∈ sz ⁻¹' {n}
          · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
            exact mul_le_mul_right (hpt τ) _
          · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, zero_mul]
      _ = P (sz ⁻¹' {n}) * ENNReal.ofReal (R.bound F m) := by
          rw [ENNReal.tsum_mul_right,
            Measure.tsum_indicator_apply_singleton P _ MeasurableSet.of_discrete]
  rw [historyStaleness, staleness]
  rcases eq_or_ne (P (sz ⁻¹' {n})) 0 with h0 | h0
  · rw [h0, zero_mul] at hsum
    rw [h0, nonpos_iff_eq_zero.1 hsum, mul_zero]
    exact zero_le
  · calc (P (sz ⁻¹' {n}))⁻¹ * _
        ≤ (P (sz ⁻¹' {n}))⁻¹ * (P (sz ⁻¹' {n}) * ENNReal.ofReal (R.bound F m)) := by gcongr
      _ = ENNReal.ofReal (R.bound F m) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top P _), one_mul]

/-- **The size law of the truncated ramp conditioned below the level**,
`q′_n = Q_{λ,J}(sz = n) / Q_{λ,J}(sz < J)`. JUNK VALUE: `0` when the ramp gives the sizes below
`J` no mass. -/
noncomputable def belowLevelLaw (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J n : ℕ) : ℝ :=
  ((truncatedProjection P sz J R F m lam : Measure T) (sz ⁻¹' {n})).toReal /
    ((truncatedProjection P sz J R F m lam : Measure T) {τ | sz τ < J}).toReal

/-- **The relative entropy of the conditioned size law** from the base's size law,
`KL(q′ ‖ P) = Σ_{n<J} q′_n ln(q′_n/p_n)`. -/
noncomputable def belowLevelEntropy (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) : ℝ :=
  ∑ n ∈ Finset.range J, belowLevelLaw P sz R F m lam J n *
    Real.log (belowLevelLaw P sz R F m lam J n / ((P : Measure T) (sz ⁻¹' {n})).toReal)

/-- The conditioned size law is nonnegative. -/
lemma belowLevelLaw_nonneg (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J n : ℕ) : 0 ≤ belowLevelLaw P sz R F m lam J n :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- **The conditioned size law sums to one** over the sizes below `J`, when the truncated ramp
charges them (countable outcomes). -/
lemma sum_belowLevelLaw [MeasurableSingletonClass T] [Countable T] (P : ProbabilityMeasure T)
    (sz : T → ℕ) (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ)
    (h : (truncatedProjection P sz J R F m lam : Measure T) {τ | sz τ < J} ≠ 0) :
    ∑ n ∈ Finset.range J, belowLevelLaw P sz R F m lam J n = 1 := by
  set Q : Measure T := (truncatedProjection P sz J R F m lam : Measure T) with hQ
  have hU : ∑ n ∈ Finset.range J, Q (sz ⁻¹' {n}) = Q {τ | sz τ < J} := by
    rw [← measure_biUnion_finset (fun a _ b _ hab => ?_) fun _ _ => MeasurableSet.of_discrete]
    · congr 1
      ext τ
      simp
    · exact Set.disjoint_left.2 fun τ ha hb => hab (ha.symm.trans hb)
  have hne : (Q {τ | sz τ < J}).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨h, measure_ne_top Q _⟩
  simp only [belowLevelLaw, ← hQ]
  rw [← Finset.sum_div, ← ENNReal.toReal_sum fun _ _ => measure_ne_top Q _, hU, div_self hne]

/-! ### The ramp's ratio bound and the run's ratio bound at or beyond the level -/

open Classical in
/-- **The ramp's ratio bound `κ_J(λ)`**: the supremum, in `ℝ≥0∞`, of the `x ≥ 1` for which some
reals `s_n ∈ [0, h_n + (m − 1)·π_n·x·e^{−λ s_n}]` (`n < J`) have
`ln x ≤ KL(q′ ‖ P) + λ Σ_{n<J} q′_n s_n`, `h_n` the history's staleness, `π_n` the collision rate,
`m` the stage's draws and `q′` the truncated ramp's size law conditioned below `J`; `⊤` when the
truncated ramp gives the sizes below `J` no mass. That it bounds the inverse normaliser of the ramp
is not proved here.
-/
noncomputable def rampRatioBound (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) : ℝ≥0∞ :=
  if (truncatedProjection P sz J R F m lam : Measure T) {τ | sz τ < J} = 0 then ⊤ else
  ⨆ (x : ℝ) (_ : 1 ≤ x ∧ ∃ s : ℕ → ℝ, (∀ n < J, 0 ≤ s n ∧
        s n ≤ (historyStaleness (P : Measure T) sz R F m n).toReal +
          ((m - 1 : ℕ) : ℝ) * (sizeCollisionRate (P : Measure T) sz n).toReal * x *
            Real.exp (-(lam * s n))) ∧
      Real.log x ≤ belowLevelEntropy P sz R F m lam J +
        lam * ∑ n ∈ Finset.range J, belowLevelLaw P sz R F m lam J n * s n),
    ENNReal.ofReal x

/-- The ramp's ratio bound `κ_J(λ)` is `⊤` when the truncated ramp gives the sizes below `J` no
mass. -/
lemma rampRatioBound_of_eq_zero {P : ProbabilityMeasure T} {sz : T → ℕ} {R : RepeatMeasure T}
    {F : DrawFamily T κ} {m : ℕ} {lam : ℝ≥0} {J : ℕ}
    (h : (truncatedProjection P sz J R F m lam : Measure T) {τ | sz τ < J} = 0) :
    rampRatioBound P sz R F m lam J = ⊤ := by
  classical
  rw [rampRatioBound, if_pos h]

/-- **The capped ratio bound** `κ^cap_J(λ) = min(e^{λΛ}, κ_J(λ))`, `κ_J(λ)` the ramp's ratio bound
and `Λ` the stage's gradient bound. -/
noncomputable def rampRatioCap (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (Real.exp (lam * R.bound F m))) (rampRatioBound P sz R F m lam J)

/-- The capped ratio bound is at most `e^{λΛ}`: `κ^cap_J(λ) ≤ e^{λΛ}`, `Λ` the stage's gradient
bound. -/
lemma rampRatioCap_le (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) :
    rampRatioCap P sz R F m lam J ≤ ENNReal.ofReal (Real.exp (lam * R.bound F m)) :=
  min_le_left _ _

/-- **The largest density ratio at or beyond the level**, `sup_{sz τ ≥ J} μ(τ)/P(τ)`, in `ℝ≥0∞`:
`0/0 = 0`, and a positive mass on an outcome the base does not charge gives `⊤`. -/
noncomputable def tailDensityRatio (μ P : Measure T) (sz : T → ℕ) (J : ℕ) : ℝ≥0∞ :=
  ⨆ (τ : T) (_ : J ≤ sz τ), μ {τ} / P {τ}

/-- The density ratio at or beyond the level is at most the largest density ratio. -/
lemma tailDensityRatio_le_maxDensityRatio (μ P : Measure T) (sz : T → ℕ) (J : ℕ) :
    tailDensityRatio μ P sz J ≤ RepeatPenalty.maxDensityRatio μ P :=
  iSup₂_le fun τ _ => le_iSup (fun τ => μ {τ} / P {τ}) τ

/-! ### The crude tail bound -/

/-- **The crude tail bound** `(N − 1)·max(e^{λΛ}, max_k K(μ_k))·(1 − Σ_{n<J} p_n)`, with `N` the
run's draws through the stage, `Λ` its gradient bound, `K(μ_k)` the largest density ratio of a
history law and `p_n` the base's mass of the size `n`: the coarser certificate the sharp one is
compared with; it qualifies no level. -/
noncomputable def crudeTailBound (P : Measure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) : ℝ≥0∞ :=
  ((F.drawCount + m - 1 : ℕ) : ℝ≥0∞) *
    max (ENNReal.ofReal (Real.exp (lam * R.bound F m)))
      (F.stages.sup fun k => RepeatPenalty.maxDensityRatio (F.law k) P) *
    (1 - ∑ n ∈ Finset.range J, P (sz ⁻¹' {n}))

/-- The crude tail bound is finite when the history's laws have finite largest density
ratios. -/
lemma crudeTailBound_ne_top {P : Measure T} {sz : T → ℕ} {R : RepeatMeasure T}
    {F : DrawFamily T κ} (hK : ∀ k ∈ F.stages, RepeatPenalty.maxDensityRatio (F.law k) P ≠ ⊤)
    (m : ℕ) (lam : ℝ≥0) (J : ℕ) : crudeTailBound P sz R F m lam J ≠ ⊤ := by
  have hD : max (ENNReal.ofReal (Real.exp (lam * R.bound F m)))
      (F.stages.sup fun k => RepeatPenalty.maxDensityRatio (F.law k) P) ≠ ⊤ := by
    refine max_ne_top ENNReal.ofReal_ne_top ?_
    rw [← lt_top_iff_ne_top, Finset.sup_lt_iff bot_lt_top]
    exact fun k hk => lt_top_iff_ne_top.2 (hK k hk)
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hD)
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)

/-! ### The truncation gap -/

/-- **The truncation gap's closed form**
`2λt + λ·min(2Λ(e^{2λt} − 1), c·(e^{2λt} − 1)²)`, at a strength `λ`, a gradient bound `Λ`, a
curvature constant `c` and a tail staleness `t`. -/
noncomputable def sharpGap (lam Λ c t : ℝ) : ℝ :=
  2 * lam * t + lam * min (2 * Λ * (Real.exp (2 * lam * t) - 1))
    (c * (Real.exp (2 * lam * t) - 1) ^ 2)

/-- The truncation gap vanishes at strength `0`. -/
@[simp]
lemma sharpGap_zero_left (Λ c t : ℝ) : sharpGap 0 Λ c t = 0 := by
  simp [sharpGap]

/-- The truncation gap vanishes at tail staleness `0`. -/
@[simp]
lemma sharpGap_zero_right (lam Λ c : ℝ) : sharpGap lam Λ c 0 = 0 := by
  simp [sharpGap]

/-- **The truncation gap is nonnegative** at nonnegative arguments. -/
lemma sharpGap_nonneg {lam Λ c t : ℝ} (hlam : 0 ≤ lam) (hΛ : 0 ≤ Λ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 ≤ sharpGap lam Λ c t := by
  have he : 0 ≤ Real.exp (2 * lam * t) - 1 := by
    have := Real.one_le_exp (by positivity : 0 ≤ 2 * lam * t)
    linarith
  unfold sharpGap
  have : 0 ≤ min (2 * Λ * (Real.exp (2 * lam * t) - 1)) (c * (Real.exp (2 * lam * t) - 1) ^ 2) :=
    le_min (by positivity) (by positivity)
  positivity

/-- **The two arms of the truncation gap's minimum are nondecreasing in the exponent**:
`min(2Λ(e^a − 1), c(e^a − 1)²)` is nondecreasing in `a ≥ 0` at nonnegative `Λ`, `c`. -/
lemma sharpGap_arms_mono {Λ c a b : ℝ} (hΛ : 0 ≤ Λ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) :
    min (2 * Λ * (Real.exp a - 1)) (c * (Real.exp a - 1) ^ 2) ≤
      min (2 * Λ * (Real.exp b - 1)) (c * (Real.exp b - 1) ^ 2) := by
  have h1 : 0 ≤ Real.exp a - 1 := by linarith [Real.one_le_exp ha]
  have h2 : Real.exp a - 1 ≤ Real.exp b - 1 := by linarith [Real.exp_le_exp.2 hab]
  refine min_le_min (by gcongr) (by gcongr)

/-- **The truncation gap is nondecreasing in the tail staleness** on `[0, ∞)`, at nonnegative
`λ`, `Λ`, `c`. -/
lemma monotoneOn_sharpGap {lam Λ c : ℝ} (hlam : 0 ≤ lam) (hΛ : 0 ≤ Λ) (hc : 0 ≤ c) :
    MonotoneOn (sharpGap lam Λ c) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have := sharpGap_arms_mono hΛ hc (by positivity : 0 ≤ 2 * lam * a)
    (by nlinarith : 2 * lam * a ≤ 2 * lam * b)
  unfold sharpGap
  have h1 : 2 * lam * a ≤ 2 * lam * b := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left this hlam
  linarith

/-- **The truncation gap is nondecreasing in the strength** on `[0, ∞)`, at a nonnegative gradient
bound `Λ`, curvature constant `c` and tail staleness `t`. -/
lemma sharpGap_le_of_le {lam lam' Λ c t : ℝ} (hlam : 0 ≤ lam) (hle : lam ≤ lam') (hΛ : 0 ≤ Λ)
    (hc : 0 ≤ c) (ht : 0 ≤ t) : sharpGap lam Λ c t ≤ sharpGap lam' Λ c t := by
  have hm := sharpGap_arms_mono hΛ hc (by positivity : 0 ≤ 2 * lam * t)
    (by nlinarith : 2 * lam * t ≤ 2 * lam' * t)
  have he : 0 ≤ Real.exp (2 * lam * t) - 1 := by
    linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * lam * t)]
  have hm0 : 0 ≤ min (2 * Λ * (Real.exp (2 * lam * t) - 1))
      (c * (Real.exp (2 * lam * t) - 1) ^ 2) :=
    le_min (by positivity) (by positivity)
  unfold sharpGap
  have h1 : 2 * lam * t ≤ 2 * lam' * t := by nlinarith
  have h2 : lam * min (2 * Λ * (Real.exp (2 * lam * t) - 1))
        (c * (Real.exp (2 * lam * t) - 1) ^ 2) ≤ lam' * min (2 * Λ * (Real.exp (2 * lam' * t) - 1))
        (c * (Real.exp (2 * lam' * t) - 1) ^ 2) :=
    mul_le_mul hle hm hm0 (hlam.trans hle)
  linarith

/-! ### The staleness root and the root potential -/

/-- **The staleness root**: the least `s` with `h + a·e^{−λ s} ≤ s`, the root of
`s = h + a·e^{−λ s}` for `h, a, λ ≥ 0` (that it is the root is a theorem not proved here).
JUNK VALUE: `0` when the set is empty or unbounded below. -/
noncomputable def stalenessRoot (h a lam : ℝ) : ℝ :=
  sInf {s : ℝ | h + a * Real.exp (-(lam * s)) ≤ s}

/-- **The root potential** `Ψ_J(λ, x) = KL(q′ ‖ P) + λ Σ_{n<J} q′_n s_n(x)`, `s_n(x)` the staleness
root of `s = hb_n + (m − 1)·πb_n·x·e^{−λ s}`, from any two sequences `hb`, `πb`; the bound on
`κ_J(λ)` asks `hb n` at least `h_n` and `πb n` at least `π_n`. Under the hypotheses of
`Ramp.rampRatioBound_le_of_rootPotential_le` an `x₀ ≥ 1` with `ln x₀ ≥ Ψ_J(λ, x₀)` is at least
`κ_J(λ)`. -/
noncomputable def rootPotential (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) (hb πb : ℕ → ℝ) (x : ℝ) : ℝ :=
  belowLevelEntropy P sz R F m lam J + lam * ∑ n ∈ Finset.range J,
    belowLevelLaw P sz R F m lam J n * stalenessRoot (hb n) (((m - 1 : ℕ) : ℝ) * πb n * x) lam

/-- **At checkpoints with slack, the reading a stage law is chosen by is the run's**: the reading
of stage `j` against its history is `ℛ(N (j + 1))` of the run's first `N (j + 1)` draws. Every
stage up to `j` has a draw among them, so the two families have the same law profile. -/
theorem reading_earlierStages_eq_runReading {N : ℕ → ℕ} {σ : ℝ}
    (hN : StageClock.IsSlackCheckpoints N σ) (R : RepeatMeasure T)
    (law : ℕ → ProbabilityMeasure T) (j : ℕ) :
    R.reading (StageClock.earlierStages N law j) (law j)
        (StageClock.stageDrawCount N (N (j + 1)) j) =
      R.runReading (StageClock.runDrawFamily N law (N (j + 1))) := by
  set c := StageClock.stageDrawCount N (N (j + 1)) with hc
  have himage : (Finset.range (N (j + 1))).image (StageClock.stageOf N) =
      Finset.range (j + 1) := by
    refine (StageClock.image_stageOf_subset_range N j).antisymm fun k hk => ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hpos : 0 < c k := by
      rw [hc, hN.stageDrawCount_eq_of_le (hN.monotone (by omega : k + 1 ≤ j + 1)) le_rfl]
      exact hN.stageDrawCount_pos k
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hi
    exact Finset.mem_image.2 ⟨i, hi.1, hi.2⟩
  have hprof : ((StageClock.earlierStages N law j).extend (law j) (c j)).lawProfile =
      (StageClock.runDrawFamily N law (N (j + 1))).lawProfile := by
    rw [DrawFamily.lawProfile_extend]
    simp only [DrawFamily.lawProfile, StageClock.runDrawFamily, StageClock.earlierStages,
      himage, Finset.range_val, Multiset.range_succ, Multiset.map_cons]
    congr 1
    rw [Fin.univ_val_map, Multiset.range, Multiset.map_coe, List.ofFn_eq_map,
      ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  rw [RepeatMeasure.reading, RepeatMeasure.runReading, RepeatMeasure.runReading,
    RepeatMeasure.total, RepeatMeasure.total, hprof, StageClock.drawCount_extend_earlierStages,
    StageClock.drawCount_runDrawFamily]

end Ramp

end PricedGrammars
