/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.Sweep.RepeatMeasure

/-!
# The penalised projection onto a class-invariant family over a repeat measure

(The ramp's law at one stage and one strength is the penalised projection named here,
`Ramp.minimizer`; the sweep that runs the stages and chooses the strengths is `CappedRamp`.)

A run draws in stages, and a repeat measure `ℛ` (`RepeatMeasure`) reads its
repeats. Fix the earlier stages (the history: a finite family of laws with draw counts) and a
stage of `m` draws whose law `Q` is to be chosen in the class-invariant family of a base law `P`.
The measure's per-draw reading of the run is `r(Q) = N·ℛ(N; Q)/m`, `N` the draws of the run
through the stage. The penalised objective at strength `λ ≥ 0` is `KL(Q ‖ P) + λ·r(Q)`; its
minimiser over the family is the penalised projection at strength `λ`. In its stationarity form each
class mass
is the base's times `exp(−λ ς_c)`, normalised, `ς_c` the *staleness* of class `c`: the base's
within-class average of the measure's per-derivation gradient `ℛ′_τ(Q(τ))`. When no member meets
a budget, the least-reading projection onto the closure of the family (least reading, then least
relative entropy) replaces it. This file names these objects over an arbitrary repeat measure.

## Main definitions

* `Ramp.staleness P cls R F Q m c` — the staleness `ς_c` of class `c`, in `ℝ≥0∞`.
* `Ramp.lagrangian P R F m λ Q` — `KL(Q ‖ P) + λ·r(Q)` in `ℝ≥0∞`.
* `Ramp.IsMinimizer P cls R F m λ Q`, `Ramp.minimizer P cls R F m λ` — the
  minimiser property over the family, and a chosen minimiser.
* `Ramp.IsStationaryForm P cls R F m λ Q` — `q_c = p_c·exp(−λ ς_c(Q))/Z` on every class
  of positive base mass.
* `Ramp.IsLeastReadingProjection P cls R F m Q`,
  `Ramp.leastReadingProjection` — least reading over the closure, then least relative
  entropy; a chosen one.

## Main results

* `Ramp.staleness_le_bound` — the staleness of a class is at most the gradient bound
  `Λ`, for a finite base, a history of probability laws and a probability candidate on countable
  outcomes with measurable singletons.
* `Ramp.lagrangian_zero` — at strength `0` the objective is the relative entropy.
* `Ramp.isMinimizer_zero` — a probability base minimises the objective at strength `0`.
* `Ramp.minimizer_spec`, `minimizer_of_not_exists`, `isMember_minimizer` — the chosen
  minimiser is a minimiser when one exists, the base otherwise, and a member of the family always.
* `Ramp.leastReadingProjection_spec`, `leastReadingProjection_of_not_exists` — the chosen projection
  is a least-reading projection when one exists, and the base otherwise.
* `Ramp.measure_mul_staleness` — the class mass times the staleness is the class's
  base-weighted sum of the gradient (finite base).
* `Ramp.staleness_le_sum_preimage` — the staleness of a class is at most the expected number of the
  run's other draws landing in the class (the union ceiling, averaged), with probability laws in the
  history and the candidate.
* `Ramp.staleness_pos` — a class holding an outcome charged by both the base and the candidate has
  positive staleness at a stage of at least two draws, with a finite base and probability laws in
  the history and the candidate.
* `Ramp.toReal_lagrangian`, `lagrangian_ne_top_of` — the objective in `ℝ` and its
  finiteness at a finite relative entropy and a finite per-draw reading.
* `Ramp.staleness_of_preimage_eq_singleton`, `staleness_le_ofReal_of_grad_le` — the staleness of a
  one-point class of positive base mass is the gradient there, and a bound of the gradient on a
  class bounds its staleness (finite base).

## Modeling decisions

* **The penalty is the measure's per-draw reading.** The objective penalises
  `r = N·ℛ(N; Q)/m` (`RepeatMeasure.perDraw`), the run's reading counted per draw
  of the stage. By run consistency it is the history's total over `m` plus the stage part
  `Σ_τ ∫_0^{Q(τ)} ℛ′_τ` (`RepeatMeasure.toReal_perDraw`), whose derivative in a
  class mass `q_c`, at a fixed shape within the class, is `ς_c`: the stationarity factor is
  `exp(−λ ς_c)` with no stage-dependent rescaling (a computation, not proved here). At the exact
  measure `Ramp.exactMeasure` the per-draw reading is the expected repeats per draw
  (`Ramp.perDraw_exactMeasure`) and the gradient is the probability that a fresh draw of the
  outcome coincides with one of the run's other draws (`Ramp.ofReal_grad_exactMeasure`), so the
  staleness is the class's coincidence probability.
* **Values in `ℝ≥0∞`; strength in `ℝ≥0`.** The relative entropy is the total
  `InformationTheory.discreteRelEntropy` (`⊤` when infinite, never a junk `0`), the penalty an
  `ℝ≥0∞` product, the strength `λ : ℝ≥0`. The gradient is real and enters the staleness through
  `ENNReal.ofReal` (it is nonnegative where it is read). The stationarity form reads the class
  masses and the staleness in `ℝ`.
* **Named by a property, chosen by `Classical.choose`.** The minimiser and the least-reading
  projection are chosen among probability laws having the property. JUNK VALUE of both: the base `P`
  when no law has the property (the base is the minimiser at `λ = 0`). Uniqueness, under hypotheses,
  is proved in other modules (`Ramp.IsMinimizer.eq`, `Ramp.IsLeastReadingProjection.eq`) and is not
  needed for the definition.
* **A law named by a property, drawn from a draw law.** No object here forms a law from rows
  or edits a probability: the projection is NAMED by its extremal property, and a generator
  draws it from the draw law of the node counter's conditional rows
  (`Skeleton.stage_drawLaw_theory`; a member of the closure is read on the counter skeleton
  masked to its classes of positive mass, `Skeleton.maskedCounterLaw_theory_of_measure`); no
  share vector is formed.

## Scope

Objects, definitional lemmas, and six facts about the staleness: at most `Λ`, at most the
expected count of the other draws in the class, positive where both laws charge an outcome at a
stage of at least two draws, the class-mass identity, its value on a one-point class, and its
bound by a bound of the gradient on the class. The first three assume probability laws in the
history and the candidate; all but the second assume a finite base. Nothing here proves that the
minimiser or the least-reading projection exists or is unique, that the stationarity form
characterises the minimiser, or any convexity, monotonicity or continuity in the strength: for
the minimiser these are `RampRepeatConvexity`, `RampRepeatStationaryPoint` and
`RampRepeatStrength`, for the least-reading projection on a finite set of outcomes
`RampLeastReadingFinite`. The ramp written directly in the expected repeats and the class
coincidence probabilities is the case `Ramp.exactMeasure` of these objects and is not stated
separately.

## Tags

relative entropy, penalised projection, Lagrangian, repeat measure, staleness, stationarity,
exponential family
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] {ι κ : Type*}

/-! ### The staleness of a class -/

/-- **The staleness of class `c`** for a candidate stage: given the earlier draws `F` (the
history), a repeat measure `R` and a candidate law `Q` with `m` draws, the base's within-class
average of the measure's per-derivation gradient,
`ς_c = Σ_{cls τ = c} P(τ | c)·ℛ′_τ(Q(τ))`, in `ℝ≥0∞`. JUNK VALUE: `0` on a class of zero base
mass (`0⁻¹·0 = 0`). -/
noncomputable def staleness (P : Measure T) (cls : T → ι) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (Q : Measure T) (m : ℕ) (c : ι) : ℝ≥0∞ :=
  (P (cls ⁻¹' {c}))⁻¹ *
    ∑' τ, (cls ⁻¹' {c}).indicator
      (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ

/-- **The staleness of a class is at most the gradient bound `Λ`** (against a finite base, with
probability laws in the history and the candidate). -/
lemma staleness_le_bound [MeasurableSingletonClass T] [Countable T] (P : Measure T)
    [IsFiniteMeasure P] (cls : T → ι) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) (c : ι) :
    staleness P cls R F Q m c ≤ ENNReal.ofReal (R.bound F m) := by
  have hpt : ∀ τ, ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) ≤
      ENNReal.ofReal (R.bound F m) := fun τ =>
    ENNReal.ofReal_le_ofReal (R.gradient_le_gradBound _ (isLawProfile_lawProfile hF) m τ _
      ENNReal.toReal_nonneg (RepeatMeasure.toReal_measure_singleton_le_one Q τ))
  have hsum : ∑' τ, (cls ⁻¹' {c}).indicator
      (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ ≤
        P (cls ⁻¹' {c}) * ENNReal.ofReal (R.bound F m) := by
    calc ∑' τ, (cls ⁻¹' {c}).indicator
          (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ
        ≤ ∑' τ, (cls ⁻¹' {c}).indicator (fun τ => P {τ}) τ * ENNReal.ofReal (R.bound F m) := by
          refine ENNReal.tsum_le_tsum fun τ => ?_
          by_cases hτ : τ ∈ cls ⁻¹' {c}
          · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
            exact mul_le_mul_right (hpt τ) _
          · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, zero_mul]
      _ = P (cls ⁻¹' {c}) * ENNReal.ofReal (R.bound F m) := by
          rw [ENNReal.tsum_mul_right,
            Measure.tsum_indicator_apply_singleton P _ MeasurableSet.of_discrete]
  rw [staleness]
  rcases eq_or_ne (P (cls ⁻¹' {c})) 0 with h0 | h0
  · rw [h0, zero_mul] at hsum
    rw [h0, nonpos_iff_eq_zero.1 hsum, mul_zero]
    exact zero_le
  · calc (P (cls ⁻¹' {c}))⁻¹ * _
        ≤ (P (cls ⁻¹' {c}))⁻¹ * (P (cls ⁻¹' {c}) * ENNReal.ofReal (R.bound F m)) := by gcongr
      _ = ENNReal.ofReal (R.bound F m) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top P _), one_mul]

/-! ### The Lagrangian and its minimiser -/

/-- **The penalised objective over a repeat measure** at strength `λ ≥ 0`: `KL(Q ‖ P) + λ·r(Q)`,
`r(Q)` the measure's per-draw reading of the run when the candidate stage (`m` draws from `Q`) is
added to the history `F`. In `ℝ≥0∞`: the relative entropy is the total `discreteRelEntropy` (`⊤`
when infinite, never a junk `0`). JUNK VALUE of the penalty at `m = 0`: `⊤` when the run's total
is positive, and `0·⊤ = 0` at `λ = 0`. -/
noncomputable def lagrangian (P : Measure T) (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ)
    (lam : ℝ≥0) (Q : Measure T) : ℝ≥0∞ :=
  InformationTheory.discreteRelEntropy Q P + (lam : ℝ≥0∞) * R.perDraw F Q m

/-- Unfolding the penalised objective. -/
lemma lagrangian_eq (P : Measure T) (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ)
    (lam : ℝ≥0) (Q : Measure T) :
    lagrangian P R F m lam Q = InformationTheory.discreteRelEntropy Q P + (lam : ℝ≥0∞) * R.perDraw F
        Q m := rfl

/-- At strength `0` the objective is the relative entropy. -/
@[simp]
lemma lagrangian_zero (P : Measure T) (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ)
    (Q : Measure T) : lagrangian P R F m 0 Q = InformationTheory.discreteRelEntropy Q P := by
  simp [lagrangian]

/-- **`Q` minimises the penalised objective over the family**: `Q` is a member of the
class-invariant family of `P` over `cls` and no member has a smaller objective. -/
def IsMinimizer (P : Measure T) (cls : T → ι) (R : RepeatMeasure T) (F : DrawFamily T κ)
    (m : ℕ) (lam : ℝ≥0) (Q : Measure T) : Prop :=
  ClassInvariantLaw.IsMember P cls Q ∧ ∀ Q', ClassInvariantLaw.IsMember P cls Q' → lagrangian P R F
      m lam Q ≤ lagrangian P R F m lam Q'

/-- **The base minimises the objective at strength `0`**: at `λ = 0` the objective is the relative
entropy, which vanishes at the base, a member of its own family. Here the base is a probability law.
-/
lemma isMinimizer_zero [MeasurableSingletonClass T] [Countable T] (P : Measure T)
    [IsProbabilityMeasure P] (cls : T → ι) (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) :
    IsMinimizer P cls R F m 0 P :=
  ⟨isMember_self P cls, fun Q' _ => by simp⟩

open Classical in
/-- **The ramp at strength `λ`** over a repeat measure: the penalised projection of the base `P`
onto its class-invariant family over `cls`, a chosen minimiser of `KL(· ‖ P) + λ·r` over the family
(unique over a history of probability laws at a stage of at least one draw, proved in another module
(`Ramp.IsMinimizer.eq`)). JUNK VALUE: the base `P` when no minimiser exists (the base is a minimiser
at `λ = 0`, `isMinimizer_zero`).

The law is NAMED by this property; it is not produced by editing rows. A generator draws it from
the draw law of the node counter's conditional rows (`Skeleton.stage_drawLaw_theory`); the
door share vector pricing it is not formed. -/
noncomputable def minimizer (P : ProbabilityMeasure T) (cls : T → ι) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) : ProbabilityMeasure T :=
  if h : ∃ Q : ProbabilityMeasure T, IsMinimizer (P : Measure T) cls R F m lam Q then h.choose
  else P

/-- With a minimiser, the chosen one is a minimiser. -/
lemma minimizer_spec [MeasurableSingletonClass T] [Countable T] (P : ProbabilityMeasure T)
    (cls : T → ι) (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0)
    (h : ∃ Q, IsMinimizer (P : Measure T) cls R F m lam Q) :
    IsMinimizer (P : Measure T) cls R F m lam (minimizer P cls R F m lam) := by
  have h' : ∃ Q : ProbabilityMeasure T, IsMinimizer (P : Measure T) cls R F m lam Q := by
    obtain ⟨Q, hQ⟩ := h
    have := ClassInvariantLaw.IsMember.isProbabilityMeasure hQ.1
    exact ⟨⟨Q, this⟩, hQ⟩
  rw [minimizer, dif_pos h']
  exact h'.choose_spec

/-- When there is no minimiser, the chosen minimiser is the base, its junk value. -/
lemma minimizer_of_not_exists (P : ProbabilityMeasure T) (cls : T → ι) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0)
    (h : ¬ ∃ Q, IsMinimizer (P : Measure T) cls R F m lam Q) :
    minimizer P cls R F m lam = P := by
  rw [minimizer, dif_neg fun ⟨Q, hQ⟩ => h ⟨Q, hQ⟩]

/-- **The chosen minimiser is always a member of the family** (the base, its junk value, is one). -/
lemma isMember_minimizer [MeasurableSingletonClass T] [Countable T] (P : ProbabilityMeasure T)
    (cls : T → ι) (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) :
    ClassInvariantLaw.IsMember (P : Measure T) cls (minimizer P cls R F m lam) := by
  by_cases h : ∃ Q, IsMinimizer (P : Measure T) cls R F m lam Q
  · exact (minimizer_spec P cls R F m lam h).1
  · rw [minimizer_of_not_exists P cls R F m lam h]
    exact isMember_self _ cls

/-! ### The stationarity form -/

/-- **The stationarity form at strength `λ`**: the class masses of `Q` are proportional to the
base's times `exp(−λ·ς_c(Q))`, `q_c = p_c·exp(−λ ς_c(Q))/Z` with one `Z > 0`, on every class of
positive base mass (`ς_c(Q)` the staleness of class `c` with `Q` as the candidate's law, read in
`ℝ`). A fixed-point identity in the class masses; read together with membership in the family of a
probability base, it certifies the minimiser over a history of probability laws at a stage of at
least one draw, as proved in another module (`Ramp.isMinimizer_of_isStationaryForm`). -/
def IsStationaryForm (P : Measure T) (cls : T → ι) (R : RepeatMeasure T) (F : DrawFamily T κ)
    (m : ℕ) (lam : ℝ≥0) (Q : Measure T) : Prop :=
  ∃ Z : ℝ, 0 < Z ∧ ∀ c, P (cls ⁻¹' {c}) ≠ 0 →
    (Q (cls ⁻¹' {c})).toReal = (P (cls ⁻¹' {c})).toReal *
      Real.exp (-((lam : ℝ) * (staleness P cls R F Q m c).toReal)) / Z

/-! ### The least-reading projection onto the closure -/

/-- **`Q` is the least-reading projection onto the closure**: `Q` is a member of the closure of
the family (factors `≥ 0`, not all zero), no member of the closure has a smaller reading
`ℛ(N; ·)` of the run (`m` draws from the candidate after the history `F`), and among the members
of least reading `Q` has the least relative entropy from `P`. -/
def IsLeastReadingProjection (P : Measure T) (cls : T → ι) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (Q : Measure T) : Prop :=
  IsClosureMember P cls Q ∧
    (∀ Q', IsClosureMember P cls Q' → R.reading F Q m ≤ R.reading F Q' m) ∧
    ∀ Q', IsClosureMember P cls Q' →
      (∀ Q'', IsClosureMember P cls Q'' → R.reading F Q' m ≤ R.reading F Q'' m) →
      InformationTheory.discreteRelEntropy Q P ≤ InformationTheory.discreteRelEntropy Q' P

open Classical in
/-- **The least-reading projection** of `P` onto the closure of its family over `cls`: a chosen law
with the property `IsLeastReadingProjection` (unique on a finite set of outcomes, against a
probability base charging every outcome and over a history of probability laws, as proved in another
module (`Ramp.IsLeastReadingProjection.eq`)). JUNK VALUE: the base `P` when there is none. The law
is named by the property; a generator draws it on the counter skeleton masked to its classes of
positive mass (`Skeleton.maskedCounterLaw_theory_of_measure`), never by editing rows; no share
vector is formed. -/
noncomputable def leastReadingProjection (P : ProbabilityMeasure T) (cls : T → ι)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) : ProbabilityMeasure T :=
  if h : ∃ Q : ProbabilityMeasure T, IsLeastReadingProjection (P : Measure T) cls R F m Q then
    h.choose
  else P

/-- With a least-reading projection, the chosen one has the property. -/
lemma leastReadingProjection_spec [MeasurableSingletonClass T] [Countable T]
    (P : ProbabilityMeasure T) (cls : T → ι) (R : RepeatMeasure T) (F : DrawFamily T κ)
    (m : ℕ) (h : ∃ Q, IsLeastReadingProjection (P : Measure T) cls R F m Q) :
    IsLeastReadingProjection (P : Measure T) cls R F m (leastReadingProjection P cls R F m) := by
  have h' : ∃ Q : ProbabilityMeasure T, IsLeastReadingProjection (P : Measure T) cls R F m Q := by
    obtain ⟨Q, hQ⟩ := h
    have := hQ.1.isProbabilityMeasure
    exact ⟨⟨Q, this⟩, hQ⟩
  rw [leastReadingProjection, dif_pos h']
  exact h'.choose_spec

/-- When there is no least-reading projection, the chosen one is the base, its junk value. -/
lemma leastReadingProjection_of_not_exists (P : ProbabilityMeasure T) (cls : T → ι)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ)
    (h : ¬ ∃ Q, IsLeastReadingProjection (P : Measure T) cls R F m Q) :
    leastReadingProjection P cls R F m = P := by
  rw [leastReadingProjection, dif_neg fun ⟨Q, hQ⟩ => h ⟨Q, hQ⟩]

/-! ### Facts on the staleness and the objective -/

/-- **A class holding an outcome charged by the base and by the candidate has positive staleness**
at a stage of at least two draws: the measure's gradient is positive at positive mass on such a
stage. Here the base is a finite measure, and the candidate and the laws of the history are
probability laws. -/
theorem staleness_pos (P : Measure T) [IsFiniteMeasure P] (cls : T → ι) (R : RepeatMeasure T)
    {F : DrawFamily T κ} (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] {m : ℕ} (hm : 2 ≤ m) {τ : T} (hP : P {τ} ≠ 0) (hQ : Q {τ} ≠ 0) :
    0 < staleness P cls R F Q m (cls τ) := by
  have hq : 0 < (Q {τ}).toReal := ENNReal.toReal_pos hQ (measure_ne_top Q _)
  have hg : 0 < R.grad F m τ (Q {τ}).toReal :=
    R.gradient_pos _ m _ ((isLawProfile_lawProfile hF).isMassProfile τ) hm hq
      (RepeatMeasure.toReal_measure_singleton_le_one Q τ)
  have hterm : 0 < P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) :=
    ENNReal.mul_pos hP (ENNReal.ofReal_pos.2 hg).ne'
  have hsum : 0 < ∑' σ, (cls ⁻¹' {cls τ}).indicator
      (fun σ => P {σ} * ENNReal.ofReal (R.grad F m σ (Q {σ}).toReal)) σ := by
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)
    rwa [Set.indicator_of_mem (show τ ∈ cls ⁻¹' {cls τ} from rfl)]
  rw [staleness]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (measure_ne_top P _)) hsum.ne'

/-- The objective in `ℝ` at a finite relative entropy and a finite per-draw reading. -/
lemma toReal_lagrangian {P Q : Measure T} {R : RepeatMeasure T} {F : DrawFamily T κ} {m : ℕ}
    {lam : ℝ≥0} (hK : InformationTheory.discreteRelEntropy Q P ≠ ⊤) (hr : R.perDraw F Q m ≠ ⊤) :
    (lagrangian P R F m lam Q).toReal =
      (InformationTheory.discreteRelEntropy Q P).toReal + (lam : ℝ) * (R.perDraw F Q m).toReal := by
  rw [lagrangian_eq, ENNReal.toReal_add hK (ENNReal.mul_ne_top ENNReal.coe_ne_top hr),
    ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- The objective is finite at a finite relative entropy and a finite per-draw reading. -/
lemma lagrangian_ne_top_of {P Q : Measure T} {R : RepeatMeasure T} {F : DrawFamily T κ} {m : ℕ}
    {lam : ℝ≥0} (hK : InformationTheory.discreteRelEntropy Q P ≠ ⊤) (hr : R.perDraw F Q m ≠ ⊤) :
    lagrangian P R F m lam Q ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨hK, ENNReal.mul_ne_top ENNReal.coe_ne_top hr⟩

/-- **The class mass times the staleness** is the class's base-weighted sum of the gradient:
`P(cls⁻¹{c})·ς_c = Σ_{cls τ = c} P{τ}·ℛ′_τ(Q{τ})`. Here the base `P` is a finite measure and `Q` is
the candidate. -/
lemma measure_mul_staleness (P : Measure T) [IsFiniteMeasure P] (cls : T → ι)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (Q : Measure T) (m : ℕ) (c : ι) :
    P (cls ⁻¹' {c}) * staleness P cls R F Q m c = ∑' τ, (cls ⁻¹' {c}).indicator
      (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ := by
  rw [staleness, ← mul_assoc]
  rcases eq_or_ne (P (cls ⁻¹' {c})) 0 with h0 | h0
  · have hz : ∑' τ, (cls ⁻¹' {c}).indicator
        (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun τ => ?_
      by_cases hτ : τ ∈ cls ⁻¹' {c}
      · rw [Set.indicator_of_mem hτ, nonpos_iff_eq_zero.1
          ((measure_mono (Set.singleton_subset_iff.2 hτ)).trans h0.le), zero_mul]
      · exact Set.indicator_of_notMem hτ _
    rw [h0, hz, mul_zero]
  · rw [ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

/-- **The staleness of a class is at most the expected number of the other draws of the run landing
in the class**: `ς_c ≤ Σ_k n_k μ_k(c) + (m − 1)·Q(c)`. The union ceiling bounds each derivation's
gradient by the expected number of other draws equal to it, and averaging over the class against the
base weights each outcome by at most one. Here the candidate `Q`, with `m` draws, and the laws `μ_k`
of the history, with `n_k` draws each, are probability laws. -/
theorem staleness_le_sum_preimage [MeasurableSingletonClass T] [Countable T] (P : Measure T)
    (cls : T → ι) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) (c : ι) :
    staleness P cls R F Q m c ≤ ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k (cls ⁻¹' {c}) +
      ((m - 1 : ℕ) : ℝ≥0∞) * Q (cls ⁻¹' {c}) := by
  set s := cls ⁻¹' {c} with hs
  set B : T → ℝ≥0∞ := fun τ =>
    ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} + ((m - 1 : ℕ) : ℝ≥0∞) * Q {τ} with hB
  have hpt : ∀ τ, ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) ≤ B τ := fun τ => by
    refine (ENNReal.ofReal_le_ofReal (R.grad_le hF m τ ENNReal.toReal_nonneg
      (RepeatMeasure.toReal_measure_singleton_le_one Q τ))).trans_eq ?_
    have hk : ∀ k ∈ F.stages, 0 ≤ (F.count k : ℝ) * (F.law k {τ}).toReal := fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_add (Finset.sum_nonneg hk)
        (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg hk]
    simp only [hB]
    congr 1
    · refine Finset.sum_congr rfl fun k hk' => ?_
      have := hF k hk'
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsum : ∑' τ, s.indicator
      (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ ≤
        P s * ∑' τ, s.indicator B τ := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    by_cases hτ : τ ∈ s
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
      exact mul_le_mul' (measure_mono (Set.singleton_subset_iff.2 hτ)) (hpt τ)
    · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, mul_zero]
  have hind : ∀ τ, s.indicator B τ =
      ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * s.indicator (fun τ => F.law k {τ}) τ +
        ((m - 1 : ℕ) : ℝ≥0∞) * s.indicator (fun τ => Q {τ}) τ := fun τ => by
    by_cases hτ : τ ∈ s
    · simp only [Set.indicator_of_mem hτ, hB]
    · simp only [Set.indicator_of_notMem hτ, mul_zero, Finset.sum_const_zero, add_zero]
  have hB' : ∑' τ, s.indicator B τ =
      ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k s + ((m - 1 : ℕ) : ℝ≥0∞) * Q s := by
    rw [tsum_congr hind, ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
      ENNReal.tsum_mul_left, Measure.tsum_indicator_apply_singleton Q s MeasurableSet.of_discrete]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.tsum_mul_left,
      Measure.tsum_indicator_apply_singleton (F.law k) s MeasurableSet.of_discrete]
  rw [staleness, ← hs]
  calc (P s)⁻¹ * _ ≤ (P s)⁻¹ * (P s * ∑' τ, s.indicator B τ) := by gcongr
    _ ≤ ∑' τ, s.indicator B τ := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one (P s))
    _ = _ := hB'

/-- **The staleness of a one-point class** of positive base mass is the gradient at that point. Here
the base is a finite measure. -/
lemma staleness_of_preimage_eq_singleton {T : Type*} [MeasurableSpace T] {ι : Type*} {κ : Type*}
    (P : MeasureTheory.Measure T) [MeasureTheory.IsFiniteMeasure P] (cls : T → ι)
    (R : PricedGrammars.RepeatMeasure T)
    (F : PricedGrammars.Occupancy.DrawFamily T κ) (Q : MeasureTheory.Measure T) (m : ℕ)
    {c : ι} {b : T} (hc : cls ⁻¹' {c} = {b}) (hb : (P : Set T → ENNReal) {b} ≠ (0 : ENNReal)) :
    PricedGrammars.Ramp.staleness P cls R F Q m c = ENNReal.ofReal (R.grad F m b
    ((Q : Set T → ENNReal) {b}).toReal) := by
  have h : ∀ g : T → ℝ≥0∞, ∑' τ, ({b} : Set T).indicator g τ = g b := fun g => by
    rw [tsum_eq_single b fun τ hτ => by simp [hτ]]
    simp
  rw [staleness, hc, h, ENNReal.inv_mul_cancel_left hb (measure_ne_top _ _)]

/-- **The staleness of a class is at most a bound of the gradient on the class**, the gradient read
at the candidate's point masses. Here the base is a finite measure. -/
lemma staleness_le_ofReal_of_grad_le {T : Type*} [MeasurableSpace T] {ι : Type*} {κ : Type*}
    [MeasurableSingletonClass T] [Countable T] (P : MeasureTheory.Measure T)
    [MeasureTheory.IsFiniteMeasure P] (cls : T → ι)
    (R : PricedGrammars.RepeatMeasure T)
    (F : PricedGrammars.Occupancy.DrawFamily T κ) (Q : MeasureTheory.Measure T) (m : ℕ)
    (c : ι) {a : ℝ}
    (ha : ∀ (τ : T), cls τ = c → R.grad F m τ ((Q : Set T → ENNReal) {τ}).toReal ≤ a) :
    PricedGrammars.Ramp.staleness P cls R F Q m c ≤ ENNReal.ofReal a := by
  have hsum : ∑' τ, (cls ⁻¹' {c}).indicator
      (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ ≤
        P (cls ⁻¹' {c}) * ENNReal.ofReal a := by
    calc ∑' τ, (cls ⁻¹' {c}).indicator
          (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ
        ≤ ∑' τ, (cls ⁻¹' {c}).indicator (fun τ => P {τ}) τ * ENNReal.ofReal a := by
          refine ENNReal.tsum_le_tsum fun τ => ?_
          by_cases hτ : τ ∈ cls ⁻¹' {c}
          · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
            exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (ha τ hτ)) _
          · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, zero_mul]
      _ = P (cls ⁻¹' {c}) * ENNReal.ofReal a := by
          rw [ENNReal.tsum_mul_right,
            Measure.tsum_indicator_apply_singleton P _ MeasurableSet.of_discrete]
  rw [staleness]
  rcases eq_or_ne (P (cls ⁻¹' {c})) 0 with h0 | h0
  · rw [h0, zero_mul] at hsum
    rw [h0, nonpos_iff_eq_zero.1 hsum, mul_zero]
    exact zero_le
  · calc (P (cls ⁻¹' {c}))⁻¹ * _
        ≤ (P (cls ⁻¹' {c}))⁻¹ * (P (cls ⁻¹' {c}) * ENNReal.ofReal a) := by gcongr
      _ = ENNReal.ofReal a := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top P _), one_mul]

end Ramp

end PricedGrammars
