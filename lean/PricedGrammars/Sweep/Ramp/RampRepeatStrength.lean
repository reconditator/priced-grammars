/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.RampBudgetStages
public import PricedGrammars.Sweep.Ramp.RampRepeatStationaryPoint
public import PricedGrammars.Sweep.StageDrawRepeats
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Sweep.Ramp.RampRepeatConvexity
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The ramp over a repeat measure: the minimiser, its stationarity form, and the strength

Fix a repeat measure `ℛ` (`RepeatMeasure`), a probability base `P` on a countable
set, a class map, a history of probability laws and a stage of `m ≥ 1` draws. The penalised
objective `KL(· ‖ P) + λ·r(·)`, `r` the measure's per-draw reading, has exactly one minimiser over
the class-invariant family: the member in stationarity form is one (existence), and strict
convexity of the objective makes it the only one. Hence a member is the minimiser exactly when it
is in stationarity form, and the minimiser is the law with class factors `exp(−λ ς_c)`, each in
`[e^{−λΛ}, 1]`, with normaliser `Z ∈ [e^{−λΛ}, 1]` (`Λ` the measure's gradient bound, `ς_c` the
class staleness). Along the strength, adding the minimisations at `λ` and `μ` gives the exchange
inequality `(λ − μ)(r(Q_λ) − r(Q_μ)) ≤ 0`: the per-draw reading and the reading
`ℛ(N; ·) = m·r/N` are nonincreasing and the relative entropy is nondecreasing; all three are
continuous in `λ`. For a budget `δ` on the reading, the least strength meeting it is attained when
finite, is `0` exactly when the base meets the budget, and the projection there is the member of
least relative entropy among those meeting the budget. The last section reads all of this at a
stage of a run on checkpoints with slack.

## Main results

All over a repeat measure `R`, a probability base on a countable set with measurable singletons,
a history of probability laws (`hF`) and a stage of at least one draw (`hm`).

* `Ramp.isMinimizer_stationaryLaw`, `existsUnique_isMinimizer` — the minimiser exists
  and is unique (any class map).
* `Ramp.IsMinimizer.eq_stationaryLaw`, `isMinimizer_iff_isStationaryForm` — every
  minimiser is the law in stationarity form; a member is the minimiser iff it is in stationarity
  form.
* `Ramp.IsMinimizer.exists_factor` — the minimiser's point and class masses are the
  base's times `exp(−λ ς)/Z` with `Z ∈ [e^{−λΛ}, 1]`.
* `Ramp.isMinimizer_minimizer`, `minimizer_eq_stationaryLaw`, `minimizer_zero`,
  `isMinimizer_truncatedProjection`, `IsMinimizer.eq_truncatedProjection`,
  `truncatedProjection_zero` — the chosen objects are the minimiser, and the base at strength `0`.
* `Ramp.exchange_minimizer`, `antitone_perDraw_minimizer`,
  `monotone_discreteRelEntropy_minimizer`, `antitone_reading_minimizer` — the exchange
  inequality and monotonicity in the strength.
* `Ramp.continuous_discreteRelEntropy_minimizer`, `continuous_perDraw_minimizer`,
  `continuous_reading_minimizer` — continuity in the strength (every class map).
* `Ramp.isLeast_leastStrength`, `leastStrength_eq_zero_iff`,
  `leastStrength_ne_top_of_le`, `leastStrength_ne_top_of_lt`, `leastStrength_optimal` — the
  least strength meeting a budget on the reading, at every level `J : ℕ∞`.
* `Ramp.stageProjection_convex_unique`, `stageProjection_isMinimizer_iff`,
  `stageProjection_strength`, `stageProjection_budget` — the same at a stage of a run on checkpoints
  with slack (the budget form at a finite level).
* `Ramp.discreteRelEntropy_le_add_of_isMinimizer` — for a minimiser `Q_λ` with reading at least `ℛ̲`
  and a member `Q` with reading at most `δ`: `KL(Q_λ ‖ P) ≤ KL(Q ‖ P) + λ·((N_F + m)/m)·(δ − ℛ̲)`,
  `N_F` the history's draws (probability base, history of probability laws, `m ≥ 1`).
* `Ramp.discreteRelEntropy_le_of_residualForm` — a member in stationarity form up to a residual
  bounded by `ε` has `KL(Q̃ ‖ Q_λ) ≤ 2ε` (same hypotheses; any class map).
* `Ramp.lt_leastStrength_le_of_bracket` — `λ_lo < λ(J) ≤ λ_hi` for the truncated ramp, at every
  level `J : ℕ∞` (same hypotheses).
* `Ramp.stageProjection_certifiedReadings` — the three statements at stage `j` of a run on
  checkpoints with slack, with `N = N (j + 1)` and `n_j` the stage's draws, over the family
  truncated at any `J : ℕ∞`.

## Modeling decisions

* **Every repeat measure at once.** Only the interface fields of `RepeatMeasure`
  are used, through the convexity, sufficiency and stationary-point results over a repeat
  measure. The constants are read off the measure's gradient bound `Λ` (`RepeatMeasure.bound`).
* **Values.** The relative entropy and the per-draw reading are in `[0, ∞]`, the reading
  `ℛ(N; ·)` in `ℝ`, the strength in `ℝ≥0`, the least strength in `[0, ∞]` (`⊤` when no strength
  meets the budget). Real forms are used where finiteness is known (a stage of at least one
  draw, a minimiser's finite relative entropy).
* **Every class map and every level.** Existence comes from the stationarity form, not from
  compactness, so every statement before the budget section holds for any class map, hence at
  every truncation level `J : ℕ∞`, `J = ⊤` included; continuity in the strength holds there too.
  Finiteness of the least strength from a member strictly within the budget asks only for that
  member's finite relative entropy, which holds for every member at a finite level.
* **The stage.** On checkpoints with slack a stage has at least one draw and the earlier stages
  are probability laws; the stage theorems take the schedule, the history equation and the draw
  count equation and nothing about how the base arises.
* **Laws named, not built.** Every law here is named by an extremal property or the stationarity
  form; nothing edits a probability. A member of the family, the minimiser included, is
  drawn from the draw law of the node counter's conditional rows
  (`Skeleton.stage_drawLaw_theory`); `factorLaw` names the member by
  its class factor and is not a generation mechanism.
* **A certified reading is a pair of reals.** `lo ≤ ℛ(N; Q_λ) ≤ hi`; how the interval is computed
  (outward rounding) is not modelled. The excess bound is read in `ℝ` and added in `[0, ∞]`
  through `ENNReal.ofReal` (so a negative value counts as `0`).
* **The residual form.** It is the stationarity form with an additive error `e_c` in the
  exponent, the staleness read at `Q̃` itself, imposed on the classes of positive base mass only;
  `Q̃` is a member of the family. The bound needs no sign on `ε` (a negative `ε` admits no
  residual).
* **The bracket in its true form.** The bracket is stated with the true readings at `λ_lo` and
  `λ_hi`; a certified `ℛ̲ > δ` or `ℛ̄ ≤ δ` implies them.

## Scope

Existence, uniqueness, the stationarity characterisation with the factor and normaliser brackets,
monotonicity and continuity in the strength, and the constrained form. Every result on the objective
assumes a history of probability laws and a stage of at least one draw (at `m = 0` the per-draw
reading is a junk value). The brackets are one-sided in `Λ`, the measure's gradient bound, and are
not claimed sharp. No rate of change in the strength, no bound on the least strength beyond the
bracket by two readings (`Ramp.lt_leastStrength_le_of_bracket`), and nothing about the least-reading
fallback (when no member meets the budget) is proved here. The stage's budget statement is made at a
finite level, where every member has finite relative entropy
(`ClassInvariantLaw.discreteRelEntropy_ne_top_of_finite_range`); at `J = ⊤` the least strength is
attained whenever it is finite (`Ramp.isLeast_leastStrength`), and it is finite when the base meets
the budget or a member of finite relative entropy is strictly within it
(`leastStrength_ne_top_of_le`, `leastStrength_ne_top_of_lt`), with no claim on which members have
finite relative entropy.

The certificates read a computed interval `lo ≤ ℛ(N; Q_λ) ≤ hi` of the reading. The residual bound
compares `Q̃` with the minimiser in one direction only (`KL(Q̃ ‖ Q_λ)`) and is linear in `ε`, and is
not claimed sharp. Nothing here computes a reading, bounds the rounding error of a computed
interval, or says how small the residual of a computed member is; nor does the bracket bound the
width of `(λ_lo, λ_hi]`. Over every repeat measure, so at the exact measure `Ramp.exactMeasure`
(whose reading is the run's expected repeat fraction) too; no separate statement in the class
coincidence probabilities is made.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

penalised projection, minimiser, stationarity, exchange inequality, least strength, budget,
repeat measure
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι κ : Type*}

/-! ### Existence, uniqueness and the stationarity form -/

section Generic

variable {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι} {R : RepeatMeasure T}
  {F : DrawFamily T κ} {m : ℕ} {lam : ℝ≥0}

/-- **A minimiser exists**: the law in stationarity form minimises the penalised objective over the
family, for a probability base, a history of probability laws and a stage of at least one draw. -/
theorem isMinimizer_stationaryLaw (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) (lam : ℝ≥0) :
    IsMinimizer P cls R F m lam (stationaryLaw P cls R F m lam) :=
  isMinimizer_of_isStationaryForm R hF hm (isMember_stationaryLaw P cls R F m hF lam)
    (isStationaryForm_stationaryLaw P cls R F m hF lam)

/-- **The penalised objective over a repeat measure has exactly one minimiser over the family.**
Here the base and the laws of the history are probability laws and the stage has at least one draw.
-/
theorem existsUnique_isMinimizer (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) (lam : ℝ≥0) : ∃! Q, IsMinimizer P cls R F m lam Q :=
  ⟨_, isMinimizer_stationaryLaw hF hm lam, fun _ hQ => hQ.eq hF hm
    (isMinimizer_stationaryLaw hF hm lam)⟩

/-- **Every minimiser is the law in stationarity form.** Here the base and the laws of the history
are probability laws and the stage has at least one draw. -/
theorem IsMinimizer.eq_stationaryLaw (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) {Q : Measure T} (h : IsMinimizer P cls R F m lam Q) :
    Q = stationaryLaw P cls R F m lam :=
  h.eq hF hm (isMinimizer_stationaryLaw hF hm lam)

/-- **The stationarity certificate over a repeat measure**: a member of the family is the minimiser
of the penalised objective exactly when it is in stationarity form, `q_c = p_c·exp(−λ ς_c)/Z` on
every class of positive base mass, `p_c` and `q_c` the class masses of the base and the member,
`ς_c` the class staleness at the member and `λ` the strength. Here the base and the laws of the
history are probability laws and the stage has at least one draw. -/
theorem isMinimizer_iff_isStationaryForm (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) {Q : Measure T} (hQ : ClassInvariantLaw.IsMember P cls Q) :
    IsMinimizer P cls R F m lam Q ↔ IsStationaryForm P cls R F m lam Q :=
  ⟨fun h => (h.eq_stationaryLaw hF hm) ▸ isStationaryForm_stationaryLaw P cls R F m hF lam,
    isMinimizer_of_isStationaryForm R hF hm hQ⟩

/-- **The minimiser's masses are the base's times `exp(−λ ς)/Z`, `Z ∈ [e^{−λΛ}, 1]`**, at every
point and on every class (`ς` the class staleness at the minimiser, `λ` the strength and `Λ` the
measure's gradient bound at the stage). Here the base and the laws of the history are probability
laws and the stage has at least one draw. -/
theorem IsMinimizer.exists_factor (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) {Q : Measure T} (h : IsMinimizer P cls R F m lam Q) :
    ∃ Z : ℝ, Real.exp (-(lam * R.bound F m)) ≤ Z ∧ Z ≤ 1 ∧
      (∀ τ, (Q {τ}).toReal = (P {τ}).toReal *
        Real.exp (-(lam * (staleness P cls R F Q m (cls τ)).toReal)) / Z) ∧
      ∀ c, (Q (cls ⁻¹' {c})).toReal = (P (cls ⁻¹' {c})).toReal *
        Real.exp (-(lam * (staleness P cls R F Q m c).toReal)) / Z := by
  rw [h.eq_stationaryLaw hF hm]
  have hl := inv_stationarityLevel_mem P cls R F m hF lam
  exact ⟨_, hl.1, hl.2, toReal_stationaryLaw_singleton_eq P cls R F m hF lam,
    toReal_stationaryLaw_preimage_eq P cls R F m hF lam⟩

end Generic

section Residual

variable {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι} {R : RepeatMeasure T}
  {F : DrawFamily T κ} {m : ℕ}

/-- **The staleness is monotone**: for two members `Q`, `Q'` of the class-invariant family of a
probability base `P`, a history of probability laws and at least one draw,
`Σ Q·ς(Q') − Σ Q'·ς(Q') − Σ Q·ς(Q) + Σ Q'·ς(Q) ≤ 0`, the staleness read at each point's class. -/
private theorem tsum_mul_staleness_pairing_nonpos
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) {Q Q' : Measure T}
    (hQ : ClassInvariantLaw.IsMember P cls Q) (hQ' : ClassInvariantLaw.IsMember P cls Q') :
    ∑' τ, (Q {τ}).toReal * (staleness P cls R F Q' m (cls τ)).toReal -
        ∑' τ, (Q' {τ}).toReal * (staleness P cls R F Q' m (cls τ)).toReal -
        ∑' τ, (Q {τ}).toReal * (staleness P cls R F Q m (cls τ)).toReal +
      ∑' τ, (Q' {τ}).toReal * (staleness P cls R F Q m (cls τ)).toReal ≤ 0 := by
  have := hQ.isProbabilityMeasure
  have := hQ'.isProbabilityMeasure
  obtain ⟨d, -, hd, -⟩ := hQ.exists_density
  obtain ⟨d', -, hd', -⟩ := hQ'.exists_density
  have hsg : ∀ (μ ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Summable fun τ => (μ {τ}).toReal * R.grad F m τ (ν {τ}).toReal := fun μ ν _ _ =>
    ((R.summable_gradient_mul (isLawProfile_lawProfile hF) m ν μ).congr fun τ => by
      rw [mul_comm]; rfl)
  have d1 : ∑' τ, R.grad F m τ (Q {τ}).toReal * ((Q' {τ}).toReal - (Q {τ}).toReal) =
      ∑' τ, (Q' {τ}).toReal * (staleness P cls R F Q m (cls τ)).toReal -
        ∑' τ, (Q {τ}).toReal * (staleness P cls R F Q m (cls τ)).toReal := by
    rw [← tsum_toReal_mul_grad_eq P cls R hF Q m hd, ← tsum_toReal_mul_grad_eq P cls R hF Q m hd',
      ← (hsg Q' Q).tsum_sub (hsg Q Q)]
    exact tsum_congr fun τ => by ring
  have d2 : ∑' τ, R.grad F m τ (Q' {τ}).toReal * ((Q {τ}).toReal - (Q' {τ}).toReal) =
      ∑' τ, (Q {τ}).toReal * (staleness P cls R F Q' m (cls τ)).toReal -
        ∑' τ, (Q' {τ}).toReal * (staleness P cls R F Q' m (cls τ)).toReal := by
    rw [← tsum_toReal_mul_grad_eq P cls R hF Q' m hd,
      ← tsum_toReal_mul_grad_eq P cls R hF Q' m hd', ← (hsg Q Q').tsum_sub (hsg Q' Q')]
    exact tsum_congr fun τ => by ring
  have t1 := R.toReal_perDraw_add_tsum_le hF hm Q Q'
  have t2 := R.toReal_perDraw_add_tsum_le hF hm Q' Q
  rw [d1] at t1
  rw [d2] at t2
  linarith

/-- **A member in stationarity form up to a residual is within `2ε` of the minimiser.** If a member
`Q̃` has class masses `p_c·exp(−λ ς_c(Q̃) + e_c)/Z` on every class of positive base mass, with
`Z > 0` and `|e_c| ≤ ε`, then `KL(Q̃ ‖ Q_λ) ≤ 2ε` for the minimiser `Q_λ` (the two exponential forms
and the tangent inequality of the per-draw reading at both laws). Here the base and the laws of the
history are probability laws, the stage has at least one draw, `λ` is the strength, `p_c` the base's
class mass and `ς_c(Q̃)` the class staleness at `Q̃`. -/
theorem discreteRelEntropy_le_of_residualForm
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) {lam : ℝ≥0}
    {Qs : Measure T} (hmin : IsMinimizer P cls R F m lam Qs) {ε : ℝ} {Qt : Measure T}
    (hQt : ClassInvariantLaw.IsMember P cls Qt)
    (hres : ∃ Z : ℝ, 0 < Z ∧ ∃ e : ι → ℝ, (∀ c, |e c| ≤ ε) ∧ ∀ c : ι,
      P (cls ⁻¹' {c}) ≠ 0 →
      (Qt (cls ⁻¹' {c})).toReal = (P (cls ⁻¹' {c})).toReal *
        Real.exp (-((lam : ℝ) * (staleness P cls R F Qt m c).toReal) + e c) / Z) :
    InformationTheory.discreteRelEntropy Qt Qs ≤ ENNReal.ofReal (2 * ε) := by
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hmin.1)
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQt)
  obtain ⟨Zs, hZs, -, hpts, -⟩ := hmin.exists_factor hF hm
  have hZs0 : 0 < Zs := lt_of_lt_of_le (Real.exp_pos _) hZs
  obtain ⟨Z, hZ, e, he, hcls⟩ := hres
  obtain ⟨d, -, hd, hdc⟩ := (ClassInvariantLaw.IsMember.exists_density
      hQt)
  set w : T → ℝ := fun τ => (P {τ}).toReal with hw
  set qt : T → ℝ := fun τ => (Qt {τ}).toReal with hqt
  set qs : T → ℝ := fun τ => (Qs {τ}).toReal with hqs
  set st : T → ℝ := fun τ => (staleness P cls R F Qt m (cls τ)).toReal with hst
  set ss : T → ℝ := fun τ => (staleness P cls R F Qs m (cls τ)).toReal with hss
  set a : T → ℝ := fun τ => -((lam : ℝ) * st τ) + e (cls τ) - Real.log Z with ha
  set b : T → ℝ := fun τ => -((lam : ℝ) * ss τ) - Real.log Zs with hb
  set D : T → ℝ := fun τ => a τ - b τ with hDdef
  set B : ℝ := max (R.bound F m) 0 with hB
  have hbound : ∀ (μ : Measure T) [IsProbabilityMeasure μ] (c : ι),
      0 ≤ (staleness P cls R F μ m c).toReal ∧ (staleness P cls R F μ m c).toReal ≤ B :=
    fun μ _ c => ⟨ENNReal.toReal_nonneg, by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (staleness_le_bound P cls R hF μ m c)
      rw [ENNReal.toReal_ofReal'] at h
      exact h⟩
  -- the point masses are exponential densities against the base
  have hqtform : ∀ τ, qt τ = w τ * Real.exp (a τ) := fun τ => by
    by_cases hP : P {τ} = 0
    · simp only [hqt, hw, hd τ, hP, mul_zero, ENNReal.toReal_zero, zero_mul]
    · have hpc : P (cls ⁻¹' {cls τ}) ≠ 0 := fun h =>
        hP (measure_mono_null (Set.singleton_subset_iff.2 (Set.mem_singleton (cls τ))) h)
      have hpos : 0 < (P (cls ⁻¹' {cls τ})).toReal :=
        ENNReal.toReal_pos hpc (measure_ne_top _ _)
      have h := hcls (cls τ) hpc
      rw [hdc, ENNReal.toReal_mul] at h
      have hdτ : (d (cls τ)).toReal = Real.exp (-((lam : ℝ) *
          (staleness P cls R F Qt m (cls τ)).toReal) + e (cls τ)) / Z := by
        field_simp at h ⊢
        nlinarith [h]
      simp only [hqt, hw, ha, hst, hd τ, ENNReal.toReal_mul, hdτ, Real.exp_sub,
        Real.exp_log hZ]
      ring
  have hqsform : ∀ τ, qs τ = w τ * Real.exp (b τ) := fun τ => by
    simp only [hqs, hw, hb, hss, hpts τ, Real.exp_sub, Real.exp_log hZs0]
    ring
  have hqtqs : ∀ τ, qt τ = qs τ * Real.exp (D τ) := fun τ => by
    rw [hqtform, hqsform, mul_assoc, ← Real.exp_add]
    simp only [hDdef]
    ring_nf
  have hqsqt : ∀ τ, qs τ = qt τ * Real.exp (-D τ) := fun τ => by
    rw [hqtqs, mul_assoc, ← Real.exp_add]
    simp
  have hqt0 : ∀ τ, 0 ≤ qt τ := fun τ => ENNReal.toReal_nonneg
  have hqs0 : ∀ τ, 0 ≤ qs τ := fun τ => ENNReal.toReal_nonneg
  have hqt1 : HasSum qt 1 := RepeatPenalty.hasSum_toReal_measure_singleton Qt
  have hqs1 : HasSum qs 1 := RepeatPenalty.hasSum_toReal_measure_singleton Qs
  -- the pairings
  have hsumB : ∀ (μ : Measure T) [IsProbabilityMeasure μ] (f : T → ℝ) (M : ℝ),
      (∀ τ, |f τ| ≤ M) → Summable fun τ => (μ {τ}).toReal * f τ := fun μ _ f M hf =>
    Summable.of_norm_bounded
      ((RepeatPenalty.hasSum_toReal_measure_singleton μ).summable.mul_right M) fun τ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hf τ) ENNReal.toReal_nonneg
  have hstB : ∀ τ, |st τ| ≤ B := fun τ => by
    rw [abs_of_nonneg (hbound Qt (cls τ)).1]; exact (hbound Qt (cls τ)).2
  have hssB : ∀ τ, |ss τ| ≤ B := fun τ => by
    rw [abs_of_nonneg (hbound Qs (cls τ)).1]; exact (hbound Qs (cls τ)).2
  have heB : ∀ τ, |e (cls τ)| ≤ ε := fun τ => he _
  set Att := ∑' τ, qt τ * st τ
  set Ats := ∑' τ, qt τ * ss τ
  set Ast := ∑' τ, qs τ * st τ
  set Ass := ∑' τ, qs τ * ss τ
  set Et := ∑' τ, qt τ * e (cls τ)
  set Es := ∑' τ, qs τ * e (cls τ)
  have hAtt : HasSum (fun τ => qt τ * st τ) Att := (hsumB Qt st B hstB).hasSum
  have hAts : HasSum (fun τ => qt τ * ss τ) Ats := (hsumB Qt ss B hssB).hasSum
  have hAst : HasSum (fun τ => qs τ * st τ) Ast := (hsumB Qs st B hstB).hasSum
  have hAss : HasSum (fun τ => qs τ * ss τ) Ass := (hsumB Qs ss B hssB).hasSum
  have hEt : HasSum (fun τ => qt τ * e (cls τ)) Et := (hsumB Qt _ ε heB).hasSum
  have hEs : HasSum (fun τ => qs τ * e (cls τ)) Es := (hsumB Qs _ ε heB).hasSum
  set c0 : ℝ := Real.log Zs - Real.log Z
  have hDexp : ∀ τ, D τ = (lam : ℝ) * ss τ - (lam : ℝ) * st τ + e (cls τ) + c0 := fun τ => by
    simp only [hDdef, ha, hb, c0]
    ring
  have hX : HasSum (fun τ => qt τ * D τ)
      ((lam : ℝ) * Ats - (lam : ℝ) * Att + Et + c0 * 1) := by
    have h := (((hAts.mul_left (lam : ℝ)).sub (hAtt.mul_left (lam : ℝ))).add hEt).add
      (hqt1.mul_left c0)
    exact h.congr_fun fun τ => by rw [hDexp]; ring
  have hY : HasSum (fun τ => qs τ * D τ)
      ((lam : ℝ) * Ass - (lam : ℝ) * Ast + Es + c0 * 1) := by
    have h := (((hAss.mul_left (lam : ℝ)).sub (hAst.mul_left (lam : ℝ))).add hEs).add
      (hqs1.mul_left c0)
    exact h.congr_fun fun τ => by rw [hDexp]; ring
  -- the relative entropy of `Qt` from `Qs`, and the reverse integrands
  have hK1 : ∀ τ, InformationTheory.klTerm (qt τ) (qs τ) =
      ENNReal.ofReal (qt τ * D τ - qt τ + qs τ) ∧ 0 ≤ qt τ * D τ - qt τ + qs τ :=
    fun τ => RepeatPenalty.klTerm_of_eq_mul_exp (hqs0 τ) (hqtqs τ)
  have hK2 : ∀ τ, 0 ≤ qs τ * (-D τ) - qs τ + qt τ :=
    fun τ => (RepeatPenalty.klTerm_of_eq_mul_exp (hqt0 τ) (hqsqt τ)).2
  have hKs := (hX.sub hqt1).add hqs1
  have hK : InformationTheory.discreteRelEntropy Qt Qs =
      ENNReal.ofReal ((lam : ℝ) * Ats - (lam : ℝ) * Att + Et + c0 * 1 - 1 + 1) := by
    rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discDiv, ← hKs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun τ => (hK1 τ).2) hKs.summable]
    exact tsum_congr fun τ => (hK1 τ).1
  have hrev : 0 ≤ -((lam : ℝ) * Ass - (lam : ℝ) * Ast + Es + c0 * 1) - 1 + 1 := by
    have h := ((hY.neg.sub hqs1).add hqt1)
    exact h.nonneg fun τ => by have := hK2 τ; linarith
  have hmono : Ats - Ass - Att + Ast ≤ 0 := tsum_mul_staleness_pairing_nonpos hF hm hQt hmin.1
  -- the residual pairing
  have hEt' : Et ≤ ε := hasSum_le (fun τ => by
      have := mul_le_mul_of_nonneg_left (le_of_abs_le (heB τ)) (hqt0 τ)
      exact this) hEt (hqt1.mul_right ε) |>.trans_eq (one_mul ε)
  have hEs' : -ε ≤ Es := by
    have h : 1 * -ε ≤ Es := hasSum_le (fun τ =>
      mul_le_mul_of_nonneg_left (neg_le_of_abs_le (heB τ)) (hqs0 τ)) (hqs1.mul_right (-ε)) hEs
    simpa using h
  rw [hK]
  refine ENNReal.ofReal_le_ofReal ?_
  have hl : (0 : ℝ) ≤ lam := lam.2
  nlinarith [mul_le_mul_of_nonneg_left hmono hl]

end Residual

/-! ### The chosen minimiser and the truncated projection -/

section Chosen

variable (P : ProbabilityMeasure T) (cls : T → ι) (R : RepeatMeasure T) {F : DrawFamily T κ}
  {m : ℕ}

/-- **The chosen minimiser is the minimiser.** Here the base and the laws of the history are
probability laws and the stage has at least one draw. -/
theorem isMinimizer_minimizer (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) (lam : ℝ≥0) :
    IsMinimizer (P : Measure T) cls R F m lam (minimizer P cls R F m lam) :=
  minimizer_spec P cls R F m lam ⟨_, isMinimizer_stationaryLaw hF hm lam⟩

/-- **Every minimiser is the chosen minimiser.** Here the base and the laws of the history are
probability laws and the stage has at least one draw. -/
theorem IsMinimizer.eq_minimizer (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) {lam : ℝ≥0} {Q : Measure T}
    (h : IsMinimizer (P : Measure T) cls R F m lam Q) : Q = minimizer P cls R F m lam :=
  h.eq hF hm (isMinimizer_minimizer P cls R hF hm lam)

/-- The chosen minimiser is the law in stationarity form. Here the base and the laws of the history
are probability laws and the stage has at least one draw. -/
theorem minimizer_eq_stationaryLaw (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) (lam : ℝ≥0) :
    (minimizer P cls R F m lam : Measure T) = stationaryLaw (P : Measure T) cls R F m lam :=
  (isMinimizer_minimizer P cls R hF hm lam).eq_stationaryLaw hF hm

/-- **At strength `0` the chosen minimiser is the base.** -/
theorem minimizer_zero (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) :
    (minimizer P cls R F m 0 : Measure T) = P :=
  ((isMinimizer_zero (P : Measure T) cls R F m).eq_minimizer P cls R hF hm).symm

variable (sz : T → ℕ) (J : ℕ∞)

/-- **The truncated projection is the minimiser** over the family truncated at `J`. Here the base
and the laws of the history are probability laws and the stage has at least one draw. -/
theorem isMinimizer_truncatedProjection (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) (lam : ℝ≥0) :
    IsMinimizer (P : Measure T) (truncatedSize sz J) R F m lam
      (truncatedProjection P sz J R F m lam) :=
  isMinimizer_minimizer P _ R hF hm lam

/-- **Every minimiser over the family truncated at `J` is the truncated projection.** Here the base
and the laws of the history are probability laws and the stage has at least one draw. -/
theorem IsMinimizer.eq_truncatedProjection
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) {lam : ℝ≥0}
    {Q : Measure T} (h : IsMinimizer (P : Measure T) (truncatedSize sz J) R F m lam Q) :
    Q = truncatedProjection P sz J R F m lam :=
  h.eq_minimizer P _ R hF hm

/-- **At strength `0` the truncated projection is the base.** Here the base and the laws of the
history are probability laws and the stage has at least one draw. -/
theorem truncatedProjection_zero (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) : (truncatedProjection P sz J R F m 0 : Measure T) = P :=
  minimizer_zero P _ R hF hm

end Chosen

/-! ### Along the strength -/

section Strength

variable (P : ProbabilityMeasure T) (cls : T → ι) (R : RepeatMeasure T) {F : DrawFamily T κ}
  {m : ℕ}

omit [MeasurableSingletonClass T] [Countable T] in
/-- **The reading is the per-draw reading rescaled**: `ℛ(N; Q) = m·r(N; Q)/N`, `N` the history's
draws plus `m` and `r` the per-draw reading, at a stage of `m ≥ 1` draws from a probability law `Q`.
Here the laws of the history are probability laws. -/
lemma reading_eq_mul_toReal_perDraw (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q : Measure T) [IsProbabilityMeasure Q] (hm : 1 ≤ m) :
    R.reading F Q m = m * (R.perDraw F Q m).toReal / (F.drawCount + m) := by
  rw [R.reading_eq hF, R.toReal_perDraw hF]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp

/-- **The exchange inequality**: `(λ − μ)·(r(Q_λ) − r(Q_μ)) ≤ 0`, from adding the two minimisations
at `λ` and at `μ`. Here `Q_λ` is the chosen minimiser at strength `λ` and `r` the per-draw reading,
the base and the laws of the history are probability laws, and the stage has at least one draw. -/
theorem exchange_minimizer (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m)
    (lam mu : ℝ≥0) :
    ((lam : ℝ) - mu) * ((R.perDraw F (minimizer P cls R F m lam) m).toReal -
      (R.perDraw F (minimizer P cls R F m mu) m).toReal) ≤ 0 := by
  have h₁ := isMinimizer_minimizer P cls R hF hm lam
  have h₂ := isMinimizer_minimizer P cls R hF hm mu
  have hK₁ := h₁.discreteRelEntropy_ne_top hm
  have hK₂ := h₂.discreteRelEntropy_ne_top hm
  have hr₁ := R.perDraw_ne_top (F := F) (minimizer P cls R F m lam : Measure T) hm
  have hr₂ := R.perDraw_ne_top (F := F) (minimizer P cls R F m mu : Measure T) hm
  have a : (lagrangian (P : Measure T) R F m lam (minimizer P cls R F m lam)).toReal ≤
      (lagrangian (P : Measure T) R F m lam (minimizer P cls R F m mu)).toReal :=
    ENNReal.toReal_mono (lagrangian_ne_top_of hK₂ hr₂) (h₁.2 _ h₂.1)
  have b : (lagrangian (P : Measure T) R F m mu (minimizer P cls R F m mu)).toReal ≤
      (lagrangian (P : Measure T) R F m mu (minimizer P cls R F m lam)).toReal :=
    ENNReal.toReal_mono (lagrangian_ne_top_of hK₁ hr₁) (h₂.2 _ h₁.1)
  rw [toReal_lagrangian hK₁ hr₁, toReal_lagrangian hK₂ hr₂] at a b
  linarith

/-- **The per-draw reading of the minimiser is nonincreasing in the strength.** Here the base and
the laws of the history are probability laws and the stage has at least one draw. -/
theorem antitone_perDraw_minimizer (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) : Antitone fun lam => R.perDraw F (minimizer P cls R F m lam) m := by
  intro lam mu hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · rw [← ENNReal.toReal_le_toReal (R.perDraw_ne_top _ hm) (R.perDraw_ne_top _ hm)]
    have h := exchange_minimizer P cls R hF hm lam mu
    have hneg : (lam : ℝ) - mu < 0 := sub_neg.2 (by exact_mod_cast hlt)
    nlinarith

/-- **The relative entropy of the minimiser is nondecreasing in the strength.** Here the base and
the laws of the history are probability laws and the stage has at least one draw. -/
theorem monotone_discreteRelEntropy_minimizer
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) :
    Monotone fun lam =>
      InformationTheory.discreteRelEntropy (minimizer P cls R F m lam : Measure T) (P : Measure T)
          := by
  intro lam mu hle
  have h₁ := isMinimizer_minimizer P cls R hF hm lam
  have h₂ := isMinimizer_minimizer P cls R hF hm mu
  have hK₁ := h₁.discreteRelEntropy_ne_top hm
  have hK₂ := h₂.discreteRelEntropy_ne_top hm
  have hr₁ := R.perDraw_ne_top (F := F) (minimizer P cls R F m lam : Measure T) hm
  have hr₂ := R.perDraw_ne_top (F := F) (minimizer P cls R F m mu : Measure T) hm
  have hr := ENNReal.toReal_mono hr₁ (antitone_perDraw_minimizer P cls R hF hm hle)
  have a : (lagrangian (P : Measure T) R F m lam (minimizer P cls R F m lam)).toReal ≤
      (lagrangian (P : Measure T) R F m lam (minimizer P cls R F m mu)).toReal :=
    ENNReal.toReal_mono (lagrangian_ne_top_of hK₂ hr₂) (h₁.2 _ h₂.1)
  rw [toReal_lagrangian hK₁ hr₁, toReal_lagrangian hK₂ hr₂] at a
  rw [← ENNReal.toReal_le_toReal hK₁ hK₂]
  nlinarith [mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg lam)]

/-- **The reading of the run along the minimiser is nonincreasing in the strength.** Here the base
and the laws of the history are probability laws and the stage has at least one draw. -/
theorem antitone_reading_minimizer (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) : Antitone fun lam => R.reading F (minimizer P cls R F m lam) m := by
  intro lam mu hle
  simp only
  rw [reading_eq_mul_toReal_perDraw R hF _ hm, reading_eq_mul_toReal_perDraw R hF _ hm]
  have h := ENNReal.toReal_mono (R.perDraw_ne_top _ hm)
    (antitone_perDraw_minimizer P cls R hF hm hle)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m))
    (by positivity)

/-- **The relative entropy of the minimiser is continuous in the strength.** Here the base and the
laws of the history are probability laws and the stage has at least one draw. -/
theorem continuous_discreteRelEntropy_minimizer
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) :
    Continuous fun lam =>
      InformationTheory.discreteRelEntropy (minimizer P cls R F m lam : Measure T) (P : Measure T)
          := by
  have e : (fun lam =>
      InformationTheory.discreteRelEntropy (minimizer P cls R F m lam : Measure T) (P : Measure T))
          =
      fun lam => InformationTheory.discreteRelEntropy (stationaryLaw (P : Measure T) cls R F m lam)
          P :=
    funext fun lam => by rw [minimizer_eq_stationaryLaw P cls R hF hm]
  rw [e]
  exact continuous_discreteRelEntropy_stationaryLaw (P : Measure T) cls R F m hF

/-- **The per-draw reading of the minimiser is continuous in the strength.** Here the base and the
laws of the history are probability laws and the stage has at least one draw. -/
theorem continuous_perDraw_minimizer (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) : Continuous fun lam => R.perDraw F (minimizer P cls R F m lam) m := by
  have e : (fun lam => R.perDraw F (minimizer P cls R F m lam) m) =
      fun lam => R.perDraw F (stationaryLaw (P : Measure T) cls R F m lam) m :=
    funext fun lam => by rw [minimizer_eq_stationaryLaw P cls R hF hm]
  rw [e]
  exact continuous_perDraw_stationaryLaw (P : Measure T) cls R F m hF hm

/-- **The reading of the run along the minimiser is continuous in the strength.** Here the base and
the laws of the history are probability laws and the stage has at least one draw. -/
theorem continuous_reading_minimizer (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) : Continuous fun lam => R.reading F (minimizer P cls R F m lam) m := by
  have e : (fun lam => R.reading F (minimizer P cls R F m lam) m) =
      fun lam => R.reading F (stationaryLaw (P : Measure T) cls R F m lam) m :=
    funext fun lam => by rw [minimizer_eq_stationaryLaw P cls R hF hm]
  rw [e]
  exact continuous_reading_stationaryLaw (P : Measure T) cls R F m hF

end Strength

/-! ### The least strength meeting a budget -/

section Budget

variable (P : ProbabilityMeasure T) (sz : T → ℕ) (J : ℕ∞) (R : RepeatMeasure T)
  {F : DrawFamily T κ} {m : ℕ}

/-- **The least strength is attained whenever it is finite**: the strengths at which the truncated
projection meets the budget form a closed set (the reading is continuous in the strength), and the
least strength is its least element. Here the base and the laws of the history are probability laws
and the stage has at least one draw. -/
theorem isLeast_leastStrength (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m)
    {δ : ℝ} (h : leastStrength P sz J R F m δ ≠ ⊤) :
    IsLeast {lam : ℝ≥0 | R.reading F (truncatedProjection P sz J R F m lam) m ≤ δ}
      (leastStrength P sz J R F m δ).toNNReal := by
  set A := {lam : ℝ≥0 | R.reading F (truncatedProjection P sz J R F m lam) m ≤ δ}
  have hA : IsClosed A :=
    isClosed_le (continuous_reading_minimizer P (truncatedSize sz J) R hF hm) continuous_const
  have hne : A.Nonempty := by
    by_contra hemp
    apply h
    rw [leastStrength_eq]
    exact iInf₂_eq_top.2 fun lam hlam => absurd ⟨lam, hlam⟩ hemp
  have heq : leastStrength P sz J R F m δ = ((sInf A : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_sInf hne, leastStrength_eq]
    rfl
  rw [heq, ENNReal.toNNReal_coe]
  exact ⟨hA.csInf_mem hne (OrderBot.bddBelow A), fun b hb => csInf_le (OrderBot.bddBelow A) hb⟩

/-- **The least strength is `0` exactly when the base meets the budget.** Here the base and the laws
of the history are probability laws and the stage has at least one draw. -/
theorem leastStrength_eq_zero_iff (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) {δ : ℝ} :
    leastStrength P sz J R F m δ = 0 ↔ R.reading F (P : Measure T) m ≤ δ := by
  have h0 := truncatedProjection_zero P R sz J hF hm
  constructor
  · intro h
    have hl := (isLeast_leastStrength P sz J R hF hm (h ▸ ENNReal.zero_ne_top)).1
    rw [h, ENNReal.toNNReal_zero] at hl
    have hl' : R.reading F (truncatedProjection P sz J R F m 0 : Measure T) m ≤ δ := hl
    rwa [h0] at hl'
  · intro h
    have hle : leastStrength P sz J R F m δ ≤ ((0 : ℝ≥0) : ℝ≥0∞) := leastStrength_le (by rwa [h0])
    rwa [ENNReal.coe_zero, nonpos_iff_eq_zero] at hle

/-- When the base meets the budget the least strength is finite. Here the base and the laws of the
history are probability laws and the stage has at least one draw. -/
theorem leastStrength_ne_top_of_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) {δ : ℝ} (h : R.reading F (P : Measure T) m ≤ δ) :
    leastStrength P sz J R F m δ ≠ ⊤ := by
  rw [(leastStrength_eq_zero_iff P sz J R hF hm).2 h]
  exact ENNReal.zero_ne_top

/-- **A member of finite relative entropy strictly within the budget makes the least strength
finite**: at strength `λ` the minimiser's per-draw reading is at most `r(Q) + KL(Q ‖ P)/λ`. Here the
base and the laws of the history are probability laws and the stage has at least one draw. -/
theorem leastStrength_ne_top_of_lt (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) {δ : ℝ} {Q : Measure T} (hQ : ClassInvariantLaw.IsMember (P : Measure T)
        (truncatedSize sz J) Q)
    (hK : InformationTheory.discreteRelEntropy Q P ≠ ⊤) (hlt : R.reading F Q m < δ) :
    leastStrength P sz J R F m δ ≠ ⊤ := by
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ)
  set N : ℝ := (F.drawCount : ℝ) + m with hNdef
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : 0 < N := by rw [hNdef]; positivity
  set K := (InformationTheory.discreteRelEntropy Q P).toReal
  set r := (R.perDraw F Q m).toReal
  set g := δ - R.reading F Q m with hg
  have hgpos : 0 < g := sub_pos.2 hlt
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ m * K / (N * g) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg m) hK0) (mul_pos hN hgpos).le
  set lam : ℝ≥0 := ⟨m * K / (N * g) + 1, add_nonneg hq0 zero_le_one⟩ with hlam
  have hlamv : (lam : ℝ) = m * K / (N * g) + 1 := rfl
  have hlampos : (0 : ℝ) < lam := by rw [hlamv]; exact add_pos_of_nonneg_of_pos hq0 one_pos
  have hmin := isMinimizer_truncatedProjection P R sz J hF hm lam
  have hKl := hmin.discreteRelEntropy_ne_top hm
  have hrl := R.perDraw_ne_top (F := F) (truncatedProjection P sz J R F m lam : Measure T) hm
  have hrQ := R.perDraw_ne_top (F := F) Q hm
  have a : (lagrangian (P : Measure T) R F m lam (truncatedProjection P sz J R F m lam)).toReal ≤
      (lagrangian (P : Measure T) R F m lam Q).toReal :=
    ENNReal.toReal_mono (lagrangian_ne_top_of hK hrQ) (hmin.2 Q hQ)
  rw [toReal_lagrangian hKl hrl, toReal_lagrangian hK hrQ] at a
  refine ne_top_of_le_ne_top ENNReal.coe_ne_top (leastStrength_le (lam := lam) ?_)
  rw [reading_eq_mul_toReal_perDraw R hF _ hm, div_le_iff₀ hN]
  have hrep := reading_eq_mul_toReal_perDraw R hF Q hm
  have hδ : δ * N = m * r + g * N := by
    rw [hg, hrep]; field_simp; ring
  have hKl0 : 0 ≤
      (InformationTheory.discreteRelEntropy (truncatedProjection P sz J R F m lam : Measure T)
          P).toReal :=
    ENNReal.toReal_nonneg
  have hlK : m * K ≤ lam * (N * g) := by
    have : m * K / (N * g) ≤ lam := by rw [hlamv]; linarith
    rwa [div_le_iff₀ (by positivity)] at this
  set rl := (R.perDraw F (truncatedProjection P sz J R F m lam : Measure T) m).toReal
  have h1 : (lam : ℝ) * rl ≤ K + lam * r := by linarith
  have h2 : (lam : ℝ) * (m * rl) ≤ lam * (m * r + g * N) := by nlinarith
  rw [hδ]
  exact le_of_mul_le_mul_left h2 hlampos

/-- **The projection at the least strength is the constrained optimum**: a member meeting the
budget, of least relative entropy from the base among the members meeting the budget, and the only
one of that relative entropy. Here the least strength is finite, the base and the laws of the
history are probability laws, and the stage has at least one draw. -/
theorem leastStrength_optimal (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m)
    {δ : ℝ} (h : leastStrength P sz J R F m δ ≠ ⊤) {Qstar : Measure T}
    (hQstar : Qstar = truncatedProjection P sz J R F m (leastStrength P sz J R F m δ).toNNReal) :
    ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Qstar ∧ R.reading F Qstar m ≤ δ
        ∧
      ∀ Q : Measure T, ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q →
        R.reading F Q m ≤ δ →
          InformationTheory.discreteRelEntropy Qstar P ≤ InformationTheory.discreteRelEntropy Q P ∧
            (InformationTheory.discreteRelEntropy Q P = InformationTheory.discreteRelEntropy Qstar P
                → Q = Qstar) := by
  subst hQstar
  set lstar := (leastStrength P sz J R F m δ).toNNReal with hlstar
  have hlst := isLeast_leastStrength P sz J R hF hm h
  have hmin := isMinimizer_truncatedProjection P R sz J hF hm lstar
  refine ⟨hmin.1, hlst.1, fun Q hQ hQδ => ?_⟩
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ)
  rcases eq_or_ne lstar 0 with h0 | hpos
  · rw [h0, truncatedProjection_zero P R sz J hF hm, InformationTheory.discreteRelEntropy_self]
    exact ⟨zero_le, fun hQ0 => ClassInvariantLaw.eq_of_discreteRelEntropy_eq_zero hQ0⟩
  -- at a positive least strength the budget is met with equality
  set Qs : Measure T := (truncatedProjection P sz J R F m lstar : Measure T) with hQs
  have hge : δ ≤ R.reading F Qs m := by
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    have hopen : {lam : ℝ≥0 | R.reading F (truncatedProjection P sz J R F m lam) m < δ}
        ∈ 𝓝 lstar := (isOpen_lt (continuous_reading_minimizer P (truncatedSize sz J) R hF hm)
          continuous_const).mem_nhds hlt'
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hopen ⟨0, pos_iff_ne_zero.2 hpos⟩
    obtain ⟨l', h1, h2⟩ := exists_between hl
    have h3 : R.reading F (truncatedProjection P sz J R F m l' : Measure T) m < δ :=
      hsub ⟨h1, h2.le⟩
    exact absurd (hlst.2 h3.le) (not_le.2 h2)
  have hr : (R.perDraw F Q m).toReal ≤ (R.perDraw F Qs m).toReal := by
    have hle := hQδ.trans hge
    rw [reading_eq_mul_toReal_perDraw R hF _ hm, reading_eq_mul_toReal_perDraw R hF _ hm] at hle
    have hN : (0 : ℝ) < (F.drawCount : ℝ) + m := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_div_iff_of_pos_right hN] at hle
    exact le_of_mul_le_mul_left hle hm0
  have hKs := hmin.discreteRelEntropy_ne_top hm
  have hrs := R.perDraw_ne_top (F := F) (truncatedProjection P sz J R F m lstar : Measure T) hm
  have hrQ := R.perDraw_ne_top (F := F) Q hm
  by_cases hKQ : InformationTheory.discreteRelEntropy Q P = ⊤
  · refine ⟨hKQ ▸ le_top, fun heq => absurd (heq ▸ hKQ) hKs⟩
  have a : (lagrangian (P : Measure T) R F m lstar Qs).toReal ≤
      (lagrangian (P : Measure T) R F m lstar Q).toReal :=
    ENNReal.toReal_mono (lagrangian_ne_top_of hKQ hrQ) (hmin.2 Q hQ)
  rw [toReal_lagrangian hKs hrs, toReal_lagrangian hKQ hrQ] at a
  have hl0 : (0 : ℝ) ≤ lstar := NNReal.coe_nonneg _
  have hKle : (InformationTheory.discreteRelEntropy (truncatedProjection P sz J R F m lstar :
      Measure T) P).toReal ≤
      (InformationTheory.discreteRelEntropy Q P).toReal := by
    nlinarith [mul_le_mul_of_nonneg_left hr hl0]
  refine ⟨(ENNReal.toReal_le_toReal hKs hKQ).1 hKle, fun heq => ?_⟩
  have hLQ : lagrangian (P : Measure T) R F m lstar Q ≤
      lagrangian (P : Measure T) R F m lstar (truncatedProjection P sz J R F m lstar) := by
    rw [← ENNReal.toReal_le_toReal (lagrangian_ne_top_of hKQ hrQ) (lagrangian_ne_top_of hKs hrs),
      toReal_lagrangian hKQ hrQ, toReal_lagrangian hKs hrs, heq]
    nlinarith [mul_le_mul_of_nonneg_left hr hl0]
  exact IsMinimizer.eq_truncatedProjection P R sz J hF hm
    ⟨hQ, fun Q' hQ' => hLQ.trans (hmin.2 Q' hQ')⟩

end Budget

/-! ### At a stage of a run -/

section Stage

open StageClock

variable (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T) {N : ℕ → ℕ} {σ : ℝ}
  {law : ℕ → ProbabilityMeasure T} {j : ℕ} {hist : DrawFamily T (Fin j)} {nj : ℕ}

/-- **The ramp of a stage over a repeat measure: convexity and a unique minimiser.** Against the
history of a stage on checkpoints with slack, with the stage's own draws and a probability base: the
per-draw reading is convex along mixtures of members of the family truncated at `J`, the relative
entropy is strictly convex between distinct members of finite relative entropy, the objective has
exactly one minimiser over the family, and the truncated projection is that minimiser. -/
theorem stageProjection_convex_unique (hN : IsSlackCheckpoints N σ)
    (hhist : hist = earlierStages N law j) (hnj : nj = stageDrawCount N (N (j + 1)) j)
    (lam : ℝ≥0) (J : ℕ∞) :
    (∀ Q₁ Q₂ : Measure T,
      ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q₁ →
      ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q₂ →
      ∀ a : ℝ≥0, a ≤ 1 →
        R.perDraw hist (a • Q₁ + (1 - a) • Q₂) nj ≤
          (a : ℝ≥0∞) * R.perDraw hist Q₁ nj + ((1 - a : ℝ≥0) : ℝ≥0∞) * R.perDraw hist Q₂ nj) ∧
    (∀ Q₁ Q₂ : Measure T,
      ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q₁ →
      ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q₂ →
      Q₁ ≠ Q₂ →
      InformationTheory.discreteRelEntropy Q₁ (P : Measure T) ≠ ⊤ →
      InformationTheory.discreteRelEntropy Q₂ (P : Measure T) ≠ ⊤ →
      ∀ a : ℝ≥0, 0 < a → a < 1 →
        InformationTheory.discreteRelEntropy (a • Q₁ + (1 - a) • Q₂) (P : Measure T) <
          (a : ℝ≥0∞) * InformationTheory.discreteRelEntropy Q₁ (P : Measure T) +
            ((1 - a : ℝ≥0) : ℝ≥0∞) * InformationTheory.discreteRelEntropy Q₂ (P : Measure T)) ∧
    (∃! Q : Measure T, IsMinimizer (P : Measure T) (truncatedSize sz J) R hist nj lam Q) ∧
    IsMinimizer (P : Measure T) (truncatedSize sz J) R hist nj lam
      (truncatedProjection P sz J R hist nj lam : Measure T) := by
  subst hhist hnj
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N law j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ stageDrawCount N (N (j + 1)) j := hN.stageDrawCount_pos j
  refine ⟨fun Q₁ Q₂ h₁ h₂ a ha => ?_, fun Q₁ Q₂ h₁ h₂ hne hK₁ hK₂ a ha0 ha1 => ?_,
    existsUnique_isMinimizer hF hm lam, isMinimizer_truncatedProjection P R sz J hF hm lam⟩
  · have := (ClassInvariantLaw.IsMember.isProbabilityMeasure h₁)
    have := (ClassInvariantLaw.IsMember.isProbabilityMeasure h₂)
    exact R.perDraw_mix_le hF Q₁ Q₂ ha _
  · have := (ClassInvariantLaw.IsMember.isProbabilityMeasure h₁)
    have := (ClassInvariantLaw.IsMember.isProbabilityMeasure h₂)
    exact RepeatPenalty.discreteRelEntropy_mix_lt _ hne hK₁ hK₂ ha0 ha1

/-- **The stationarity certificate of a stage over a repeat measure.** Against the history of a
stage on checkpoints with slack, with the stage's own draws and a probability base, a member of the
family truncated at `J` is the minimiser of the penalised objective exactly when it is in
stationarity form. -/
theorem stageProjection_isMinimizer_iff (hN : IsSlackCheckpoints N σ)
    (hhist : hist = earlierStages N law j) (hnj : nj = stageDrawCount N (N (j + 1)) j)
    (lam : ℝ≥0) (J : ℕ∞) :
    ∀ Q : Measure T, ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q →
      (IsMinimizer (P : Measure T) (truncatedSize sz J) R hist nj lam Q ↔
        IsStationaryForm (P : Measure T) (truncatedSize sz J) R hist nj lam Q) := by
  subst hhist hnj
  exact fun Q hQ => isMinimizer_iff_isStationaryForm
    (fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i)
    (hN.stageDrawCount_pos j) hQ

/-- **The ramp of a stage along the strength, over a repeat measure.** Against the history of a
stage on checkpoints with slack, with the stage's own draws and a probability base: at strength `0`
the projection is the base; the relative entropy of the projection is nondecreasing and its per-draw
reading and reading are nonincreasing in the strength; all three are continuous in the strength, at
every level `J`. -/
theorem stageProjection_strength (hN : IsSlackCheckpoints N σ)
    (hhist : hist = earlierStages N law j) (hnj : nj = stageDrawCount N (N (j + 1)) j)
    (J : ℕ∞) :
    (truncatedProjection P sz J R hist nj 0 : Measure T) = P ∧
    Monotone (fun lam : ℝ≥0 => InformationTheory.discreteRelEntropy
      (truncatedProjection P sz J R hist nj lam : Measure T) (P : Measure T)) ∧
    Antitone (fun lam : ℝ≥0 => R.perDraw hist
      (truncatedProjection P sz J R hist nj lam : Measure T) nj) ∧
    Antitone (fun lam : ℝ≥0 => R.reading hist
      (truncatedProjection P sz J R hist nj lam : Measure T) nj) ∧
    Continuous (fun lam : ℝ≥0 => InformationTheory.discreteRelEntropy
      (truncatedProjection P sz J R hist nj lam : Measure T) (P : Measure T)) ∧
    Continuous (fun lam : ℝ≥0 => R.perDraw hist
      (truncatedProjection P sz J R hist nj lam : Measure T) nj) ∧
    Continuous (fun lam : ℝ≥0 => R.reading hist
      (truncatedProjection P sz J R hist nj lam : Measure T) nj) := by
  subst hhist hnj
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N law j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ stageDrawCount N (N (j + 1)) j := hN.stageDrawCount_pos j
  exact ⟨truncatedProjection_zero P R sz J hF hm,
    monotone_discreteRelEntropy_minimizer P _ R hF hm,
    antitone_perDraw_minimizer P _ R hF hm, antitone_reading_minimizer P _ R hF hm,
    continuous_discreteRelEntropy_minimizer P _ R hF hm,
    continuous_perDraw_minimizer P _ R hF hm, continuous_reading_minimizer P _ R hF hm⟩

/-- **The constrained form of a stage's ramp, over a repeat measure.** Against the history of a
stage on checkpoints with slack, with the stage's own draws and a probability base, at a finite
level `J`, when the base meets the budget `δ` on the reading or some member of the truncated family
has reading below `δ`: the least strength is finite and is the least strength at which the
projection meets the budget; the projection at the least strength is a member meeting the budget, of
least relative entropy from the base among the members meeting the budget and the only one of that
relative entropy; and the least strength is `0` exactly when the base meets the budget. -/
theorem stageProjection_budget (hN : IsSlackCheckpoints N σ)
    (hhist : hist = earlierStages N law j) (hnj : nj = stageDrawCount N (N (j + 1)) j)
    (J : ℕ) {δ : ℝ}
    (hatt : R.reading hist (P : Measure T) nj ≤ δ ∨
      ∃ Q : Measure T, ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q ∧
        R.reading hist Q nj < δ)
    {Qstar : Measure T}
    (hQstar : Qstar = (truncatedProjection P sz J R hist nj
      (leastStrength P sz J R hist nj δ).toNNReal : Measure T)) :
    leastStrength P sz J R hist nj δ ≠ ⊤ ∧
    IsLeast {lam : ℝ≥0 | R.reading hist
        (truncatedProjection P sz J R hist nj lam : Measure T) nj ≤ δ}
      (leastStrength P sz J R hist nj δ).toNNReal ∧
    ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Qstar ∧
    R.reading hist Qstar nj ≤ δ ∧
    (∀ Q : Measure T, ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q →
      R.reading hist Q nj ≤ δ →
        InformationTheory.discreteRelEntropy Qstar (P : Measure T)
            ≤ InformationTheory.discreteRelEntropy Q (P : Measure T) ∧
        (InformationTheory.discreteRelEntropy Q (P : Measure T)
            = InformationTheory.discreteRelEntropy Qstar (P : Measure T) →
          Q = Qstar)) ∧
    (leastStrength P sz J R hist nj δ = 0 ↔ R.reading hist (P : Measure T) nj ≤ δ) := by
  subst hhist hnj
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N law j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ stageDrawCount N (N (j + 1)) j := hN.stageDrawCount_pos j
  have hfin : leastStrength P sz J R (earlierStages N law j)
      (stageDrawCount N (N (j + 1)) j) δ ≠ ⊤ :=
    hatt.elim (leastStrength_ne_top_of_le P sz J R hF hm) fun ⟨Q, hQ, hlt⟩ =>
      leastStrength_ne_top_of_lt P sz J R hF hm hQ
        (ClassInvariantLaw.discreteRelEntropy_ne_top_of_finite_range
          (ClassInvariantLaw.finite_range_truncatedSize sz J) hQ) hlt
  obtain ⟨h1, h2, h3⟩ := leastStrength_optimal P sz J R hF hm hfin hQstar
  exact ⟨hfin, isLeast_leastStrength P sz J R hF hm hfin, h1, h2, h3,
    leastStrength_eq_zero_iff P sz J R hF hm⟩

/-- **A certified reading bounds the ramp's excess relative entropy.** If the minimiser `Q_λ` of the
penalised objective has reading at least `lo` and a member `Q` of the family has reading at most
`δ`, then `KL(Q_λ ‖ P)` exceeds `KL(Q ‖ P)` by at most `λ·((N_F + m)/m)·(δ − lo)`, by comparing the
objective at the two laws. Here the base and the laws of the history are probability laws, `N_F` is
the number of the history's draws, the stage has `m ≥ 1` draws, `λ` is the strength, and a negative
bound counts as `0`. -/
theorem discreteRelEntropy_le_add_of_isMinimizer {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {ι : Type*} {κ : Type*} {P : MeasureTheory.Measure T}
    [MeasureTheory.IsProbabilityMeasure P] {cls : T → ι}
    {R : PricedGrammars.RepeatMeasure T}
    {F : PricedGrammars.Occupancy.DrawFamily T κ} {m : ℕ}
    (hF : ∀ k ∈ F.stages, MeasureTheory.IsProbabilityMeasure (F.law k)) (hm : (1 : ℕ) ≤ m)
    {lam : NNReal} {Qs : MeasureTheory.Measure T}
    (hmin : PricedGrammars.Ramp.IsMinimizer P cls R F m lam Qs) {lo δ : ℝ}
    (hlo : lo ≤ R.reading F Qs m) {Q : MeasureTheory.Measure T}
    (hQ : ClassInvariantLaw.IsMember P cls Q) (hQδ : R.reading F Q m ≤ δ) :
    InformationTheory.discreteRelEntropy Qs P ≤ InformationTheory.discreteRelEntropy Q P +
    ENNReal.ofReal ((↑lam : ℝ) * (((↑F.drawCount : ℝ) + (↑m : ℝ)) / (↑m : ℝ)) * (δ - lo)) := by
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hmin.1)
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ)
  by_cases hKQ : InformationTheory.discreteRelEntropy Q P = ⊤
  · rw [hKQ, top_add]
    exact le_top
  have hKs := hmin.discreteRelEntropy_ne_top hm
  have hrs := R.perDraw_ne_top (F := F) Qs hm
  have hrQ := R.perDraw_ne_top (F := F) Q hm
  have a : (lagrangian P R F m lam Qs).toReal ≤ (lagrangian P R F m lam Q).toReal :=
    ENNReal.toReal_mono (lagrangian_ne_top_of hKQ hrQ) (hmin.2 Q hQ)
  rw [toReal_lagrangian hKs hrs, toReal_lagrangian hKQ hrQ] at a
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD : (0 : ℝ) < (F.drawCount : ℝ) + m := by positivity
  have r1 : (R.perDraw F Qs m).toReal = ((F.drawCount : ℝ) + m) / m * R.reading F Qs m := by
    rw [reading_eq_mul_toReal_perDraw R hF Qs hm]
    field_simp
  have r2 : (R.perDraw F Q m).toReal = ((F.drawCount : ℝ) + m) / m * R.reading F Q m := by
    rw [reading_eq_mul_toReal_perDraw R hF Q hm]
    field_simp
  rw [r1, r2] at a
  have hl0 : (0 : ℝ) ≤ lam := lam.2
  have hDm : (0 : ℝ) ≤ ((F.drawCount : ℝ) + m) / m := by positivity
  have key : (InformationTheory.discreteRelEntropy Qs P).toReal ≤
      (InformationTheory.discreteRelEntropy Q P).toReal + lam * (((F.drawCount : ℝ) + m) / m) * (δ
          - lo) := by
    nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub hQδ hlo) (mul_nonneg hl0 hDm)]
  calc InformationTheory.discreteRelEntropy Qs P
      = ENNReal.ofReal (InformationTheory.discreteRelEntropy Qs P).toReal :=
        (ENNReal.ofReal_toReal hKs).symm
    _ ≤ ENNReal.ofReal ((InformationTheory.discreteRelEntropy Q P).toReal +
          lam * (((F.drawCount : ℝ) + m) / m) * (δ - lo)) := ENNReal.ofReal_le_ofReal key
    _ ≤ ENNReal.ofReal (InformationTheory.discreteRelEntropy Q P).toReal +
          ENNReal.ofReal (lam * (((F.drawCount : ℝ) + m) / m) * (δ - lo)) :=
        ENNReal.ofReal_add_le
    _ = _ := by rw [ENNReal.ofReal_toReal hKQ]

/-- **The certified strength bracket**: if the truncated ramp at `lo` has reading above `δ` and the
one at `hi` has reading at most `δ`, then `lo < λ(J) ≤ hi`, at every level `J : ℕ∞`, `λ(J)` the
least strength meeting the budget `δ` on the reading. Here the base and the laws of the history are
probability laws and the stage has at least one draw. -/
theorem lt_leastStrength_le_of_bracket {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] {κ : Type*} (P : MeasureTheory.ProbabilityMeasure T) (sz : T → ℕ) (J : ℕ∞)
    (R : PricedGrammars.RepeatMeasure T)
    {F : PricedGrammars.Occupancy.DrawFamily T κ} {m : ℕ}
    (hF : ∀ k ∈ F.stages, MeasureTheory.IsProbabilityMeasure (F.law k)) (hm : (1 : ℕ) ≤ m) {δ : ℝ}
    {lo hi : NNReal}
    (hlo : δ < R.reading F (↑(PricedGrammars.Ramp.truncatedProjection P sz J R F m lo) :
        MeasureTheory.Measure T) m)
    (hhi : R.reading F (↑(PricedGrammars.Ramp.truncatedProjection P sz J R F m hi) :
        MeasureTheory.Measure T) m ≤ δ) :
    (↑lo : ENNReal) < PricedGrammars.Ramp.leastStrength P sz J R F m δ ∧
    PricedGrammars.Ramp.leastStrength P sz J R F m δ ≤ (↑hi : ENNReal) := by
  have hle : leastStrength P sz J R F m δ ≤ hi := leastStrength_le hhi
  refine ⟨?_, hle⟩
  have hne : leastStrength P sz J R F m δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hl := isLeast_leastStrength P sz J R hF hm hne
  by_contra hcon
  rw [not_lt] at hcon
  have hl' : (leastStrength P sz J R F m δ).toNNReal ≤ lo := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]
    exact hcon
  have hanti := antitone_reading_minimizer P (truncatedSize sz J) R hF hm hl'
  exact absurd (hanti.trans hl.1) (not_le.2 hlo)

/-- **Certified readings of a stage's ramp over a repeat measure.** Against the history of stage `j`
on checkpoints with slack, with the stage's own `n_j` draws, `N = N (j + 1)` and a probability base,
over the family truncated at any `J : ℕ∞`: (1) a certified reading `lo ≤ ℛ(N; Q_{λ,J}) ≤ hi ≤ δ`
gives `ℛ(N; Q_{λ,J}) ≤ δ` and an excess relative entropy of at most `λ·(N/n_j)·(δ − lo)` over every
member meeting the budget; (2) a member in stationarity form up to a residual bounded by `ε` is
within `2ε` of `Q_{λ,J}` in relative entropy; (3) readings above `δ` at `lo` and at most `δ` at `hi`
bracket the least strength, `lo < λ_j(J) ≤ hi`. -/
theorem stageProjection_certifiedReadings (hN : IsSlackCheckpoints N σ)
    (hhist : hist = earlierStages N law j) (hnj : nj = stageDrawCount N (N (j + 1)) j)
    (J : ℕ∞) (δ : ℝ) :
    (∀ (lam : ℝ≥0) (lo hi : ℝ),
      lo ≤ R.reading hist (truncatedProjection P sz J R hist nj lam : Measure T) nj →
      R.reading hist (truncatedProjection P sz J R hist nj lam : Measure T) nj ≤ hi → hi ≤ δ →
        R.reading hist (truncatedProjection P sz J R hist nj lam : Measure T) nj ≤ δ ∧
        ∀ Q : Measure T, ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q →
          R.reading hist Q nj ≤ δ →
          InformationTheory.discreteRelEntropy (truncatedProjection P sz J R hist nj lam : Measure
              T)
              (P : Measure T) ≤
            InformationTheory.discreteRelEntropy Q (P : Measure T) +
              ENNReal.ofReal (lam * ((N (j + 1) : ℝ) / nj) * (δ - lo))) ∧
    (∀ (lam : ℝ≥0) (ε : ℝ) (Qt : Measure T),
      ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Qt →
      (∃ Z : ℝ, 0 < Z ∧ ∃ e : ℕ∞ → ℝ, (∀ c, |e c| ≤ ε) ∧ ∀ c : ℕ∞,
        (P : Measure T) (truncatedSize sz J ⁻¹' {c}) ≠ 0 →
        (Qt (truncatedSize sz J ⁻¹' {c})).toReal =
          ((P : Measure T) (truncatedSize sz J ⁻¹' {c})).toReal *
            Real.exp (-((lam : ℝ) * (staleness (P : Measure T) (truncatedSize sz J) R hist Qt nj
              c).toReal) + e c) / Z) →
      InformationTheory.discreteRelEntropy Qt (truncatedProjection P sz J R hist nj lam : Measure T)
          ≤
        ENNReal.ofReal (2 * ε)) ∧
    (∀ lo hi : ℝ≥0,
      δ < R.reading hist (truncatedProjection P sz J R hist nj lo : Measure T) nj →
      R.reading hist (truncatedProjection P sz J R hist nj hi : Measure T) nj ≤ δ →
      (lo : ℝ≥0∞) < leastStrength P sz J R hist nj δ ∧
        leastStrength P sz J R hist nj δ ≤ hi) := by
  have hc : (N (j + 1) : ℝ) = (hist.drawCount : ℝ) + nj := by
    subst hhist hnj
    have h := congrArg (Nat.cast : ℕ → ℝ) (stageDrawCount_add_drawCount_earlierStages N law j)
    push_cast at h
    linarith
  subst hhist hnj
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N law j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ stageDrawCount N (N (j + 1)) j := hN.stageDrawCount_pos j
  refine ⟨fun lam lo hi h1 h2 h3 => ⟨h2.trans h3, fun Q hQ hQδ => ?_⟩,
    fun lam ε Qt hQt hres => discreteRelEntropy_le_of_residualForm hF hm
      (isMinimizer_truncatedProjection P R sz J hF hm lam) hQt hres,
    fun lo hi hlo hhi => lt_leastStrength_le_of_bracket P sz J R hF hm hlo hhi⟩
  rw [hc]
  exact discreteRelEntropy_le_add_of_isMinimizer hF hm
    (isMinimizer_truncatedProjection P R sz J hF hm lam) h1 hQ hQδ

end Stage

end Ramp

end PricedGrammars
