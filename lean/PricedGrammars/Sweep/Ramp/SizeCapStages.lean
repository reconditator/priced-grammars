/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.RampBudgetStages
import PricedGrammars.Sweep.Ramp.RampNormalizerBound
import PricedGrammars.Sweep.Ramp.RampStageLogBounds

/-!
# Stage laws over a repeat measure at any ratio cap

A run draws in stages; a repeat measure `ℛ` (`RepeatMeasure`) reads its repeats, and
each stage's law is chosen, against the stages before it, as the ramp of the size family of the
base `P` truncated at the stage's *frontier* `J`, at the least strength whose run meets the repeat
budget `δ`. A level qualifies when the truncation gap read at the sharp tail-staleness certificate
is within the tolerance `η`; the certificate and the gap read one number, a *ratio cap*: an upper
bound on the inverse normaliser `1/Z` of the ramp, hence on its density against the base.

This module states what a ratio cap must satisfy (`CappedRamp.RatioCap`) and defines the
certificate, the gap, the frontier and the stage laws ONCE, at any ratio cap. The capped ratio
bound `κ^cap_J(λ) = min(e^{λΛ}, κ_J(λ))` (`Ramp.rampRatioCap`) is one ratio cap
(`CappedRamp.RatioCap.ramp`).

## Main definitions

* `CappedRamp.RatioCap` — a ratio cap: a function of `(P, sz, ℛ, F, m, λ, J)` in `[0, ∞]`,
  at most `e^{λΛ}`, and at least `1/Z` for every normaliser `Z` of the untruncated ramp and of the
  ramp truncated at `J`.
* `CappedRamp.RatioCap.ramp` — the capped ratio bound `κ^cap_J(λ)` as a ratio cap.
* `CappedRamp.sharpDensityBound C`, `sharpTailBound C`, `gapConstant C`, `stageGap C` — the run's
  ratio bound at or beyond the level `max(κ^cap, max_k sup_{|τ| ≥ J} μ_k(τ)/P(τ))`, the sharp
  certificate `ς^c_J(λ)`, the curvature constant `c̄_J(λ)` and the truncation gap `g_J(λ, t)`, at
  the cap `C`.
* `CappedRamp.IsQualifyingLevel C`, `truncationLevel C` — the qualifying levels and the
  frontier.
* `CappedRamp.stageLawStep C`, `stageLaws C` — the stage law against a history and the stage
  laws, by strong recursion on the stage.
* `Ramp.sharpDensityBound`, `Ramp.sharpTailBound`, `Ramp.gapConstant`, `Ramp.stageGap`,
  `Ramp.IsQualifyingLevel`, `Ramp.truncationLevel`, `Ramp.stageLawStep`, `Ramp.stageLaws` — the
  names of these objects at the capped ratio bound `RatioCap.ramp`.

## Main results

* `CappedRamp.normalizer_eq_of_classMass` — two normalisers that give a probability law the
  same class masses `x_c/Z = x_c/Z′` are equal (countable outcomes).
* `CappedRamp.RatioCap.cap_ne_top`, `sharpDensityBound_le`, `sharpDensityBound_ne_top`,
  `sharpTailBound_ne_top`, `gapConstant_nonneg`, `monotoneOn_stageGap` — the elementary bounds of
  the stage objects, at every ratio cap.
* `CappedRamp.truncationLevel_spec`, `truncationLevel_of_not_exists`,
  `stageLawStep_of_exists`, `stageLawStep_of_not_exists`, `isMember_stageLawStep_of_exists`,
  `stageLaws_eq` — the frontier, the two branches of the stage law, and the recursion, at every
  ratio cap.
* `CappedRamp.truncationLevel_eq_of_isQualifyingLevel` — a qualifying level below which no
  level qualifies is the frontier, at every ratio cap.
* `CappedRamp.RatioCap.ramp_cap` — the cap of `RatioCap.ramp` is `Ramp.rampRatioCap`.

## Modeling decisions

* **The interface, and why these fields.** The fields are the three properties of `κ^cap_J(λ)`
  through which the tail-staleness certificate, its comparison with the crude bound and the
  logarithmic bounds on the stage laws read it: it is at most `e^{λΛ}` (which bounds the run's
  ratio bound by the crude one and keeps every cap finite, so `gapConstant` reads it through
  `toReal` without a junk value), it is at least `1/Z` for the untruncated ramp (which bounds that
  ramp's density against the base), and it is at least `1/Z` for the ramp truncated at the level.
  A sharper certificate is one more instance, and the stage objects are not redefined. A result
  that reads the second argument `κ_J(λ)` of `κ^cap_J(λ)` itself is outside the interface.
* **Validity at every normaliser.** The two validity fields are stated for every `Z > 0` giving the
  ramp's class masses `p_c·e^{−λ ς_c}/Z`, not for one chosen normaliser; the normaliser of a
  probability law is unique (`normalizer_eq_of_classMass`), so this is no stronger than validity at
  the normaliser of the stationarity form, and it lets a cap be checked against any normaliser a
  proof has at hand.
* **Universe of the history index.** The cap reads histories `F : DrawFamily T κ` with `κ` in one
  universe `u`, a parameter of `RatioCap`; the stage laws use `κ = Fin j`, so they run at
  `RatioCap.{0}`.
* **The cap as an argument.** The stage objects are defined once, with the cap as an argument; at
  `RatioCap.ramp` they have names in `Ramp`, abbreviations. Every cap-free object (the budget, the
  least strength, the truncated ramp, the strata, the history's staleness, the crude certificate,
  the gap's closed form `Ramp.sharpGap`) is the one of `Ramp`, read by name.
* **Laws named, drawn from draw laws.** No object here edits a probability. Each stage law is
  NAMED by its extremal property; a generator draws it from the draw law of the node counter's
  conditional rows at the frontier (`Skeleton.stage_drawLaw_theory`; a factor with zero
  classes is read on the masked counter skeleton,
  `Skeleton.maskedCounterLaw_theory_of_measure`); the door share vector pricing it on the
  counter skeleton (`Skeleton.counterLaw_existsUnique_chart_eq`) is not formed.

## Scope

Objects, definitional lemmas and elementary bounds, at every ratio cap. Nothing here proves that a
level qualifies, that the certificate bounds the tail staleness at a general cap (that is in
`SizeCapCertificate`), or any property of the stage laws along the run. The validity fields are
hypotheses of the interface; this module proves them only for `RatioCap.ramp`, from
`Ramp.exists_normalizer_le_rampRatioCap` and
`Ramp.exists_normalizer_truncatedProjection`, and needs measurable points and countable
outcomes for that.

## Tags

ratio cap, interface, frontier certificate, truncation gap, frontier, stage laws, repeat measure
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

universe u v

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy

/-! ### The normaliser of a probability law is unique -/

/-- **Two normalisers of the same class masses are equal**: if a probability law on countable
outcomes has class masses `x_c/Z` and also `x_c/Z′` at every class, then `Z = Z′` (some class has
positive mass). -/
theorem normalizer_eq_of_classMass {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] {ι : Type*} (Q : Measure T) [IsProbabilityMeasure Q] (cls : T → ι)
    (x : ι → ℝ) {Z Z' : ℝ} (h : ∀ c, (Q (cls ⁻¹' {c})).toReal = x c / Z)
    (h' : ∀ c, (Q (cls ⁻¹' {c})).toReal = x c / Z') : Z = Z' := by
  obtain ⟨τ, hτ⟩ : ∃ τ, Q {τ} ≠ 0 := by
    by_contra hcon
    have hz : ∀ τ, Q {τ} = 0 := fun τ => not_not.1 fun h => hcon ⟨τ, h⟩
    have h1 := Measure.tsum_indicator_apply_singleton Q Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ, hz, tsum_zero, measure_univ] at h1
    exact zero_ne_one h1
  have hpos : (Q (cls ⁻¹' {cls τ})).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨fun h0 => hτ (measure_mono_null
      (Set.singleton_subset_iff.2 (show τ ∈ cls ⁻¹' {cls τ} from rfl)) h0), measure_ne_top _ _⟩
  have e := (h (cls τ)).symm.trans (h' (cls τ))
  rw [h (cls τ)] at hpos
  have hx : x (cls τ) ≠ 0 := fun h0 => hpos (by rw [h0, zero_div])
  have hZ : Z ≠ 0 := fun h0 => hpos (by rw [h0, div_zero])
  have hZ' : Z' ≠ 0 := fun h0 => hpos (by rw [e, h0, div_zero])
  rw [div_eq_div_iff hZ hZ'] at e
  exact mul_left_cancel₀ hx e.symm

/-! ### The ratio-cap interface -/

/-- **A ratio cap**: a bound `κ^cap(P, sz, ℛ, F, m, λ, J)` in `[0, ∞]` on the inverse normaliser of
the ramp at strength `λ` over the size family of `P`, at a stage of `m` draws against the history
`F` and a level `J`. It is at most `e^{λΛ}` (`Λ` the stage's gradient bound), and at least `1/Z` for
every normaliser `Z` of the untruncated ramp (size-class masses `p_n·e^{−λ ς_n}/Z`) and of the
ramp truncated at `J` (class masses `p_c·e^{−λ ς_c}/Z` over the truncated classes), whenever the
history consists of probability laws and the stage has a draw, on countable outcomes with
measurable points. -/
structure RatioCap (T : Type v) [MeasurableSpace T] where
  /-- The cap, as a function of the base, the size map, the repeat measure, the history, the
  stage's draws, the strength and the level. -/
  cap : ∀ {κ : Type u}, ProbabilityMeasure T → (T → ℕ) → RepeatMeasure T →
    DrawFamily T κ → ℕ → ℝ≥0 → ℕ → ℝ≥0∞
  /-- The cap is at most `e^{λΛ}`. -/
  le_exp : ∀ {κ : Type u} (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ),
    cap P sz R F m lam J ≤ ENNReal.ofReal (Real.exp (lam * R.bound F m))
  /-- The cap bounds the inverse of every normaliser of the untruncated ramp, whenever the history
consists of probability laws and the stage has a draw. -/
  valid_top : ∀ [MeasurableSingletonClass T] [Countable T] {κ : Type u} (P : ProbabilityMeasure T)
    (sz : T → ℕ) (R : RepeatMeasure T) {F : DrawFamily T κ},
    (∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) → ∀ {m : ℕ}, 1 ≤ m →
    ∀ (lam : ℝ≥0) (J : ℕ) {Z : ℝ}, 0 < Z →
    (∀ n : ℕ, ((Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T)
        (sz ⁻¹' {n})).toReal =
      ((P : Measure T) (sz ⁻¹' {n})).toReal *
        Real.exp (-(lam * (Ramp.staleness (P : Measure T) sz R F
          (Ramp.truncatedProjection P sz ⊤ R F m lam) m n).toReal)) / Z) →
    ENNReal.ofReal Z⁻¹ ≤ cap P sz R F m lam J
  /-- The cap bounds the inverse of every normaliser of the ramp truncated at the level, whenever
the history consists of probability laws and the stage has a draw. -/
  valid_trunc : ∀ [MeasurableSingletonClass T] [Countable T] {κ : Type u}
    (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    {F : DrawFamily T κ}, (∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) → ∀ {m : ℕ}, 1 ≤ m →
    ∀ (lam : ℝ≥0) (J : ℕ) {Z : ℝ}, 0 < Z →
    (∀ c : ℕ∞, ((Ramp.truncatedProjection P sz J R F m lam : Measure T)
        (truncatedSize sz J ⁻¹' {c})).toReal =
      ((P : Measure T) (truncatedSize sz J ⁻¹' {c})).toReal *
        Real.exp (-(lam * (Ramp.staleness (P : Measure T) (truncatedSize sz J) R F
          (Ramp.truncatedProjection P sz J R F m lam) m c).toReal)) / Z) →
    ENNReal.ofReal Z⁻¹ ≤ cap P sz R F m lam J

namespace RatioCap

variable {T : Type v} [MeasurableSpace T]

/-- A ratio cap is finite. -/
lemma cap_ne_top (C : RatioCap.{u} T) {κ : Type u} (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) :
    C.cap P sz R F m lam J ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (C.le_exp P sz R F m lam J)

/-- **The capped ratio bound `κ^cap_J(λ) = min(e^{λΛ}, κ_J(λ))` as a ratio cap**: its validity is
`Ramp.exists_normalizer_le_rampRatioCap` for the untruncated ramp and
`Ramp.exists_normalizer_truncatedProjection` for the truncated one, through the
uniqueness of the normaliser. -/
noncomputable def ramp : RatioCap.{u} T where
  cap := fun P sz R F m lam J => Ramp.rampRatioCap P sz R F m lam J
  le_exp := fun P sz R F m lam J => Ramp.rampRatioCap_le P sz R F m lam J
  valid_top := by
    intro _ _ κ P sz R F hF m hm lam J Z _ hcls
    obtain ⟨Z', -, hcls', -, hcap⟩ :=
      Ramp.exists_normalizer_le_rampRatioCap P sz R hF hm lam J
    rw [normalizer_eq_of_classMass _ sz _ hcls hcls']
    exact hcap
  valid_trunc := by
    intro _ _ κ P sz R F hF m hm lam J Z _ hcls
    obtain ⟨Z', -, -, -, hcls', hcap⟩ :=
      Ramp.exists_normalizer_truncatedProjection P sz R hF hm lam J
    rw [normalizer_eq_of_classMass _ (truncatedSize sz J) _ hcls hcls']
    exact hcap

/-- The cap of `RatioCap.ramp` is `Ramp.rampRatioCap`. -/
@[simp]
lemma ramp_cap {κ : Type u} (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) :
    (ramp : RatioCap.{u} T).cap P sz R F m lam J = Ramp.rampRatioCap P sz R F m lam J :=
  rfl

end RatioCap

variable {T : Type v} [MeasurableSpace T] {κ : Type u}

/-! ### The run's ratio bound and the tail-staleness certificate at a ratio cap -/

/-- **The run's ratio bound at or beyond the level** `κ^run_j(λ, J)` at the cap `C`: the larger of
the cap and the history laws' density ratios at or beyond `J`. -/
noncomputable def sharpDensityBound (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) :
    ℝ≥0∞ :=
  max (C.cap P sz R F m lam J)
    (F.stages.sup fun k => Ramp.tailDensityRatio (F.law k) (P : Measure T) sz J)

/-- `κ^run_j(λ, J) ≤ max(e^{λΛ}, max_k K(μ_k))` at every ratio cap. Here `κ^run_j(λ, J)` is the
run's ratio bound at or beyond the level, `Λ` the stage's gradient bound and `K(μ_k)` the largest
density ratio of the history law `μ_k` against the base. -/
lemma sharpDensityBound_le (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) :
    sharpDensityBound C P sz R F m lam J ≤
      max (ENNReal.ofReal (Real.exp (lam * R.bound F m)))
        (F.stages.sup fun k => RepeatPenalty.maxDensityRatio (F.law k) P) :=
  max_le_max (C.le_exp P sz R F m lam J)
    (Finset.sup_mono_fun fun _ _ => Ramp.tailDensityRatio_le_maxDensityRatio _ _ sz J)

/-- The run's ratio bound at or beyond the level is finite when the history's laws have finite
density ratios at or beyond the level. -/
lemma sharpDensityBound_ne_top (C : RatioCap.{u} T) {P : ProbabilityMeasure T} {sz : T → ℕ}
    {R : RepeatMeasure T} {F : DrawFamily T κ} {m : ℕ} {lam : ℝ≥0} {J : ℕ}
    (hK : ∀ k ∈ F.stages, Ramp.tailDensityRatio (F.law k) (P : Measure T) sz J ≠ ⊤) :
    sharpDensityBound C P sz R F m lam J ≠ ⊤ := by
  refine max_ne_top (C.cap_ne_top P sz R F m lam J) ?_
  rw [← lt_top_iff_ne_top, Finset.sup_lt_iff bot_lt_top]
  exact fun k hk => lt_top_iff_ne_top.2 (hK k hk)

/-- **The sharp tail-staleness certificate** at the cap `C`,
`ς^c_J(λ) = (N − 1)·κ^run_j(λ, J)·(Σ_{n ≥ J} S_n(2))^{1/2}`, `N = F.drawCount + m`, `κ^run_j` the
run's ratio bound at or beyond the level and `S_n(2)` the sum of the squared base masses over the
size `n`; `N − 1` is `0` at `N = 0`. -/
noncomputable def sharpTailBound (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) :
    ℝ≥0∞ :=
  ((F.drawCount + m - 1 : ℕ) : ℝ≥0∞) * sharpDensityBound C P sz R F m lam J *
    Ramp.collisionTail (P : Measure T) sz J ^ ((1 : ℝ) / 2)

/-- **The sharp certificate is finite** when the history's laws have finite density ratios at or
beyond the level (countable outcomes). -/
lemma sharpTailBound_ne_top [MeasurableSingletonClass T] [Countable T] (C : RatioCap.{u} T)
    {P : ProbabilityMeasure T} {sz : T → ℕ} {R : RepeatMeasure T}
    {F : DrawFamily T κ} {m : ℕ} {lam : ℝ≥0} {J : ℕ}
    (hK : ∀ k ∈ F.stages, Ramp.tailDensityRatio (F.law k) (P : Measure T) sz J ≠ ⊤) :
    sharpTailBound C P sz R F m lam J ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (sharpDensityBound_ne_top C hK))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (Ramp.collisionTail_le_one _ sz J)))

/-! ### The truncation gap at a ratio cap -/

/-- **The curvature constant** at the cap `C`, `c̄_J(λ) = ((m − 1)/2)·(κ^cap)²·Y_2`, `κ^cap` the
cap's value and `Y_2 = Σ_τ P(τ)²`; `m − 1` is `0` at `m = 0`. -/
noncomputable def gapConstant (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) : ℝ :=
  ((m - 1 : ℕ) : ℝ) / 2 * (C.cap P sz R F m lam J).toReal ^ 2 *
    (∑' τ, (P : Measure T) {τ} ^ 2).toReal

/-- The curvature constant is nonnegative. -/
lemma gapConstant_nonneg (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) :
    0 ≤ gapConstant C P sz R F m lam J := by
  unfold gapConstant
  positivity

/-- **The truncation gap of a stage** at the cap `C`, `g_J(λ, t)` at strength `λ` and tail staleness
`t`: the closed form `Ramp.sharpGap` at the stage's gradient bound and the curvature constant at
`C`. -/
noncomputable def stageGap (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ)
    (t : ℝ) : ℝ :=
  Ramp.sharpGap lam (R.bound F m) (gapConstant C P sz R F m lam J) t

/-- **The truncation gap of a stage is nondecreasing in the tail staleness** on `[0, ∞)`, when
the stage's gradient bound is nonnegative. -/
lemma monotoneOn_stageGap (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ)
    (hΛ : 0 ≤ R.bound F m) : MonotoneOn (stageGap C P sz R F m lam J) (Set.Ici 0) :=
  Ramp.monotoneOn_sharpGap lam.coe_nonneg hΛ (gapConstant_nonneg C P sz R F m lam J)

/-! ### The frontier at a ratio cap -/

/-- **`J` is a qualifying level** at the cap `C`: `J ≥ 1`, the budget is attainable in the family
truncated at `J`, its least strength `λ(J)` is finite, the sharp certificate `ς^c_J(λ(J))` at `C`
is finite, and the truncation gap `g_J(λ(J), ς^c_J(λ(J)))` at `C` is at most `η`. -/
def IsQualifyingLevel (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (F : DrawFamily T κ) (m J : ℕ) : Prop :=
  1 ≤ J ∧ Ramp.IsBudgetAttainable (P : Measure T) sz J R F m δ ∧
    Ramp.leastStrength P sz J R F m δ ≠ ⊤ ∧
    sharpTailBound C P sz R F m (Ramp.leastStrength P sz J R F m δ).toNNReal J ≠ ⊤ ∧
    stageGap C P sz R F m (Ramp.leastStrength P sz J R F m δ).toNNReal J
      (sharpTailBound C P sz R F m (Ramp.leastStrength P sz J R F m δ).toNNReal
        J).toReal ≤ η

open Classical in
/-- **The frontier of a stage** at the cap `C`: the least qualifying level; when no level
qualifies, `1 +` the largest size of an outcome of positive base mass. JUNK VALUE: `1` when no
level qualifies and the sizes of the support are unbounded. -/
noncomputable def truncationLevel (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (F : DrawFamily T κ) (m : ℕ) : ℕ :=
  if h : ∃ J, IsQualifyingLevel C P sz R δ η F m J then Nat.find h
  else 1 + sSup (sz '' {τ | (P : Measure T) {τ} ≠ 0})

/-- With a qualifying level, the frontier is the least one. -/
lemma truncationLevel_spec (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (F : DrawFamily T κ) (m : ℕ)
    (h : ∃ J, IsQualifyingLevel C P sz R δ η F m J) :
    IsQualifyingLevel C P sz R δ η F m (truncationLevel C P sz R δ η F m) ∧
      ∀ J < truncationLevel C P sz R δ η F m, ¬ IsQualifyingLevel C P sz R δ η F m J := by
  classical
  rw [truncationLevel, dif_pos h]
  exact ⟨Nat.find_spec h, fun J hJ => Nat.find_min h hJ⟩

/-- Without a qualifying level, the frontier is `1 +` the largest size of the support, and `1` when
those sizes are unbounded. -/
lemma truncationLevel_of_not_exists (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (F : DrawFamily T κ) (m : ℕ)
    (h : ¬ ∃ J, IsQualifyingLevel C P sz R δ η F m J) :
    truncationLevel C P sz R δ η F m = 1 + sSup (sz '' {τ | (P : Measure T) {τ} ≠ 0}) := by
  rw [truncationLevel, dif_neg h]

/-! ### The stage law and the stage-law recursion at a ratio cap -/

open Classical in
/-- **The stage law against a history** at the cap `C`: the truncated ramp at the frontier and
its least strength when some level qualifies; otherwise the least-reading projection onto the
closure of the size family. The law is NAMED by these properties, never produced by editing
probabilities; a generator draws it from the draw law of the node counter's conditional rows at
the frontier (`Skeleton.stage_drawLaw_theory`); the door share vector pricing it is not
formed. -/
noncomputable def stageLawStep (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (F : DrawFamily T κ) (m : ℕ) :
    ProbabilityMeasure T :=
  if ∃ J, IsQualifyingLevel C P sz R δ η F m J then
    Ramp.truncatedProjection P sz (truncationLevel C P sz R δ η F m) R F m
      (Ramp.leastStrength P sz (truncationLevel C P sz R δ η F m) R F m δ).toNNReal
  else Ramp.leastReadingProjection P sz R F m

/-- With a qualifying level, the stage law is the truncated ramp at the frontier and its least
strength. -/
lemma stageLawStep_of_exists (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (F : DrawFamily T κ) (m : ℕ)
    (h : ∃ J, IsQualifyingLevel C P sz R δ η F m J) :
    stageLawStep C P sz R δ η F m =
      Ramp.truncatedProjection P sz (truncationLevel C P sz R δ η F m) R F m
        (Ramp.leastStrength P sz (truncationLevel C P sz R δ η F m) R F m
          δ).toNNReal := by
  classical
  rw [stageLawStep, if_pos h]

/-- Without a qualifying level, the stage law is the least-reading projection onto the closure of
the size family. -/
lemma stageLawStep_of_not_exists (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (F : DrawFamily T κ) (m : ℕ)
    (h : ¬ ∃ J, IsQualifyingLevel C P sz R δ η F m J) :
    stageLawStep C P sz R δ η F m = Ramp.leastReadingProjection P sz R F m := by
  classical
  rw [stageLawStep, if_neg h]

/-- **With a qualifying level, the stage law is a member of the family truncated at the
frontier.** -/
lemma isMember_stageLawStep_of_exists [MeasurableSingletonClass T] [Countable T]
    (C : RatioCap.{u} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (F : DrawFamily T κ) (m : ℕ)
    (h : ∃ J, IsQualifyingLevel C P sz R δ η F m J) :
    ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz (truncationLevel C P sz R δ η F m))
      (stageLawStep C P sz R δ η F m) := by
  rw [stageLawStep_of_exists C P sz R δ η F m h]
  exact Ramp.isMember_minimizer P _ R F m _

/-- **The stage laws of the sweep at the cap `C`**, by strong recursion on the stage: stage `j`'s
law is `stageLawStep C` against the history of the stages before it (their laws and their draws
among the first `N (j + 1)` draws) with the stage's own draws among them. A function of
`(C, P, sz, R, δ, η, N)` alone: no draw and no score is read. -/
noncomputable def stageLaws (C : RatioCap.{0} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (N : ℕ → ℕ) : ℕ → ProbabilityMeasure T
  | j => stageLawStep C P sz R δ η
      { stages := Finset.univ
        law := fun i : Fin j => (stageLaws C P sz R δ η N i : Measure T)
        count := fun i => StageClock.stageDrawCount N (N (j + 1)) i }
      (StageClock.stageDrawCount N (N (j + 1)) j)
termination_by j => j
decreasing_by exact i.isLt

/-- **The recursion**: stage `j`'s law is the stage law against the earlier stages. -/
lemma stageLaws_eq (C : RatioCap.{0} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ) :
    stageLaws C P sz R δ η N j =
      stageLawStep C P sz R δ η (StageClock.earlierStages N (stageLaws C P sz R δ η N) j)
        (StageClock.stageDrawCount N (N (j + 1)) j) := by
  rw [stageLaws]
  rfl

/-! ### The frontier is the least qualifying level -/

open PricedGrammars.Skeleton PricedGrammars.DerivationLaw
  PricedGrammars.Ramp in
/-- **A qualifying level below which no level qualifies is the frontier.** -/
theorem truncationLevel_eq_of_isQualifyingLevel {T : Type*} [MeasurableSpace T] {ι : Type*}
    (C : PricedGrammars.CappedRamp.RatioCap T) (P : MeasureTheory.ProbabilityMeasure T)
    (sz : T → ℕ) (R : PricedGrammars.RepeatMeasure T) (δ η : ℝ)
    (F : PricedGrammars.Occupancy.DrawFamily T ι) (m J : ℕ)
    (hJ : PricedGrammars.CappedRamp.IsQualifyingLevel C P sz R δ η F m J)
    (hlt : ∀ J' < J,
      ¬PricedGrammars.CappedRamp.IsQualifyingLevel C P sz R δ η F m J') :
    PricedGrammars.CappedRamp.truncationLevel C P sz R δ η F m = J := by
  obtain ⟨hq, hmin⟩ := CappedRamp.truncationLevel_spec C P sz R δ η F m ⟨J, hJ⟩
  rcases lt_trichotomy (CappedRamp.truncationLevel C P sz R δ η F m) J with h | h | h
  · exact absurd hq (hlt _ h)
  · exact h
  · exact absurd hJ (hmin J h)

end CappedRamp

/-! ### The stage objects at the capped ratio bound -/

namespace Ramp

open Occupancy CappedRamp

variable {T : Type v} [MeasurableSpace T] {κ : Type u}

/-- **The run's ratio bound at or beyond the level** `κ^run_j(λ, J)`: `CappedRamp.sharpDensityBound`
at the capped ramp ratio bound `κ^cap_J(λ)`, the larger of it and the history laws' density ratios
at or beyond `J`. -/
noncomputable abbrev sharpDensityBound (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) : ℝ≥0∞ :=
  CappedRamp.sharpDensityBound RatioCap.ramp P sz R F m lam J

/-- **The sharp tail-staleness certificate**
`ς^c_J(λ) = (N − 1)·κ^run_j(λ, J)·(Σ_{n ≥ J} S_n(2))^{1/2}`: `CappedRamp.sharpTailBound` at the
capped ramp ratio bound. -/
noncomputable abbrev sharpTailBound (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) : ℝ≥0∞ :=
  CappedRamp.sharpTailBound RatioCap.ramp P sz R F m lam J

/-- **The curvature constant** `c̄_J(λ) = ((m − 1)/2)·κ^cap_J(λ)²·Y_2`: `CappedRamp.gapConstant`
at the capped ramp ratio bound. -/
noncomputable abbrev gapConstant (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) : ℝ :=
  CappedRamp.gapConstant RatioCap.ramp P sz R F m lam J

/-- **The truncation gap of a stage** `g_J(λ, t)`: `CappedRamp.stageGap` at the capped ramp ratio
bound. -/
noncomputable abbrev stageGap (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) (J : ℕ) (t : ℝ) : ℝ :=
  CappedRamp.stageGap RatioCap.ramp P sz R F m lam J t

/-- **`J` is a qualifying level**: `CappedRamp.IsQualifyingLevel` at the capped ramp ratio
bound. -/
abbrev IsQualifyingLevel (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T) (δ η : ℝ)
    (F : DrawFamily T κ) (m J : ℕ) : Prop :=
  CappedRamp.IsQualifyingLevel RatioCap.ramp P sz R δ η F m J

/-- **The frontier of a stage**, the least qualifying level: `CappedRamp.truncationLevel` at the
capped ramp ratio bound, with its junk value. -/
noncomputable abbrev truncationLevel (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (F : DrawFamily T κ) (m : ℕ) : ℕ :=
  CappedRamp.truncationLevel RatioCap.ramp P sz R δ η F m

/-- **The stage law against a history**: `CappedRamp.stageLawStep` at the capped ramp ratio
bound. -/
noncomputable abbrev stageLawStep (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (δ η : ℝ) (F : DrawFamily T κ) (m : ℕ) : ProbabilityMeasure T :=
  CappedRamp.stageLawStep RatioCap.ramp P sz R δ η F m

/-- **The stage laws of the sweep over a repeat measure**, by strong recursion on the stage:
`CappedRamp.stageLaws` at the capped ramp ratio bound. A function of `(P, sz, R, δ, η, N)` alone:
no draw and no score is read, so the laws are fixed before any draw (stateless by
construction). -/
noncomputable abbrev stageLaws (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (δ η : ℝ) (N : ℕ → ℕ) : ℕ → ProbabilityMeasure T :=
  CappedRamp.stageLaws RatioCap.ramp P sz R δ η N

end Ramp

end PricedGrammars
