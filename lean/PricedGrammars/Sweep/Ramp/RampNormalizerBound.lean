/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.RampBudgetStages
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.InformationTheory.GibbsInequality
import PricedGrammars.Sweep.Ramp.RampDensityRatio
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The sharp frontier certificate over a repeat measure

A run draws in stages; a repeat measure `ℛ` (`RepeatMeasure`) reads its repeats, and
the ramp `Q_λ` at strength `λ ≥ 0` is the minimiser of `KL(· ‖ P) + λ·r` over the size family of
the base `P`. Its size-class masses are `p_n·e^{−λ ς_n}/Z`, `ς_n` the staleness of the size `n`.
This module proves ingredients of the certificate that would bound the tail staleness
`s_J = sup_{n ≥ J} ς_n(Q_λ)` of the untruncated ramp by the sharp computed bound `ς^c_J(λ)`
(`Ramp.sharpTailBound`): the bound of the ramp's inverse normaliser by `κ_J(λ)`, the
facts about the order-two tail, and the clause by which a computed root `x₀` may stand for the
ramp's ratio bound `κ_J(λ)`.

The central step is `1/Z ≤ κ_J(λ)`: by the Gibbs inequality against any law `q′` on the sizes below
`J`, `ln(1/Z) ≤ KL(q′ ‖ P) + λ Σ_{n<J} q′_n ς_n`, and the curvature bound of the measure gives `ς_n
≤ h_n + (m − 1)·π_n·e^{−λ ς_n}/Z`; so `x = 1/Z` is a feasible ratio of `κ_J(λ)`. With `1/Z ≤
e^{λΛ}`, the ramp's density against the base is at most `κ^cap_J(λ) = min(e^{λΛ}, κ_J(λ))`, which
feeds the union-ceiling bound `ς_n ≤ (N − 1)·κ^run_j(λ, J)·π_n` at or beyond the level.

## Main results

* `Ramp.exists_normalizer_le_rampRatioBound`, `exists_normalizer_le_rampRatioCap` — the
  untruncated ramp has size-class masses `p_n e^{−λ ς_n}/Z` with `1/Z ≤ κ_J(λ)` and
  `1/Z ≤ κ^cap_J(λ)`, at every level `J` (history of probability laws, a stage of at least one
  draw, a probability base on countable outcomes).
* `Ramp.toReal_staleness_le_of_singleton_eq` — at a probability candidate equal to `c·P` on the size
  class `n`, `c ≥ 0`, with a probability base `P` and a history of probability laws,
  `ς_n ≤ h_n + (m − 1)·π_n·c`.
* `Ramp.collisionTail_eq_tsum`, `sizeCollision_le_collisionTail`, `collisionTail_rpow_le`
  — `Σ_{n ≥ J} S_n(2)` is the sum of `P(τ)²` over `sz τ ≥ J`, it bounds each `S_n(2)` with
  `n ≥ J`, and its square root is at most `1 − Σ_{n<J} p_n` (a probability base).
* `Ramp.stalenessRoot_mem` — at `h, a, λ ≥ 0` the staleness root `r` has
  `h + a e^{−λ r} ≤ r`.
* `Ramp.rampRatioBound_le_of_rootPotential_le`, `stage_rampRatioBound_le_of_rootPotential_le` — when
  the base charges the sizes below `J`, every `x₀ ≥ 1` with `ln x₀ ≥ Ψ_J(λ, x₀)`, at upper brackets
  of `h_n` and `π_n`, is at least `κ_J(λ)` (history of probability laws and a stage of at least one
  draw, or a stage of a slack clock; a probability base on countable outcomes).

## Modeling decisions

* **Generic in the repeat measure.** Every statement takes the repeat measure `R` as an argument;
  only its interface is used (the curvature bound, the union ceiling, the gradient bound `Λ`).
* **`κ_J(λ)` is the feasible-set supremum** `Ramp.rampRatioBound`, read in
  `[0, ∞]`; `1/Z` and `x₀` are compared with it through `ENNReal.ofReal`. The law `q′` in its
  definition is the size law of the truncated ramp below `J`; the Gibbs inequality holds against
  every law on the sizes below `J`, so this choice costs nothing.
* **The normaliser `Z` is the one of the stationarity form** of the minimiser
  (`Ramp.IsMinimizer.exists_factor`); the size-class identity holds at every size, those
  of zero base mass included (both sides are then `0`).
* **The stage clock.** At stage `j` of a slack clock the history's draws plus the stage's own are
  `N (j + 1)` (`StageClock.stageDrawCount_add_drawCount_earlierStages`), so the `(F.drawCount + m −
  1)` of the certificates is `N (j + 1) − 1`.
* **Laws named, not built.** The ramp is a minimiser named by its extremal property and every
  other law is an argument; nothing here forms a law by editing a probability.

## Scope

The bounds are one-sided: `κ_J(λ)`, `κ^cap_J(λ)`, `ς^c_J(λ)` and `x₀` are upper bounds, never
claimed attained. The root clause needs the base to charge some size below `J` (it makes the
truncated ramp charge them, so that `κ_J(λ)` is the supremum and not the value `⊤`) and brackets
that dominate `h_n` and `π_n` at the sizes below `J` only. The bound of the tail staleness `s_J` by
`ς^c_J(λ)`, its limit as `J → ∞`, and the comparison of truncation gaps at `s_J` and `ς^c_J(λ)`
are not stated here; only the base's mass from `J` on is shown to tend to `0`
(`Ramp.tendsto_one_sub_sum_measure_sizeClass`). That the truncation gap bounds the loss
of truncating is not proved here.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

frontier certificate, Gibbs inequality, repeat measure, staleness, collision tail, density ratio
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-! ### Point-mass comparisons on countable outcomes -/

/-- **Point-mass domination passes to every set** on countable outcomes:
`c·μ(τ) ≤ d·ν(τ)` for every `τ` gives `c·μ(A) ≤ d·ν(A)`. -/
lemma mul_measure_le_mul_measure_of_singleton {μ ν : Measure T} {c d : ℝ≥0∞}
    (h : ∀ τ, c * μ {τ} ≤ d * ν {τ}) (A : Set T) : c * μ A ≤ d * ν A := by
  rw [← Measure.tsum_indicator_apply_singleton μ A MeasurableSet.of_discrete,
    ← Measure.tsum_indicator_apply_singleton ν A MeasurableSet.of_discrete,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  by_cases hτ : τ ∈ A
  · simp only [Set.indicator_of_mem hτ]
    exact h τ
  · simp [Set.indicator_of_notMem hτ]

/-- The size classes below `J` partition the set of outcomes of size below `J`:
`Σ_{n<J} μ(sz = n) = μ(sz < J)`. -/
lemma sum_measure_sizeClass (μ : Measure T) (sz : T → ℕ) (J : ℕ) :
    ∑ n ∈ Finset.range J, μ (sz ⁻¹' {n}) = μ {τ | sz τ < J} := by
  rw [← measure_biUnion_finset (fun a _ b _ hab => ?_) fun _ _ => MeasurableSet.of_discrete]
  · congr 1
    ext τ
    simp
  · exact Set.disjoint_left.2 fun τ ha hb => hab (ha.symm.trans hb)

/-! ### The order-two tail -/

/-- The squared point masses of a probability law sum to at most `1`. -/
lemma tsum_sq_le_one (P : Measure T) [IsProbabilityMeasure P] : ∑' τ, P {τ} ^ 2 ≤ 1 := by
  have h1 : ∑' τ, P {τ} = 1 := by
    have := Measure.tsum_indicator_apply_singleton P Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at this
    rw [this, measure_univ]
  rw [← h1]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  calc P {τ} ^ 2 = P {τ} * P {τ} := sq _
    _ ≤ P {τ} * 1 := mul_le_mul_right prob_le_one _
    _ = P {τ} := mul_one _

omit [MeasurableSingletonClass T] [Countable T] in
/-- **The order-two strata over a finite set of sizes**: `Σ_{n ∈ s} S_n(2)` is the sum of the
squared point masses over the outcomes whose size lies in `s`. -/
lemma sum_sizeCollision (P : Measure T) (sz : T → ℕ) (s : Finset ℕ) :
    ∑ n ∈ s, sizeCollision P sz n =
      ∑' τ, {τ | sz τ ∈ s}.indicator (fun τ => P {τ} ^ 2) τ := by
  simp only [sizeCollision]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  congr 1
  ext τ
  classical
  have h : ∀ i, (sz ⁻¹' {i}).indicator (fun τ => P {τ} ^ 2) τ =
      if sz τ = i then P {τ} ^ 2 else 0 := fun i => by simp [Set.indicator_apply]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq]
  simp [Set.indicator_apply]

/-- **The order-two tail is the sum of the squared point masses at the sizes from `J` on**,
`Σ_{n ≥ J} S_n(2) = Σ_{sz τ ≥ J} P(τ)²`, for a probability base on countable outcomes. -/
lemma collisionTail_eq_tsum (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ) (J : ℕ) :
    collisionTail P sz J = ∑' τ, {τ | J ≤ sz τ}.indicator (fun τ => P {τ} ^ 2) τ := by
  have hsplit : ∑' τ, P {τ} ^ 2 =
      ∑' τ, {τ | sz τ ∈ Finset.range J}.indicator (fun τ => P {τ} ^ 2) τ +
        ∑' τ, {τ | J ≤ sz τ}.indicator (fun τ => P {τ} ^ 2) τ := by
    rw [← ENNReal.tsum_add]
    congr 1
    ext τ
    by_cases h : sz τ < J
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  have hne : ∑' τ, {τ | sz τ ∈ Finset.range J}.indicator (fun τ => P {τ} ^ 2) τ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <| (ENNReal.tsum_le_tsum fun τ =>
      Set.indicator_le_self _ _ τ).trans (tsum_sq_le_one P)
  rw [collisionTail, sum_sizeCollision, hsplit, ENNReal.add_sub_cancel_left hne]

/-- **`S_n(2) ≤ Σ_{k ≥ J} S_k(2)` for `n ≥ J`**: a stratum at or beyond the level is part of the
order-two tail (a probability base on countable outcomes). -/
lemma sizeCollision_le_collisionTail (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ)
    {J n : ℕ} (hn : J ≤ n) : sizeCollision P sz n ≤ collisionTail P sz J := by
  rw [collisionTail_eq_tsum, sizeCollision]
  refine ENNReal.tsum_le_tsum fun τ => Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) τ
  intro τ hτ
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hτ
  change J ≤ sz τ
  omega

/-- **`(Σ_{n ≥ J} S_n(2))^{1/2} ≤ 1 − Σ_{n<J} p_n`**: the order-two tail is at most the square of
the base's mass from `J` on (a probability base on countable outcomes). -/
lemma collisionTail_rpow_le (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ) (J : ℕ) :
    collisionTail P sz J ^ ((1 : ℝ) / 2) ≤ 1 - ∑ n ∈ Finset.range J, P (sz ⁻¹' {n}) := by
  set A : Set T := {τ | J ≤ sz τ} with hA
  have hAc : 1 - ∑ n ∈ Finset.range J, P (sz ⁻¹' {n}) = P A := by
    rw [sum_measure_sizeClass, ← prob_compl_eq_one_sub MeasurableSet.of_discrete]
    congr 1
    ext τ
    simp [hA]
  have hsq : collisionTail P sz J ≤ P A ^ 2 := by
    rw [collisionTail_eq_tsum, sq, ← Measure.tsum_indicator_apply_singleton P A
      MeasurableSet.of_discrete, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    by_cases hτ : τ ∈ A
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ, sq,
        Measure.tsum_indicator_apply_singleton P A MeasurableSet.of_discrete]
      gcongr
      exact Set.singleton_subset_iff.2 hτ
    · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, zero_mul]
  rw [hAc]
  calc collisionTail P sz J ^ ((1 : ℝ) / 2) ≤ (P A ^ 2) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = P A := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- **The base's mass from `J` on tends to zero** as `J → ∞`, for a probability base. -/
lemma tendsto_one_sub_sum_measure_sizeClass (P : Measure T) [IsProbabilityMeasure P]
    (sz : T → ℕ) :
    Tendsto (fun J => 1 - ∑ n ∈ Finset.range J, P (sz ⁻¹' {n})) atTop (𝓝 0) := by
  have hAc : ∀ J, 1 - ∑ n ∈ Finset.range J, P (sz ⁻¹' {n}) = P {τ | J ≤ sz τ} := fun J => by
    rw [sum_measure_sizeClass, ← prob_compl_eq_one_sub MeasurableSet.of_discrete]
    congr 1
    ext τ
    simp
  simp_rw [hAc]
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun J => {τ : T | J ≤ sz τ})
    (fun _ => MeasurableSet.of_discrete.nullMeasurableSet)
    (fun a b hab τ hτ => le_trans hab hτ) ⟨0, measure_ne_top P _⟩
  have hempty : (⋂ J, {τ : T | J ≤ sz τ}) = ∅ := by
    ext τ
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨sz τ + 1, Nat.not_succ_le_self _⟩
  rw [hempty, measure_empty] at h
  exact h

/-! ### The staleness of a size class below the level -/

/-- **The staleness of a size class at a law with a constant density on it**: when the candidate `Q`
has `Q(τ) = c·P(τ)` on the size class `n`, its staleness there is at most `h_n + (m − 1)·π_n·c`,
`h_n` the history's staleness at mass zero, `π_n` the collision rate and `m` the stage's draws: by
the curvature bound each gradient rises by at most `(m − 1)·Q(τ)` above its value at `0`. Here
`c ≥ 0`, and the base `P`, the candidate `Q` and the laws of the history are probability laws. -/
theorem toReal_staleness_le_of_singleton_eq (P : Measure T) [IsProbabilityMeasure P]
    (sz : T → ℕ) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T) [IsProbabilityMeasure Q]
    (m n : ℕ) {c : ℝ} (hc : 0 ≤ c) (hQ : ∀ τ, sz τ = n → (Q {τ}).toReal = (P {τ}).toReal * c) :
    (staleness P sz R F Q m n).toReal ≤
      (historyStaleness P sz R F m n).toReal +
        ((m - 1 : ℕ) : ℝ) * (sizeCollisionRate P sz n).toReal * c := by
  set C : ℝ≥0∞ := ENNReal.ofReal (((m - 1 : ℕ) : ℝ) * c) with hC
  have hpt : ∀ τ, sz τ = n → P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) ≤
      P {τ} * ENNReal.ofReal (R.grad F m τ ((0 : Measure T) {τ}).toReal) + C * P {τ} ^ 2 := by
    intro τ hτ
    have hq0 : 0 ≤ (Q {τ}).toReal := ENNReal.toReal_nonneg
    have hq1 := RepeatMeasure.toReal_measure_singleton_le_one Q τ
    have hg := R.gradient_sub_le _ m 0 _ ((isLawProfile_lawProfile hF).isMassProfile τ) le_rfl hq0
      hq1
    have hg' : R.grad F m τ (Q {τ}).toReal ≤
        R.grad F m τ 0 + ((m - 1 : ℕ) : ℝ) * c * (P {τ}).toReal := by
      have e : (Q {τ}).toReal - 0 = (P {τ}).toReal * c := by rw [hQ τ hτ, sub_zero]
      rw [e] at hg
      rw [RepeatMeasure.grad, RepeatMeasure.grad]
      linarith
    have hz : ((0 : Measure T) {τ}).toReal = 0 := by simp
    rw [hz]
    calc P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)
        ≤ P {τ} * (ENNReal.ofReal (R.grad F m τ 0) + C * P {τ}) := by
          gcongr
          refine (ENNReal.ofReal_le_ofReal hg').trans ((ENNReal.ofReal_add_le).trans_eq ?_)
          rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hc),
            ENNReal.ofReal_toReal (measure_ne_top P _)]
      _ = P {τ} * ENNReal.ofReal (R.grad F m τ 0) + C * P {τ} ^ 2 := by ring
  have hsum : ∑' τ, (sz ⁻¹' {n}).indicator
      (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ ≤
        ∑' τ, (sz ⁻¹' {n}).indicator
          (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ ((0 : Measure T) {τ}).toReal)) τ +
        C * sizeCollision P sz n := by
    rw [sizeCollision, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    by_cases hτ : τ ∈ sz ⁻¹' {n}
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
      exact hpt τ hτ
    · simp [Set.indicator_of_notMem hτ]
  have hle : staleness P sz R F Q m n ≤
      historyStaleness P sz R F m n + C * sizeCollisionRate P sz n := by
    rw [staleness, historyStaleness, staleness, sizeCollisionRate, mul_left_comm, ← mul_add]
    gcongr
  have hh : historyStaleness P sz R F m n ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (historyStaleness_le_bound P sz R hF m n)
  have hπ : sizeCollisionRate P sz n ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (sizeCollisionRate_le_one P sz n)
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hh, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hπ⟩) hle).trans_eq ?_
  rw [ENNReal.toReal_add hh (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hπ), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hc)]
  ring

/-! ### The ramp's inverse normaliser is at most `κ_J(λ)` -/

/-- **The ramp's inverse normaliser is a feasible ratio of `κ_J(λ)`.** The untruncated ramp `Q_λ`
puts mass `p_n·exp(−λ ς_n)/Z` on the size class `n` (`p_n` the mass of the class under the base `P`,
`ς_n` its staleness at `Q_λ`), with `Z ∈ [e^{−λΛ}, 1]`, `Λ` the stage's gradient bound, and
`Q_λ(τ) ≤ Z⁻¹·P(τ)`; and `1/Z ≤ κ_J(λ)` at every level `J`: by the Gibbs inequality against the size
law `q′` of the truncated ramp below `J`, `ln(1/Z) ≤ KL(q′ ‖ P) + λ Σ_{n<J} q′_n ς_n`, and the
curvature bound gives `ς_n ≤ h_n + (m − 1)·π_n·e^{−λ ς_n}/Z`, so `x = 1/Z` with `s_n = ς_n` is
feasible. History of probability laws, a stage of at least one draw, a probability base on countable
outcomes. -/
theorem exists_normalizer_le_rampRatioBound (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) :
    ∃ Z : ℝ, Real.exp (-(lam * R.bound F m)) ≤ Z ∧ Z ≤ 1 ∧
      (∀ n : ℕ, ((truncatedProjection P sz ⊤ R F m lam : Measure T) (sz ⁻¹' {n})).toReal =
        ((P : Measure T) (sz ⁻¹' {n})).toReal *
          Real.exp (-(lam * (staleness (P : Measure T) sz R F
            (truncatedProjection P sz ⊤ R F m lam) m n).toReal)) / Z) ∧
      (∀ τ, (truncatedProjection P sz ⊤ R F m lam : Measure T) {τ} ≤
        ENNReal.ofReal Z⁻¹ * (P : Measure T) {τ}) ∧
      ENNReal.ofReal Z⁻¹ ≤ rampRatioBound P sz R F m lam J := by
  set Q := truncatedProjection P sz ⊤ R F m lam with hQdef
  obtain ⟨Z, hZl, hZu, hpt, hcls⟩ :=
    (isMinimizer_truncatedProjection P R sz ⊤ hF hm lam).exists_factor hF hm
  have hZ0 : 0 < Z := (Real.exp_pos _).trans_le hZl
  set ς : ℕ → ℝ := fun n => (staleness (P : Measure T) sz R F Q m n).toReal with hς
  have hpt' : ∀ τ, ((Q : Measure T) {τ}).toReal =
      ((P : Measure T) {τ}).toReal * (Real.exp (-(lam * ς (sz τ))) / Z) := fun τ => by
    rw [hpt τ, mul_div_assoc, truncatedSize_eq, min_top_right, staleness_truncatedSize_top]
  have hcls' : ∀ n : ℕ, ((Q : Measure T) (sz ⁻¹' {n})).toReal =
      ((P : Measure T) (sz ⁻¹' {n})).toReal * Real.exp (-(lam * ς n)) / Z := fun n => by
    have := hcls (n : ℕ∞)
    rwa [preimage_truncatedSize_top_singleton, staleness_truncatedSize_top] at this
  have hς0 : ∀ n, 0 ≤ ς n := fun n => ENNReal.toReal_nonneg
  refine ⟨Z, hZl, hZu, hcls', fun τ => ?_, ?_⟩
  · have hQ : (Q : Measure T) {τ} =
        ENNReal.ofReal (Real.exp (-(lam * ς (sz τ))) / Z) * (P : Measure T) {τ} :=
      measure_singleton_eq_ofReal_mul (hpt' τ)
    rw [hQ]
    gcongr
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hZ0.le)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (NNReal.coe_nonneg _) (hς0 _))))
  -- the Gibbs inequality against the conditioned size law below the level
  set QJ := truncatedProjection P sz J R F m lam with hQJ
  by_cases h0 : (QJ : Measure T) {τ | sz τ < J} = 0
  · rw [rampRatioBound_of_eq_zero h0]
    exact le_top
  classical
  rw [rampRatioBound, if_neg h0]
  set q : ℕ → ℝ := fun n => belowLevelLaw P sz R F m lam J n with hq
  set p : ℕ → ℝ := fun n => ((P : Measure T) (sz ⁻¹' {n})).toReal with hp
  set b : ℕ → ℝ := fun n => Z⁻¹ * (p n * Real.exp (-(lam * ς n))) with hb
  have hb_eq : ∀ n, b n = ((Q : Measure T) (sz ⁻¹' {n})).toReal := fun n => by
    rw [hcls' n]
    simp only [hb, hp]
    field_simp
  have hq1 : ∑ n ∈ Finset.range J, q n = 1 := sum_belowLevelLaw P sz R F m lam J h0
  have hq0 : ∀ n, 0 ≤ q n := fun n => belowLevelLaw_nonneg P sz R F m lam J n
  -- a size the conditioned law charges has positive base mass
  have hqp : ∀ n, q n ≠ 0 → 0 < p n := by
    intro n hn
    have hQJn : (QJ : Measure T) (sz ⁻¹' {n}) ≠ 0 := by
      intro h
      apply hn
      simp only [hq, belowLevelLaw, ← hQJ, h, ENNReal.toReal_zero, zero_div]
    have hdom := mul_measure_le_mul_measure_of_singleton (c := 1)
      (fun τ => (one_mul ((QJ : Measure T) {τ})).symm ▸
        ((isMinimizer_truncatedProjection P R sz J hF hm lam).density_bounds hF hm τ).2)
      (sz ⁻¹' {n})
    have hPn : (P : Measure T) (sz ⁻¹' {n}) ≠ 0 := by
      intro h
      rw [h, mul_zero, one_mul] at hdom
      exact hQJn (le_antisymm hdom zero_le)
    exact ENNReal.toReal_pos hPn (measure_ne_top _ _)
  have hgibbs : 0 ≤ ∑ n ∈ Finset.range J, q n * Real.log (q n / b n) := by
    have := Real.sum_mul_log_div_nonneg (ι := Fin J) (a := fun i => q i)
      (b := fun i => b i) (fun i => hq0 i) (fun i => (hb_eq i).symm ▸ ENNReal.toReal_nonneg)
      (fun i hi => by
        have := hqp i hi
        simp only [hb]
        positivity)
      (by
        rw [Fin.sum_univ_eq_sum_range (fun i => b i) J, Fin.sum_univ_eq_sum_range (fun i => q i) J,
          hq1]
        simp_rw [hb_eq]
        rw [← ENNReal.toReal_sum fun _ _ => measure_ne_top _ _, sum_measure_sizeClass]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    rwa [Fin.sum_univ_eq_sum_range (fun i => q i * Real.log (q i / b i)) J] at this
  have hterm : ∀ n, q n * Real.log (q n / b n) =
      q n * Real.log (q n / p n) + lam * (q n * ς n) - q n * Real.log Z⁻¹ := by
    intro n
    rcases eq_or_ne (q n) 0 with h | h
    · simp [h]
    have hpn := hqp n h
    have hqn : 0 < q n := lt_of_le_of_ne (hq0 n) (Ne.symm h)
    rw [hb, Real.log_div hqn.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hpn.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div hqn.ne' hpn.ne']
    ring
  have hlog : Real.log Z⁻¹ ≤ belowLevelEntropy P sz R F m lam J +
      lam * ∑ n ∈ Finset.range J, belowLevelLaw P sz R F m lam J n * ς n := by
    have hs : ∑ n ∈ Finset.range J, q n * Real.log (q n / b n) =
        belowLevelEntropy P sz R F m lam J + lam * ∑ n ∈ Finset.range J, q n * ς n -
          Real.log Z⁻¹ := by
      rw [Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hq1, one_mul]
      rfl
    rw [hs] at hgibbs
    linarith
  refine le_iSup₂_of_le (f := fun (x : ℝ) _ => ENNReal.ofReal x) Z⁻¹
    ⟨(one_le_inv₀ hZ0).2 hZu, ς, fun n _ => ⟨hς0 n, ?_⟩, hlog⟩ le_rfl
  refine (toReal_staleness_le_of_singleton_eq (P : Measure T) sz R hF (Q : Measure T) m n
    (div_nonneg (Real.exp_pos _).le hZ0.le) fun τ hτ => hτ ▸ hpt' τ).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

/-- **The ramp's inverse normaliser is at most `κ^cap_J(λ)`**: the untruncated ramp has size-class
masses `p_n·exp(−λ ς_n)/Z` with `Z > 0` and `1/Z ≤ κ^cap_J(λ) = min(e^{λΛ}, κ_J(λ))`, `p_n` the
base's mass of the size `n`, `ς_n` its staleness at the ramp and `Λ` the stage's gradient bound
(history of probability laws, a stage of at least one draw, a probability base on countable
outcomes). -/
theorem exists_normalizer_le_rampRatioCap (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧
      (∀ n : ℕ, ((truncatedProjection P sz ⊤ R F m lam : Measure T) (sz ⁻¹' {n})).toReal =
        ((P : Measure T) (sz ⁻¹' {n})).toReal *
          Real.exp (-(lam * (staleness (P : Measure T) sz R F
            (truncatedProjection P sz ⊤ R F m lam) m n).toReal)) / Z) ∧
      (∀ τ, (truncatedProjection P sz ⊤ R F m lam : Measure T) {τ} ≤
        ENNReal.ofReal Z⁻¹ * (P : Measure T) {τ}) ∧
      ENNReal.ofReal Z⁻¹ ≤ rampRatioCap P sz R F m lam J := by
  obtain ⟨Z, hZl, -, hcls, hpt, hκ⟩ := exists_normalizer_le_rampRatioBound P sz R hF hm lam J
  have hZ0 : 0 < Z := (Real.exp_pos _).trans_le hZl
  refine ⟨Z, hZ0, hcls, hpt, le_min (ENNReal.ofReal_le_ofReal ?_) hκ⟩
  calc Z⁻¹ ≤ (Real.exp (-(lam * R.bound F m)))⁻¹ := inv_anti₀ (Real.exp_pos _) hZl
    _ = Real.exp (lam * R.bound F m) := by rw [Real.exp_neg, inv_inv]

/-! ### The root clause -/

/-- **The staleness root solves its inequality**: at `h, a, λ ≥ 0` the root `r` has
`h + a·e^{−λ r} ≤ r` (the defining set is closed, nonempty and bounded below by `h`). -/
lemma stalenessRoot_mem {h a lam : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) (hlam : 0 ≤ lam) :
    h + a * Real.exp (-(lam * stalenessRoot h a lam)) ≤ stalenessRoot h a lam := by
  have hc : IsClosed {s : ℝ | h + a * Real.exp (-(lam * s)) ≤ s} :=
    isClosed_le (by fun_prop) continuous_id
  have hne : (h + a) ∈ {s : ℝ | h + a * Real.exp (-(lam * s)) ≤ s} := by
    change h + a * Real.exp (-(lam * (h + a))) ≤ h + a
    have : Real.exp (-(lam * (h + a))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam (add_nonneg hh ha)))
    nlinarith
  have hbdd : BddBelow {s : ℝ | h + a * Real.exp (-(lam * s)) ≤ s} :=
    ⟨h, fun s hs => le_trans (le_add_of_nonneg_right (by positivity)) hs⟩
  exact hc.csInf_mem ⟨_, hne⟩ hbdd

/-- **A root certificate bounds `κ_J(λ)`**: when the base charges the sizes below `J`, any
`x₀ ≥ 1` with `ln x₀ ≥ Ψ_J(λ, x₀)` — `Ψ_J` the root potential at upper brackets `hb n ≥ h_n` and
`πb n ≥ π_n` of the history's staleness and the collision rates below `J` — is at least
`κ_J(λ)`: a feasible `x > x₀` would give `λ(s_n − s_n(x₀)) < ln x − ln x₀` at every size below
`J`, against the feasibility of `x` (history of probability laws, a stage of at least one draw, a
probability base on countable outcomes). -/
theorem rampRatioBound_le_of_rootPotential_le (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    {J : ℕ} (hbelow : (P : Measure T) {τ | sz τ < J} ≠ 0) (hb πb : ℕ → ℝ)
    (hhb : ∀ n < J, (historyStaleness (P : Measure T) sz R F m n).toReal ≤ hb n)
    (hπb : ∀ n < J, (sizeCollisionRate (P : Measure T) sz n).toReal ≤ πb n) {x₀ : ℝ}
    (hx₀ : 1 ≤ x₀) (hroot : rootPotential P sz R F m lam J hb πb x₀ ≤ Real.log x₀) :
    rampRatioBound P sz R F m lam J ≤ ENNReal.ofReal x₀ := by
  set QJ := truncatedProjection P sz J R F m lam with hQJ
  have hQJ0 : (QJ : Measure T) {τ | sz τ < J} ≠ 0 := by
    have hdom := mul_measure_le_mul_measure_of_singleton (d := 1)
      (fun τ => (one_mul ((QJ : Measure T) {τ})).symm ▸
        ((isMinimizer_truncatedProjection P R sz J hF hm lam).density_bounds hF hm τ).1)
      {τ | sz τ < J}
    intro h
    rw [h, mul_zero, nonpos_iff_eq_zero, mul_eq_zero] at hdom
    rcases hdom with h1 | h1
    · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' h1
    · exact hbelow h1
  classical
  rw [rampRatioBound, if_neg hQJ0]
  refine iSup₂_le fun x ⟨hx1, s, hs, hlog⟩ => ENNReal.ofReal_le_ofReal ?_
  by_contra hlt
  rw [not_le] at hlt
  have hx₀0 : 0 < x₀ := zero_lt_one.trans_le hx₀
  have hx0 : 0 < x := hx₀0.trans hlt
  have hlx : Real.log x₀ < Real.log x := Real.log_lt_log hx₀0 hlt
  set q : ℕ → ℝ := fun n => belowLevelLaw P sz R F m lam J n with hq
  set r : ℕ → ℝ := fun n => stalenessRoot (hb n) (((m - 1 : ℕ) : ℝ) * πb n * x₀) lam with hr
  have hlam : (0 : ℝ) ≤ lam := lam.coe_nonneg
  -- every size below the level gains less than `ln x − ln x₀`
  have hstep : ∀ n ∈ Finset.range J, lam * (s n - r n) < Real.log x - Real.log x₀ := by
    intro n hn
    have hn' := Finset.mem_range.1 hn
    have hh0 : 0 ≤ hb n := ENNReal.toReal_nonneg.trans (hhb n hn')
    have hπ0 : 0 ≤ πb n := ENNReal.toReal_nonneg.trans (hπb n hn')
    have hc0 : 0 ≤ ((m - 1 : ℕ) : ℝ) * πb n := mul_nonneg (Nat.cast_nonneg _) hπ0
    have hmem := stalenessRoot_mem hh0 (mul_nonneg hc0 hx₀0.le) hlam
    change hb n + ((m - 1 : ℕ) : ℝ) * πb n * x₀ * Real.exp (-(lam * r n)) ≤ r n at hmem
    have hsn : s n ≤ hb n + ((m - 1 : ℕ) : ℝ) * πb n * x * Real.exp (-(lam * s n)) := by
      refine (hs n hn').2.trans ?_
      gcongr
      · exact hhb n hn'
      · exact hπb n hn'
    rcases le_or_gt (s n) (r n) with hle | hgt
    · have : lam * (s n - r n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam (by linarith)
      linarith
    · have hlt' : ((m - 1 : ℕ) : ℝ) * πb n * (x₀ * Real.exp (-(lam * r n))) <
          ((m - 1 : ℕ) : ℝ) * πb n * (x * Real.exp (-(lam * s n))) := by
        nlinarith
      have hlt'' := lt_of_mul_lt_mul_left hlt' hc0
      have hlog' := Real.log_lt_log (by positivity) hlt''
      rw [Real.log_mul hx₀0.ne' (Real.exp_pos _).ne', Real.log_mul hx0.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp] at hlog'
      linarith
  have hq1 : ∑ n ∈ Finset.range J, q n = 1 := sum_belowLevelLaw P sz R F m lam J hQJ0
  have hq0 : ∀ n, 0 ≤ q n := fun n => belowLevelLaw_nonneg P sz R F m lam J n
  obtain ⟨i, hi, hqi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hq1 ▸ one_ne_zero :
    ∑ n ∈ Finset.range J, q n ≠ 0)
  have hsum : ∑ n ∈ Finset.range J, q n * (lam * (s n - r n)) <
      ∑ n ∈ Finset.range J, q n * (Real.log x - Real.log x₀) := by
    refine Finset.sum_lt_sum (fun n hn => mul_le_mul_of_nonneg_left (hstep n hn).le (hq0 n))
      ⟨i, hi, mul_lt_mul_of_pos_left (hstep i hi) (lt_of_le_of_ne (hq0 i) (Ne.symm hqi))⟩
  rw [← Finset.sum_mul, hq1, one_mul] at hsum
  have hsplit : ∑ n ∈ Finset.range J, q n * (lam * (s n - r n)) =
      lam * ∑ n ∈ Finset.range J, q n * s n - lam * ∑ n ∈ Finset.range J, q n * r n := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit] at hsum
  have hroot' : belowLevelEntropy P sz R F m lam J + lam * ∑ n ∈ Finset.range J, q n * r n ≤
      Real.log x₀ := hroot
  linarith

/-! ### At a stage of the sweep -/

variable {N : ℕ → ℕ} {σ : ℝ}

/-- **The root clause at a stage of the sweep**: at the stage `j` of a slack clock, with the
earlier stages as history, when the base charges the sizes below `J`, any `x₀ ≥ 1` with
`ln x₀ ≥ Ψ_J(λ, x₀)` at upper brackets of `h_n` and `π_n` is at least `κ_J(λ)` (a probability base
on countable outcomes). -/
theorem stage_rampRatioBound_le_of_rootPotential_le (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure T) (j : ℕ) (hist : DrawFamily T (Fin j))
    (hhist : hist = StageClock.earlierStages N law j) (nj : ℕ)
    (hnj : nj = StageClock.stageDrawCount N (N (j + 1)) j) (lam : ℝ≥0) (J : ℕ)
    (hbelow : (P : Measure T) {τ | sz τ < J} ≠ 0) :
    ∀ hb πb : ℕ → ℝ,
      (∀ n < J, (historyStaleness (P : Measure T) sz R hist nj n).toReal ≤ hb n) →
      (∀ n < J, (sizeCollisionRate (P : Measure T) sz n).toReal ≤ πb n) →
      ∀ x₀ : ℝ, 1 ≤ x₀ → rootPotential P sz R hist nj lam J hb πb x₀ ≤ Real.log x₀ →
        rampRatioBound P sz R hist nj lam J ≤ ENNReal.ofReal x₀ := by
  intro hb πb hhb hπb x₀ hx₀ hroot
  have hF : ∀ k ∈ hist.stages, IsProbabilityMeasure (hist.law k) :=
    fun i _ => hhist ▸ RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ nj := hnj ▸ hN.stageDrawCount_pos j
  exact rampRatioBound_le_of_rootPotential_le P sz R hF hm lam hbelow hb πb hhb hπb hx₀ hroot

end Ramp

end PricedGrammars
