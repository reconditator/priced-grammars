/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Census.RuleStrataLogRate
public import PricedGrammars.Sweep.Ramp.RampBudgetStages
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# Density ratios over a repeat measure, and the staleness of the size classes at or beyond a level

A run draws in stages; a repeat measure `ℛ` (`RepeatMeasure`) reads its repeats,
and the ramp at strength `λ` is the minimiser of `KL(· ‖ P) + λ·r` over the class-invariant
family of the base `P`. Its point masses are `P(τ)·exp(−λ ς)/Z` with the staleness `ς ∈ [0, Λ]`
and the normaliser `Z ∈ [e^{−λΛ}, 1]`, `Λ` the stage's gradient bound, so its density against the
base lies in `[e^{−λΛ}, e^{λΛ}]`, and is at most `1/Z` everywhere.

The staleness of a size class `n ≥ J` is bounded through the union ceiling of the measure (`φ_τ(q) ≤
Σ_k n_k μ_k(τ) + (m − 1)q`): when the candidate and every history law have point masses at most
`K·P(τ)` on the sizes from `J` on, `ς_n ≤ (N − 1)·K·π_n`, `N` the run's draws through the stage and
`π_n = S_n(2)/p_n` the collision rate of the size. Since `S_n(2) ≤ p_n²`, the collision rate is at
most `S_n(2)^{1/2}`. For a law with a size factor `f` the largest density ratio at or beyond `J` is
the largest `f_n/Z_f` over the sizes `n ≥ J` that occur.

## Main results

* `Ramp.IsMinimizer.density_bounds` — the minimiser's point masses lie between
  `e^{−λΛ}·P(τ)` and `e^{λΛ}·P(τ)` (history of probability laws, a stage of at least one draw,
  a probability base on countable outcomes); `Ramp.maxDensityRatio_truncatedProjection_le`
  — the truncated ramp's largest density ratio is at most `e^{λΛ}`, at every level `J : ℕ∞`.
* `Ramp.IsMinimizer.exists_factor_le` — the minimiser's class masses are `p_c·exp(−λ ς_c)/Z` with
  `Z ∈ [e^{−λΛ}, 1]`, and its point masses are at most `Z⁻¹·P(τ)`, under the same hypotheses;
  `Ramp.truncatedProjection_top_exists_factor` — the same for the untruncated ramp, read on the size
  classes `n : ℕ` with the staleness over the size map.
* `Ramp.staleness_le_mul_sizeCollisionRate` — `ς_n ≤ (N − 1)·K·π_n` for `n ≥ J`, given a density
  bound `K` on the candidate and on every history law at the sizes from `J` on (at the outcomes the
  base charges), for a probability candidate, a history of probability laws and a stage of at least
  one draw.
* `Ramp.sizeCollision_le_sq`, `sizeCollisionRate_le_rpow` — `S_n(2) ≤ p_n²` (a base
  on countable outcomes) and `π_n ≤ S_n(2)^{1/2}` (a finite base on countable outcomes).
* `Ramp.tailDensityRatio_factorLaw`, `Skeleton.tailDensityRatio_factorLaw_nodeCount` — against a
  finite base charging every outcome, the density ratio at or beyond `J` of the law with size factor
  `f` is `sup_{n ≥ J occurring} f_n/Z_f`; for derivations of a proper, strictly positive,
  subcritical law the occurring sizes are the attainable sizes.
* `Ramp.truncatedProjection_exists_normalizer_of_stage` — at a stage of a slack clock the ramp of a
  probability base at every frontier has class masses `p_c·exp(−λ ς_c)/Z` with `exp(−λ Λ) ≤ Z ≤ 1`.

## Modeling decisions

* **Generic in the repeat measure.** Every statement takes the repeat measure `R` as an argument
  and its gradient bound `Λ` is `RepeatMeasure.bound` of the stage; nothing is proved for one
  instance only.
* **Ratios in `[0, ∞]`, stated multiplicatively.** Density bounds are inequalities between point
  masses, `Q(τ) ≤ K·P(τ)`, in `ℝ≥0∞`; `K = ⊤` is allowed and the bounds are then trivial. The
  hypotheses on `K` are asked only at outcomes of positive base mass, where a ratio is
  meaningful: base-null outcomes add nothing to a staleness.
* **The number of other draws is `N − 1`** with `N = F.drawCount + m`, read in `ℕ` and cast, as in
  `Ramp.sharpTailBound`; a stage of at least one draw is assumed.
* **Junk values.** `sizeCollisionRate` is `0` on a size of zero base mass (then `S_n(2) = 0`), and
  `tailDensityRatio` uses `0/0 = 0`; the statements hold with these conventions.
* **Laws named, not built.** Every law here is an argument, a minimiser named by its extremal
  property, or a law with a class factor named by its factor; nothing forms a law by editing a
  probability.

## Scope

Bounds on density ratios and on the staleness of the size classes at or beyond a level, and the
collision-rate bound. Nothing here bounds `1/Z` by `κ_J(λ)`, specialises the staleness bound to the
run density bound `sharpDensityBound`, relates `S_n(2)` to the order-two tail `collisionTail`,
compares `sharpTailBound` with `crudeTailBound`, or proves that a tail bound tends to zero. The
density bounds `e^{±λΛ}` are one-sided bounds, not attained values.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

density ratio, repeat measure, union ceiling, staleness, collision rate, class-invariant family
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] {ι κ : Type*}

/-! ### Point masses through a real identity -/

/-- A point mass `Q(τ)` given in `ℝ` as `P(τ)·x` is `x·P(τ)` in `ℝ≥0∞`, for finite measures `P` and
`Q`. -/
lemma measure_singleton_eq_ofReal_mul {P Q : Measure T} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {τ : T} {x : ℝ} (h : (Q {τ}).toReal = (P {τ}).toReal * x) :
    Q {τ} = ENNReal.ofReal x * P {τ} := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top Q {τ}), h,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top P _),
    mul_comm]

/-! ### The density of the minimiser -/

section Minimizer

variable [MeasurableSingletonClass T] [Countable T] {P : Measure T} [IsProbabilityMeasure P]
  {cls : T → ι} {R : RepeatMeasure T} {F : DrawFamily T κ} {m : ℕ} {lam : ℝ≥0}

/-- **The minimiser's density lies in `[e^{−λΛ}, e^{λΛ}]`**: at every outcome its mass lies between
`e^{−λΛ}` and `e^{λΛ}` times the base's, `λ` the strength and `Λ` the stage's gradient bound, since
its point masses are the base's times `exp(−λ ς)/Z` with `Z ∈ [e^{−λΛ}, 1]`
(`Ramp.IsMinimizer.exists_factor`) and the staleness `ς` lies in `[0, Λ]`. Here the base and the
laws of the history are probability laws, and the stage has at least one draw. -/
theorem IsMinimizer.density_bounds (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) {Q : Measure T} (h : IsMinimizer P cls R F m lam Q) (τ : T) :
    ENNReal.ofReal (Real.exp (-(lam * R.bound F m))) * P {τ} ≤ Q {τ} ∧
      Q {τ} ≤ ENNReal.ofReal (Real.exp (lam * R.bound F m)) * P {τ} := by
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure h.1)
  have := nonempty_of_isProbabilityMeasure P
  obtain ⟨Z, hZl, hZu, hpt, -⟩ := h.exists_factor hF hm
  set ς := (staleness P cls R F Q m (cls τ)).toReal with hς
  have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (isLawProfile_lawProfile hF) m
  have hl : (0 : ℝ) ≤ lam := NNReal.coe_nonneg lam
  have hς0 : 0 ≤ ς := ENNReal.toReal_nonneg
  have hςΛ : ς ≤ R.bound F m := by
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (staleness_le_bound P cls R hF Q m (cls τ))
    rwa [ENNReal.toReal_ofReal hΛ] at h'
  have hZ0 : 0 < Z := (Real.exp_pos _).trans_le hZl
  have hQ : Q {τ} = ENNReal.ofReal (Real.exp (-(lam * ς)) / Z) * P {τ} :=
    measure_singleton_eq_ofReal_mul (by rw [hpt τ, mul_div_assoc])
  have hlow : Real.exp (-(lam * R.bound F m)) ≤ Real.exp (-(lam * ς)) / Z := by
    rw [le_div_iff₀ hZ0]
    calc Real.exp (-(lam * R.bound F m)) * Z ≤ Real.exp (-(lam * R.bound F m)) * 1 := by
          gcongr
      _ = Real.exp (-(lam * R.bound F m)) := mul_one _
      _ ≤ Real.exp (-(lam * ς)) := by gcongr
  have hup : Real.exp (-(lam * ς)) / Z ≤ Real.exp (lam * R.bound F m) := by
    rw [div_le_iff₀ hZ0]
    calc Real.exp (-(lam * ς)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hl hς0))
      _ = Real.exp (lam * R.bound F m) * Real.exp (-(lam * R.bound F m)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp (lam * R.bound F m) * Z := by gcongr
  rw [hQ]
  exact ⟨by gcongr, by gcongr⟩

/-- **The minimiser's masses through one normaliser**: its class masses are `p_c·exp(−λ ς_c)/Z` with
`Z ∈ [e^{−λΛ}, 1]`, and its point masses are at most `Z⁻¹·P(τ)`; `p_c` is the mass of the class `c`
under the base `P`, `ς_c` its staleness at the minimiser, `λ` the strength and `Λ` the stage's
gradient bound. Here the base and the laws of the history are probability laws, and the stage has at
least one draw. -/
theorem IsMinimizer.exists_factor_le (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hm : 1 ≤ m) {Q : Measure T} (h : IsMinimizer P cls R F m lam Q) :
    ∃ Z : ℝ, Real.exp (-(lam * R.bound F m)) ≤ Z ∧ Z ≤ 1 ∧
      (∀ c, (Q (cls ⁻¹' {c})).toReal = (P (cls ⁻¹' {c})).toReal *
        Real.exp (-(lam * (staleness P cls R F Q m c).toReal)) / Z) ∧
      ∀ τ, Q {τ} ≤ ENNReal.ofReal Z⁻¹ * P {τ} := by
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure h.1)
  obtain ⟨Z, hZl, hZu, hpt, hc⟩ := h.exists_factor hF hm
  have hZ0 : 0 < Z := (Real.exp_pos _).trans_le hZl
  refine ⟨Z, hZl, hZu, hc, fun τ => ?_⟩
  have hQ : Q {τ} = ENNReal.ofReal
      (Real.exp (-(lam * (staleness P cls R F Q m (cls τ)).toReal)) / Z) * P {τ} :=
    measure_singleton_eq_ofReal_mul (by rw [hpt τ, mul_div_assoc])
  rw [hQ]
  gcongr
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 hZ0.le)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (NNReal.coe_nonneg _)
      ENNReal.toReal_nonneg)))

end Minimizer

/-- **The staleness over the untruncated size classes is the staleness over the sizes**: the
class `n` of `truncatedSize sz ⊤` is the size class `n`. -/
lemma staleness_truncatedSize_top (P : Measure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (Q : Measure T) (m n : ℕ) :
    staleness P (truncatedSize sz ⊤) R F Q m (n : ℕ∞) = staleness P sz R F Q m n := by
  simp only [staleness, preimage_truncatedSize_top_singleton]

section Projection

variable [MeasurableSingletonClass T] [Countable T]

/-- **The truncated ramp's largest density ratio is at most `e^{λΛ}`**, at every truncation level
`J : ℕ∞` (`J = ⊤` included), `λ` the strength and `Λ` the stage's gradient bound. Here the base and
the laws of the history are probability laws, and the stage has at least one draw. -/
theorem maxDensityRatio_truncatedProjection_le (P : ProbabilityMeasure T) (sz : T → ℕ)
    (J : ℕ∞) (R : RepeatMeasure T) {F : DrawFamily T κ} {m : ℕ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) (lam : ℝ≥0) :
    RepeatPenalty.maxDensityRatio (truncatedProjection P sz J R F m lam : Measure T) P ≤
      ENNReal.ofReal (Real.exp (lam * R.bound F m)) :=
  RepeatPenalty.maxDensityRatio_le_of_le_mul fun τ =>
    ((isMinimizer_truncatedProjection P R sz J hF hm lam).density_bounds hF hm τ).2

/-- **The untruncated ramp's size law and its density through one normaliser**: the ramp `Q_λ` puts
mass `p_n·exp(−λ ς_n)/Z` on the size class `n`, `ς_n` the staleness of the size `n` with `Q_λ` as
the candidate, with `Z ∈ [e^{−λΛ}, 1]`, and `Q_λ(τ) ≤ Z⁻¹·P(τ)`; `p_n` is the mass of the size `n`
under the base `P` and `Λ` the stage's gradient bound. Here the base and the laws of the history are
probability laws, and the stage has at least one draw. -/
theorem truncatedProjection_top_exists_factor (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ} {m : ℕ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) (lam : ℝ≥0) :
    ∃ Z : ℝ, Real.exp (-(lam * R.bound F m)) ≤ Z ∧ Z ≤ 1 ∧
      (∀ n : ℕ, ((truncatedProjection P sz ⊤ R F m lam : Measure T) (sz ⁻¹' {n})).toReal =
        ((P : Measure T) (sz ⁻¹' {n})).toReal *
          Real.exp (-(lam * (staleness (P : Measure T) sz R F
            (truncatedProjection P sz ⊤ R F m lam) m n).toReal)) / Z) ∧
      ∀ τ, (truncatedProjection P sz ⊤ R F m lam : Measure T) {τ} ≤
        ENNReal.ofReal Z⁻¹ * (P : Measure T) {τ} := by
  obtain ⟨Z, h1, h2, hc, hpt⟩ :=
    (isMinimizer_truncatedProjection P R sz ⊤ hF hm lam).exists_factor_le hF hm
  refine ⟨Z, h1, h2, fun n => ?_, hpt⟩
  have := hc (n : ℕ∞)
  rwa [preimage_truncatedSize_top_singleton, staleness_truncatedSize_top] at this

end Projection

/-! ### The staleness of the size classes at or beyond a level -/

/-- **The density ratio at or beyond the level bounds the point masses** there, at an outcome of
nonzero finite base mass. -/
lemma measure_singleton_le_tailDensityRatio_mul (μ P : Measure T) (sz : T → ℕ) {J : ℕ} {τ : T}
    (hJ : J ≤ sz τ) (h0 : P {τ} ≠ 0) (htop : P {τ} ≠ ⊤) :
    μ {τ} ≤ tailDensityRatio μ P sz J * P {τ} :=
  calc μ {τ} = μ {τ} / P {τ} * P {τ} := (ENNReal.div_mul_cancel h0 htop).symm
    _ ≤ tailDensityRatio μ P sz J * P {τ} := by
        gcongr
        exact le_iSup₂ (f := fun τ (_ : J ≤ sz τ) => μ {τ} / P {τ}) τ hJ

/-- **The staleness of a size class at or beyond the level is at most `(N − 1)·K·π_n`**, `N` the
draws of the run through the stage, `K` a bound on the density of the candidate and of every history
law at the sizes from `J` on, and `π_n` the collision rate of the size: by the union ceiling a
derivation's gradient is at most the expected number `(N − 1)·K·P(τ)` of the other draws equal to
it, and averaging `P(τ)` over the size against the base gives `π_n`. -/
theorem staleness_le_mul_sizeCollisionRate (P : Measure T) (sz : T → ℕ) (R : RepeatMeasure T)
    {F : DrawFamily T κ} (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] {m : ℕ} (hm : 1 ≤ m) {J : ℕ} {K : ℝ≥0∞}
    (hQ : ∀ τ, J ≤ sz τ → P {τ} ≠ 0 → Q {τ} ≤ K * P {τ})
    (hK : ∀ k ∈ F.stages, ∀ τ, J ≤ sz τ → P {τ} ≠ 0 → F.law k {τ} ≤ K * P {τ}) {n : ℕ}
    (hn : J ≤ n) :
    staleness P sz R F Q m n ≤
      ((F.drawCount + m - 1 : ℕ) : ℝ≥0∞) * K * sizeCollisionRate P sz n := by
  set M : ℝ≥0∞ := ((F.drawCount + m - 1 : ℕ) : ℝ≥0∞) with hM
  have hpt : ∀ τ, sz τ = n →
      P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) ≤ M * K * P {τ} ^ 2 := by
    intro τ hτ
    rcases eq_or_ne (P {τ}) 0 with h0 | h0
    · simp [h0]
    have hJ : J ≤ sz τ := hτ ▸ hn
    have hg : ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) ≤
        ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} + ((m - 1 : ℕ) : ℝ≥0∞) * Q {τ} := by
      refine (ENNReal.ofReal_le_ofReal (R.grad_le hF m τ ENNReal.toReal_nonneg
        (RepeatMeasure.toReal_measure_singleton_le_one Q τ))).trans_eq ?_
      have hk : ∀ k ∈ F.stages, 0 ≤ (F.count k : ℝ) * (F.law k {τ}).toReal := fun _ _ =>
        mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_add (Finset.sum_nonneg hk)
          (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg),
        ENNReal.ofReal_sum_of_nonneg hk]
      congr 1
      · refine Finset.sum_congr rfl fun k hk' => ?_
        have := hF k hk'
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hb : ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} +
        ((m - 1 : ℕ) : ℝ≥0∞) * Q {τ} ≤ M * K * P {τ} := by
      calc ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * F.law k {τ} + ((m - 1 : ℕ) : ℝ≥0∞) * Q {τ}
          ≤ ∑ k ∈ F.stages, (F.count k : ℝ≥0∞) * (K * P {τ}) +
              ((m - 1 : ℕ) : ℝ≥0∞) * (K * P {τ}) := by
            gcongr with k hk
            · exact hK k hk τ hJ h0
            · exact hQ τ hJ h0
        _ = M * K * P {τ} := by
            rw [← Finset.sum_mul, ← add_mul, ← Nat.cast_sum, ← Nat.cast_add, hM, mul_assoc]
            congr 3
            rw [DrawFamily.drawCount]
            omega
    calc P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) ≤ P {τ} * (M * K * P {τ}) := by
          gcongr
          exact hg.trans hb
      _ = M * K * P {τ} ^ 2 := by ring
  have hsum : ∑' τ, (sz ⁻¹' {n}).indicator
      (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ ≤
        M * K * sizeCollision P sz n := by
    rw [sizeCollision, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    by_cases hτ : τ ∈ sz ⁻¹' {n}
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
      exact hpt τ hτ
    · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, mul_zero]
  rw [staleness, sizeCollisionRate]
  calc (P (sz ⁻¹' {n}))⁻¹ * _ ≤ (P (sz ⁻¹' {n}))⁻¹ * (M * K * sizeCollision P sz n) := by
        gcongr
    _ = M * K * ((P (sz ⁻¹' {n}))⁻¹ * sizeCollision P sz n) := by ring

/-! ### The collision rate of a size -/

variable [MeasurableSingletonClass T] [Countable T]

/-- **`S_n(2) ≤ p_n²`** for a base on countable outcomes. -/
lemma sizeCollision_le_sq (P : Measure T) (sz : T → ℕ) (n : ℕ) :
    sizeCollision P sz n ≤ P (sz ⁻¹' {n}) ^ 2 := by
  calc sizeCollision P sz n
      ≤ ∑' τ, (sz ⁻¹' {n}).indicator (fun τ => P {τ}) τ * P (sz ⁻¹' {n}) := by
        refine ENNReal.tsum_le_tsum fun τ => ?_
        by_cases hτ : τ ∈ sz ⁻¹' {n}
        · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ, sq]
          gcongr
          exact Set.singleton_subset_iff.2 hτ
        · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, zero_mul]
    _ = P (sz ⁻¹' {n}) ^ 2 := by
        rw [ENNReal.tsum_mul_right,
          Measure.tsum_indicator_apply_singleton P _ MeasurableSet.of_discrete, sq]

/-- **`π_n ≤ S_n(2)^{1/2}`**: the collision rate of a size is at most the square root of the
base's stratum at order two, since `S_n(2) ≤ p_n²` (a finite base on countable outcomes). -/
theorem sizeCollisionRate_le_rpow (P : Measure T) [IsFiniteMeasure P] (sz : T → ℕ) (n : ℕ) :
    sizeCollisionRate P sz n ≤ sizeCollision P sz n ^ ((1 : ℝ) / 2) := by
  have hS := sizeCollision_le_sq P sz n
  rw [sizeCollisionRate]
  rcases eq_or_ne (P (sz ⁻¹' {n})) 0 with h0 | h0
  · rw [h0] at hS
    have hz : sizeCollision P sz n = 0 := by simpa using hS
    rw [hz, mul_zero]
    exact zero_le
  have htop : P (sz ⁻¹' {n}) ≠ ⊤ := measure_ne_top P _
  set r := sizeCollision P sz n ^ ((1 : ℝ) / 2) with hr
  have hrr : r * r = sizeCollision P sz n := by
    rw [hr, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hrp : r ≤ P (sz ⁻¹' {n}) := by
    calc r ≤ (P (sz ⁻¹' {n}) ^ 2) ^ ((1 : ℝ) / 2) := ENNReal.rpow_le_rpow hS (by norm_num)
      _ = P (sz ⁻¹' {n}) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  calc (P (sz ⁻¹' {n}))⁻¹ * sizeCollision P sz n = (P (sz ⁻¹' {n}))⁻¹ * (r * r) := by
        rw [hrr]
    _ ≤ (P (sz ⁻¹' {n}))⁻¹ * (P (sz ⁻¹' {n}) * r) := by gcongr
    _ = r := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]

/-! ### The density ratio at or beyond the level of a law with a size factor -/

omit [Countable T] in
/-- **The density ratio at or beyond the level of a law with a size factor**: against a finite base
charging every outcome, `sup_{sz τ ≥ J} Q(τ)/P(τ)` for `Q` the law with size factor `f` is the
largest `f_n/Z_f` over the sizes `n ≥ J` that occur, `Z_f` the normaliser of the factor. -/
theorem tailDensityRatio_factorLaw (P : Measure T) [IsFiniteMeasure P] (sz : T → ℕ)
    (f : ℕ → ℝ≥0) (hP : ∀ τ, P {τ} ≠ 0) (J : ℕ) :
    tailDensityRatio (ClassInvariantLaw.factorLaw P sz f) P sz J =
      ⨆ n ∈ {n | n ∈ Set.range sz ∧ J ≤ n}, (f n : ℝ≥0∞) / ClassInvariantLaw.classNormalizer P sz f
          := by
  have hτ : ∀ τ, ClassInvariantLaw.factorLaw P sz f {τ} / P {τ} = (f (sz τ) : ℝ≥0∞)
      / ClassInvariantLaw.classNormalizer P sz f :=
    fun τ => factorLaw_singleton_div P sz f (hP τ) (measure_ne_top P _)
  rw [tailDensityRatio]
  simp_rw [hτ]
  refine le_antisymm (iSup₂_le fun τ h => ?_) (iSup₂_le fun n hn => ?_)
  · exact le_iSup₂_of_le (f := fun n (_ : n ∈ {n | n ∈ Set.range sz ∧ J ≤ n}) =>
      (f n : ℝ≥0∞) / ClassInvariantLaw.classNormalizer P sz f) (sz τ) ⟨⟨τ, rfl⟩, h⟩ le_rfl
  · obtain ⟨⟨τ, rfl⟩, h⟩ := hn
    exact le_iSup₂_of_le (f := fun τ (_ : J ≤ sz τ) =>
      (f (sz τ) : ℝ≥0∞) / ClassInvariantLaw.classNormalizer P sz f) τ h le_rfl

end Ramp

namespace Skeleton

open ClassInvariantLaw

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The density ratio at or beyond the level of a member of the size family of a derivation law**:
against a proper, strictly positive, subcritical base law, the law with size factor `f` has density
ratio at or beyond `J` equal to `sup_{n ∈ attainableSizes s, n ≥ J} f n / Z_f`, the largest factor
over the attainable sizes from `J` on divided by the normaliser. -/
theorem tailDensityRatio_factorLaw_nodeCount {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s) (f : ℕ → ℝ≥0)
    (J : ℕ) :
    Ramp.tailDensityRatio
        (ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount f)
        (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount J =
      ⨆ n ∈ {n ∈ G.attainableSizes s | J ≤ n}, (f n : ℝ≥0∞) /
        ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount f
            :=
  Ramp.tailDensityRatio_factorLaw _ _ f
    (fun τ => hPm ▸ G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ) J

end Skeleton

open ClassInvariantLaw in
/-- **The ramp's normaliser bracket at a stage of a slack clock.** At the stage `j` of a slack
clock, with the history the earlier stages of `law` and the draw count the stage draw count, the
ramp of a probability base `P` at the strength `λ` and every frontier `J` has, with `ς_c` the
staleness of the class `c` at the ramp, class masses `P(c)·exp(−λ ς_c)/Z` on the classes of the
family truncated at `J`, with `exp(−λ Λ) ≤ Z ≤ 1`, `Λ` the repeat measure's bound. -/
theorem Ramp.truncatedProjection_exists_normalizer_of_stage {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : MeasureTheory.ProbabilityMeasure T) (sz : T → ℕ)
    (R : PricedGrammars.RepeatMeasure T) {N : ℕ → ℕ} {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ)
    {law : ℕ → MeasureTheory.ProbabilityMeasure T} {j : ℕ}
    {hist : PricedGrammars.Occupancy.DrawFamily T (Fin j)}
    (hhist : hist = PricedGrammars.StageClock.earlierStages N law j) {nj : ℕ}
    (hnj : nj = PricedGrammars.StageClock.stageDrawCount N (N (j + (1 : ℕ))) j)
    (lam : NNReal) (J : ℕ∞) : ∃ Z, Real.exp (-((↑lam : ℝ) * R.bound hist nj)) ≤ Z ∧ Z ≤ (1 : ℝ)
        ∧ ∀ (c
    : ℕ∞), (((↑(PricedGrammars.Ramp.truncatedProjection P sz J R hist nj lam) :
    MeasureTheory.Measure T) : Set T → ENNReal)
    (ClassInvariantLaw.truncatedSize sz J ⁻¹' {c})).toReal = (((↑P :
    MeasureTheory.Measure T) : Set T → ENNReal)
    (ClassInvariantLaw.truncatedSize sz J ⁻¹' {c})).toReal * Real.exp
    (-((↑lam : ℝ) * (PricedGrammars.Ramp.staleness (↑P : MeasureTheory.Measure T)
    (ClassInvariantLaw.truncatedSize sz J) R hist
    (↑(PricedGrammars.Ramp.truncatedProjection P sz J R hist nj lam) :
    MeasureTheory.Measure T) nj c).toReal)) / Z := by
  subst hhist hnj
  obtain ⟨Z, h1, h2, h3, -⟩ := (isMinimizer_truncatedProjection P R sz J
    (fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i)
    (hN.stageDrawCount_pos j)
    lam).exists_factor_le (fun i _ =>
      RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i)
    (hN.stageDrawCount_pos j)
  exact ⟨Z, h1, h2, h3⟩

end PricedGrammars
