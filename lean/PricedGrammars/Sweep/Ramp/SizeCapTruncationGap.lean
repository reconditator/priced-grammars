/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.DerivationLaw.Census.RuleStrataLogRate
public import PricedGrammars.Sweep.Ramp.SizeCapStages
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.InformationTheory.BoundedDensityRatio
import PricedGrammars.Classical.InformationTheory.DiscretePinsker
import PricedGrammars.Sweep.Ramp.RampDensityRatio
import PricedGrammars.Sweep.Ramp.RampNormalizerBound
import PricedGrammars.Sweep.Ramp.RampRepeatConvexity
import PricedGrammars.Sweep.Ramp.RampRepeatPerturbation
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.RepeatFrozenFactor
import PricedGrammars.Sweep.Ramp.SizeCapCertificate
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The truncation gap of the ramp over a repeat measure, with and without a ratio cap

Fix a repeat measure `ℛ` (`RepeatMeasure`) with gradient bound `Λ`, a base `P` on a
countable set, a size map `sz`, a history of probability laws, a stage of `m ≥ 1` draws and a
strength `λ ≥ 0`. Let `Q_λ` be the ramp onto the whole size family
(`Ramp.truncatedProjection P sz ⊤`), `Q_{λ,J}` the ramp onto the family truncated at
`J`, and `s_J = sup_{n ≥ J} ς_n(Q_λ)` the largest staleness of the sizes `≥ J` with `Q_λ` as the
candidate.

The module first proves the two ingredients of the truncation gap
`g_J(λ, s_J) = 2λ s_J + λ·min(2Λ(e^{2λ s_J} − 1), c̄_J(λ)(e^{2λ s_J} − 1)²)` (`Ramp.stageGap`), with
no cap. The loss bound: a member of the family whose point masses lie within `e^{±2λs}` of the
minimiser `Q`, itself at most `K·P`, loses at most `2λs` plus `λ` times the minimum of two arms —
the first from the `Λ`-Lipschitz reading, the second from the curvature bound of the gradient
together with `Σ_τ Q(τ)² ≤ K²·Σ_τ P(τ)²`. The freezing bound: replacing the factor of `Q_λ` from `J`
on by its value at the least attainable size `J′ ≥ J`, against a base charging every outcome, moves
every point mass by at most `e^{±2λ s_J}`.

It then reads both at a ratio cap `C` (`CappedRamp.RatioCap`): the density bound
`Q_λ ≤ κ^cap·P` with `κ^cap` the cap `C` (`CappedRamp.truncatedProjection_top_le`) bounds the
loss of the frozen law by the truncation gap at `C` (`CappedRamp.stageGap`), and the
Pythagorean inequality of `Q_λ` and Pinsker's inequality then compare `Q_{λ,J}` with `Q_λ`, in
general and on the derivations of a grammar.

## Main results

### The two ingredients of the gap

* `Ramp.tsum_toReal_sq_le_of_le_mul` — a density bound `Q ≤ κ·P` (`κ` finite) gives
  `Σ_τ Q(τ)² ≤ κ²·Σ_τ P(τ)²`, for probability laws on a countable set.
* `Ramp.IsMinimizer.lagrangian_le_of_density_bounds_of_le_mul` — the curvature arm: a
  member `Q′` of the family with `Q′/Q ∈ [e^{−t}, e^t]` against the minimiser `Q`, itself at most
  `κ·P`, has `L_λ(Q′) ≤ L_λ(Q) + t + λ·((m − 1)/2)·κ²·Y_2·(e^t − 1)²`, `Y_2 = Σ_τ P(τ)²`.
* `Ramp.IsMinimizer.lagrangian_le_add_sharpGap` — both arms at `t = 2λs`: the loss is at
  most `Ramp.sharpGap λ Λ c s`, `c = ((m − 1)/2)·κ²·Y_2`.
* `Ramp.freeze_density_bounds` — freezing the factor of the untruncated ramp from `J` on moves every
  point mass by a factor within `e^{±2λ s_J}`, for a base charging every outcome and a factor in
  logarithmic form with finite normaliser.

These statements assume a probability base on a countable set with measurable singletons, a
history of probability laws and a stage of at least one draw; the freezing bound assumes in
addition that the base charges every outcome.

### The gap at a ratio cap

* `Ramp.freeze_density_bounds`, `CappedRamp.freeze_lagrangian_le_add_stageGap` — freezing the factor
  of the untruncated ramp from `J` on (a member of the family truncated at `J`, by
  `RepeatPenalty.isMember_freeze` in `RepeatFrozenFactor`): point masses within `e^{±2λ s_J}`, and
  objective within the truncation gap `g_J(λ, s_J)` read at the cap `C`; against a base charging
  every outcome, with a history of probability laws and a stage of at least one draw.
* `CappedRamp.discreteRelEntropy_truncatedProjection_add_lagrangian_le`,
  `CappedRamp.truncatedProjection_lagrangian_le_add_stageGap`,
  `CappedRamp.abs_sub_truncatedProjection_le_sqrt_stageGap` — the truncated ramp against the
  untruncated one: `KL(Q_{λ,J} ‖ Q_λ) + L_λ(Q_λ) ≤ L_λ(Q_{λ,J})` (no cap is read, and the base need
  not charge every outcome; the laws of the history are probability laws and the stage has at least
  one draw), and, under the hypotheses of the freezing bound,
  `L_λ(Q_{λ,J}) ≤ L_λ(Q_λ) + g_J(λ, s_J)` and `|Q_{λ,J}(A) − Q_λ(A)| ≤ √(g_J(λ, s_J)/2)`, the gap
  read at `C`.
* `CappedRamp.freeze_theory_of_derivations`,
  `CappedRamp.truncatedProjection_gap_of_derivations` — the same on the derivations of a
  proper, strictly positive, subcritical base with the node count as the size, for the stage of a
  run on checkpoints with slack, at every ratio cap.

## Modeling decisions

* **Every repeat measure at once.** Only the interface of `RepeatMeasure` is read,
  through the three-point identity, the two bounds on the Bregman gap and the logarithmic form of
  the minimiser; `Λ` is `RepeatMeasure.bound`.
* **The cap through the interface only.** The cap enters through its finiteness
  (`CappedRamp.RatioCap.cap_ne_top`) and the density bound of the untruncated ramp
  (`CappedRamp.truncatedProjection_top_le`), which rests on the interface's validity field for
  the untruncated ramp. Nothing reads a particular cap.
* **The frozen factor** is `n ↦ f n` below `J` and `f J′` from `J` on, with
  `J′ = sInf {n ≥ J attainable}` (on derivations, `attainableSizes`). When no size `≥ J` is
  attainable the frozen law is the ramp itself, and the value `sInf ∅ = 0` of `J′` is never read.
* **Differences read additively in `[0, ∞]`**: `L_λ(Q′) ≤ L_λ(Q) + g`; `s_J` enters through
  `toReal`, and it is finite because every staleness is at most `Λ`.
* **The gap is the minimum of two arms**, both proved: neither arm is assumed to be the smaller.
* **Laws named, not built.** The ramps are named by their extremal properties and the frozen law
  by its factor; a generator draws a law of a class factor from the draw law of the node counter's
  conditional rows (`Skeleton.stage_drawLaw_theory`), never from an edited probability.

## Scope

* Bounds at one stage, one level, one strength and (where a cap is read) one cap, all one-sided.
  Nothing here chooses the level or the strength, bounds `s_J` by a certificate, or follows the
  stage laws along a run.
* The curvature arm takes a density bound `Q ≤ K·P` as a hypothesis, read at a cap through
  `Q_λ ≤ κ^cap·P`; a sharper bound on `Σ_τ Q(τ)²` is not sought.
* The freezing bound and the comparisons need a base charging every outcome (on derivations, a
  strictly positive base).
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

truncation, ramp, repeat measure, ratio cap, Bregman gap, curvature, density ratio,
Pinsker inequality, frozen factor
-/

@[expose] public section
section GapIngredients

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-! ### The two arms of the gap -/

/-- **A density bound bounds the collision mass**: if `Q(τ) ≤ κ·P(τ)` for every outcome, `κ`
finite, then `Σ_τ Q(τ)² ≤ κ²·Σ_τ P(τ)²`, for probability laws on a countable set (masses read in
`ℝ`). -/
theorem tsum_toReal_sq_le_of_le_mul (P Q : Measure T) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) (h : ∀ τ, Q {τ} ≤ κ * P {τ}) :
    ∑' τ, (Q {τ}).toReal ^ 2 ≤ κ.toReal ^ 2 * (∑' τ, P {τ} ^ 2).toReal := by
  have hle : ∑' τ, Q {τ} ^ 2 ≤ κ ^ 2 * ∑' τ, P {τ} ^ 2 := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun τ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ bot_le (h τ) 2
  have hfin : κ ^ 2 * ∑' τ, P {τ} ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hκ)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_sq_le_one P))
  have hL : ∑' τ, (Q {τ}).toReal ^ 2 = (∑' τ, Q {τ} ^ 2).toReal := by
    rw [ENNReal.tsum_toReal_eq fun τ => ENNReal.pow_ne_top (measure_ne_top Q _)]
    simp only [ENNReal.toReal_pow]
  rw [hL, ← ENNReal.toReal_pow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfin hle

section Arms

variable {ι κ : Type*} {P : Measure T} [IsProbabilityMeasure P] {cls : T → ι}
  {R : RepeatMeasure T} {F : DrawFamily T κ} {m : ℕ} {lam : ℝ≥0}

/-- **The curvature arm**: for the minimiser `Q` of the penalised objective `L_λ` over the
class-invariant family of a probability base `P`, itself at most `K·P` (`K` finite), a member `Q′`
of the family with `e^{−t}·Q{τ} ≤ Q′{τ} ≤ e^t·Q{τ}` has
`L_λ(Q′) ≤ L_λ(Q) + t + λ·((m − 1)/2)·K²·Y_2·(e^t − 1)²`, `Y_2 = Σ_τ P(τ)²`, over a history of
probability laws at a stage of `m ≥ 1` draws. By the three-point identity in Bregman form, the
relative entropy at most `t`, and the curvature bound on the Bregman gap. -/
theorem IsMinimizer.lagrangian_le_of_density_bounds_of_le_mul
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) {Q : Measure T}
    (h : IsMinimizer P cls R F m lam Q) {Q' : Measure T} (hQ' : ClassInvariantLaw.IsMember P cls Q')
        {t : ℝ}
    (hb : ∀ τ, ENNReal.ofReal (Real.exp (-t)) * Q {τ} ≤ Q' {τ} ∧
      Q' {τ} ≤ ENNReal.ofReal (Real.exp t) * Q {τ})
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (hQK : ∀ τ, Q {τ} ≤ K * P {τ}) :
    lagrangian P R F m lam Q' ≤ lagrangian P R F m lam Q +
      ENNReal.ofReal (t + lam * (((m - 1 : ℕ) : ℝ) / 2 * K.toReal ^ 2 *
        (∑' τ, P {τ} ^ 2).toReal * (Real.exp t - 1) ^ 2)) := by
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure h.1)
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ')
  have ht : 0 ≤ t := InformationTheory.nonneg_of_le_mul_exp Q Q' fun τ => (hb τ).2
  have hKL := InformationTheory.discreteRelEntropy_le_of_le_mul_exp Q Q' (fun τ => (hb τ).2)
  have hm2 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / 2 := by positivity
  have hsq := tsum_sq_sub_le_of_mem_exp Q Q' hb
  have hQ2 := tsum_toReal_sq_le_of_le_mul P Q hK hQK
  have hB : R.bregman F m Q Q' ≤ ((m - 1 : ℕ) : ℝ) / 2 * K.toReal ^ 2 *
      (∑' τ, P {τ} ^ 2).toReal * (Real.exp t - 1) ^ 2 := by
    refine (R.bregman_le_sq hF m Q Q').trans ?_
    calc ((m - 1 : ℕ) : ℝ) / 2 * ∑' τ, ((Q' {τ}).toReal - (Q {τ}).toReal) ^ 2
        ≤ ((m - 1 : ℕ) : ℝ) / 2 * ((Real.exp t - 1) ^ 2 *
            (K.toReal ^ 2 * (∑' τ, P {τ} ^ 2).toReal)) := by
          gcongr
          exact hsq.trans (by gcongr)
      _ = _ := by ring
  have hX : 0 ≤ (lam : ℝ) * (((m - 1 : ℕ) : ℝ) / 2 * K.toReal ^ 2 *
      (∑' τ, P {τ} ^ 2).toReal * (Real.exp t - 1) ^ 2) := by positivity
  rw [h.lagrangian_eq_add_bregman hF hm hQ', ENNReal.ofReal_add ht hX]
  calc InformationTheory.discreteRelEntropy Q' Q + lagrangian P R F m lam Q +
        ENNReal.ofReal (lam * R.bregman F m Q Q')
      ≤ ENNReal.ofReal t + lagrangian P R F m lam Q +
          ENNReal.ofReal (lam * (((m - 1 : ℕ) : ℝ) / 2 * K.toReal ^ 2 *
            (∑' τ, P {τ} ^ 2).toReal * (Real.exp t - 1) ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- **Both arms of the truncation gap**: for the minimiser `Q` of the penalised objective `L_λ` over
the class-invariant family of a probability base `P`, itself at most `K·P` (`K` finite), a member
`Q′` of the family within a ratio `e^{±2λs}` of `Q` has
`L_λ(Q′) ≤ L_λ(Q) + 2λs + λ·min(2Λ(e^{2λs} − 1), c·(e^{2λs} − 1)²)`, `c = ((m − 1)/2)·K²·Y_2`,
`Y_2 = Σ_τ P(τ)²` and `Λ` the gradient bound of the stage, over a history of probability laws at a
stage of `m ≥ 1` draws. -/
theorem IsMinimizer.lagrangian_le_add_sharpGap
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) {Q : Measure T}
    (h : IsMinimizer P cls R F m lam Q) {Q' : Measure T} (hQ' : ClassInvariantLaw.IsMember P cls Q')
        {s : ℝ}
    (hb : ∀ τ, ENNReal.ofReal (Real.exp (-(2 * lam * s))) * Q {τ} ≤ Q' {τ} ∧
      Q' {τ} ≤ ENNReal.ofReal (Real.exp (2 * lam * s)) * Q {τ})
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (hQK : ∀ τ, Q {τ} ≤ K * P {τ}) :
    lagrangian P R F m lam Q' ≤ lagrangian P R F m lam Q +
      ENNReal.ofReal (sharpGap lam (R.bound F m)
        (((m - 1 : ℕ) : ℝ) / 2 * K.toReal ^ 2 * (∑' τ, P {τ} ^ 2).toReal) s) := by
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ')
  have h1 := h.lagrangian_le_of_density_bounds hF hm Q' hb
  have h2 := h.lagrangian_le_of_density_bounds_of_le_mul hF hm hQ' hb hK hQK
  have heq : sharpGap lam (R.bound F m)
      (((m - 1 : ℕ) : ℝ) / 2 * K.toReal ^ 2 * (∑' τ, P {τ} ^ 2).toReal) s =
      min (2 * lam * s + 2 * lam * R.bound F m * (Real.exp (2 * lam * s) - 1))
        (2 * lam * s + lam * (((m - 1 : ℕ) : ℝ) / 2 * K.toReal ^ 2 *
          (∑' τ, P {τ} ^ 2).toReal * (Real.exp (2 * lam * s) - 1) ^ 2)) := by
    rw [sharpGap, mul_min_of_nonneg _ _ (NNReal.coe_nonneg lam), min_add_add_left]
    congr 2
    ring
  rw [heq]
  rcases min_choice (2 * lam * s + 2 * lam * R.bound F m * (Real.exp (2 * lam * s) - 1))
      (2 * lam * s + lam * (((m - 1 : ℕ) : ℝ) / 2 * K.toReal ^ 2 *
        (∑' τ, P {τ} ^ 2).toReal * (Real.exp (2 * lam * s) - 1) ^ 2)) with hmin | hmin <;>
    rw [hmin]
  · exact h1
  · exact h2

end Arms

/-! ### Freezing the factor from a level on -/

section Freeze

variable {κ : Type*}

/-- **Freezing the ramp's factor from `J` on moves every point mass by a factor within
`e^{±2λ s_J}`**, `s_J = sup_{n ≥ J} ς_n` the tail staleness of the untruncated ramp against a base
charging every outcome. The ramp's factor is `f_n = C·exp(−λ ς_n)` on the attainable sizes (its
logarithmic form), so replacing `f_n` by `f_{J′}` for `n ≥ J` (`J′` the least attainable size `≥ J`)
moves each factor by `e^{±λ s_J}`, and the normaliser likewise. Here the laws of the history are
probability laws, the stage has at least one draw, and the ramp is the law of a strictly positive
factor `f` of finite normaliser. -/
theorem freeze_density_bounds (P : ProbabilityMeasure T) (hP : ∀ τ, (P : Measure T) {τ} ≠ 0)
    (sz : T → ℕ) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) {sJ : ℝ≥0∞}
    (hsJ : sJ = ⨆ (n : ℕ) (_ : J ≤ n), staleness (P : Measure T) sz R F
      (truncatedProjection P sz ⊤ R F m lam : Measure T) m n)
    {f : ℕ → ℝ≥0} (hf : ∀ n, 0 < f n) (hZ : ClassInvariantLaw.classNormalizer (P : Measure T) sz f ≠
        ⊤)
    (hQf : (truncatedProjection P sz ⊤ R F m lam : Measure T) = ClassInvariantLaw.factorLaw P sz f)
        :
    ∀ τ, ENNReal.ofReal (Real.exp (-(2 * lam * sJ.toReal))) *
        (truncatedProjection P sz ⊤ R F m lam : Measure T) {τ} ≤
      ClassInvariantLaw.factorLaw (P : Measure T) sz
        (fun n => if n < J then f n else f (sInf {n' | J ≤ n' ∧ n' ∈ Set.range sz})) {τ} ∧
    ClassInvariantLaw.factorLaw (P : Measure T) sz
        (fun n => if n < J then f n else f (sInf {n' | J ≤ n' ∧ n' ∈ Set.range sz})) {τ} ≤
      ENNReal.ofReal (Real.exp (2 * lam * sJ.toReal)) *
        (truncatedProjection P sz ⊤ R F m lam : Measure T) {τ} := by
  set Q := (truncatedProjection P sz ⊤ R F m lam : Measure T) with hQdef
  set J' := sInf {n' | J ≤ n' ∧ n' ∈ Set.range sz} with hJ'
  set g : ℕ → ℝ≥0 := fun n => if n < J then f n else f J' with hg
  have hmin : IsMinimizer (P : Measure T) (truncatedSize sz ⊤) R F m lam Q :=
    isMinimizer_truncatedProjection P R sz ⊤ hF hm lam
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hmin.1)
  obtain ⟨L, -, -, hpt⟩ := hmin.exists_log_form hF hm
  set ς : ℕ → ℝ := fun n => (staleness (P : Measure T) sz R F Q m n).toReal with hςdef
  have hsJle : sJ ≤ ENNReal.ofReal (R.bound F m) :=
    hsJ ▸ iSup₂_le fun n _ => staleness_le_bound (P : Measure T) sz R hF Q m n
  have hsJfin : sJ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsJle
  set s := sJ.toReal with hs
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hς : ∀ n, J ≤ n → 0 ≤ ς n ∧ ς n ≤ s := fun n hn => ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_mono hsJfin (hsJ ▸ le_iSup₂ (f := fun n (_ : J ≤ n) =>
      staleness (P : Measure T) sz R F Q m n) n hn)⟩
  have hZ0 : ClassInvariantLaw.classNormalizer (P : Measure T) sz f ≠ 0 := classNormalizer_ne_zero _
      sz hf
  set Zr := (ClassInvariantLaw.classNormalizer (P : Measure T) sz f).toReal with hZr
  have hZrpos : 0 < Zr := ENNReal.toReal_pos hZ0 hZ
  have hfac : ∀ τ, (f (sz τ) : ℝ) = Zr * Real.exp L * Real.exp (-(lam * ς (sz τ))) := by
    intro τ
    have h1 := hpt τ
    have htop : truncatedSize sz ⊤ τ = (sz τ : ℕ∞) := by rw [truncatedSize_top]
    rw [htop, staleness_truncatedSize_top] at h1
    have h2 : (Q {τ}).toReal = Zr⁻¹ * ((f (sz τ) : ℝ) * ((P : Measure T) {τ}).toReal) := by
      rw [hQf, ClassInvariantLaw.factorLaw_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_mul,
        ENNReal.coe_toReal]
    have hp : 0 < ((P : Measure T) {τ}).toReal := ENNReal.toReal_pos (hP τ) (measure_ne_top _ _)
    rw [h2, sub_eq_add_neg, Real.exp_add] at h1
    field_simp at h1
    exact h1
  have hl : (0 : ℝ) ≤ lam := NNReal.coe_nonneg lam
  have hls : 0 ≤ (lam : ℝ) * s := mul_nonneg hl hs0
  have hgb : ∀ τ, Real.exp (-(lam * s)) * (f (sz τ) : ℝ) ≤ (g (sz τ) : ℝ) ∧
      (g (sz τ) : ℝ) ≤ Real.exp (lam * s) * (f (sz τ) : ℝ) := by
    intro τ
    by_cases hlt : sz τ < J
    · have hgf : g (sz τ) = f (sz τ) := if_pos hlt
      rw [hgf]
      have hf0 : (0 : ℝ) ≤ f (sz τ) := NNReal.coe_nonneg _
      exact ⟨mul_le_of_le_one_left hf0 (Real.exp_le_one_iff.2 (by linarith)),
        le_mul_of_one_le_left hf0 (Real.one_le_exp hls)⟩
    · have hge : J ≤ sz τ := not_lt.1 hlt
      have hmemS : sz τ ∈ {n' | J ≤ n' ∧ n' ∈ Set.range sz} := ⟨hge, τ, rfl⟩
      obtain ⟨hJJ', τ₀, hτ₀⟩ := Nat.sInf_mem ⟨_, hmemS⟩
      have hgJ : g (sz τ) = f (sz τ₀) := by
        change (if sz τ < J then f (sz τ) else f J') = _
        rw [if_neg hlt, hJ', ← hτ₀]
      rw [hgJ, hfac τ, hfac τ₀]
      obtain ⟨h0, h1⟩ := hς (sz τ) hge
      obtain ⟨h0', h1'⟩ := hς (sz τ₀) (hτ₀ ▸ hJJ')
      have hC : 0 < Zr * Real.exp L := mul_pos hZrpos (Real.exp_pos L)
      constructor
      · rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      · rw [mul_left_comm (Real.exp (lam * s))]
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
  set a := ENNReal.ofReal (Real.exp (lam * s)) with ha
  set b := ENNReal.ofReal (Real.exp (-(lam * s))) with hb
  have hgbE : ∀ τ, b * (f (sz τ) : ℝ≥0∞) ≤ (g (sz τ) : ℝ≥0∞) ∧
      (g (sz τ) : ℝ≥0∞) ≤ a * (f (sz τ) : ℝ≥0∞) := fun τ => by
    have e1 : b * (f (sz τ) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-(lam * s)) * f (sz τ)) := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]
    have e2 : a * (f (sz τ) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (lam * s) * f (sz τ)) := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]
    have e3 : (g (sz τ) : ℝ≥0∞) = ENNReal.ofReal (g (sz τ)) := (ENNReal.ofReal_coe_nnreal).symm
    rw [e1, e2, e3]
    exact ⟨ENNReal.ofReal_le_ofReal (hgb τ).1, ENNReal.ofReal_le_ofReal (hgb τ).2⟩
  set Z := ClassInvariantLaw.classNormalizer (P : Measure T) sz f with hZdef
  set Z' := ClassInvariantLaw.classNormalizer (P : Measure T) sz g with hZ'def
  have hZ'le : Z' ≤ a * Z := by
    rw [hZ'def, hZdef, ClassInvariantLaw.classNormalizer, ClassInvariantLaw.classNormalizer,
        ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun τ => by rw [← mul_assoc]; gcongr; exact (hgbE τ).2
  have hZ'ge : b * Z ≤ Z' := by
    rw [hZ'def, hZdef, ClassInvariantLaw.classNormalizer, ClassInvariantLaw.classNormalizer,
        ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun τ => by rw [← mul_assoc]; gcongr; exact (hgbE τ).1
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hb0 : b ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hab : a * b = 1 := by
    rw [ha, hb, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  have hainv : a⁻¹ = b := (ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hab)).symm
  have hbinv : b⁻¹ = a := (ENNReal.eq_inv_of_mul_eq_one_left hab).symm
  have haa : a * a = ENNReal.ofReal (Real.exp (2 * lam * s)) := by
    rw [ha, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hbb : b * b = ENNReal.ofReal (Real.exp (-(2 * lam * s))) := by
    rw [hb, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  intro τ
  have hQτ : Q {τ} = Z⁻¹ * ((f (sz τ) : ℝ≥0∞) * (P : Measure T) {τ}) := by
    rw [hQf, ClassInvariantLaw.factorLaw_singleton]
  have hfrτ : ClassInvariantLaw.factorLaw (P : Measure T) sz g {τ} =
      Z'⁻¹ * ((g (sz τ) : ℝ≥0∞) * (P : Measure T) {τ}) :=
    ClassInvariantLaw.factorLaw_singleton _ sz g τ
  change ENNReal.ofReal (Real.exp (-(2 * lam * s))) * Q {τ} ≤ ClassInvariantLaw.factorLaw (P :
      Measure T) sz g {τ} ∧
    ClassInvariantLaw.factorLaw (P : Measure T) sz g {τ} ≤ ENNReal.ofReal (Real.exp (2 * lam * s))
        * Q {τ}
  rw [hfrτ, hQτ, ← haa, ← hbb]
  constructor
  · have hinv : b * Z⁻¹ ≤ Z'⁻¹ := by
      calc b * Z⁻¹ = (a * Z)⁻¹ := by
            rw [ENNReal.mul_inv (Or.inl ha0) (Or.inl ENNReal.ofReal_ne_top), hainv]
        _ ≤ Z'⁻¹ := ENNReal.inv_le_inv.2 hZ'le
    calc b * b * (Z⁻¹ * ((f (sz τ) : ℝ≥0∞) * (P : Measure T) {τ}))
        = (b * Z⁻¹) * ((b * (f (sz τ) : ℝ≥0∞)) * (P : Measure T) {τ}) := by ring
      _ ≤ Z'⁻¹ * ((g (sz τ) : ℝ≥0∞) * (P : Measure T) {τ}) := by
          gcongr
          exact (hgbE τ).1
  · have hinv : Z'⁻¹ ≤ a * Z⁻¹ := by
      calc Z'⁻¹ ≤ (b * Z)⁻¹ := ENNReal.inv_le_inv.2 hZ'ge
        _ = a * Z⁻¹ := by
            rw [ENNReal.mul_inv (Or.inl hb0) (Or.inl ENNReal.ofReal_ne_top), hbinv]
    calc Z'⁻¹ * ((g (sz τ) : ℝ≥0∞) * (P : Measure T) {τ})
        ≤ (a * Z⁻¹) * ((a * (f (sz τ) : ℝ≥0∞)) * (P : Measure T) {τ}) := by
          gcongr
          exact (hgbE τ).2
      _ = a * a * (Z⁻¹ * ((f (sz τ) : ℝ≥0∞) * (P : Measure T) {τ})) := by ring

end Freeze

end Ramp

end PricedGrammars

end GapIngredients

section GapAtRatioCap

open MeasureTheory

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type u}

/-! ### Freezing the factor from a level on, at a ratio cap -/

/-- **Freezing the ramp's factor from `J` on costs at most the truncation gap, at a ratio cap**:
against a base charging every outcome, the frozen law's objective exceeds the untruncated ramp's by
at most the truncation gap `g_J(λ, s_J)` read at the cap `C`, `s_J` the largest staleness of the
sizes `≥ J` at the untruncated ramp. Here the laws of the history are probability laws, the stage
has at least one draw, and the ramp is the law of a strictly positive factor `f` of finite
normaliser, frozen at its value at the least attainable size `≥ J`. -/
theorem freeze_lagrangian_le_add_stageGap (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ) (R : RepeatMeasure T)
    {F : DrawFamily T κ} (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ}
    (hm : 1 ≤ m) (lam : ℝ≥0) (J : ℕ) {sJ : ℝ≥0∞}
    (hsJ : sJ = ⨆ (n : ℕ) (_ : J ≤ n), Ramp.staleness (P : Measure T) sz R F
      (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) m n)
    {f : ℕ → ℝ≥0} (hf : ∀ n, 0 < f n) (hZ : ClassInvariantLaw.classNormalizer (P : Measure T) sz f ≠
        ⊤)
    (hQf : (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) =
      ClassInvariantLaw.factorLaw P sz f) :
    Ramp.lagrangian (P : Measure T) R F m lam (ClassInvariantLaw.factorLaw (P : Measure T) sz
        (fun n => if n < J then f n else f (sInf {n' | J ≤ n' ∧ n' ∈ Set.range sz}))) ≤
      Ramp.lagrangian (P : Measure T) R F m lam
          (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) +
        ENNReal.ofReal (stageGap C P sz R F m lam J sJ.toReal) := by
  have hmem := RepeatPenalty.isMember_freeze (P : Measure T) sz hf hZ J
    (sInf {n' | J ≤ n' ∧ n' ∈ Set.range sz})
  have hb := Ramp.freeze_density_bounds P hP sz R hF hm lam J hsJ hf hZ hQf
  have hmemT := (isMember_truncatedSize_top_iff _ sz _).2
      (ClassInvariantLaw.IsMember.of_truncatedSize hmem)
  exact (Ramp.isMinimizer_truncatedProjection P R sz ⊤ hF hm lam
    ).lagrangian_le_add_sharpGap hF hm hmemT hb
      (C.cap_ne_top P sz R F m lam J) (truncatedProjection_top_le C P sz R hF hm lam J)

/-- **The truncated ramp is closer to the untruncated one than its objective excess**: with `Q_λ`
the ramp onto the whole size family and `Q_{λ,J}` the ramp onto the family truncated at `J`,
`KL(Q_{λ,J} ‖ Q_λ) + L_λ(Q_λ) ≤ L_λ(Q_{λ,J})` (no cap is read). Here the laws of the history are
probability laws and the stage has at least one draw. -/
theorem discreteRelEntropy_truncatedProjection_add_lagrangian_le (P : ProbabilityMeasure T)
    (sz : T → ℕ) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) :
    InformationTheory.discreteRelEntropy (Ramp.truncatedProjection P sz J R F m lam : Measure T)
        (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) +
        Ramp.lagrangian (P : Measure T) R F m lam
          (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) ≤
      Ramp.lagrangian (P : Measure T) R F m lam
        (Ramp.truncatedProjection P sz J R F m lam : Measure T) :=
  (Ramp.isMinimizer_truncatedProjection P R sz ⊤ hF hm lam).discreteRelEntropy_add_lagrangian_le
    hF hm ((isMember_truncatedSize_top_iff _ sz _).2
      (ClassInvariantLaw.IsMember.of_truncatedSize
        (Ramp.isMinimizer_truncatedProjection P R sz J hF hm lam).1))

/-- **The truncated ramp's objective exceeds the untruncated one's by at most the truncation gap, at
a ratio cap**: `L_λ(Q_{λ,J}) ≤ L_λ(Q_λ) + g_J(λ, s_J)`, the gap read at the cap `C`, against a base
charging every outcome, with `s_J` the largest staleness of the sizes `≥ J` at the untruncated ramp
`Q_λ`, and `Q_{λ,J}` the ramp truncated at `J`. Here the laws of the history are probability laws
and the stage has at least one draw. -/
theorem truncatedProjection_lagrangian_le_add_stageGap (C : RatioCap.{u} T)
    (P : ProbabilityMeasure T) (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) {sJ : ℝ≥0∞}
    (hsJ : sJ = ⨆ (n : ℕ) (_ : J ≤ n), Ramp.staleness (P : Measure T) sz R F
      (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) m n) :
    Ramp.lagrangian (P : Measure T) R F m lam
        (Ramp.truncatedProjection P sz J R F m lam : Measure T) ≤
      Ramp.lagrangian (P : Measure T) R F m lam
          (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) +
        ENNReal.ofReal (stageGap C P sz R F m lam J sJ.toReal) := by
  obtain ⟨f, hf, hZ, hQf⟩ :=
    (isMember_truncatedSize_top_iff _ sz _).1 (Ramp.isMinimizer_truncatedProjection P R sz ⊤ hF hm
      lam).1
  exact ((Ramp.isMinimizer_truncatedProjection P R sz J hF hm lam).2 _
    (RepeatPenalty.isMember_freeze (P : Measure T) sz hf hZ J
      (sInf {n' | J ≤ n' ∧ n' ∈ Set.range sz}))).trans
    (freeze_lagrangian_le_add_stageGap C P hP sz R hF hm lam J hsJ hf hZ hQf)

/-- **The truncated ramp is uniformly close to the untruncated one, at a ratio cap**: every event
has `|Q_{λ,J}(A) − Q_λ(A)| ≤ √(g_J(λ, s_J)/2)` (Pinsker), the gap read at the cap `C`, against a
base charging every outcome, with `s_J` the largest staleness of the sizes `≥ J` at the untruncated
ramp `Q_λ`, and `Q_{λ,J}` the ramp truncated at `J`. Here the laws of the history are probability
laws and the stage has at least one draw. -/
theorem abs_sub_truncatedProjection_le_sqrt_stageGap (C : RatioCap.{u} T)
    (P : ProbabilityMeasure T) (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0)
    (J : ℕ) {sJ : ℝ≥0∞}
    (hsJ : sJ = ⨆ (n : ℕ) (_ : J ≤ n), Ramp.staleness (P : Measure T) sz R F
      (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) m n) (A : Set T) :
    |((Ramp.truncatedProjection P sz J R F m lam : Measure T) A).toReal -
        ((Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) A).toReal| ≤
      Real.sqrt (stageGap C P sz R F m lam J sJ.toReal / 2) := by
  have h1 := discreteRelEntropy_truncatedProjection_add_lagrangian_le P sz R hF hm lam J
  have h2 := truncatedProjection_lagrangian_le_add_stageGap C P hP sz R hF hm lam J hsJ
  have hfin := (Ramp.isMinimizer_truncatedProjection P R sz ⊤ hF hm lam).lagrangian_ne_top hm
  have hK : InformationTheory.discreteRelEntropy (Ramp.truncatedProjection P sz J R F m lam :
      Measure T)
      (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) ≤
        ENNReal.ofReal (stageGap C P sz R F m lam J sJ.toReal) := by
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    rw [add_comm (ENNReal.ofReal _)]
    exact h1.trans h2
  exact InformationTheory.abs_sub_le_sqrt_of_discreteRelEntropy_le _ _ hK A

/-! ### The stage's ramp on derivations, at a ratio cap -/

section Derivations

open StageClock

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) {s : V} {P : G.ProdFun}
  {Pm : ProbabilityMeasure (G.Derivation s)} {N : ℕ → ℕ} {σ : ℝ}
  {law : ℕ → ProbabilityMeasure (G.Derivation s)} {j : ℕ}
  {hist : DrawFamily (G.Derivation s) (Fin j)} {nj : ℕ}

/-- **Freezing the stage's ramp from a size on, at a ratio cap**: on the derivations of a proper,
strictly positive, subcritical base, against the history of a stage on checkpoints with slack, over
any repeat measure and at any ratio cap `C`, freezing a strictly positive factor of finite
normaliser of the untruncated ramp `Q_λ` from the size `J` on (at the least attainable size `≥ J`)
gives a member of the family truncated at `J` whose point masses are within `e^{±2λ s_J}` of `Q_λ`'s
and whose objective exceeds `Q_λ`'s by at most `g_J(λ, s_J)` read at `C`, `s_J` the largest
staleness of the sizes `≥ J`. Here the derivations are those from a rule `s`, and their size is the
node count. -/
theorem freeze_theory_of_derivations (C : RatioCap.{0} (G.Derivation s))
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hN : IsSlackCheckpoints N σ) (hhist : hist = earlierStages N law j)
    (hnj : nj = stageDrawCount N (N (j + 1)) j) (lam : ℝ≥0) (J : ℕ)
    {Qlam : ProbabilityMeasure (G.Derivation s)}
    (hQlam : Qlam =
      Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R hist nj lam)
    {sJ : ℝ≥0∞}
    (hsJ : sJ = ⨆ (n : ℕ) (_ : J ≤ n), Ramp.staleness
      (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount R hist
      (Qlam : Measure (G.Derivation s)) nj n) :
    ∀ f : ℕ → ℝ≥0, (∀ n, 0 < f n) →
      ClassInvariantLaw.classNormalizer (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount f ≠
          ⊤ →
      (Qlam : Measure (G.Derivation s)) =
        ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount f →
      ∀ Qfr : Measure (G.Derivation s),
        Qfr = ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount
          (fun n => if n < J then f n else f (sInf {n' | J ≤ n' ∧ n' ∈ G.attainableSizes s})) →
        ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
          (truncatedSize DerivationLaw.nodeCount J) Qfr ∧
        (∀ τ : G.Derivation s,
          ENNReal.ofReal (Real.exp (-(2 * lam * sJ.toReal))) *
              (Qlam : Measure (G.Derivation s)) {τ} ≤ Qfr {τ} ∧
            Qfr {τ} ≤
              ENNReal.ofReal (Real.exp (2 * lam * sJ.toReal)) *
                (Qlam : Measure (G.Derivation s)) {τ}) ∧
        Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam Qfr ≤
          Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
              (Qlam : Measure (G.Derivation s)) +
            ENNReal.ofReal (stageGap C Pm DerivationLaw.nodeCount R hist nj lam J
              sJ.toReal) := by
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ =>
    hPm ▸ G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have hF : ∀ k ∈ hist.stages, IsProbabilityMeasure (hist.law k) :=
    fun i _ => hhist ▸ RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ nj := hnj ▸ hN.stageDrawCount_pos j
  subst hQlam
  intro f hf hZ hQf Qfr hQfr
  subst hQfr
  exact ⟨RepeatPenalty.isMember_freeze (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount hf
      hZ J _, Ramp.freeze_density_bounds Pm hP DerivationLaw.nodeCount R hF hm lam J hsJ hf hZ hQf,
    freeze_lagrangian_le_add_stageGap C Pm hP DerivationLaw.nodeCount R hF hm lam J hsJ hf hZ hQf⟩

/-- **The stage's truncated ramp is close to the untruncated one, at a ratio cap**: on the
derivations of a proper, strictly positive, subcritical base, against the history of a stage on
checkpoints with slack, over any repeat measure and at any ratio cap `C`,
`KL(Q_{λ,J} ‖ Q_λ) + L_λ(Q_λ) ≤ L_λ(Q_{λ,J}) ≤ L_λ(Q_λ) + g_J(λ, s_J)` and
`|Q_{λ,J}(A) − Q_λ(A)| ≤ √(g_J(λ, s_J)/2)` for every set of derivations `A`, the gap read at `C`.
Here the derivations are those from a rule `s`, their size is the node count, `Q_λ` is the
untruncated ramp, `Q_{λ,J}` the ramp truncated at `J`, and `s_J` the largest staleness of the sizes
`≥ J` at `Q_λ`. -/
theorem truncatedProjection_gap_of_derivations (C : RatioCap.{0} (G.Derivation s))
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P)
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hN : IsSlackCheckpoints N σ) (hhist : hist = earlierStages N law j)
    (hnj : nj = stageDrawCount N (N (j + 1)) j) (lam : ℝ≥0) (J : ℕ)
    {Qlam : ProbabilityMeasure (G.Derivation s)}
    (hQlam : Qlam =
      Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R hist nj lam)
    {sJ : ℝ≥0∞}
    (hsJ : sJ = ⨆ (n : ℕ) (_ : J ≤ n), Ramp.staleness
      (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount R hist
      (Qlam : Measure (G.Derivation s)) nj n) :
    InformationTheory.discreteRelEntropy
        (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
          Measure (G.Derivation s)) (Qlam : Measure (G.Derivation s)) +
        Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
          (Qlam : Measure (G.Derivation s)) ≤
      Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
        (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
          Measure (G.Derivation s)) ∧
    Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
        (Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
          Measure (G.Derivation s)) ≤
      Ramp.lagrangian (Pm : Measure (G.Derivation s)) R hist nj lam
          (Qlam : Measure (G.Derivation s)) +
        ENNReal.ofReal (stageGap C Pm DerivationLaw.nodeCount R hist nj lam J
          sJ.toReal) ∧
    ∀ A : Set (G.Derivation s),
      |((Ramp.truncatedProjection Pm DerivationLaw.nodeCount J R hist nj lam :
          Measure (G.Derivation s)) A).toReal -
          ((Qlam : Measure (G.Derivation s)) A).toReal| ≤
        Real.sqrt (stageGap C Pm DerivationLaw.nodeCount R hist nj lam J
          sJ.toReal / 2) := by
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ =>
    hPm ▸ G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have hF : ∀ k ∈ hist.stages, IsProbabilityMeasure (hist.law k) :=
    fun i _ => hhist ▸ RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ nj := hnj ▸ hN.stageDrawCount_pos j
  subst hQlam
  exact ⟨discreteRelEntropy_truncatedProjection_add_lagrangian_le Pm DerivationLaw.nodeCount R hF
      hm lam J,
    truncatedProjection_lagrangian_le_add_stageGap C Pm hP DerivationLaw.nodeCount R hF hm lam J
      hsJ,
    abs_sub_truncatedProjection_le_sqrt_stageGap C Pm hP DerivationLaw.nodeCount R hF hm lam J
      hsJ⟩

end Derivations

end CappedRamp

end PricedGrammars

end GapAtRatioCap
