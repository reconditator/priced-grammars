/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
public import PricedGrammars.Sweep.Ramp.SizeCapContract
import PricedGrammars.Classical.InformationTheory.BoundedDensityRatio
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.Sweep.Ramp.RampBudgetAttainability
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.RampStageLogBounds
import PricedGrammars.Sweep.Ramp.RampSweepBaseFacts
import PricedGrammars.Sweep.Ramp.SizeCapEntropySlack
import PricedGrammars.Sweep.Ramp.SizeCapInvariant
import PricedGrammars.Sweep.Ramp.SizeCapSizeFloor
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The cost of the sweep from above, at a base spread over a window of sizes

A run draws in stages at checkpoints `N_0 < N_1 < ⋯`, and the law of a stage is the truncated ramp:
of the laws that keep the base's shares within every size, one close to the base that reads at most
`δ` of repeats. The truncation costs at most the tolerance `η`, so the stage law's relative entropy
from the base is within `η` of the least one at which the budget can be met. Any member of the size
family that meets the budget is therefore a competitor, and its relative entropy bounds the stage
law's; an exponential moment of the size turns that into a bound on the expected size.

A competitor is read off the base. Take a finite set `S` of sizes and give each the same mass. If
each derivation of a size in `S` carries at most `|S|/X` of its size's mass, the competitor's
point masses are at most `1/X`, and at `X = N/δ`, `N` the count at the stage's end, it meets the
budget. Its density against the base is at most the largest `1/p_n` over `S`, which is exponential
in the largest size of `S`. So a stage law's expected size is at most a constant times the largest
size needed: logarithmic where single sizes of logarithmic length are spread, and a power of the
count where the derivations of a size are polynomially many and share its mass evenly.

The last theorem is a floor: a grammar with boundedly many derivations of each size has a linear
cost, whatever its reach.

## Main results

* `InformationTheory.ofReal_mul_lintegral_size_le` — the entropy inequality for a size:
  `t·E_Q[sz] ≤ KL(Q ‖ P) + E_P[e^{t·sz}]` for `t > 0`.
* `CappedRamp.exists_isMember_window` — the competitor of a window of sizes.
* `CappedRamp.IsBudgetedSweep.discreteRelEntropy_le_of_reading_le` — along a budgeted sweep on a
  clock with slack, against a base charging every outcome, a stage law's relative entropy from the
  base is at most that of any member of the size family meeting the stage's budget, plus the
  tolerance.
* `Skeleton.not_isAcyclicBelow_of_window` — a base charging every derivation, with windows for every
  `X ≥ 1`, has a cyclic component reachable.
* `Skeleton.ratioCap_stageLaws_size_le_of_window` — on the derivations of a productive grammar at
  proper, strictly positive, subcritical rows: where every `X ≥ 1` has a window of sizes at most
  `g X`, stage `j`'s law has relative entropy from the base and expected size at most
  `C₀·(1 + g(N_{j+1}/δ))`, one `C₀` for each tolerance, whatever the ratio cap, the repeat measure,
  the budget and the clock.
* `Skeleton.ratioCap_stageLaws_size_linear_of_exactCount_le` — on the derivations of a productive
  grammar at proper, strictly positive, subcritical rows, with a cyclic component reachable from the
  start: if at most `D` derivations from the start have each size, the law of the draw of index `n`
  has expected size at least `((1 − δ)²/(16 D))·(n + 1)` for all large `n`; the draws are indexed
  from zero.

## Modeling decisions

* **Every repeat measure and every ratio cap.** The competitor's stage part is read through the
  union bound alone (`Ramp.mul_stagePart_le_of_le_inv`), and the comparison through the truncation
  gap at the cap (`IsBudgetedSweep.excess_le_stageGap`).
* **The bound is read at the checkpoint.** `N (j + 1)` is the count at the end of stage `j`. A clock
  with slack may let consecutive checkpoints grow faster than any fixed ratio, so no bound in the
  index of a draw inside the stage is stated.
* **The pace is a function.** `g` is any real function; only its value at `N_{j+1}/δ` enters.
* **Laws named, not built.** The competitor is a member of the size family, used in the proof alone;
  the laws of the sweep are those of `CappedRamp.stageLaws`.

## Scope

* No bound on the strength or on the frontier is stated here: the comparison reads the stage law's
  objective only.
* The upper bound needs windows at every `X ≥ 1`, and says nothing where one derivation keeps a
  fixed share of every size; there `SizeCapSizeFloor` gives floors. The constants are not optimised.
* The budget is below one, `δ ∈ (0, 1)`.

## Tags

budgeted sweep, relative entropy, competitor, window of sizes, expected size, entropy inequality,
linear cost, ratio cap
-/

@[expose] public section

open Filter MeasureTheory

open scoped ENNReal NNReal Topology

namespace InformationTheory

/-- **The entropy inequality for a size.** If a finite measure `Q` on a countable set has relative
entropy `KL(Q ‖ P)` from a finite base `P` whose exponential moment of order `t > 0` of the size is
at most `M`, then `t` times the integral of the size under `Q` is at most `KL(Q ‖ P) + M`. -/
theorem ofReal_mul_lintegral_size_le {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] (P Q : Measure T) [IsFiniteMeasure P] [IsFiniteMeasure Q] (sz : T → ℕ) {t : ℝ}
    (ht : 0 < t) {M : ℝ≥0∞}
    (hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂P ≤ M) :
    ENNReal.ofReal t * ∫⁻ τ, (sz τ : ℝ≥0∞) ∂Q ≤ discreteRelEntropy Q P + M := by
  -- Young's inequality, read at one outcome
  have hpt : ∀ τ, ENNReal.ofReal t * ((sz τ : ℝ≥0∞) * Q {τ}) ≤
      klTerm (Q {τ}).toReal (P {τ}).toReal +
        ENNReal.ofReal (Real.exp (t * sz τ)) * P {τ} := fun τ => by
    set q := (Q {τ}).toReal with hq
    set p := (P {τ}).toReal with hp
    have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    rcases hq0.eq_or_lt with h0 | hqpos
    · have : Q {τ} = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).1 h0.symm with h | h
        · exact h
        · exact absurd h (measure_ne_top _ _)
      rw [this, mul_zero, mul_zero]
      exact zero_le
    rcases hp0.eq_or_lt with h0 | hppos
    · rw [← h0, klTerm, if_neg (not_le.2 hqpos), if_pos le_rfl, top_add]
      exact le_top
    rw [klTerm_of_pos hqpos hppos, ← ENNReal.ofReal_toReal (measure_ne_top Q {τ}),
      ← ENNReal.ofReal_toReal (measure_ne_top P {τ}), ← hq, ← hp, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul ht.le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    set y : ℝ := t * sz τ with hy
    have h1 := Real.add_one_le_exp (y - Real.log (q / p))
    rw [Real.exp_sub, Real.exp_log (div_pos hqpos hppos), div_div_eq_mul_div,
      le_div_iff₀ hqpos] at h1
    have h2 : t * ((sz τ : ℝ) * q) = y * q := by rw [hy]; ring
    rw [h2]
    nlinarith
  rw [lintegral_countable'] at hM ⊢
  rw [← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_add]
  exact add_le_add le_rfl hM

end InformationTheory

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **A member of the size family concentrated on a window of sizes.** Let `S` be a finite nonempty
set of sizes `n` of positive mass `p_n` under a probability base, at which each outcome carries at
most `|S|/X` of its size's mass (`1 ≤ X < ∞`), and let `1/p_n ≤ e^B` for `n ∈ S`, `B ≥ 0`. Then some
member of the size family has point masses at most `1/X` and density against the base at most `e^B`;
the proof takes the law with factor `1/p_n` on the sizes of `S` and `|S|/X` on every other size. -/
theorem exists_isMember_window (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ)
    {S : Finset ℕ} (hS : S.Nonempty) {X : ℝ≥0∞} (hX1 : 1 ≤ X) (hXt : X ≠ ⊤)
    (hp : ∀ n ∈ S, P (sz ⁻¹' {n}) ≠ 0)
    (hconc : ∀ τ, sz τ ∈ S → X * P {τ} ≤ S.card * P (sz ⁻¹' {sz τ}))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ n ∈ S, (P (sz ⁻¹' {n}))⁻¹ ≤ ENNReal.ofReal (Real.exp B)) :
    ∃ Q, IsMember P sz Q ∧ (∀ τ, Q {τ} ≤ X⁻¹) ∧
      ∀ τ, Q {τ} ≤ ENNReal.ofReal (Real.exp B) * P {τ} := by
  classical
  have hX0 : X ≠ 0 := (lt_of_lt_of_le one_pos hX1).ne'
  set k : ℝ≥0∞ := (S.card : ℝ≥0∞) with hk
  have hk0 : k ≠ 0 := by
    rw [hk, Nat.cast_ne_zero]
    exact hS.card_pos.ne'
  have hkt : k ≠ ⊤ := ENNReal.natCast_ne_top _
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact_mod_cast hS.card_pos
  have hB1 : 1 ≤ ENNReal.ofReal (Real.exp B) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hB0)
  set f : ℕ → ℝ≥0 := fun n => if n ∈ S then (P (sz ⁻¹' {n}))⁻¹.toNNReal else (k / X).toNNReal
    with hf
  have hfS : ∀ n ∈ S, (f n : ℝ≥0∞) = (P (sz ⁻¹' {n}))⁻¹ := fun n hn => by
    simp only [hf, if_pos hn]
    exact ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 (hp n hn))
  have hkXt : k / X ≠ ⊤ := ENNReal.div_ne_top hkt hX0
  have hfN : ∀ n, n ∉ S → (f n : ℝ≥0∞) = k / X := fun n hn => by
    simp only [hf, if_neg hn]
    exact ENNReal.coe_toNNReal hkXt
  have hfpos : ∀ n, 0 < f n := fun n => by
    rw [← ENNReal.coe_pos]
    by_cases hn : n ∈ S
    · rw [hfS n hn]
      exact ENNReal.inv_pos.2 (measure_ne_top _ _)
    · rw [hfN n hn]
      exact ENNReal.div_pos hk0 hXt
  set Z := classNormalizer P sz f with hZ
  have hclass : ∀ n, ∑' τ, (sz ⁻¹' {n}).indicator (fun τ => P {τ}) τ = P (sz ⁻¹' {n}) := fun n =>
    Measure.tsum_indicator_apply_singleton P _ MeasurableSet.of_discrete
  -- the sizes of the window weigh one each
  have hsum : ∑' τ, ∑ n ∈ S, (P (sz ⁻¹' {n}))⁻¹ * (sz ⁻¹' {n}).indicator (fun τ => P {τ}) τ =
      k := by
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp_rw [ENNReal.tsum_mul_left, hclass]
    rw [Finset.sum_congr rfl fun n hn => ENNReal.inv_mul_cancel (hp n hn) (measure_ne_top _ _),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hin : ∀ τ, sz τ ∈ S →
      ∑ n ∈ S, (P (sz ⁻¹' {n}))⁻¹ * (sz ⁻¹' {n}).indicator (fun τ => P {τ}) τ =
        (f (sz τ) : ℝ≥0∞) * P {τ} := fun τ hτ => by
    rw [Finset.sum_eq_single (sz τ) (fun n _ hne => ?_) fun h => absurd hτ h,
      Set.indicator_of_mem (show τ ∈ sz ⁻¹' {sz τ} from rfl), hfS _ hτ]
    rw [Set.indicator_of_notMem (fun h : τ ∈ sz ⁻¹' {n} => hne (by simpa using h.symm)), mul_zero]
  have hkZ : k ≤ Z := by
    rw [← hsum, hZ, classNormalizer]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    by_cases hτ : sz τ ∈ S
    · exact (hin τ hτ).le
    · rw [Finset.sum_eq_zero fun n hn => ?_]
      · exact zero_le
      · rw [Set.indicator_of_notMem (fun h : τ ∈ sz ⁻¹' {n} => hτ (by
          rw [show sz τ = n from h]; exact hn)), mul_zero]
  have hZt : Z ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hkt, hkXt⟩) (b := k + k / X) ?_
    calc Z = ∑' τ, (f (sz τ) : ℝ≥0∞) * P {τ} := rfl
      _ ≤ ∑' τ, (∑ n ∈ S, (P (sz ⁻¹' {n}))⁻¹ * (sz ⁻¹' {n}).indicator (fun τ => P {τ}) τ +
            k / X * P {τ}) := ENNReal.tsum_le_tsum fun τ => by
          by_cases hτ : sz τ ∈ S
          · rw [hin τ hτ]; exact le_self_add
          · rw [hfN _ hτ]; exact le_add_self
      _ = k + k / X := by
          rw [ENNReal.tsum_add, hsum, ENNReal.tsum_mul_left,
            ProbabilityTheory.Occupancy.tsum_measure_singleton P, mul_one]
  have hZinv : Z⁻¹ ≤ k⁻¹ := ENNReal.inv_le_inv.2 hkZ
  have hkk : k⁻¹ * (k / X) = X⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel hk0 hkt, one_mul]
  refine ⟨factorLaw P sz f, ⟨f, hfpos, hZt, rfl⟩, fun τ => ?_, fun τ => ?_⟩
  · rw [factorLaw_singleton]
    by_cases hτ : sz τ ∈ S
    · rw [hfS _ hτ]
      have h0 := hp _ hτ
      have ht := measure_ne_top P (sz ⁻¹' {sz τ})
      calc Z⁻¹ * ((P (sz ⁻¹' {sz τ}))⁻¹ * P {τ})
          ≤ k⁻¹ * ((P (sz ⁻¹' {sz τ}))⁻¹ * (k * P (sz ⁻¹' {sz τ}) / X)) := by
            gcongr
            rw [ENNReal.le_div_iff_mul_le (Or.inl hX0) (Or.inl hXt), mul_comm]
            exact hconc τ hτ
        _ = k⁻¹ * k * ((P (sz ⁻¹' {sz τ}))⁻¹ * P (sz ⁻¹' {sz τ})) * X⁻¹ := by
            rw [div_eq_mul_inv]; ring
        _ = X⁻¹ := by
            rw [ENNReal.inv_mul_cancel hk0 hkt, ENNReal.inv_mul_cancel h0 ht, one_mul, one_mul]
    · rw [hfN _ hτ]
      calc Z⁻¹ * (k / X * P {τ}) ≤ k⁻¹ * (k / X * 1) := by gcongr; exact prob_le_one
        _ = X⁻¹ := by rw [mul_one, hkk]
  · rw [factorLaw_singleton, ← mul_assoc]
    gcongr
    by_cases hτ : sz τ ∈ S
    · rw [hfS _ hτ]
      calc Z⁻¹ * (P (sz ⁻¹' {sz τ}))⁻¹ ≤ 1 * ENNReal.ofReal (Real.exp B) := by
            gcongr
            · exact hZinv.trans (ENNReal.inv_le_one.2 hk1)
            · exact hB _ hτ
        _ = _ := one_mul _
    · rw [hfN _ hτ]
      calc Z⁻¹ * (k / X) ≤ k⁻¹ * (k / X) := by gcongr
        _ = X⁻¹ := hkk
        _ ≤ 1 := ENNReal.inv_le_one.2 hX1
        _ ≤ _ := hB1

variable {C : RatioCap.{0} T} {P : ProbabilityMeasure T} {sz : T → ℕ} {R : RepeatMeasure T}
  {δ η : ℝ} {N : ℕ → ℕ} {law : ℕ → ProbabilityMeasure T}

/-- **A stage law is within the tolerance of the least relative entropy that meets its budget.**
Along a budgeted sweep at any ratio cap and over any repeat measure, with budget `δ` and tolerance
`η`, on a clock with slack, against a base `P` charging every outcome: for every member `Q` of the
size family whose reading as stage `j`'s law is at most `δ`, the stage law `μ_j` has
`KL(μ_j ‖ P) ≤ KL(Q ‖ P) + η`. -/
theorem IsBudgetedSweep.discreteRelEntropy_le_of_reading_le
    (hsw : IsBudgetedSweep C P sz R δ η N law) (hP : ∀ τ, (P : Measure T) {τ} ≠ 0)
    {σ : ℝ} (hN : IsSlackCheckpoints N σ) (j : ℕ) {Q : Measure T}
    (hQ : IsMember (P : Measure T) sz Q)
    (hread : R.reading (earlierStages N law j) Q (stageDrawCount N (N (j + 1)) j) ≤ δ) :
    InformationTheory.discreteRelEntropy (law j : Measure T) (P : Measure T) ≤
      InformationTheory.discreteRelEntropy Q (P : Measure T) + ENNReal.ofReal η := by
  obtain ⟨-, -, h2, h3⟩ := hsw.excess_le_stageGap hP hN j
  have he := h2.trans (ENNReal.ofReal_le_ofReal h3)
  set F := earlierStages N law j
  set m := stageDrawCount N (N (j + 1)) j
  set lam := (stageStrength C P sz R δ η N law j).toNNReal with hlam
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ m := hN.stageDrawCount_pos j
  have := hQ.isProbabilityMeasure
  have hmin := (Ramp.isMinimizer_truncatedProjection P R sz ⊤ hF hm lam).2 _
    ((isMember_truncatedSize_top_iff _ sz _).2 hQ)
  have hS : (lam : ℝ≥0∞) * R.perDraw F Q m ≤ lam * R.perDraw F (law j : Measure T) m := by
    rcases eq_or_ne lam 0 with h0 | h0
    · simp [h0]
    have hpos : 0 < stageStrength C P sz R δ η N law j :=
      pos_iff_ne_zero.2 fun h => h0 (by rw [hlam, h, ENNReal.toNNReal_zero])
    have h12 := hread.trans (hsw.stageReading_eq j hpos).ge
    rw [Ramp.reading_eq_mul_toReal_perDraw R hF _ hm,
      Ramp.reading_eq_mul_toReal_perDraw R hF _ hm] at h12
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hD : (0 : ℝ) < (F.drawCount : ℝ) + m := by positivity
    rw [div_le_div_iff_of_pos_right hD, mul_le_mul_iff_right₀ hm0] at h12
    gcongr
    exact (ENNReal.toReal_le_toReal (R.perDraw_ne_top _ hm) (R.perDraw_ne_top _ hm)).1 h12
  have hfin : (lam : ℝ≥0∞) * R.perDraw F (law j : Measure T) m ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (R.perDraw_ne_top _ hm)
  refine ENNReal.le_of_add_le_add_right hfin ?_
  calc InformationTheory.discreteRelEntropy (law j : Measure T) (P : Measure T) +
        lam * R.perDraw F (law j : Measure T) m
      = Ramp.lagrangian (P : Measure T) R F m lam (law j : Measure T) := rfl
    _ ≤ Ramp.lagrangian (P : Measure T) R F m lam
          (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) + ENNReal.ofReal η :=
        le_add_tsub.trans (add_le_add le_rfl he)
    _ ≤ Ramp.lagrangian (P : Measure T) R F m lam Q + ENNReal.ofReal η := by gcongr
    _ = InformationTheory.discreteRelEntropy Q (P : Measure T) + lam * R.perDraw F Q m +
          ENNReal.ofReal η := rfl
    _ ≤ InformationTheory.discreteRelEntropy Q (P : Measure T) +
          lam * R.perDraw F (law j : Measure T) m + ENNReal.ofReal η := by gcongr
    _ = _ := by ring

end CappedRamp

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock CappedRamp Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A base spread over windows has a cyclic component reachable.** Let a law charge every
derivation from `s` and let, for every `X ≥ 1`, some finite nonempty set `S` of sizes (node counts)
of positive mass have each of its derivations at most `|S|/X` of its size's mass. Then the rules
reachable from `s` do not all lie in acyclic components: with finitely many derivations `|S|` is
bounded, and so is `X`. -/
theorem not_isAcyclicBelow_of_window {s : V} {Pm : ProbabilityMeasure (G.Derivation s)}
    (hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0)
    (hwin : ∀ X : ℝ, 1 ≤ X → ∃ S : Finset ℕ, S.Nonempty ∧
      (∀ n ∈ S, (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0) ∧
      ∀ τ, DerivationLaw.nodeCount τ ∈ S → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤ S.card *
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹'
            {DerivationLaw.nodeCount τ})) :
    ¬ IsAcyclicBelow G s := by
  classical
  intro hac
  have hfin : Finite (G.Derivation s) :=
    DerivationCount.finite_derivation_of_acyclicBelow fun S hS =>
      hac S ((Condensation.mem_downClosure G s S).2
        ((Skeleton.mem_downClosure_singleton_iff G s S).1 hS))
  have := Fintype.ofFinite (G.Derivation s)
  -- some derivation is light against the number of all derivations
  have hlight : ∀ X : ℝ, 1 ≤ X → ∃ τ, ENNReal.ofReal X * (Pm : Measure (G.Derivation s)) {τ} ≤
      (Fintype.card (G.Derivation s) : ℝ≥0∞) := by
    intro X hX
    obtain ⟨S, ⟨n, hn⟩, hS0, hS⟩ := hwin X hX
    have hatt : ∀ k ∈ S, ∃ τ : G.Derivation s, DerivationLaw.nodeCount τ = k := fun k hk => by
      by_contra hne
      exact hS0 k hk (by
        rw [Set.eq_empty_of_forall_notMem (s := (DerivationLaw.nodeCount ⁻¹' {k} :
          Set (G.Derivation s))) fun τ hτ => hne ⟨τ, hτ⟩, measure_empty])
    obtain ⟨τ, hτ⟩ := hatt n hn
    have hcard : S.card ≤ Fintype.card (G.Derivation s) := by
      refine (Finset.card_le_card (t := Finset.univ.image
        (DerivationLaw.nodeCount : G.Derivation s → ℕ)) fun k hk => ?_).trans Finset.card_image_le
      obtain ⟨τ', h'⟩ := hatt k hk
      exact Finset.mem_image.2 ⟨τ', Finset.mem_univ _, h'⟩
    refine ⟨τ, (hS τ (hτ ▸ hn)).trans ?_⟩
    calc (S.card : ℝ≥0∞) * _ ≤ (Fintype.card (G.Derivation s) : ℝ≥0∞) * 1 := by
          gcongr
          exact prob_le_one
      _ = _ := mul_one _
  obtain ⟨τ₁, -⟩ := hlight 1 le_rfl
  have : Nonempty (G.Derivation s) := ⟨τ₁⟩
  obtain ⟨τ₀, hτ₀⟩ := Finite.exists_min fun τ => (Pm : Measure (G.Derivation s)) {τ}
  set q : ℝ := ((Pm : Measure (G.Derivation s)) {τ₀}).toReal with hq
  have hq0 : 0 < q := ENNReal.toReal_pos (hP τ₀) (measure_ne_top _ _)
  have hq1 : q ≤ 1 := RepeatMeasure.toReal_measure_singleton_le_one _ _
  set c : ℝ := (Fintype.card (G.Derivation s) : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  obtain ⟨τ, hτ⟩ := hlight ((c + 1) / q) (by rw [le_div_iff₀ hq0]; linarith)
  have h2 := (mul_le_mul' (le_refl (ENNReal.ofReal ((c + 1) / q))) (hτ₀ τ)).trans hτ
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Pm : Measure (G.Derivation s)) {τ₀}), ← hq,
    ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hq0.ne', ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff hc0] at h2
  linarith

/-- **The cost of the sweep from above, at a base spread over windows of sizes.** At proper,
strictly positive, subcritical rows of a productive grammar with derivation law `Pm` from `s`, let
`g` be such that for every `X ≥ 1` some finite nonempty set `S` of sizes (node counts) of positive
mass, each at most `g X`, has each of its derivations carrying at most `|S|/X` of its size's mass.
Then for every tolerance `η > 0` there is one constant `C₀` such that at every ratio cap, every
repeat measure, every `δ ∈ (0, 1)`, on every slack clock, the law of stage `j` has relative entropy
from the base and expected size at most `C₀·(1 + g(N_{j+1}/δ))`. A cyclic component reachable from
`s` is not assumed; the windows give it (`not_isAcyclicBelow_of_window`). -/
theorem ratioCap_stageLaws_size_le_of_window (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s) {g : ℝ → ℝ}
    (hwin : ∀ X : ℝ, 1 ≤ X → ∃ S : Finset ℕ, S.Nonempty ∧
      (∀ n ∈ S, (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠ 0 ∧
        (n : ℝ) ≤ g X) ∧
      ∀ τ, DerivationLaw.nodeCount τ ∈ S → ENNReal.ofReal X *
        (Pm : Measure (G.Derivation s)) {τ} ≤ S.card *
          (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹'
            {DerivationLaw.nodeCount τ}))
    {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (C : CappedRamp.RatioCap.{0} (G.Derivation s))
      (R : RepeatMeasure (G.Derivation s)) (δ : ℝ), 0 < δ → δ < 1 →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ j : ℕ,
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
              Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * (1 + g (N (j + 1) / δ))) ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
              Measure (G.Derivation s)) ≤
          ENNReal.ofReal (C₀ * (1 + g (N (j + 1) / δ))) := by
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ =>
    hPm ▸ G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have hcyc : ¬ IsAcyclicBelow G s := not_isAcyclicBelow_of_window hP fun X hX => by
    obtain ⟨S, h1, h2, h3⟩ := hwin X hX
    exact ⟨S, h1, fun n hn => (h2 n hn).1, h3⟩
  obtain ⟨-, hunb, ⟨c, hc, hfl⟩, t, M, ht, hM0, hM⟩ :=
    ramp_sweep_base_facts hG hPp hPpos hPsub Pm hPm hcyc
  set A : ℝ := c + η with hA
  have hA0 : 0 < A := by positivity
  refine ⟨A + (A + M) / t, by positivity, fun C R δ hδ hδ1 N σ hN j => ?_⟩
  set law := CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N with hlaw
  have hsw := ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη
  set F := earlierStages N law j with hFdef
  set m := stageDrawCount N (N (j + 1)) j with hmdef
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ m := hN.stageDrawCount_pos j
  have hh : R.total F ≤ δ * F.drawCount :=
    (Ramp.budget_of_earlierStages (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount hN R law j
      hδ fun i _ => CappedRamp.stageLaws_runReading_le C Pm hP DerivationLaw.nodeCount hunb R hN hδ
        hη i).1
  have hsum : m + F.drawCount = N (j + 1) := stageDrawCount_add_drawCount_earlierStages N law j
  set Nt : ℝ := (N (j + 1) : ℝ) with hNt
  have hN1 : (1 : ℝ) ≤ Nt := by rw [hNt]; exact_mod_cast hN.one_le (j + 1)
  have hcast : (F.drawCount : ℝ) + m = Nt := by
    rw [hNt, ← hsum]
    push_cast
    ring
  set X : ℝ := Nt / δ with hX
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ hδ]
    linarith
  have hX0 : 0 < X := one_pos.trans_le hX1
  -- the competitor spread over the window
  obtain ⟨S, hS, hSn, hSτ⟩ := hwin X hX1
  have hg0 : 0 ≤ g X := by
    obtain ⟨n, hn⟩ := hS
    exact (Nat.cast_nonneg n).trans (hSn n hn).2
  have hB : ∀ n ∈ S, ((Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}))⁻¹ ≤
      ENNReal.ofReal (Real.exp (c * g X)) := fun n hn => by
    obtain ⟨hn0, hng⟩ := hSn n hn
    obtain ⟨τ, hτ⟩ : ∃ τ : G.Derivation s, DerivationLaw.nodeCount τ = n := by
      by_contra hne
      exact hn0 (by
        rw [Set.eq_empty_of_forall_notMem (s := (DerivationLaw.nodeCount ⁻¹' {n} :
          Set (G.Derivation s))) fun τ hτ => hne ⟨τ, hτ⟩, measure_empty])
    have hτ0 : 0 < ((Pm : Measure (G.Derivation s)) {τ}).toReal :=
      ENNReal.toReal_pos (hP τ) (measure_ne_top _ _)
    have h1 := hfl τ
    rw [hτ, add_zero, ← Real.log_inv, Real.log_le_iff_le_exp (inv_pos.2 hτ0)] at h1
    calc _ ≤ ((Pm : Measure (G.Derivation s)) {τ})⁻¹ :=
          ENNReal.inv_le_inv.2 (measure_mono (Set.singleton_subset_iff.2 hτ))
      _ = ENNReal.ofReal (((Pm : Measure (G.Derivation s)) {τ}).toReal⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos hτ0, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (h1.trans (Real.exp_le_exp.2 (by gcongr)))
  obtain ⟨Q, hQmem, hQX, hQd⟩ := CappedRamp.exists_isMember_window
    (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount hS (X := ENNReal.ofReal X)
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hX1) ENNReal.ofReal_ne_top
    (fun n hn => (hSn n hn).1) hSτ (B := c * g X) (by positivity) hB
  have := hQmem.isProbabilityMeasure
  have hKL := InformationTheory.discreteRelEntropy_le_of_le_mul_exp
    (Pm : Measure (G.Derivation s)) Q hQd
  -- it meets the budget
  have hread : R.reading F Q m ≤ δ := by
    have hst := Ramp.mul_stagePart_le_of_le_inv R hF m Q hX0 fun τ => by
      rw [ENNReal.ofReal_inv_of_pos hX0]
      exact hQX τ
    have hcnt : (((F.drawCount + (m - 1) : ℕ)) : ℝ) ≤ Nt := by
      rw [← hcast]
      push_cast [Nat.cast_sub hm]
      linarith
    have hs : R.stagePart F m Q ≤ δ := by
      have h1 := hst.trans hcnt
      rw [hX, div_mul_eq_mul_div, div_le_iff₀ hδ] at h1
      exact le_of_mul_le_mul_left h1 (one_pos.trans_le hN1)
    rw [R.reading_eq hF Q m, div_le_iff₀ (by rw [hcast]; linarith)]
    have h2 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)
    linarith
  have hent := (hsw.discreteRelEntropy_le_of_reading_le hP hN j hQmem hread).trans
    (add_le_add hKL le_rfl)
  rw [← ENNReal.ofReal_add (by positivity) hη.le] at hent
  have hle : c * g X + η ≤ A * (1 + g X) := by
    have h1 : 0 ≤ η * g X := by positivity
    rw [hA]
    linarith
  have hpos : 0 ≤ (A + M) / t * (1 + g X) := by positivity
  refine ⟨hent.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · rw [add_mul]
    linarith
  · have h1 := (InformationTheory.ofReal_mul_lintegral_size_le (Pm : Measure (G.Derivation s))
      (law j : Measure (G.Derivation s)) DerivationLaw.nodeCount ht hM).trans
      (add_le_add hent le_rfl)
    rw [← ENNReal.ofReal_add (by positivity) hM0, mul_comm,
      ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ht).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos ht] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : (c * g X + η + M) / t ≤ (A + M) / t * (1 + g X) := by
      rw [div_mul_eq_mul_div]
      gcongr
      have : 0 ≤ M * g X := by positivity
      linarith
    have h3 : 0 ≤ A * (1 + g X) := by positivity
    rw [add_mul]
    linarith

/-- **Boundedly many derivations of each size make the sweep linear.** On a productive grammar, at
proper, strictly positive, subcritical rows with a cyclic component reachable from `s`: if at most
`D` derivations from `s` have size (node count) `n`, for every `n`, then at every repeat measure,
`δ ∈ (0, 1)`, `η > 0`, every ratio cap `C` and on every slack clock, the law of the draw of index
`n` of the sweep has expected size at least `((1 − δ)²/(16 D))·(n + 1)` for all large `n`. -/
theorem ratioCap_stageLaws_size_linear_of_exactCount_le (hG : G.Productive) {s : V}
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {D : ℕ} (hD : ∀ n : ℕ, DerivationSizeCount.exactCount G s n ≤ D)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {η : ℝ} (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((1 - δ) ^ 2 / (16 * D) * (n + 1)) ≤
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N n) :
          Measure (G.Derivation s)) := by
  classical
  have hne := nonempty_of_isProbabilityMeasure (Pm : Measure (G.Derivation s))
  obtain ⟨τ₀⟩ := hne
  have hD0 : 0 < D := by
    refine lt_of_lt_of_le ?_ (hD (DerivationLaw.nodeCount τ₀))
    have : Nonempty {τ : G.Derivation s // DerivationLaw.nodeCount τ =
      DerivationLaw.nodeCount τ₀} := ⟨⟨τ₀, rfl⟩⟩
    exact Nat.card_pos
  have hD0' : (0 : ℝ) < D := by exact_mod_cast hD0
  have h := ratioCap_stageLaws_size_floor_of_card_le hG hPp hPpos hPsub C Pm hPm R hcyc
    (D := D) hD0' (q := 1) one_ne_zero (fun K => ?_) hδ hδ1 hη hN
  · refine h.mono fun n hn => le_trans (le_of_eq ?_) hn
    rw [Nat.cast_one, div_one, Real.rpow_one]
    congr 1
    field_simp
    ring
  · have hcard : Nat.card {τ : G.Derivation s // DerivationLaw.nodeCount τ < K} ≤
        ∑ n ∈ Finset.range K, DerivationSizeCount.exactCount G s n := by
      refine (Nat.card_le_card_of_injective (β := Σ n : Fin K,
        {τ : G.Derivation s // DerivationLaw.nodeCount τ = n})
        (fun τ => ⟨⟨DerivationLaw.nodeCount τ.1, τ.2⟩, τ.1, rfl⟩)
        fun τ τ' h => Subtype.ext (congrArg (fun x => x.2.1) h)).trans_eq ?_
      rw [Nat.card_sigma, Finset.sum_range]
      rfl
    refine (Nat.cast_le (α := ℝ).2 hcard).trans ?_
    rw [pow_one]
    calc ((∑ n ∈ Finset.range K, DerivationSizeCount.exactCount G s n : ℕ) : ℝ) ≤
            ((K * D : ℕ) : ℝ) := by
          gcongr
          simpa using Finset.sum_le_card_nsmul (Finset.range K) _ D fun n _ => hD n
      _ = D * K := by push_cast; ring

end Skeleton

end PricedGrammars
