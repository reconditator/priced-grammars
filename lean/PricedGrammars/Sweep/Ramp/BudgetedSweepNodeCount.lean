/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
public import PricedGrammars.Sweep.CollisionRepeatMeasure
public import PricedGrammars.Sweep.Ramp.SizeCapContract
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.Sweep.SizeCutDiscovery
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# Few derivations of each size: a budgeted sweep reaches a linear expected size

Two lower bounds on the expected size of the stage laws of a budgeted sweep (`IsBudgetedSweep`)
on a slack checkpoint clock: one for grammars with at most one derivation of each size, one for the
collision measure when every stage law puts a heavy outcome at every size.

## Main results

* `CappedRamp.exists_lintegral_nodeCount_ge_of_isBudgetedSweep` — on a grammar with
  at most one derivation of each size from the start, for any repeat measure with the node count as
  the size, at `δ < 1`, at every checkpoint `N_{j+1}` some stage law used by then has expected size
  at least `(1 − δ)² N_{j+1}/4`.
* `CappedRamp.IsBudgetedSweep.collision_size_floor` — over the collision measure at `δ > 0`: if, for
  some `θ ≥ 0`, every stage law gives, at every size `n`, collision mass at least `(θ q_n)²` to the
  outcomes of size `n` and has expected size at least `1`, then stage `j`'s law has expected size at
  least `θ² N_{j+1} / (192 δ)`.

## Modeling decisions

* The sweep is any sequence of stage laws meeting the budgeted-sweep contract at a ratio cap; the
  clock is any slack checkpoint sequence; the outcome space of the second bound is any countable
  type with measurable singletons.

## Scope

* The first bound assumes at most one derivation of each size from the start, and no grammar
  without that property is covered by it; it is a lower bound at some stage before each
  checkpoint, not at every stage.
* The second bound needs the heavy-outcome hypothesis at every size and every stage.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

sweep, budget, expected size, collision measure
-/

@[expose] public section

namespace PricedGrammars.CappedRamp

open MeasureTheory PricedGrammars.Skeleton PricedGrammars.DerivationLaw in
open ClassInvariantLaw PricedGrammars.Occupancy in
open PricedGrammars.StageClock PricedGrammars.SizeCutDiscovery in
open scoped ENNReal in
/-- **The budget forces linear size when each size has one derivation.** On a grammar with at most
one derivation of each size from `s`, at every ratio cap, for every sequence of stage laws meeting
the budgeted-sweep contract at the cap over any repeat measure with the node count as the size, at
`δ < 1` and on a clock with slack, at every checkpoint `N_{j+1}` some stage law used by then has
expected size at least `(1 − δ)² N_{j+1}/4`. -/
theorem exists_lintegral_nodeCount_ge_of_isBudgetedSweep {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V}
    (hone : ∀ (n : ℕ), PricedGrammars.DerivationSizeCount.exactCount G s n ≤ (1 : ℕ))
    {Pm : MeasureTheory.ProbabilityMeasure (G.Derivation s)}
    {C : PricedGrammars.CappedRamp.RatioCap (G.Derivation s)}
    {R : PricedGrammars.RepeatMeasure (G.Derivation s)} {δ η : ℝ} (hδ1 : δ < (1 : ℝ))
    {N : ℕ → ℕ} {σ : ℝ} (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ)
    {law : ℕ → MeasureTheory.ProbabilityMeasure (G.Derivation s)}
    (hsw : PricedGrammars.CappedRamp.IsBudgetedSweep C Pm
        PricedGrammars.DerivationLaw.nodeCount R δ η N law)
    (j : ℕ) : ∃ i < N (j + (1 : ℕ)), ENNReal.ofReal (((1 : ℝ) - δ) ^ (2 : ℕ) * (↑(N (j + (1 : ℕ))) :
    ℝ) / (4 : ℝ)) ≤ ∫⁻ (τ : G.Derivation s), (↑(PricedGrammars.DerivationLaw.nodeCount τ) :
    ENNReal) ∂(↑(law (PricedGrammars.StageClock.stageOf N i)) : MeasureTheory.Measure
    (G.Derivation s)) := by
  have hinj := nodeCount_injective_of_exactCount_le_one hone
  have hpos : ∀ τ : G.Derivation s, 1 ≤ nodeCount τ := fun τ => one_le_nodeCount τ
  have hNpos : 0 < N (j + 1) := hN.one_le (j + 1)
  have hrate := mul_le_integral_distinctCountUpto N law hNpos (hsw.repeatFraction_le j)
  refine exists_ofReal_le_of_forall_le hNpos _ fun ℓ hℓ hall => ?_
  have hℓpos : 0 < ℓ := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ℓ :=
      (one_le_lintegral_nodeCount _).trans (hall 0 hNpos)
    have := ENNReal.one_le_ofReal.1 h1
    linarith
  have hU := integral_distinctCountUpto_le_two_sqrt _ hinj hpos N law (N (j + 1)) hℓpos hall
  have hM : (0 : ℝ) < N (j + 1) := Nat.cast_pos.2 hNpos
  set M : ℝ := ((N (j + 1) : ℕ) : ℝ) with hMdef
  have hsq : (1 - δ) * M ≤ 2 * Real.sqrt (M * ℓ) := hrate.trans hU
  have hMℓ : 0 ≤ M * ℓ := mul_nonneg hM.le hℓ
  have hs := Real.sq_sqrt hMℓ
  have hsn := Real.sqrt_nonneg (M * ℓ)
  have h1d : 0 < 1 - δ := by linarith
  have hsq2 : ((1 - δ) * M) ^ 2 ≤ (2 * Real.sqrt (M * ℓ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsq 2
  have : (1 - δ) ^ 2 * M * M ≤ 4 * ℓ * M := by nlinarith
  have h4 : (1 - δ) ^ 2 * M ≤ 4 * ℓ := le_of_mul_le_mul_right this hM
  linarith

open MeasureTheory PricedGrammars.StageClock PricedGrammars.Occupancy in
open scoped ENNReal in
/-- **A heavy outcome at every size makes the collision measure's sweep linear at every budget.**
For a budgeted sweep over the collision measure at a ratio cap on a slack clock, at a budget
`δ > 0`: if, for some `θ ≥ 0`, every stage law gives, at every size `n`, collision mass at least
`(θ q_n)²` to the outcomes of size `n` (`q_n` the law's mass of size `n`; one outcome holding the
share `θ` of its size is such) and has expected size at least `1`, then stage `j`'s law has expected
size at least `θ² N_{j+1} / (192 δ)`, at every stage. The stage's own pairs coincide with
probability at least `θ²/(3·E[sz])`, and the reading charges them against the budget. -/
theorem IsBudgetedSweep.collision_size_floor {T : Type*} [MeasurableSpace T]
    {C : PricedGrammars.CappedRamp.RatioCap T} {P : MeasureTheory.ProbabilityMeasure T}
    {sz : T → ℕ} {δ η : ℝ} {N : ℕ → ℕ} {law : ℕ → MeasureTheory.ProbabilityMeasure T}
    [MeasurableSingletonClass T] [Countable T]
    (hsw : PricedGrammars.CappedRamp.IsBudgetedSweep C P sz
        PricedGrammars.Ramp.collisionMeasure δ η N law)
    {σ : ℝ} (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ) (hδ : (0 : ℝ) < δ)
    {θ : ℝ} (hθ : (0 : ℝ) ≤ θ)
    (hheavy : ∀ (j n : ℕ), (ENNReal.ofReal θ * ((↑(law j) : MeasureTheory.Measure T) : Set T
        → ENNReal) (sz ⁻¹' {n})) ^ (2 : ℕ) ≤ ∑' (τ : T), (sz ⁻¹' {n}).indicator (fun τ ↦ ((↑(law j)
        : MeasureTheory.Measure T) : Set T → ENNReal) {τ} ^ (2 : ℕ)) τ)
    (hone : ∀ (j : ℕ), (1 : ENNReal) ≤ ∫⁻ (τ : T), (↑(sz τ) : ENNReal) ∂(↑(law j) :
        MeasureTheory.Measure T))
    (j : ℕ) : ENNReal.ofReal ((1 / 192 : ℝ) * θ ^ (2 : ℕ) * (↑(N (j + (1 : ℕ))) : ℝ) / δ) ≤ ∫⁻ (τ :
    T), (↑(sz τ) : ENNReal) ∂(↑(law j) : MeasureTheory.Measure T) := by
  set Q : Measure T := (law j : Measure T) with hQ
  set F := earlierStages N law j with hF
  set m : ℕ := stageDrawCount N (N (j + 1)) j with hm
  have hFp := fun i (_ : i ∈ (StageClock.earlierStages N law j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hread := hsw.stageReading_le j
  rw [Ramp.reading_collisionMeasure hFp Q m] at hread
  have hW : (m : ℝ) + F.drawCount = N (j + 1) := by
    exact_mod_cast stageDrawCount_add_drawCount_earlierStages N law j
  have hW2 : 2 * (F.drawCount : ℝ) ≤ N (j + 1) := by
    exact_mod_cast RepeatPenalty.two_mul_drawCount_earlierStages_le hN law j
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hN.two_le_stageDrawCount j
  have hMpos : (0 : ℝ) < N (j + 1) := by linarith
  set S : ℝ := (Occupancy.crossCollisionMass Q Q).toReal with hS
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hpair : ((m.choose 2 : ℕ) : ℝ) * S ≤ δ * N (j + 1) := by
    rw [show (F.drawCount : ℝ) + m = N (j + 1) by linarith, div_le_iff₀ hMpos] at hread
    have h1 : 0 ≤ F.expectedCollisions.toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ (m : ℝ) * ∑ k ∈ F.stages, (F.count k : ℝ) *
        (Occupancy.crossCollisionMass (F.law k) Q).toReal := by positivity
    linarith
  have hchoose : (N (j + 1) : ℝ) ^ 2 / 16 ≤ ((m.choose 2 : ℕ) : ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith
  have hMS : N (j + 1) * S ≤ 16 * δ := by
    have := hchoose.trans' le_rfl
    nlinarith
  -- the expected size
  set L := ∫⁻ τ, (sz τ : ℝ≥0∞) ∂Q with hL
  rcases eq_or_ne L ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hL1 : 1 ≤ L.toReal := by
    have := ENNReal.toReal_mono htop (hone j)
    simpa using this
  set K : ℕ := ⌈2 * L.toReal⌉₊ with hK
  have hK2 : 2 * L.toReal ≤ K := Nat.le_ceil _
  have hK3 : (K : ℝ) < 2 * L.toReal + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK0 : (0 : ℝ) < K := by linarith
  -- the mass of the sizes below `K`
  have hprob : IsProbabilityMeasure Q := inferInstance
  have hset : sz ⁻¹' (↑(Finset.range K) : Set ℕ) = {τ | sz τ < K} := by
    ext τ; simp
  have hsum : ∑ n ∈ Finset.range K, (Q (sz ⁻¹' {n})).toReal = (Q {τ | sz τ < K}).toReal := by
    rw [← ENNReal.toReal_sum fun n _ => measure_ne_top Q _,
      sum_measure_preimage_singleton _ fun n _ => (Set.to_countable _).measurableSet, hset]
  have htail : (Q {τ | (K : ℝ) ≤ sz τ}).toReal ≤ L.toReal / K :=
    SizeCutDiscovery.toReal_measure_le_div sz Q hK0 ENNReal.toReal_nonneg
      (ENNReal.le_ofReal_iff_toReal_le htop ENNReal.toReal_nonneg |>.2 le_rfl)
  have hcompl : (Q {τ | sz τ < K}).toReal + (Q {τ | (K : ℝ) ≤ sz τ}).toReal = 1 := by
    have hc : {τ | (K : ℝ) ≤ sz τ} = {τ | sz τ < K}ᶜ := by
      ext τ; simp [Nat.cast_le]
    rw [hc, ← ENNReal.toReal_add (measure_ne_top Q _) (measure_ne_top Q _),
      measure_add_measure_compl (Set.to_countable _).measurableSet, measure_univ,
      ENNReal.toReal_one]
  have hhalf : 1 / 2 ≤ ∑ n ∈ Finset.range K, (Q (sz ⁻¹' {n})).toReal := by
    have : L.toReal / K ≤ 1 / 2 := by
      rw [div_le_iff₀ hK0]; linarith
    linarith
  -- the collision mass of the sizes below `K`
  have hcoll : θ ^ 2 * ∑ n ∈ Finset.range K, (Q (sz ⁻¹' {n})).toReal ^ 2 ≤ S := by
    have hle : ∑ n ∈ Finset.range K, (ENNReal.ofReal θ * Q (sz ⁻¹' {n})) ^ 2 ≤
        Occupancy.crossCollisionMass Q Q := by
      rw [Occupancy.crossCollisionMass_eq,
        ClassInvariantLaw.tsum_eq_tsum_tsum_indicator sz]
      refine (Finset.sum_le_sum fun n _ => hheavy j n).trans ?_
      refine (ENNReal.sum_le_tsum _).trans (le_of_eq ?_)
      refine tsum_congr fun n => tsum_congr fun τ => ?_
      simp only [pow_two, hQ]
    have hfin : Occupancy.crossCollisionMass Q Q ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (Occupancy.crossCollisionMass_le_one Q Q)
    have := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_sum fun n _ => ENNReal.pow_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (measure_ne_top Q _))] at this
    simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ, mul_pow] at this
    rw [Finset.mul_sum]
    exact this
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range K)
    (f := fun n => (Q (sz ⁻¹' {n})).toReal)
  rw [Finset.card_range] at hcs
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ (∑ n ∈ Finset.range K, (Q (sz ⁻¹' {n})).toReal) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hhalf 2
  set sq2 := ∑ n ∈ Finset.range K, (Q (sz ⁻¹' {n})).toReal ^ 2 with hsq2
  have hsq0 : 0 ≤ sq2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hkey : θ ^ 2 / 4 ≤ K * S := by
    have h1 : θ ^ 2 * (1 / 4) ≤ θ ^ 2 * (K * sq2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg θ)
    nlinarith
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hδ]
  have hθ2 : 0 ≤ θ ^ 2 := sq_nonneg θ
  nlinarith

end PricedGrammars.CappedRamp
