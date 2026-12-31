/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
public import PricedGrammars.Sweep.Ramp.SizeCapStages
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.Sweep.Ramp.SizeCapExponent
import PricedGrammars.Sweep.StageCheckpoints

/-!
# Few derivations per size: discovery is paid for in size

Suppose the outcomes carry a size, and on a set `S` of outcomes the size is injective and at
least one. Among the first `n` draws of any sequence, the distinct outcomes of `S` shorter than a
threshold `x ≥ 0` number at most `x` (their sizes are distinct integers in `[1, x)`); every other
distinct outcome is either a draw of size at least `x`, an outcome outside `S` of size at most a
cut `m`, or a draw outside `S` of size above `m`. So

`U(n) ≤ x + #{i < n : x ≤ |ω_i|} + #{τ ∉ S : |τ| ≤ m} + #{i < n : ω_i ∉ S, m < |ω_i|}`

pathwise. Under a staged run with independent draws, the expected counts of indices are sums of
one-draw masses, Markov's inequality bounds the first by `ℓ/x` per draw when every stage law in
use has expected size at most `ℓ`, and the choice `x = √(nℓ)` gives
`E U(n) ≤ 2√(nℓ) + #{τ ∉ S : |τ| ≤ m} + n·ε` with `ε` a bound on the stage laws' mass outside `S`
beyond `m`.

For a grammar with at most one derivation of each size from the start (`S` everything), this
reads `E U(n) ≤ 2√(nℓ)`: to discover a fixed fraction of the draws, the stage laws must have
expected size linear in the count. Along the sweep (`CappedRamp.stageLaws`, at every ratio cap and
over every repeat measure) on a start reaching a cyclic component the run discovers
`(1 − δ)N_{j+1}` derivations by each checkpoint, so some stage law used by then has expected size
at least `(1 − δ)² N_{j+1}/4`.

## Main results

* `SizeCutDiscovery.distinctCountUpto_le_sizeCut` — the pathwise bound.
* `SizeCutDiscovery.integral_distinctCountUpto_le_sizeCut` — its expectation under a staged
  run, with Markov's inequality on the size.
* `SizeCutDiscovery.integral_distinctCountUpto_le_two_sqrt` — `E U(n) ≤ 2√(nℓ)` when the size
  is injective and at least one.
* `SizeCutDiscovery.exists_ofReal_le_of_forall_le` — a bound forced on every common upper bound
  of finitely many values is met by one of them.
* `Skeleton.one_size_witness` — for a skeleton with at most one derivation per size from the start:
  the pathwise bound, `E U(n) ≤ 2√(nℓ)`, and on a productive grammar the size forced by the budget
  along the sweep, at every ratio cap and over every repeat measure.

## Modeling decisions

* **Sizes are natural numbers, thresholds real.** The threshold `x` and the bounds `ℓ`, `ε` are
  reals; the stage laws' expected sizes are lower integrals, compared with `ENNReal.ofReal ℓ`.
* **The run is the product law** `StageClock.sweepMeasure N law`; the stage laws are
  arguments, nothing here builds or edits a law.

## Scope

The pathwise and expected bounds hold for any size map on a countable set of outcomes with
measurable points. The grammar results need at most one derivation of each size from the start
(every size is at least one); the budget clause needs, in addition, the
hypotheses of the sweep's discovery rate (`CappedRamp.stageLaws_discovery_rate_of_derivations`:
a productive grammar, a proper, strictly positive, subcritical base, a cyclic component reachable
from the start, `δ ∈ (0, 1)`, `η > 0`); it holds at every ratio cap and every repeat measure, the
exact measure `Ramp.exactMeasure` (whose reading is the run's expected repeat fraction) among
them.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

distinct count, discovery, size, Markov inequality, one derivation per size, budget
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal

namespace PricedGrammars

namespace SizeCutDiscovery

variable {T : Type*}

/-- **The pathwise size cut.** If the size is injective and at least one on `S`, then for every
threshold `x ≥ 0` and cut `m`, the distinct count of the first `n` draws of any sequence `ω` is at
most `x + #{i < n : x ≤ |ω_i|} + #{τ ∉ S : |τ| ≤ m} + #{i < n : ω_i ∉ S, m < |ω_i|}`. Here finitely
many outcomes outside `S` have size at most `m`. -/
theorem distinctCountUpto_le_sizeCut (size : T → ℕ) (S : Set T) [DecidablePred (· ∈ S)]
    (hinj : Set.InjOn size S) (hpos : ∀ τ ∈ S, 1 ≤ size τ) (m : ℕ)
    (hfin : {τ | τ ∉ S ∧ size τ ≤ m}.Finite) (n : ℕ) (ω : ℕ → T) {x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.Occupancy.distinctCountUpto n ω ≤
      x + (((Finset.range n).filter fun i => x ≤ (size (ω i) : ℝ)).card : ℝ) +
        ({τ | τ ∉ S ∧ size τ ≤ m}.ncard : ℝ) +
        (((Finset.range n).filter fun i => ω i ∉ S ∧ m < size (ω i)).card : ℝ) := by
  classical
  set D : Set T := Set.range (ProbabilityTheory.Occupancy.prefixSample n ω) with hD
  set A1 : Set T := D ∩ {τ | τ ∈ S ∧ (size τ : ℝ) < x} with hA1
  set F2 := (Finset.range n).filter fun i => x ≤ (size (ω i) : ℝ) with hF2
  set A3 : Set T := {τ | τ ∉ S ∧ size τ ≤ m} with hA3
  set F4 := (Finset.range n).filter fun i => ω i ∉ S ∧ m < size (ω i) with hF4
  have hsub : D ⊆ A1 ∪ (↑(F2.image ω) : Set T) ∪ A3 ∪ ↑(F4.image ω) := by
    rintro _ ⟨i, rfl⟩
    have hi : (i : ℕ) ∈ Finset.range n := Finset.mem_range.2 i.isLt
    change ω i ∈ A1 ∪ (↑(F2.image ω) : Set T) ∪ A3 ∪ ↑(F4.image ω)
    by_cases h2 : x ≤ (size (ω i) : ℝ)
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_coe.2
        (Finset.mem_image_of_mem ω (Finset.mem_filter.2 ⟨hi, h2⟩)))))
    · replace h2 := not_le.1 h2
      by_cases hS : ω i ∈ S
      · exact Or.inl (Or.inl (Or.inl ⟨⟨i, rfl⟩, hS, h2⟩))
      · by_cases hm : size (ω i) ≤ m
        · exact Or.inl (Or.inr ⟨hS, hm⟩)
        · exact Or.inr (Finset.mem_coe.2
            (Finset.mem_image_of_mem ω (Finset.mem_filter.2 ⟨hi, hS, by omega⟩)))
  have hDfin : D.Finite := Set.finite_range _
  have hA1fin : A1.Finite := hDfin.subset Set.inter_subset_left
  have hA1 : A1.ncard ≤ ⌊x⌋₊ := by
    have himg : size '' A1 ⊆ ((Finset.Icc 1 ⌊x⌋₊ : Finset ℕ) : Set ℕ) := by
      rintro _ ⟨τ, ⟨-, hS, hlt⟩, rfl⟩
      rw [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨hpos τ hS, Nat.le_floor hlt.le⟩
    rw [← Set.InjOn.ncard_image (hinj.mono fun τ h => h.2.1)]
    calc (size '' A1).ncard ≤ ((Finset.Icc 1 ⌊x⌋₊ : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard himg (Finset.finite_toSet _)
      _ = ⌊x⌋₊ := by rw [Set.ncard_coe_finset, Nat.card_Icc]; omega
  have h0 : D.ncard ≤ (A1 ∪ (↑(F2.image ω) : Set T) ∪ A3 ∪ ↑(F4.image ω)).ncard :=
    Set.ncard_le_ncard hsub
      (((hA1fin.union (Finset.finite_toSet _)).union hfin).union (Finset.finite_toSet _))
  have h1 := Set.ncard_union_le (A1 ∪ (↑(F2.image ω) : Set T) ∪ A3) ↑(F4.image ω)
  have h2 := Set.ncard_union_le (A1 ∪ (↑(F2.image ω) : Set T)) A3
  have h3 := Set.ncard_union_le A1 (↑(F2.image ω) : Set T)
  have h4 : (↑(F2.image ω) : Set T).ncard ≤ F2.card := by
    rw [Set.ncard_coe_finset]; exact Finset.card_image_le
  have h5 : (↑(F4.image ω) : Set T).ncard ≤ F4.card := by
    rw [Set.ncard_coe_finset]; exact Finset.card_image_le
  have hcount : D.ncard ≤ ⌊x⌋₊ + F2.card + A3.ncard + F4.card := by omega
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  change ((D.ncard : ℕ) : ℝ) ≤ _
  have hcast : ((D.ncard : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) + F2.card + A3.ncard + F4.card := by
    exact_mod_cast hcount
  linarith

variable [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **The expected number of draws landing in a set.** Under a staged run, the number of indices
`i < n` whose draw satisfies `p` is integrable, with expectation the sum over `i < n` of the mass
of `p` under the law of the stage of `i`. -/
theorem integral_card_filter (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (p : T → Prop)
    [DecidablePred p] (n : ℕ) :
    Integrable (fun ω : ℕ → T => (((Finset.range n).filter fun i => p (ω i)).card : ℝ))
        (StageClock.sweepMeasure N law) ∧
      ∫ ω, (((Finset.range n).filter fun i => p (ω i)).card : ℝ)
          ∂StageClock.sweepMeasure N law =
        ∑ i ∈ Finset.range n,
          ((law (StageClock.stageOf N i) : Measure T) {τ | p τ}).toReal := by
  have hA : MeasurableSet {τ : T | p τ} := (Set.to_countable _).measurableSet
  have hmeas : ∀ i : ℕ, MeasurableSet {ω : ℕ → T | p (ω i)} := fun i =>
    measurable_pi_apply i hA
  have hfun : (fun ω : ℕ → T => (((Finset.range n).filter fun i => p (ω i)).card : ℝ)) =
      fun ω => ∑ i ∈ Finset.range n, {ω : ℕ → T | p (ω i)}.indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p (ω i)
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω : ℕ → T | p (ω i)} from h)]
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω : ℕ → T | p (ω i)} from h)]
  have hmarg : ∀ i : ℕ, StageClock.sweepMeasure N law {ω : ℕ → T | p (ω i)} =
      (law (StageClock.stageOf N i) : Measure T) {τ | p τ} := by
    intro i
    rw [StageClock.sweepMeasure_eq, ← StageClock.stageLawAt_eq N law i]
    exact (measurePreserving_eval_infinitePi
      (fun i => (StageClock.stageLawAt N law i : Measure T)) i).measure_preimage
        hA.nullMeasurableSet
  rw [hfun]
  refine ⟨integrable_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hmeas i), ?_⟩
  rw [integral_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (hmeas i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (hmeas i), measureReal_def, hmarg, smul_eq_mul, mul_one]

/-- **Markov's inequality on the size**: if the expected size under a law is at most `ℓ ≥ 0`,
the mass of sizes at least `x > 0` is at most `ℓ / x`. -/
theorem toReal_measure_le_div (size : T → ℕ) (q : Measure T)
    {x ℓ : ℝ} (hx : 0 < x) (hℓ : 0 ≤ ℓ) (hq : ∫⁻ τ, (size τ : ℝ≥0∞) ∂q ≤ ENNReal.ofReal ℓ) :
    (q {τ | x ≤ (size τ : ℝ)}).toReal ≤ ℓ / x := by
  have hset : {τ | x ≤ (size τ : ℝ)} = {τ | ENNReal.ofReal x ≤ (size τ : ℝ≥0∞)} := by
    ext τ
    change x ≤ (size τ : ℝ) ↔ ENNReal.ofReal x ≤ (size τ : ℝ≥0∞)
    rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast]
  have hmk := mul_meas_ge_le_lintegral₀ (μ := q)
    (measurable_of_countable (fun τ => (size τ : ℝ≥0∞))).aemeasurable (ENNReal.ofReal x)
  rw [← hset] at hmk
  have hle : q {τ | x ≤ (size τ : ℝ)} ≤ ENNReal.ofReal (ℓ / x) := by
    rw [ENNReal.ofReal_div_of_pos hx]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hx).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmk.trans hq
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (div_nonneg hℓ hx.le)] at this

/-- **The expected size cut.** Under a staged run whose stage laws in use have expected size at most
`ℓ ≥ 0` and mass at most `ε ≥ 0` outside `S` beyond the cut `m`, for every threshold `x > 0`, the
distinct count `U(n)` of the first `n` draws has `E U(n) ≤ x + nℓ/x + #{τ ∉ S : |τ| ≤ m} + nε`. Here
the size is injective and at least one on `S`, and finitely many outcomes outside `S` have size at
most `m`. -/
theorem integral_distinctCountUpto_le_sizeCut (size : T → ℕ) (S : Set T)
    (hinj : Set.InjOn size S) (hpos : ∀ τ ∈ S, 1 ≤ size τ) (m : ℕ)
    (hfin : {τ | τ ∉ S ∧ size τ ≤ m}.Finite) (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (n : ℕ) {x ℓ ε : ℝ} (hx : 0 < x) (hℓ : 0 ≤ ℓ) (hε : 0 ≤ ε)
    (hsize : ∀ i < n, ∫⁻ τ, (size τ : ℝ≥0∞) ∂(law (StageClock.stageOf N i) : Measure T) ≤
      ENNReal.ofReal ℓ)
    (htail : ∀ i < n, (law (StageClock.stageOf N i) : Measure T) {τ | τ ∉ S ∧ m < size τ} ≤
      ENNReal.ofReal ε) :
    ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N law ≤
      x + n * ℓ / x + ({τ | τ ∉ S ∧ size τ ≤ m}.ncard : ℝ) + n * ε := by
  classical
  obtain ⟨hi2, he2⟩ := integral_card_filter N law (fun τ => x ≤ (size τ : ℝ)) n
  obtain ⟨hi4, he4⟩ := integral_card_filter N law (fun τ => τ ∉ S ∧ m < size τ) n
  set K : ℝ := ({τ | τ ∉ S ∧ size τ ≤ m}.ncard : ℝ) with hK
  have hint : Integrable (fun ω : ℕ → T => x +
      (((Finset.range n).filter fun i => x ≤ (size (ω i) : ℝ)).card : ℝ) + K +
      (((Finset.range n).filter fun i => ω i ∉ S ∧ m < size (ω i)).card : ℝ))
      (StageClock.sweepMeasure N law) :=
    (((integrable_const x).add hi2).add (integrable_const _)).add hi4
  have hmono := integral_mono (StageClock.integrable_distinctCountUpto N law n) hint
    fun ω => distinctCountUpto_le_sizeCut size S hinj hpos m hfin n ω hx.le
  refine hmono.trans ?_
  set c2 : (ℕ → T) → ℝ := fun ω =>
    (((Finset.range n).filter fun i => x ≤ (size (ω i) : ℝ)).card : ℝ) with hc2
  set c4 : (ℕ → T) → ℝ := fun ω =>
    (((Finset.range n).filter fun i => ω i ∉ S ∧ m < size (ω i)).card : ℝ) with hc4
  have hA : Integrable (fun ω => x + c2 ω) (StageClock.sweepMeasure N law) :=
    (integrable_const x).add hi2
  have hB : Integrable (fun ω => x + c2 ω + K) (StageClock.sweepMeasure N law) :=
    hA.add (integrable_const K)
  rw [integral_add hB hi4, integral_add hA (integrable_const K),
    integral_add (integrable_const x) hi2, he2, he4, integral_const, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have hs2 : ∑ i ∈ Finset.range n,
      ((law (StageClock.stageOf N i) : Measure T) {τ | x ≤ (size τ : ℝ)}).toReal ≤
        n * ℓ / x := by
    calc ∑ i ∈ Finset.range n,
          ((law (StageClock.stageOf N i) : Measure T) {τ | x ≤ (size τ : ℝ)}).toReal
        ≤ ∑ _i ∈ Finset.range n, ℓ / x := Finset.sum_le_sum fun i hi =>
          toReal_measure_le_div size _ hx hℓ (hsize i (Finset.mem_range.1 hi))
      _ = n * ℓ / x := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc]
  have hs4 : ∑ i ∈ Finset.range n,
      ((law (StageClock.stageOf N i) : Measure T) {τ | τ ∉ S ∧ m < size τ}).toReal ≤
        n * ε := by
    calc ∑ i ∈ Finset.range n,
          ((law (StageClock.stageOf N i) : Measure T) {τ | τ ∉ S ∧ m < size τ}).toReal
        ≤ ∑ _i ∈ Finset.range n, ε := Finset.sum_le_sum fun i hi => by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail i (Finset.mem_range.1 hi))
          rwa [ENNReal.toReal_ofReal hε] at this
      _ = n * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- **`E U(n) ≤ 2√(nℓ)`.** If the size is injective and at least one on every outcome, and the stage
laws of the first `n` draws of a staged run have expected size at most `ℓ` with `ℓ > 0`, the
expected distinct count of the first `n` draws is at most `2√(nℓ)`. -/
theorem integral_distinctCountUpto_le_two_sqrt (size : T → ℕ) (hinj : Function.Injective size)
    (hpos : ∀ τ, 1 ≤ size τ) (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (n : ℕ) {ℓ : ℝ}
    (hℓ : 0 < ℓ)
    (hsize : ∀ i < n, ∫⁻ τ, (size τ : ℝ≥0∞) ∂(law (StageClock.stageOf N i) : Measure T) ≤
      ENNReal.ofReal ℓ) :
    ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N law ≤
      2 * Real.sqrt (n * ℓ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := StageClock.integral_distinctCountUpto_le N law 0
    simpa using this
  have hnℓ : 0 < (n : ℝ) * ℓ := mul_pos (Nat.cast_pos.2 hn) hℓ
  have hx : 0 < Real.sqrt (n * ℓ) := Real.sqrt_pos.2 hnℓ
  have hempty : {τ : T | τ ∉ (Set.univ : Set T) ∧ size τ ≤ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun τ h => h.1 (Set.mem_univ τ)
  have h := integral_distinctCountUpto_le_sizeCut size Set.univ (hinj.injOn)
    (fun τ _ => hpos τ) 0 (by rw [hempty]; exact Set.finite_empty) N law n hx hℓ.le le_rfl
    hsize (fun i _ => by
      rw [show {τ : T | τ ∉ (Set.univ : Set T) ∧ 0 < size τ} = ∅ from
        Set.eq_empty_of_forall_notMem fun τ h => h.1 (Set.mem_univ τ), measure_empty]
      exact bot_le)
  rw [hempty, Set.ncard_empty, Nat.cast_zero, add_zero, mul_zero, add_zero] at h
  have hdiv : (n : ℝ) * ℓ / Real.sqrt (n * ℓ) = Real.sqrt (n * ℓ) := Real.div_sqrt
  rw [mul_div_assoc] at h
  rw [← mul_div_assoc, hdiv] at h
  linarith

/-- **A bound forced on every common upper bound is met by one of the values.** If, for every
`ℓ ≥ 0` bounding the values `f i` (`i < n`, `n ≥ 1`) from above, `t ≤ ℓ`, then some `f i` is at
least `t`. -/
theorem exists_ofReal_le_of_forall_le {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ≥0∞) {t : ℝ}
    (h : ∀ ℓ : ℝ, 0 ≤ ℓ → (∀ i < n, f i ≤ ENNReal.ofReal ℓ) → t ≤ ℓ) :
    ∃ i < n, ENNReal.ofReal t ≤ f i := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.range n) f
    ⟨0, Finset.mem_range.2 hn⟩
  refine ⟨k, Finset.mem_range.1 hk, ?_⟩
  by_cases htop : f k = ⊤
  · rw [htop]; exact le_top
  · have hall : ∀ i < n, f i ≤ ENNReal.ofReal (f k).toReal := fun i hi => by
      rw [ENNReal.ofReal_toReal htop]
      exact hmax i (Finset.mem_range.2 hi)
    have ht := h _ ENNReal.toReal_nonneg hall
    calc ENNReal.ofReal t ≤ ENNReal.ofReal (f k).toReal := ENNReal.ofReal_le_ofReal ht
      _ = f k := ENNReal.ofReal_toReal htop

end SizeCutDiscovery

namespace Skeleton

open SizeCutDiscovery

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The expected size is at least one** on a grammar, under any probability law on
the derivations from a rule. -/
theorem one_le_lintegral_nodeCount {s : V} (q : Measure (G.Derivation s))
    [IsProbabilityMeasure q] : 1 ≤ ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂q := by
  calc (1 : ℝ≥0∞) = ∫⁻ _τ, 1 ∂q := by rw [lintegral_const, measure_univ, one_mul]
    _ ≤ ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂q := lintegral_mono fun τ =>
        Nat.one_le_cast.2 (one_le_nodeCount τ)

/-- **At most one derivation of each size from `s` makes the size injective** on the derivations
from `s`. -/
theorem nodeCount_injective_of_exactCount_le_one {s : V}
    (hone : ∀ n : ℕ, DerivationSizeCount.exactCount G s n ≤ 1) :
    Function.Injective (DerivationLaw.nodeCount : G.Derivation s → ℕ) := by
  intro τ τ' h
  have hsub : Subsingleton {σ : G.Derivation s // DerivationLaw.nodeCount σ =
      DerivationLaw.nodeCount τ} :=
    (Finite.card_le_one_iff_subsingleton).1 (hone _)
  exact congrArg Subtype.val
    (hsub.elim ⟨τ, rfl⟩ ⟨τ', h.symm⟩)

/-- **The one-derivation-per-size witness.** On a skeleton with at most one derivation of each size
(node count) from `s`: pathwise the distinct count `U(n)` of the first `n` draws `ω_i` is at most `x
+ #{i < n : x ≤ |ω_i|}` for every `x ≥ 0`; under every staged run whose stage laws in use have
expected size at most `ℓ`, `E U(n) ≤ 2√(nℓ)`; and, the grammar productive, along the sweep
`CappedRamp.stageLaws` at every ratio cap and over every repeat measure, at a proper, strictly
positive, subcritical base with a cyclic component reachable from `s`, with a budget `δ ∈ (0, 1)`
and a tolerance `η > 0`, at every checkpoint `N_{j+1}` some stage law used by then has expected size
at least `(1 − δ)² N_{j+1}/4`.

Kept, though the proof does not read it: that the checkpoints have slack, in the second clause. A
staged run is read on a clock with slack, here as in the third clause. -/
theorem one_size_witness [DecidableEq V] (s : V)
    (hone : ∀ n : ℕ, DerivationSizeCount.exactCount G s n ≤ 1) :
    (∀ (n : ℕ) (ω : ℕ → G.Derivation s) (x : ℝ), 0 ≤ x →
      ProbabilityTheory.Occupancy.distinctCountUpto n ω ≤
        x + (((Finset.range n).filter
          fun i => x ≤ (DerivationLaw.nodeCount (ω i) : ℝ)).card : ℝ)) ∧
    (∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ →
      ∀ (law : ℕ → ProbabilityMeasure (G.Derivation s)) (n : ℕ) (ℓ : ℝ),
        (∀ i < n, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(law (StageClock.stageOf N i) : Measure (G.Derivation s)) ≤
          ENNReal.ofReal ℓ) →
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N law ≤
          2 * Real.sqrt (n * ℓ)) ∧
    (G.Productive → ∀ (P : G.ProdFun) (hPp : G.IsProperLaw P), G.IsPositiveLaw P →
      G.IsSubcriticalLaw P →
      ∀ Pm : ProbabilityMeasure (G.Derivation s),
        (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s →
      ¬ Condensation.IsAcyclicBelow G s →
      ∀ (C : CappedRamp.RatioCap.{0} (G.Derivation s)) (R : RepeatMeasure (G.Derivation s)),
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), StageClock.IsSlackCheckpoints N σ → ∀ j : ℕ,
        ∃ i < N (j + 1), ENNReal.ofReal ((1 - δ) ^ 2 * N (j + 1) / 4) ≤
          ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N
              (StageClock.stageOf N i) : Measure (G.Derivation s))) := by
  have hinj := nodeCount_injective_of_exactCount_le_one hone
  have hpos : ∀ τ : G.Derivation s, 1 ≤ DerivationLaw.nodeCount τ :=
    fun τ => one_le_nodeCount τ
  -- the expected bound, at every run
  have hexp : ∀ (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure (G.Derivation s)) (n : ℕ) (ℓ : ℝ),
      (∀ i < n, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂(law (StageClock.stageOf N i) : Measure (G.Derivation s)) ≤
        ENNReal.ofReal ℓ) →
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂StageClock.sweepMeasure N law ≤
        2 * Real.sqrt (n * ℓ) := by
    intro N law n ℓ hℓ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := StageClock.integral_distinctCountUpto_le N law 0
      simpa using this
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ℓ :=
      (one_le_lintegral_nodeCount _).trans (hℓ 0 hn)
    have hℓpos : 0 < ℓ := by
      have := ENNReal.one_le_ofReal.1 h1
      linarith
    exact integral_distinctCountUpto_le_two_sqrt _ hinj hpos N law n hℓpos hℓ
  refine ⟨fun n ω x hx => ?_, fun N _ _ law n ℓ hℓ => hexp N law n ℓ hℓ, ?_⟩
  · have h := distinctCountUpto_le_sizeCut DerivationLaw.nodeCount Set.univ hinj.injOn
      (fun τ _ => hpos τ) 0
      (by
        rw [show {τ : G.Derivation s | τ ∉ (Set.univ : Set _) ∧
          DerivationLaw.nodeCount τ ≤ 0} = ∅ from
          Set.eq_empty_of_forall_notMem fun τ h => h.1 (Set.mem_univ τ)]
        exact Set.finite_empty) n ω hx
    have hF : ((Finset.range n).filter fun i => ω i ∉ (Set.univ : Set (G.Derivation s)) ∧
        0 < DerivationLaw.nodeCount (ω i)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ h => h.1 (Set.mem_univ _)
    rw [show {τ : G.Derivation s | τ ∉ (Set.univ : Set _) ∧
        DerivationLaw.nodeCount τ ≤ 0} = ∅ from
        Set.eq_empty_of_forall_notMem fun τ h => h.1 (Set.mem_univ τ), hF] at h
    simpa using h
  · intro hG P hPp hPpos hPsub Pm hPm hcyc C R δ hδ hδ1 η hη N σ hN j
    have hrate := (CappedRamp.stageLaws_discovery_rate_of_derivations hG hPp hPpos hPsub C Pm hPm
      R hcyc hN hδ hδ1 hη).1 j
    have hNpos : 0 < N (j + 1) := hN.one_le (j + 1)
    refine exists_ofReal_le_of_forall_le hNpos _ fun ℓ hℓ hall => ?_
    have hU := hexp N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N)
      (N (j + 1)) ℓ hall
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

end Skeleton

end PricedGrammars
