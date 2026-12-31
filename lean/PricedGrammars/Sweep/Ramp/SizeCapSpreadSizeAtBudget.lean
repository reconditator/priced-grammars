/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapSpreadSize
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor
import PricedGrammars.Sweep.Ramp.RampSweepBaseFacts
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.Ramp.SizeCapSizeFloor
import PricedGrammars.Sweep.Ramp.SizeCapSpreadSizeCost
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StagePart

/-!
# The cost of the sweep at the budget itself

`PricedGrammars.Sweep.Ramp.SizeCapSpreadSizeCost` bounds the expected size of a stage law from below
by the spread size `sps_{δ'}` of the base at shares `δ' > δ`, and from above by `sps_h` at shares
`h ≤ δ` over the gradient bound. Here the bound from below is read at the budget itself. A stage may
put on its heavy derivations more than the share `δ` of its draws, since the first draw of each is
new; at most `X` derivations are heavier than `1/X`, so among `m` draws the excess is at most `X/m`.
For `X` of the order of `√m` the excess is moved to one size of small mass, where every derivation
stays light, and the move costs a bounded expected size. So the expected size of the sweep at draw
`i` is at least `sps_δ(√i/2)` up to a constant. At a gradient bound of one the bound from above is
at the same share `δ`, at a count proportional to the square of the number of draws. A logarithm
does not see the square: the cost is logarithmic if and only if `sps_δ` is.

## Main results

* `PricedGrammars.CappedRamp.spreadSize_le_add_of_excess` — an excess `t ≤ 1/(2X)` of the heavy
  share is bought at a bounded expected size;
  `PricedGrammars.CappedRamp.exists_size_measure_le` — a size of small mass.
* `PricedGrammars.CappedRamp.sub_mul_heavy_le_mul_stagePart` — at every repeat measure a stage
  charges its heavy outcomes, all but `X` draws.
* `PricedGrammars.CappedRamp.IsBudgetedSweep.eventually_spreadSize_div_le`,
  `PricedGrammars.Skeleton.ratioCap_stageLaws_size_ge_spreadSize_div` — the bound from below at the
  share `δ/L`, at a repeat measure that charges the heavy outcomes at rate `L ≥ 1`.
* `PricedGrammars.Skeleton.ratioCap_stageLaws_size_ge_spreadSize_budget` — the bound from below at
  the share `δ`, at every repeat measure.
* `PricedGrammars.Skeleton.ratioCap_sweep_log_iff_spreadSize_le_log` — at a gradient bound of one,
  logarithmic cost if and only if `sps_δ` is at most logarithmic.

## Modeling decisions

* **The rate** `L` enters as an inequality on the stage part of the repeat measure against every
  history of probability laws; every repeat measure has the rate `1`
  (`PricedGrammars.CappedRamp.sub_mul_heavy_le_mul_stagePart`).
* **Admissible grammars and bases** are as in `PricedGrammars.Sweep.Ramp.SizeCapSpreadSizeCost`.

## Scope

* The two bounds at the share `δ` are at counts of the order of the square root and of the square of
  the number of draws: at a gradient bound of one they decide whether the cost is logarithmic
  (`PricedGrammars.Skeleton.ratioCap_sweep_log_iff_spreadSize_le_log`), and they do not fix the
  exponent of a cost that is a power of the count.
* The bound from below holds for all large draws, with a threshold that depends on the clock.

## Tags

budgeted sweep, repeat measure, expected size, heavy derivation, logarithmic cost, budget
-/

@[expose] public section

open Filter MeasureTheory

open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **Some size of small mass.** For `X > 0` and `ℓ > 0`, among the sizes `n₀ + k·ℓ`, `k ≤ 2X`, a
probability law gives one a mass at most `1/(2X)`. -/
theorem exists_size_measure_le (Q : Measure T) [IsProbabilityMeasure Q] (sz : T → ℕ) (n₀ : ℕ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {X : ℝ} (hX : 0 < X) :
    ∃ k : ℕ, (k : ℝ) ≤ 2 * X ∧ Q (sz ⁻¹' {n₀ + k * ℓ}) ≤ ENNReal.ofReal (1 / (2 * X)) := by
  by_contra! hcon
  set K : ℕ := ⌊2 * X⌋₊ with hK
  have hle : ∀ k ∈ Finset.range (K + 1), (k : ℝ) ≤ 2 * X := fun k hk =>
    (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans
      (Nat.floor_le (by positivity))
  have hup : ∑ k ∈ Finset.range (K + 1), Q (sz ⁻¹' {n₀ + k * ℓ}) ≤ 1 := by
    rw [← measure_biUnion_finset (fun k _ k' _ hkk => ?_) fun k _ => MeasurableSet.of_discrete]
    · exact prob_le_one
    · refine Set.disjoint_left.2 fun τ h1 h2 => hkk ?_
      have h3 : n₀ + k * ℓ = n₀ + k' * ℓ := (show sz τ = _ from h1).symm.trans h2
      exact Nat.eq_of_mul_eq_mul_right hℓ (by omega)
  have hlow : ∑ _k ∈ Finset.range (K + 1), ENNReal.ofReal (1 / (2 * X)) ≤ 1 :=
    (Finset.sum_le_sum fun k hk => (hcon k (hle k hk)).le).trans hup
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_one, mul_one_div,
    div_le_one (by positivity)] at hlow
  have h1 := Nat.lt_floor_add_one (2 * X)
  rw [← hK] at h1
  push_cast at hlow
  linarith

/-- **A small excess of the heavy share is bought at bounded size.** Let the base be a probability
law and `Q` a law of its size family whose outcomes heavier than `1/X` carry the share `y`, let
`0 ≤ t ≤ 1/(2X)`, `X ≥ 1`, with `(1 − t) y ≤ h`, and let the sizes `n₀ + k·ℓ`, `ℓ > 0`, have
positive base mass. Then the spread size `sps_h(X)` of the base is at most the expected size of `Q`
plus `n₀ + 2ℓ`: the share `t` goes to one size to which `Q` gives mass at most `1/(2X)`, where every
outcome stays light. -/
theorem spreadSize_le_add_of_excess (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ)
    {Q : Measure T} (hQ : IsMember P sz Q) {n₀ ℓ : ℕ} (hℓ : 0 < ℓ)
    (hsizes : ∀ k : ℕ, P (sz ⁻¹' {n₀ + k * ℓ}) ≠ 0) {h X t : ℝ} (hX : 1 ≤ X) (ht0 : 0 ≤ t)
    (htX : t ≤ 1 / (2 * X))
    (hy : (1 - t) * (Q {τ | 1 < ENNReal.ofReal X * Q {τ}}).toReal ≤ h) :
    spreadSize P sz h X ≤ ∫⁻ τ, (sz τ : ℝ≥0∞) ∂Q + (n₀ + 2 * ℓ : ℕ) := by
  have := hQ.isProbabilityMeasure
  have hX0 : 0 < X := by linarith
  have ht1 : t < 1 := htX.trans_lt (by rw [div_lt_one (by positivity)]; linarith)
  obtain ⟨k, hk, hkQ⟩ := exists_size_measure_le Q sz n₀ hℓ hX0
  set n := n₀ + k * ℓ with hn
  set S : Set T := sz ⁻¹' {n} with hS
  have hε1 : ENNReal.ofReal t < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ht1
  have hpn : P S ≠ 0 := hsizes k
  obtain ⟨Q', hQ', hpt⟩ := exists_isMember_mix P sz hQ hpn hε1
  have := hQ'.isProbabilityMeasure
  have h1t : (1 : ℝ≥0∞) - ENNReal.ofReal t = ENNReal.ofReal (1 - t) := by
    rw [ENNReal.ofReal_sub 1 ht0, ENNReal.ofReal_one]
  have hcond : ∑' τ, (P S)⁻¹ * S.indicator (fun τ => P {τ}) τ = 1 := by
    rw [ENNReal.tsum_mul_left, Measure.tsum_indicator_apply_singleton _ S MeasurableSet.of_discrete,
      ENNReal.inv_mul_cancel hpn (measure_ne_top _ _)]
  refine (spreadSize_le hQ' ?_).trans ?_
  · -- the heavy outcomes of the mixture are heavy for `Q`, and avoid the chosen size
    set H : Set T := {τ | 1 < ENNReal.ofReal X * Q {τ}} with hH
    have hoff : ∀ τ, τ ∉ S → Q' {τ} = ENNReal.ofReal (1 - t) * Q {τ} := fun τ hτ => by
      rw [hpt τ, Set.indicator_of_notMem hτ, mul_zero, mul_zero, add_zero, h1t]
    have hon : ∀ τ, τ ∈ S → ENNReal.ofReal X * Q' {τ} ≤ 1 := fun τ hτ => by
      have h1 : Q' {τ} ≤ ENNReal.ofReal (1 / (2 * X)) + ENNReal.ofReal (1 / (2 * X)) := by
        rw [hpt τ]
        refine add_le_add ((mul_le_of_le_one_left' tsub_le_self).trans
          ((measure_mono (Set.singleton_subset_iff.2 hτ)).trans hkQ)) ?_
        exact (mul_le_of_le_one_right' ((ENNReal.le_tsum τ).trans hcond.le)).trans
          (ENNReal.ofReal_le_ofReal htX)
      calc _ ≤ ENNReal.ofReal X *
            (ENNReal.ofReal (1 / (2 * X)) + ENNReal.ofReal (1 / (2 * X))) := by gcongr
        _ = 1 := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hX0.le,
              ← ENNReal.ofReal_one]
            congr 1
            field_simp
            norm_num
    have hle : Q' {τ | 1 < ENNReal.ofReal X * Q' {τ}} ≤ ENNReal.ofReal (1 - t) * Q H := by
      rw [← Measure.tsum_indicator_apply_singleton Q' _ MeasurableSet.of_discrete,
        ← Measure.tsum_indicator_apply_singleton Q H MeasurableSet.of_discrete,
        ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun τ => ?_
      by_cases hτ : 1 < ENNReal.ofReal X * Q' {τ}
      · have hτS : τ ∉ S := fun h => absurd hτ (not_lt.2 (hon τ h))
        have hτH : τ ∈ H := hτ.trans_le (by
          rw [hoff τ hτS]
          gcongr
          exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith)))
        rw [Set.indicator_of_mem (show τ ∈ {τ | 1 < ENNReal.ofReal X * Q' {τ}} from hτ),
          Set.indicator_of_mem hτH, hoff τ hτS]
      · rw [Set.indicator_of_notMem (show τ ∉ {τ | 1 < ENNReal.ofReal X * Q' {τ}} from hτ)]
        exact zero_le
    refine hle.trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q H), ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal hy
  · have htn : t * n ≤ (n₀ + 2 * ℓ : ℕ) := by
      have h1 : t * k ≤ 1 := by
        calc t * k ≤ 1 / (2 * X) * (2 * X) := by gcongr
          _ = 1 := by field_simp
      have h2 : t * n₀ ≤ n₀ := mul_le_of_le_one_left (Nat.cast_nonneg _) ht1.le
      have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) ℓ)
      have h4 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      rw [hn]
      push_cast
      nlinarith
    rw [lintegral_countable', lintegral_countable']
    calc ∑' τ, (sz τ : ℝ≥0∞) * Q' {τ}
        ≤ ∑' τ, ((sz τ : ℝ≥0∞) * Q {τ} + ENNReal.ofReal t * n * ((P S)⁻¹ *
            S.indicator (fun τ => P {τ}) τ)) := ENNReal.tsum_le_tsum fun τ => by
          rw [hpt τ, mul_add]
          refine add_le_add (mul_le_mul' le_rfl (mul_le_of_le_one_left' tsub_le_self)) ?_
          by_cases hτ : τ ∈ S
          · rw [show sz τ = n from hτ]
            exact le_of_eq (by ring)
          · rw [Set.indicator_of_notMem hτ]; simp
      _ = ∑' τ, (sz τ : ℝ≥0∞) * Q {τ} + ENNReal.ofReal (t * n) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hcond, mul_one, ENNReal.ofReal_mul ht0,
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal htn

/-- **A stage charges its heavy outcomes, all but the first draw of each.** At every repeat measure,
`m` draws from a probability law `Q` against any history of probability laws have stage part times
`m` at least `(m − X) y`, `y` the mass `Q` puts on its outcomes heavier than `1/X`, `X ≥ 0`. -/
theorem sub_mul_heavy_le_mul_stagePart (R : RepeatMeasure T) {κ : Type*} {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) (Q : Measure T)
    [IsProbabilityMeasure Q] {X : ℝ} (hX0 : 0 ≤ X) :
    (m - X) * (Q {τ | 1 < ENNReal.ofReal X * Q {τ}}).toReal ≤ m * R.stagePart F m Q := by
  classical
  have hsp := R.sub_expectedDistinct_single_le_mul_stagePart hF Q m
  set ν : ℝ := (DrawFamily.single Q m).expectedDistinct.toReal with hν
  set H : Set T := {τ | 1 < ENNReal.ofReal X * Q {τ}} with hH
  set y : ℝ := (Q H).toReal with hy
  have hy1 : y ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hfew : ∑' τ, {τ | τ ∉ Hᶜ ∧ (0 : ℕ) < 1}.indicator (fun _ => (1 : ℝ≥0∞)) τ ≤
      ENNReal.ofReal X * Q H := by
    rw [← Measure.tsum_indicator_apply_singleton Q H MeasurableSet.of_discrete,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    by_cases hτ : τ ∈ H
    · rw [Set.indicator_of_mem (by simpa using hτ), Set.indicator_of_mem hτ]
      exact (show 1 < ENNReal.ofReal X * Q {τ} from hτ).le
    · rw [Set.indicator_of_notMem (by simpa using hτ)]; exact zero_le
  have hνle : ν ≤ m * (1 - y) + X * y := by
    have h1 : (DrawFamily.single Q m).expectedDistinct ≤
        (m : ℝ≥0∞) * Q Hᶜ + ENNReal.ofReal X * Q H := by
      refine (RepeatPenalty.expectedDistinct_single_le_measure_add Q (fun _ => 0) m le_rfl
        Hᶜ).trans ?_
      simp only [Nat.cast_zero, lintegral_zero, mul_zero, ENNReal.zero_div, add_zero]
      gcongr
    have h2 : Q Hᶜ = ENNReal.ofReal (1 - y) := by
      rw [prob_compl_eq_one_sub MeasurableSet.of_discrete, ENNReal.ofReal_sub 1 hy0,
        ENNReal.ofReal_one, hy, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [h2, ← ENNReal.ofReal_toReal (measure_ne_top Q H), ← hy, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hX0,
      ← ENNReal.ofReal_add (by have := sub_nonneg.2 hy1; positivity) (by positivity)] at h1
    exact ENNReal.toReal_le_of_le_ofReal (by have := sub_nonneg.2 hy1; positivity) h1
  linarith

namespace IsBudgetedSweep

variable {C : RatioCap.{0} T} {P : ProbabilityMeasure T} {sz : T → ℕ} {R : RepeatMeasure T}
  {δ η : ℝ} {N : ℕ → ℕ} {law : ℕ → ProbabilityMeasure T}

/-- **The expected size of the sweep from below, at the budget over the rate of the heavy
outcomes.** Let `L ≥ 1` and let a stage of `m` draws from a probability law `Q` have stage part
times `m` at least `L (m − L X) y`, `y` the mass `Q` puts on its outcomes heavier than `1/X`,
against every history of probability laws and for every `X ≥ 0`. In a budgeted sweep at a ratio cap
on a slack clock at a budget `δ < 1`, the law of the draw of index `i` has, for all large `i`,
expected size at least `sps_{δ/L}(√(i/L)/2) − (n₀ + 2ℓ)`, `sps` the spread size of the base, where
the sizes `n₀ + k·ℓ`, `ℓ > 0`, have positive base mass. The base has an exponential moment of the
size, and at most exponentially many outcomes below a size. -/
theorem eventually_spreadSize_div_le (hsw : IsBudgetedSweep C P sz R δ η N law) {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (hδ1 : δ < 1) {t M : ℝ} (ht : 0 < t)
    (hM : ∫⁻ τ, ENNReal.ofReal (Real.exp (t * sz τ)) ∂(P : Measure T) ≤ ENNReal.ofReal M)
    {c d : ℝ} (hcount : ∀ K : ℕ, ∑' τ, {τ | sz τ < K}.indicator (fun _ => (1 : ℝ≥0∞)) τ ≤
      ENNReal.ofReal (Real.exp (c * K + d))) {n₀ ℓ : ℕ} (hℓ : 0 < ℓ)
    (hsizes : ∀ k : ℕ, (P : Measure T) (sz ⁻¹' {n₀ + k * ℓ}) ≠ 0) {L : ℝ} (hL : 1 ≤ L)
    (hrate : ∀ {ι : Type} (F : DrawFamily T ι),
      (∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) → ∀ (m : ℕ) (Q : Measure T),
        IsProbabilityMeasure Q → ∀ X : ℝ, 0 ≤ X →
          L * (m - L * X) * (Q {τ | 1 < ENNReal.ofReal X * Q {τ}}).toReal ≤
            m * R.stagePart F m Q) :
    ∀ᶠ i : ℕ in atTop, spreadSize (P : Measure T) sz (δ / L) (√(i / L) / 2) ≤
      ∫⁻ τ, (sz τ : ℝ≥0∞) ∂(law (stageOf N i) : Measure T) + (n₀ + 2 * ℓ : ℕ) := by
  obtain ⟨j₀, hj₀⟩ := hsw.eventually_stageStrength_pos hN hδ1 ht hM hcount
  filter_upwards [eventually_ge_atTop (N (j₀ + 1) + 1), eventually_ge_atTop ⌈4 * L⌉₊]
    with i hi hiL
  obtain ⟨k, hk⟩ : ∃ k, stageOf N i = k + 1 := by
    refine ⟨stageOf N i - 1, ?_⟩
    have : stageOf N i ≠ 0 := fun h => by
      have := hN.stageOf_eq_zero_iff.1 h
      have : N 1 ≤ N (j₀ + 1) := hN.strictMono.monotone (by omega)
      omega
    omega
  obtain ⟨hki1, hki2⟩ := hN.stageOf_eq_succ_iff.1 hk
  have hkj : j₀ ≤ k := by
    by_contra hlt
    push Not at hlt
    have : N (k + 2) ≤ N (j₀ + 1) := hN.strictMono.monotone (by omega)
    omega
  rw [hk]
  have hT1 := (hsw.total_succ_facts hN k).2 (hj₀ k hkj)
  have hT2 := (hsw.total_succ_facts hN (k + 1)).1
  have hadd := Ramp.total_earlierStages_succ_eq_add hN R law (k + 1)
  obtain ⟨hmS, hm2, -⟩ := RepeatPenalty.stageDrawCount_succ_facts hN k
  set m : ℕ := stageDrawCount N (N (k + 1 + 1)) (k + 1) with hm
  set Q : Measure T := (law (k + 1) : Measure T) with hQd
  have hst : m * R.stagePart (earlierStages N law (k + 1)) m Q ≤ δ * m := by
    have : δ * (N (k + 1 + 1) : ℝ) = δ * N (k + 1) + δ * m := by rw [hmS]; ring
    linarith
  have hireal : (i : ℝ) < N (k + 1 + 1) := by exact_mod_cast hki2
  have hmi : (i : ℝ) < 2 * m := by linarith
  have hL0 : 0 < L := by linarith
  have hi4 : 4 * L ≤ i := (Nat.le_ceil _).trans (by exact_mod_cast hiL)
  have hmpos : (0 : ℝ) < m := by linarith
  set X : ℝ := √(i / L) / 2 with hXd
  have hXsq : 4 * L * X ^ 2 = i := by
    rw [hXd, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hX1 : 1 ≤ X := by
    rw [hXd, le_div_iff₀ two_pos, one_mul]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hL0]
    linarith
  have hX0 : 0 < X := by linarith
  have key := (hrate (earlierStages N law (k + 1))
    (fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law (k + 1) i)
    m Q inferInstance X
    hX0.le).trans hst
  refine spreadSize_le_add_of_excess (P : Measure T) sz (hsw.isMember (k + 1)).of_truncatedSize hℓ
    hsizes (t := L * X / m) hX1 (by positivity) ?_ ?_
  · rw [div_le_div_iff₀ hmpos (by positivity)]
    nlinarith
  · set y : ℝ := (Q {τ | 1 < ENNReal.ofReal X * Q {τ}}).toReal with hy
    rw [le_div_iff₀ hL0]
    have h1 : (1 - L * X / m) * y * L = L * (m - L * X) * y / m := by field_simp
    rw [h1, div_le_iff₀ hmpos]
    exact key

end IsBudgetedSweep

end CappedRamp

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock CappedRamp Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {P : G.ProdFun}

/-- **The expected size of the sweep from below, at a repeat measure that charges the heavy
derivations at rate `L`.** On a productive grammar, at proper, strictly positive, subcritical rows
with a cyclic component reachable from `s`, there is a number `D` such that, for every `L ≥ 1`, at
every repeat measure whose stage of `m` draws from a probability law `Q` has stage part times `m` at
least `L (m − L X) y` (`y` the mass `Q` puts on its derivations heavier than `1/X`) against every
history of probability laws and for every `X ≥ 0`, every ratio cap, every budget `0 < δ < 1`, every
tolerance `η > 0` and on every slack clock, the law of the draw of index `i` has expected size at
least `sps_{δ/L}(√(i/L)/2) − D`, `sps` the spread size of the base, for all large `i`. -/
theorem ratioCap_stageLaws_size_ge_spreadSize_div (hG : G.Productive)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) :
    ∃ D : ℕ, ∀ (C : CappedRamp.RatioCap.{0} (G.Derivation s))
      (R : RepeatMeasure (G.Derivation s)) (L : ℝ), 1 ≤ L →
      (∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι),
        (∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) →
        ∀ (m : ℕ) (Q : Measure (G.Derivation s)), IsProbabilityMeasure Q → ∀ X : ℝ, 0 ≤ X →
          L * (m - L * X) * (Q {τ | 1 < ENNReal.ofReal X * Q {τ}}).toReal ≤
            m * R.stagePart F m Q) →
      ∀ δ η : ℝ, 0 < δ → δ < 1 → 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ᶠ i : ℕ in atTop,
        spreadSize (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount (δ / L)
            (√(i / L) / 2) ≤
          ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) + D := by
  obtain ⟨hP, -, -, t, M, ht, -, hM⟩ := ramp_sweep_base_facts hG hPp hPpos hPsub Pm hPm hcyc
  obtain ⟨c, d, -, hcount⟩ := tsum_indicator_nodeCount_lt_le_exp hPp hPpos hPsub s
  obtain ⟨n₀, ℓ, hℓ, hsizes⟩ := exists_size_progression hG hcyc
  have hsz : ∀ k : ℕ, (Pm : Measure (G.Derivation s))
      (DerivationLaw.nodeCount ⁻¹' {n₀ + k * ℓ}) ≠ 0 := fun k => by
    obtain ⟨τ, hτ⟩ := hsizes k
    exact fun h0 => hP τ (measure_mono_null (Set.singleton_subset_iff.2 hτ) h0)
  exact ⟨n₀ + 2 * ℓ, fun C R L hL hrate δ η hδ hδ1 hη N σ hN =>
    (ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ
      hη).eventually_spreadSize_div_le hN hδ1 ht hM hcount hℓ hsz hL hrate⟩

/-- **The expected size of the sweep from below, at the budget itself.** On a productive grammar, at
proper, strictly positive, subcritical rows with a cyclic component reachable from `s`, there is a
number `D` such that at every ratio cap, every repeat measure, every budget `0 < δ < 1`, every
tolerance `η > 0` and on every slack clock the law of the draw of index `i` has expected size at
least `sps_δ(√i/2) − D`, `sps` the spread size of the base, for all large `i`. The share is the
budget, with no margin. -/
theorem ratioCap_stageLaws_size_ge_spreadSize_budget (hG : G.Productive)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) :
    ∃ D : ℕ, ∀ (C : CappedRamp.RatioCap.{0} (G.Derivation s))
      (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ), 0 < δ → δ < 1 → 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ᶠ i : ℕ in atTop,
        spreadSize (Pm : Measure (G.Derivation s)) DerivationLaw.nodeCount δ (√i / 2) ≤
          ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
              Measure (G.Derivation s)) + D := by
  obtain ⟨D, hD⟩ := ratioCap_stageLaws_size_ge_spreadSize_div hG hPp hPpos hPsub Pm hPm hcyc
  refine ⟨D, fun C R δ η hδ hδ1 hη N σ hN => ?_⟩
  simpa only [div_one] using hD C R 1 le_rfl (fun F hF m Q hQ X hX => by
    simpa only [one_mul] using sub_mul_heavy_le_mul_stagePart R hF m Q hX) δ η hδ hδ1 hη N σ hN

/-- **The cost is logarithmic exactly where the spread size at the budget is.** On a productive
grammar, at proper, strictly positive, subcritical rows with a cyclic component reachable from `s`,
at every ratio cap, a repeat measure whose gradient bound is at most one at every history and stage
(the exact measure is one), a budget `0 < δ < 1`, a tolerance `η > 0` and on every slack clock: the
expected size of the law of the draw of index `i` is at most a multiple of `ln i` for all large `i`
if and only if `sps_δ(X) ≤ a ln X + b` for some `a`, `b` and every `X ≥ 1`. -/
theorem ratioCap_sweep_log_iff_spreadSize_le_log (hG : G.Productive)
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (hcyc : ¬ IsAcyclicBelow G s) (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (R : RepeatMeasure (G.Derivation s))
    (hΛ : ∀ {ι : Type} (F : DrawFamily (G.Derivation s) ι) (m : ℕ), R.bound F m ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) :
    (∃ A : ℝ, ∀ᶠ i : ℕ in atTop, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
      ∂(CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N (stageOf N i) :
        Measure (G.Derivation s)) ≤ ENNReal.ofReal (A * Real.log i)) ↔
    ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → spreadSize (Pm : Measure (G.Derivation s))
      DerivationLaw.nodeCount δ X ≤ ENNReal.ofReal (a * Real.log X + b) := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨D, hD⟩ := ratioCap_stageLaws_size_ge_spreadSize_budget hG hPp hPpos hPsub Pm hPm hcyc
    obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hA.and (hD C R δ η hδ hδ1 hη N σ hN))
    refine ⟨2 * |A|, |A| * Real.log (4 + 1 + i₀ + 1) + D, fun X hX => ?_⟩
    set i : ℕ := ⌈4 * X ^ 2⌉₊ + i₀ + 1 with hi
    obtain ⟨h1, h2⟩ := hi₀ i (by omega)
    have hc4 : ((⌈4 * X ^ 2⌉₊ : ℕ) : ℝ) ≤ i := by exact_mod_cast (by omega : ⌈4 * X ^ 2⌉₊ ≤ i)
    have hiX : X ≤ √i / 2 := by
      rw [le_div_iff₀ two_pos]
      refine Real.le_sqrt_of_sq_le ?_
      have := Nat.le_ceil (4 * X ^ 2)
      nlinarith
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
    have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX
    have hile : (i : ℝ) ≤ X ^ 2 * (4 + 1 + i₀ + 1) := by
      have h3 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * X ^ 2)).le
      have h5 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
      rw [hi]
      push_cast
      nlinarith
    have hlogi : A * Real.log i ≤ |A| * (2 * Real.log X + Real.log (4 + 1 + i₀ + 1)) :=
      calc A * Real.log i ≤ |A| * Real.log i :=
            mul_le_mul_of_nonneg_right (le_abs_self A) (Real.log_nonneg hi1)
        _ ≤ |A| * Real.log (X ^ 2 * (4 + 1 + i₀ + 1)) := by gcongr
        _ = _ := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast
            ring
    have hpos : 0 ≤ |A| * (2 * Real.log X + Real.log (4 + 1 + i₀ + 1)) := by
      have h3 := Real.log_nonneg hX
      have h4 : 0 ≤ Real.log (4 + 1 + (i₀ : ℝ) + 1) :=
        Real.log_nonneg (by have : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _; linarith)
      positivity
    refine (spreadSize_mono _ _ le_rfl hiX).trans (h2.trans ?_)
    calc _ ≤ ENNReal.ofReal (|A| * (2 * Real.log X + Real.log (4 + 1 + i₀ + 1))) +
          ENNReal.ofReal D := by
          rw [ENNReal.ofReal_natCast]
          gcongr
          exact h1.trans (ENNReal.ofReal_le_ofReal hlogi)
      _ = _ := by
          rw [← ENNReal.ofReal_add hpos (Nat.cast_nonneg _)]
          congr 1
          ring
  · intro hlog
    obtain ⟨⟨C₀, hC₀, h⟩, -⟩ := ratioCap_sweep_cost_of_spreadSize_le_log hG hPp hPpos hPsub Pm hPm
      hcyc C R hΛ hδ hδ1 hδ.le (by rw [mul_one]) hη hlog
    refine ⟨2 * C₀, ?_⟩
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (h N σ hN), eventually_ge_atTop 2]
      with i hi hi2
    refine (hi i (Nat.lt_succ_self i)).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : (2 : ℝ) ≤ i := by exact_mod_cast hi2
    have h3 : Real.log ((i + 1 : ℕ) : ℝ) ≤ 2 * Real.log i := by
      rw [← Real.log_rpow (by linarith), Real.rpow_two]
      refine Real.log_le_log (by positivity) ?_
      push_cast
      nlinarith
    nlinarith

end Skeleton

end PricedGrammars

end
