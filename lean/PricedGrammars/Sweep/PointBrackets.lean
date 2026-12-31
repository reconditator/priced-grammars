/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.ExactRepeatMeasure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon

/-!
# Brackets for repeats concentrated at one outcome

When every law of a draw family puts mass at most `ε` on every outcome other than one outcome `b`,
the repeat fraction, and the reading of a stage at the exact measure, are bracketed by the excess
of `b` divided by the draws, up to an error `N ε`.

## Main results

* `Occupancy.DrawFamily.repeatFraction_mem_of_point` — with at least one draw and `N ε ≤ 1`, the
  expected repeats lie between the excess `B = Σ_k n_k μ_k(b) − P(b drawn)` and `B + N² ε`.
* `Ramp.reading_exactMeasure_mem_of_point` — for a stage of `m ≥ 1` draws from a probability law
  `Q` after a history of probability laws, all with mass at most `ε` off `b` and `N ε ≤ 1`, the
  reading lies between `B/N` and `B/N + N ε` for the stage's excess `B`.

## Modeling decisions

* The laws are arbitrary probability measures on a countable type with measurable singletons;
  `N` counts every draw of the family (and of the stage).

## Scope

* Two-sided brackets, informative only when `N ε` is small; nothing is claimed when the mass
  off `b` is not uniformly small.

## Tags

repeat fraction, exact measure, draw family
-/

@[expose] public section

namespace PricedGrammars.Occupancy.DrawFamily

open MeasureTheory in
open scoped ENNReal in
/-- **The repeat fraction split at one outcome.** For a family of probability laws with at least
one draw, whose laws put mass at most `ε ≥ 0` on every outcome other than `b`, with `N ε ≤ 1`
(`N` the draws), the expected repeats `N·rep` lie between the excess
`B = Σ_k n_k μ_k(b) − P(b drawn)` of the outcome `b` and `B + N² ε`. -/
theorem repeatFraction_mem_of_point {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] {ι : Type*} (G : PricedGrammars.Occupancy.DrawFamily T ι)
    (hG : ∀ k ∈ G.stages, MeasureTheory.IsProbabilityMeasure (G.law k)) (hN : G.drawCount ≠ (0 : ℕ))
    (b : T) {ε : ℝ} (hε0 : (0 : ℝ) ≤ ε)
    (hε : ∀ k ∈ G.stages, ∀ (τ : T), τ ≠ b → ((G.law k : Set T → ENNReal) {τ}).toReal ≤ ε)
    (hNε : (↑G.drawCount : ℝ) * ε ≤ (1 : ℝ)) : (∑ k ∈ G.stages, (↑(G.count k) : ℝ) * ((G.law k : Set
    T → ENNReal) {b}).toReal - ((1 : ENNReal) - G.missProb b).toReal) / (↑G.drawCount : ℝ) ≤
    G.repeatFraction ∧ G.repeatFraction ≤ (∑ k ∈ G.stages, (↑(G.count k) : ℝ) * ((G.law k : Set T
        → ENNReal)
    {b}).toReal - ((1 : ENNReal) - G.missProb b).toReal) / (↑G.drawCount : ℝ) + (↑G.drawCount : ℝ) *
    ε := by
  classical
  set N : ℝ := (G.drawCount : ℝ) with hNdef
  set s : T → ℝ := fun τ => ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {τ}).toReal with hs
  set e : T → ℝ := fun τ => (1 - G.missProb τ).toReal with he
  have hlaw : ∀ k ∈ G.stages, ∀ τ, G.law k {τ} ≤ 1 := fun k hk τ => by
    have := hG k hk
    exact prob_le_one
  have hsN : HasSum s N := by
    have h : HasSum s (∑ k ∈ G.stages, (G.count k : ℝ) * 1) := hasSum_sum fun k hk => by
      have := hG k hk
      exact (RepeatPenalty.hasSum_toReal_measure_singleton (G.law k)).mul_left _
    simpa [hNdef, drawCount] using h
  have hes : ∀ τ, e τ ≤ s τ := fun τ => by
    have hne : ∀ k ∈ G.stages, (G.count k : ℝ≥0∞) * G.law k {τ} ≠ ⊤ := fun k hk =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_top_of_le_ne_top ENNReal.one_ne_top
        (hlaw k hk τ))
    calc e τ ≤ (∑ k ∈ G.stages, (G.count k : ℝ≥0∞) * G.law k {τ}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hne) (G.one_sub_missProb_le τ)
      _ = s τ := by
          rw [ENNReal.toReal_sum hne]
          simp [hs, ENNReal.toReal_mul]
  have he0 : ∀ τ, 0 ≤ e τ := fun τ => ENNReal.toReal_nonneg
  have hEU : HasSum e G.expectedDistinct.toReal := by
    rw [expectedDistinct, ENNReal.tsum_toReal_eq fun τ =>
      ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self]
    exact (hsN.summable.of_nonneg_of_le he0 hes).hasSum
  have hD : HasSum (fun τ => s τ - e τ) (N - G.expectedDistinct.toReal) := hsN.sub hEU
  have hD0 : ∀ τ, 0 ≤ s τ - e τ := fun τ => sub_nonneg.2 (hes τ)
  have hNpos : 0 < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hrep : G.repeatFraction = (N - G.expectedDistinct.toReal) / N := by
    rw [repeatFraction, sub_div, div_self hNpos.ne']
  have hs0 : ∀ τ, 0 ≤ s τ := fun τ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hsea : ∀ τ, τ ≠ b → s τ - e τ ≤ N * ε * s τ := by
    intro τ hτ
    have hsle : s τ ≤ N * ε := by
      calc s τ ≤ ∑ k ∈ G.stages, (G.count k : ℝ) * ε :=
            Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (hε k hk τ hτ) (Nat.cast_nonneg _)
        _ = N * ε := by rw [← Finset.sum_mul]; simp [hNdef, drawCount]
    have hs1 : s τ ≤ 1 := hsle.trans hNε
    have hmiss : (G.missProb τ).toReal ≤ Real.exp (-s τ) := by
      rw [missProb, ENNReal.toReal_prod, hs, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod (fun k _ => ENNReal.toReal_nonneg) fun k hk => ?_
      have hx1 : (G.law k {τ}).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hlaw k hk τ)
      rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le (hlaw k hk τ) ENNReal.one_ne_top,
        ENNReal.toReal_one]
      calc (1 - (G.law k {τ}).toReal) ^ G.count k
          ≤ Real.exp (-(G.law k {τ}).toReal) ^ G.count k :=
            pow_le_pow_left₀ (sub_nonneg.2 hx1)
              (by linarith [Real.add_one_le_exp (-(G.law k {τ}).toReal)]) _
        _ = Real.exp (-((G.count k : ℝ) * (G.law k {τ}).toReal)) := by
            rw [← Real.exp_nat_mul]
            ring_nf
    have hexp : Real.exp (-s τ) ≤ 1 - s τ + s τ ^ 2 := by
      have h := Real.abs_exp_sub_one_sub_id_le (x := -s τ)
        (by rw [abs_neg, abs_of_nonneg (hs0 τ)]; exact hs1)
      have := (abs_le.1 h).2
      nlinarith
    have heτ : e τ = 1 - (G.missProb τ).toReal := by
      change (1 - G.missProb τ).toReal = _
      rw [ENNReal.toReal_sub_of_le (G.missProb_le_one τ) ENNReal.one_ne_top,
        ENNReal.toReal_one]
    rw [heτ]
    nlinarith [hs0 τ]
  have hlow : s b - e b ≤ N - G.expectedDistinct.toReal :=
    le_hasSum hD b fun τ _ => hD0 τ
  have hup : N - G.expectedDistinct.toReal ≤ (s b - e b) + N * ε * N := by
    have hg : HasSum (fun τ => (if τ = b then s b - e b else 0) + N * ε * s τ)
        ((s b - e b) + N * ε * N) := (hasSum_ite_eq b (s b - e b)).add (hsN.mul_left _)
    refine hasSum_le (fun τ => ?_) hD hg
    by_cases h : τ = b
    · subst h
      simp only [if_true]
      nlinarith [hs0 τ, mul_nonneg (mul_nonneg hNpos.le hε0) (hs0 τ)]
    · simp only [h, if_false, zero_add]
      exact hsea τ h
  rw [hrep]
  refine ⟨div_le_div_of_nonneg_right hlow hNpos.le, ?_⟩
  rw [div_add' _ _ _ hNpos.ne']
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  nlinarith

end PricedGrammars.Occupancy.DrawFamily

namespace PricedGrammars.Ramp

open PricedGrammars.Occupancy in
open MeasureTheory in
open scoped ENNReal in
/-- **The reading of a stage at the exact measure, split at one outcome.** With a history of
probability laws and a stage of `m ≥ 1` draws from a probability law `Q`, all putting mass at most
`ε ≥ 0` on every outcome other than `b`, and `N ε ≤ 1` (`N` the run's draws), the reading lies
between `B/N` and `B/N + N ε`, `B = m Q(b) + Σ_k n_k μ_k(b) − (1 − h(b)(1 − Q(b))^m)` the excess
of the outcome `b` (`h(b)` the history's miss probability of `b`). -/
theorem reading_exactMeasure_mem_of_point {T : Type*} [MeasurableSpace T] {κ : Type*}
    [MeasurableSingletonClass T] [Countable T]
    {F : PricedGrammars.Occupancy.DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, MeasureTheory.IsProbabilityMeasure (F.law k))
    (Q : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure Q] {m : ℕ} (hm : (1 : ℕ) ≤ m)
    (b : T) {ε : ℝ} (hε0 : (0 : ℝ) ≤ ε)
    (hεF : ∀ k ∈ F.stages, ∀ (τ : T), τ ≠ b → ((F.law k : Set T → ENNReal) {τ}).toReal ≤ ε)
    (hεQ : ∀ (τ : T), τ ≠ b → ((Q : Set T → ENNReal) {τ}).toReal ≤ ε)
    (hNε : (↑(m + F.drawCount) : ℝ) * ε ≤ (1 : ℝ)) : ((↑m : ℝ) * ((Q : Set T → ENNReal) {b}).toReal
    + ∑ k ∈ F.stages, (↑(F.count k) : ℝ) * ((F.law k : Set T → ENNReal) {b}).toReal - ((1 : ℝ) -
    (F.missProb b).toReal * ((1 : ℝ) - ((Q : Set T → ENNReal) {b}).toReal) ^ m)) / (↑(m +
    F.drawCount) : ℝ) ≤ PricedGrammars.Ramp.exactMeasure.reading F Q m ∧
    PricedGrammars.Ramp.exactMeasure.reading F Q m ≤ ((↑m : ℝ) * ((Q : Set T → ENNReal)
    {b}).toReal + ∑ k ∈ F.stages, (↑(F.count k) : ℝ) * ((F.law k : Set T → ENNReal) {b}).toReal -
    ((1 : ℝ) - (F.missProb b).toReal * ((1 : ℝ) - ((Q : Set T → ENNReal) {b}).toReal) ^ m)) / (↑(m +
    F.drawCount) : ℝ) + (↑(m + F.drawCount) : ℝ) * ε := by
  have hN : (F.extend Q m).drawCount ≠ 0 := by rw [DrawFamily.drawCount_extend]; omega
  have hG := RepeatPenalty.isProbabilityMeasure_extend_law hF (Q := Q) m
  have hε : ∀ k ∈ (F.extend Q m).stages, ∀ τ, τ ≠ b →
      ((F.extend Q m).law k {τ}).toReal ≤ ε := by
    intro k hk τ hτ
    cases k with
    | none => exact hεQ τ hτ
    | some k =>
      exact hεF k (by simpa [DrawFamily.extend, Finset.mem_insertNone] using hk) τ hτ
  have h := (F.extend Q m).repeatFraction_mem_of_point hG hN b hε0 hε
    (by rw [DrawFamily.drawCount_extend]; exact hNε)
  have hQb : Q {b} ≤ 1 := prob_le_one
  have hB : ∑ k ∈ (F.extend Q m).stages, ((F.extend Q m).count k : ℝ) *
        ((F.extend Q m).law k {b}).toReal - (1 - (F.extend Q m).missProb b).toReal =
      m * (Q {b}).toReal + ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {b}).toReal -
        (1 - (F.missProb b).toReal * (1 - (Q {b}).toReal) ^ m) := by
    rw [ENNReal.toReal_sub_of_le ((F.extend Q m).missProb_le_one b) ENNReal.one_ne_top,
      DrawFamily.missProb_extend, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le hQb ENNReal.one_ne_top]
    simp only [DrawFamily.extend, Finset.sum_insertNone, Option.elim_none, Option.elim_some,
      ENNReal.toReal_one]
    ring
  rw [hB, DrawFamily.drawCount_extend] at h
  rw [reading_exactMeasure F Q (by omega)]
  exact h

end PricedGrammars.Ramp
