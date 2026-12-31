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
# Brackets for repeats concentrated on finitely many outcomes

The expected repeats of a family of independent draws are a sum over the outcomes: the expected
hits of an outcome less the chance that it is drawn. This module splits the sum at a finite set `A`
of outcomes. When every outcome outside `A` has at most `S ≤ 1` expected hits, the outcomes outside
`A` add between `0` and `S` times their expected hits.

## Main results

* `Occupancy.DrawFamily.hits_sub_drawn_le_mul` — for probability laws, an outcome with at most
  `S ≤ 1` expected hits has expected hits less chance of being drawn at most `S` times its expected
  hits.
* `Occupancy.DrawFamily.hasSum_hits_sub_drawn` — for probability laws and at least one draw, `N·rep`
  is the sum over the outcomes of the expected hits less the chance of being drawn, each term
  nonnegative.
* `Occupancy.DrawFamily.repeats_mem_of_finset` — for a family of probability laws with at least one
  draw: `N·rep` lies between the excess `B` of the outcomes of `A` and `B + S·(N − H)`, `H` the
  expected hits of `A`.
* `Ramp.reading_exactMeasure_mem_of_finset` — the same for the reading of a stage of `m ≥ 1` draws
  from a probability law after a history of probability laws, at the exact measure.
* `Ramp.reading_exactMeasure_eq_sum` — on finitely many outcomes, the same reading, times the draws
  of the run, is the sum of the excesses of all outcomes.

## Modeling decisions

* The laws are arbitrary probability measures on a countable type with measurable singletons;
  `N` counts every draw of the family (and of the stage).
* The brackets are multiplied out by the number of draws.

## Scope

* The upper bracket asks `S ≤ 1` and is informative only when `S` is small.

## Tags

repeat fraction, exact measure, draw family, expected repeats
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars.Occupancy.DrawFamily

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {ι : Type*}

omit [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] in
/-- A sum of nonnegative terms `f`, each at most `S` times the term of `s` outside a finite set `A`,
lies between the part of `A` and that part plus `S` times the rest of the sum of `s`. -/
lemma sum_le_and_le_of_hasSum {s f : T → ℝ} {a c S : ℝ} (hs : HasSum s a) (hf : HasSum f c)
    (h0 : ∀ τ, 0 ≤ f τ) (A : Finset T) (hle : ∀ τ ∉ A, f τ ≤ S * s τ) :
    ∑ b ∈ A, f b ≤ c ∧ c ≤ ∑ b ∈ A, f b + S * (a - ∑ b ∈ A, s b) := by
  classical
  refine ⟨sum_le_hasSum A (fun τ _ => h0 τ) hf, ?_⟩
  have h1 : HasSum (fun τ => if τ ∈ A then f τ - S * s τ else 0) (∑ b ∈ A, (f b - S * s b)) := by
    rw [Finset.sum_congr rfl fun b hb => (if_pos hb :
      (if b ∈ A then f b - S * s b else 0) = f b - S * s b).symm]
    exact hasSum_sum_of_ne_finset_zero fun b hb => if_neg hb
  have h2 := hasSum_le (fun τ => ?_) hf (h1.add (hs.mul_left S))
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
    linarith
  · by_cases h : τ ∈ A
    · simp [h]
    · simpa [h] using hle τ h

omit [MeasurableSingletonClass T] [Countable T] in
/-- **The excess of an outcome with few expected hits.** For probability laws, an outcome with at
most `S ≤ 1` expected hits has expected hits less chance of being drawn at most `S` times its
expected hits. -/
theorem hits_sub_drawn_le_mul (G : DrawFamily T ι)
    (hG : ∀ k ∈ G.stages, IsProbabilityMeasure (G.law k)) (τ : T) {S : ℝ} (hS1 : S ≤ 1)
    (hS : ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {τ}).toReal ≤ S) :
    ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {τ}).toReal - (1 - (G.missProb τ).toReal) ≤
      S * ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {τ}).toReal := by
  set s : ℝ := ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {τ}).toReal with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun k _ =>
    mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hmiss : (G.missProb τ).toReal ≤ Real.exp (-s) := by
    rw [missProb, ENNReal.toReal_prod, hs, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun k _ => ENNReal.toReal_nonneg) fun k hk => ?_
    have := hG k hk
    have hx := RepeatMeasure.toReal_measure_singleton_le_one (G.law k) τ
    rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one]
    calc (1 - (G.law k {τ}).toReal) ^ G.count k
        ≤ Real.exp (-(G.law k {τ}).toReal) ^ G.count k :=
          pow_le_pow_left₀ (sub_nonneg.2 hx)
            (by linarith [Real.add_one_le_exp (-(G.law k {τ}).toReal)]) _
      _ = Real.exp (-((G.count k : ℝ) * (G.law k {τ}).toReal)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  have hexp : Real.exp (-s) ≤ 1 - s + s ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := -s)
      (by rw [abs_neg, abs_of_nonneg hs0]; exact hS.trans hS1)
    have := (abs_le.1 h).2
    nlinarith
  nlinarith

/-- **The expected repeats as a sum over the outcomes**: the expected hits less the chance of being
drawn, a nonnegative term each (probability laws, at least one draw); the expected hits alone sum to
the number of draws. -/
theorem hasSum_hits_sub_drawn (G : DrawFamily T ι)
    (hG : ∀ k ∈ G.stages, IsProbabilityMeasure (G.law k)) (hN : G.drawCount ≠ 0) :
    HasSum (fun τ => ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {τ}).toReal) G.drawCount ∧
      HasSum (fun τ => ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {τ}).toReal -
        (1 - (G.missProb τ).toReal)) (G.drawCount * G.repeatFraction) ∧
      ∀ τ, 0 ≤ ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {τ}).toReal -
        (1 - (G.missProb τ).toReal) := by
  have hsN : HasSum (fun τ => ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {τ}).toReal)
      G.drawCount := by
    have h : HasSum (fun τ => ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {τ}).toReal)
        (∑ k ∈ G.stages, (G.count k : ℝ) * 1) := hasSum_sum fun k hk => by
      have := hG k hk
      exact (RepeatPenalty.hasSum_toReal_measure_singleton (G.law k)).mul_left _
    simpa [drawCount] using h
  have heq : ∀ τ, (1 - G.missProb τ).toReal = 1 - (G.missProb τ).toReal := fun τ => by
    rw [ENNReal.toReal_sub_of_le (G.missProb_le_one τ) ENNReal.one_ne_top, ENNReal.toReal_one]
  have hes : ∀ τ, (1 - G.missProb τ).toReal ≤
      ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {τ}).toReal := fun τ => by
    have hne : ∀ k ∈ G.stages, (G.count k : ℝ≥0∞) * G.law k {τ} ≠ ⊤ := fun k hk => by
      have := hG k hk
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hne) (G.one_sub_missProb_le τ)).trans_eq ?_
    rw [ENNReal.toReal_sum hne]
    simp [ENNReal.toReal_mul]
  have hEU : HasSum (fun τ => (1 - G.missProb τ).toReal) G.expectedDistinct.toReal := by
    rw [expectedDistinct, ENNReal.tsum_toReal_eq fun τ =>
      ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self]
    exact (hsN.summable.of_nonneg_of_le (fun τ => ENNReal.toReal_nonneg) hes).hasSum
  have hrep : (G.drawCount : ℝ) * G.repeatFraction =
      G.drawCount - G.expectedDistinct.toReal := by
    have : (G.drawCount : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    rw [repeatFraction]
    field_simp
  refine ⟨hsN, ?_, fun τ => ?_⟩
  · rw [hrep]
    simpa only [heq] using hsN.sub hEU
  · rw [← heq τ]
    exact sub_nonneg.2 (hes τ)

/-- **The expected repeats split at finitely many outcomes.** For a family of probability laws with
at least one draw and a finite set `A` of outcomes such that every outcome outside `A` has at most
`S ≤ 1` expected hits: the expected repeats `N·rep`, `N` the draws and `rep` the repeat fraction,
lie between the excess `B = Σ_{b ∈ A} (hits of b − P(b drawn))` and `B + S·(N − hits of A)`. -/
theorem repeats_mem_of_finset (G : DrawFamily T ι)
    (hG : ∀ k ∈ G.stages, IsProbabilityMeasure (G.law k)) (hN : G.drawCount ≠ 0)
    (A : Finset T) {S : ℝ} (hS1 : S ≤ 1)
    (hS : ∀ τ ∉ A, ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {τ}).toReal ≤ S) :
    ∑ b ∈ A, (∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {b}).toReal -
        (1 - (G.missProb b).toReal)) ≤ G.drawCount * G.repeatFraction ∧
      G.drawCount * G.repeatFraction ≤
        ∑ b ∈ A, (∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {b}).toReal -
          (1 - (G.missProb b).toReal)) +
        S * (G.drawCount - ∑ b ∈ A, ∑ k ∈ G.stages, (G.count k : ℝ) * (G.law k {b}).toReal) := by
  classical
  obtain ⟨hs, hd, h0⟩ := G.hasSum_hits_sub_drawn hG hN
  have hle := fun τ hτ => G.hits_sub_drawn_le_mul hG τ hS1 (hS τ hτ)
  exact sum_le_and_le_of_hasSum hs hd h0 A hle

end PricedGrammars.Occupancy.DrawFamily

namespace PricedGrammars.Ramp

open Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-- **The reading of a stage at the exact measure, split at finitely many outcomes.** With a history
of probability laws, a stage of `m ≥ 1` draws from a probability law `Q`, and a finite set `A` of
outcomes such that every outcome outside `A` has at most `S` expected hits in the run, `S ≤ 1`: the
reading times the draws lies between the excess `B` of the outcomes of `A` and
`B + S·(N − hits of A)`, `N` the draws of the run. -/
theorem reading_exactMeasure_mem_of_finset {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T) [IsProbabilityMeasure Q]
    {m : ℕ} (hm : 1 ≤ m) (A : Finset T) {S : ℝ} (hS1 : S ≤ 1)
    (hS : ∀ τ ∉ A, m * (Q {τ}).toReal + ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {τ}).toReal ≤
      S) :
    ∑ b ∈ A, (m * (Q {b}).toReal + ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {b}).toReal -
        (1 - (F.missProb b).toReal * (1 - (Q {b}).toReal) ^ m)) ≤
      (m + F.drawCount) * exactMeasure.reading F Q m ∧
    (m + F.drawCount) * exactMeasure.reading F Q m ≤
      ∑ b ∈ A, (m * (Q {b}).toReal + ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {b}).toReal -
        (1 - (F.missProb b).toReal * (1 - (Q {b}).toReal) ^ m)) +
      S * (m + F.drawCount - ∑ b ∈ A, (m * (Q {b}).toReal +
        ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {b}).toReal)) := by
  have hN : (F.extend Q m).drawCount ≠ 0 := by rw [DrawFamily.drawCount_extend]; omega
  have hG := RepeatPenalty.isProbabilityMeasure_extend_law hF (Q := Q) m
  have hhits : ∀ τ, ∑ k ∈ (F.extend Q m).stages, ((F.extend Q m).count k : ℝ) *
      ((F.extend Q m).law k {τ}).toReal =
        m * (Q {τ}).toReal + ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {τ}).toReal := fun τ => by
    simp only [DrawFamily.extend, Finset.sum_insertNone, Option.elim_none, Option.elim_some]
  have hmiss : ∀ τ, ((F.extend Q m).missProb τ).toReal =
      (F.missProb τ).toReal * (1 - (Q {τ}).toReal) ^ m := fun τ => by
    rw [DrawFamily.missProb_extend, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, mul_comm]
  have h := (F.extend Q m).repeats_mem_of_finset hG hN A hS1 fun τ hτ => by
    rw [hhits]; exact hS τ hτ
  simp only [hhits, hmiss, DrawFamily.drawCount_extend, Nat.cast_add] at h
  rw [reading_exactMeasure F Q (by omega)]
  exact h

/-- **The reading of a stage at the exact measure, on finitely many outcomes**, multiplied out by
the draws: the sum over the outcomes of the expected hits less the chance of being drawn. Here the
history's laws and the candidate are probability laws, and the stage has at least one draw. -/
theorem reading_exactMeasure_eq_sum [Fintype T] {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T) [IsProbabilityMeasure Q]
    {m : ℕ} (hm : 1 ≤ m) :
    (m + F.drawCount) * exactMeasure.reading F Q m =
      ∑ b, (m * (Q {b}).toReal + ∑ k ∈ F.stages, (F.count k : ℝ) * (F.law k {b}).toReal -
        (1 - (F.missProb b).toReal * (1 - (Q {b}).toReal) ^ m)) := by
  have h := reading_exactMeasure_mem_of_finset hF Q hm Finset.univ (S := 0) zero_le_one
    fun τ hτ => absurd (Finset.mem_univ τ) hτ
  rw [zero_mul, add_zero] at h
  exact le_antisymm h.2 h.1

end PricedGrammars.Ramp
