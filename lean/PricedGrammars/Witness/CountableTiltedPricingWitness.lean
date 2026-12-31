/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Pricing at the tilted rows on the one-rule grammar `R → a | ⟨R⟩⟨R⟩`

On the one-rule grammar `R → a | ⟨R⟩⟨R⟩` at the unit charge, take shares `1 − σ` on `a` and `σ`
on `⟨R⟩⟨R⟩`, and price with the factor `x^{γ(p)}·Π_S L(S)^{c_p(S)}` of the charge tilt in place of
the production charge: the harmonic mean of the charged operator becomes
`1/L = (1 − σ)/x + σ/(x·L²)`, and the pricing output is the row
`((1 − σ)·L/x, σ/(x·L))` on `(a, ⟨R⟩⟨R⟩)`, a probability row at every solution. This module shows
that this system loses existence and uniqueness:
* for `x > 0` and `0 < σ < 1` it has a positive solution iff `σ(1 − σ) ≤ x²/4`; at `x = 9/10` iff
  `σ ≤ (1 − √0.19)/2` or `σ ≥ (1 + √0.19)/2`; the decimal threshold `0.2821` lies above
  `(1 − √0.19)/2`, and the share `σ = 0.2821` itself has no solution;
* at `x = 9/10`, `σ = 1/5` its positive solutions are exactly `(0.9 ∓ √0.17)/1.6`, in
  `(0.3048, 0.3049)` and `(0.8201, 0.8203)`, and the two pricing outputs are each other's mirror
  (`P_{L₁}(a) = P_{L₂}(⟨R⟩⟨R⟩)`), a law and its Harris dual.

## Main results

All in `PricedGrammars.CountableSkeleton.TiltedPricingWitness`.
* `exists_solution_iff` — `0 < σ < 1`, `0 < x`: a positive solution exists iff
  `σ(1 − σ) ≤ x²/4`.
* `exists_solution_iff_nine_tenths` — `0 < σ < 1`, at `x = 9/10`: iff
  `σ ≤ (1 − √0.19)/2 ∨ (1 + √0.19)/2 ≤ σ`.
* `not_exists_isSolution_share_2821` — at `x = 9/10` the share `σ = 0.2821` has no
  positive solution.
* `solution_iff_one_fifth`, `root_brackets`, `smaller_root_gt` — at `x = 9/10`, `σ = 1/5`: the
  positive solutions are exactly `(0.9 ∓ √0.17)/1.6`, with the brackets (the smaller root above
  `0.3048`).
* `output_sum_eq_one`, `output_mirror` — for `x > 0` the two entries of the pricing output sum to
  one at every solution, and the two outputs at `x = 9/10`, `σ = 1/5` are mirrored.

## Modeling decisions

* **Real numbers on one rule.** The grammar has one rule, so the system is one real equation in
  `L > 0`; no skeleton object is built, the grammar enters through the equation and the row it
  prices. The equation is the harmonic mean of the charged operator with `x^{γ(p)}Π_S L(S)^{c_p(S)}`
  (unit charge: `x` on `a`, `x·L²` on `⟨R⟩⟨R⟩`) for the production charge of `p`.

## Scope

* Only this one-rule grammar is treated; the decimals that bracket the two roots are bounds, not
  values.

## Tags

witness, charge tilt, pricing, harmonic mean, quadratic, Harris dual
-/

@[expose] public section

noncomputable section

namespace PricedGrammars.CountableSkeleton.TiltedPricingWitness

/-- **The tilted pricing equation** on `R → a | ⟨R⟩⟨R⟩` at shares `(1 − σ, σ)` and parameter `x`:
`1/L = (1 − σ)/x + σ/(x·L²)`, with `L > 0`. -/
def IsSolution (σ x L : ℝ) : Prop := 0 < L ∧ L⁻¹ = (1 - σ) / x + σ / (x * L ^ 2)

/-- The equation is the quadratic `(1 − σ)L² − xL + σ = 0` at `L > 0`, `x > 0`. -/
theorem isSolution_iff {σ x L : ℝ} (hx : 0 < x) :
    IsSolution σ x L ↔ 0 < L ∧ (1 - σ) * L ^ 2 - x * L + σ = 0 := by
  unfold IsSolution
  constructor
  · rintro ⟨hL, h⟩
    refine ⟨hL, ?_⟩
    field_simp at h
    linarith
  · rintro ⟨hL, h⟩
    refine ⟨hL, ?_⟩
    field_simp
    linarith

/-- **A positive solution exists iff `σ(1 − σ) ≤ x²/4`**, for `0 < σ < 1` and `x > 0`. -/
theorem exists_solution_iff {σ x : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hx : 0 < x) :
    (∃ L, IsSolution σ x L) ↔ σ * (1 - σ) ≤ x ^ 2 / 4 := by
  simp only [isSolution_iff hx]
  constructor
  · rintro ⟨L, -, h⟩
    nlinarith [sq_nonneg (x - 2 * (1 - σ) * L)]
  · intro h
    set D := x ^ 2 - 4 * σ * (1 - σ) with hD
    have hD0 : 0 ≤ D := by rw [hD]; linarith
    have hDx : Real.sqrt D < x := by
      rw [Real.sqrt_lt' hx]
      rw [hD]
      nlinarith
    refine ⟨(x - Real.sqrt D) / (2 * (1 - σ)), div_pos (by linarith) (by linarith), ?_⟩
    have hs := Real.sq_sqrt hD0
    have h1 : 1 - σ ≠ 0 := by linarith
    have key : (1 - σ) * ((x - Real.sqrt D) / (2 * (1 - σ))) ^ 2 -
        x * ((x - Real.sqrt D) / (2 * (1 - σ))) + σ =
        (Real.sqrt D ^ 2 - x ^ 2 + 4 * σ * (1 - σ)) / (4 * (1 - σ)) := by
      field_simp
      ring
    rw [key, hs, hD]
    simp

/-- **At `x = 9/10` and `0 < σ < 1`**: a positive solution exists iff `σ ≤ (1 − √0.19)/2` or
`σ ≥ (1 + √0.19)/2`. -/
theorem exists_solution_iff_nine_tenths {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    (∃ L, IsSolution σ (9 / 10) L) ↔
      σ ≤ (1 - Real.sqrt (19 / 100)) / 2 ∨ (1 + Real.sqrt (19 / 100)) / 2 ≤ σ := by
  rw [exists_solution_iff hσ0 hσ1 (by norm_num)]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 19 / 100 by norm_num)
  have hs0 := Real.sqrt_nonneg (19 / 100 : ℝ)
  constructor
  · intro h
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    nlinarith [hc.1, hc.2]
  · rintro (h | h) <;> nlinarith

/-- **The share `0.2821` has no solution**: at `x = 9/10` the share `σ = 0.2821` has none
(`0.2821·0.7179 > 0.2025`). -/
theorem not_exists_isSolution_share_2821 :
    ¬ ∃ L, IsSolution (2821 / 10000) (9 / 10) L := by
  rw [exists_solution_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- **At `x = 9/10`, `σ = 1/5` the positive solutions are exactly `(0.9 ∓ √0.17)/1.6`.** -/
theorem solution_iff_one_fifth {L : ℝ} :
    IsSolution (1 / 5) (9 / 10) L ↔
      L = (9 / 10 - Real.sqrt (17 / 100)) / (16 / 10) ∨
        L = (9 / 10 + Real.sqrt (17 / 100)) / (16 / 10) := by
  rw [isSolution_iff (by norm_num)]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 17 / 100 by norm_num)
  have hs0 := Real.sqrt_nonneg (17 / 100 : ℝ)
  have hlt : Real.sqrt (17 / 100) < 9 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rintro ⟨_, h⟩
    have hfac : (L - (9 / 10 - Real.sqrt (17 / 100)) / (16 / 10)) *
        (L - (9 / 10 + Real.sqrt (17 / 100)) / (16 / 10)) = 0 := by nlinarith
    rcases mul_eq_zero.1 hfac with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact ⟨div_pos (by linarith) (by norm_num), by nlinarith⟩
    · exact ⟨div_pos (by linarith) (by norm_num), by nlinarith⟩

/-- **Brackets of the two roots**: `(0.9 − √0.17)/1.6 ∈ (0.3047, 0.3049)` and
`(0.9 + √0.17)/1.6 ∈ (0.8201, 0.8203)`. -/
theorem root_brackets :
    (3047 / 10000 < (9 / 10 - Real.sqrt (17 / 100)) / (16 / 10) ∧
      (9 / 10 - Real.sqrt (17 / 100)) / (16 / 10) < 3049 / 10000) ∧
    (8201 / 10000 < (9 / 10 + Real.sqrt (17 / 100)) / (16 / 10) ∧
      (9 / 10 + Real.sqrt (17 / 100)) / (16 / 10) < 8203 / 10000) := by
  have h1 : (41228 / 100000 : ℝ) < Real.sqrt (17 / 100) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (17 / 100) < 41234 / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- **The smaller root lies above `0.3048`**: `0.3048 < (0.9 − √0.17)/1.6`, a sharper lower
bracket than `root_brackets` gives. -/
theorem smaller_root_gt :
    (3048 / 10000 : ℝ) < (9 / 10 - Real.sqrt (17 / 100)) / (16 / 10) := by
  have h : Real.sqrt (17 / 100) < 412311 / 1000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [lt_div_iff₀ (by norm_num)]; linarith

/-- **The two entries of the pricing output sum to one at every solution**, for `x > 0`:
`(1 − σ)L/x + σ/(xL) = 1`. -/
theorem output_sum_eq_one {σ x L : ℝ} (hx : 0 < x) (h : IsSolution σ x L) :
    (1 - σ) * L / x + σ / (x * L) = 1 := by
  obtain ⟨hL, hq⟩ := (isSolution_iff hx).1 h
  field_simp
  linarith

/-- **The two outputs at `σ = 1/5` and `x = 9/10` are mirrored** (a law and its Harris dual): the
output on `a` at the smaller root is the output on `⟨R⟩⟨R⟩` at the larger. -/
theorem output_mirror :
    (1 - 1 / 5) * ((9 / 10 - Real.sqrt (17 / 100)) / (16 / 10)) / (9 / 10) =
      1 / 5 / (9 / 10 * ((9 / 10 + Real.sqrt (17 / 100)) / (16 / 10))) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 17 / 100 by norm_num)
  have hlt : Real.sqrt (17 / 100) < 9 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < 9 / 10 + Real.sqrt (17 / 100) := by positivity
  field_simp
  nlinarith

end PricedGrammars.CountableSkeleton.TiltedPricingWitness

end
