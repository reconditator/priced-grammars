/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
import Mathlib.Algebra.Order.Star.Real

/-!
# The Taylor expansion of the chain step

For a probabilistic system on two rules `A = 0`, `C = 1` with `M A A = 1`, the step
`G_A(a, c) = 𝟙 − 𝔉_A(1 − a, 1 − c)` is `a + β c − B_A a² + O(a c + c² + a³)` on `[0, 1]²`,
with `β = M A C` and some constant `K ≥ 0`.

## Main results

* `DepthTail.chain_taylor` — the expansion with a constant `K`.

## Modeling decisions

* The quadratic coefficient is `B_A = ½ 𝔉_A″(𝟙)[e_A, e_A]` as in the statement of the chain theorem.

## Scope

Two rules, one expansion; no limit statement.

## Tags

chain, Taylor remainder, critical
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DepthTail

open MonotonePolySystem

/-- **The chain step expands at the origin.** For a probabilistic system `𝔉` on two rules, `A = 0`
and `C = 1`, with mean matrix `M` and `M A A = 1`, there is `K ≥ 0` with
`|1 − 𝔉_A(1 − a, 1 − c) − (a + β c − B_A a²)| ≤ K (a c + c² + a³)` on `[0, 1]²`, where `β = M A C`
and `B_A = ½ ∂²_{AA}𝔉_A(𝟙)`. -/
theorem chain_taylor (F : MonotonePolySystem (Fin 2)) (hF : F.IsProbabilistic)
    (hAA : F.meanMatrix 0 0 = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ c → c ≤ 1 →
      |1 - F.evalReal (1 - ![a, c]) 0 -
        (a + F.meanMatrix 0 1 * c - (F.hessianOne (Pi.single 0 1) 0 / 2) * a ^ 2)| ≤
        K * (a * c + c ^ 2 + a ^ 3) := by
  set K3 : ℝ := ∑ k, F.coeff 0 k * (∑ S, (F.exponent 0 k S : ℝ)) ^ 3 with hK3
  set E : ℝ := ∑ k, F.coeff 0 k * (2 * (F.exponent 0 k 0 : ℝ) * F.exponent 0 k 1 +
    (F.exponent 0 k 1 : ℝ) ^ 2) with hE
  have hK30 : 0 ≤ K3 := Finset.sum_nonneg fun k _ =>
    mul_nonneg (F.coeff_nonneg 0 k) (pow_nonneg (Finset.sum_nonneg fun S _ => Nat.cast_nonneg _) _)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun k _ => mul_nonneg (F.coeff_nonneg 0 k) (by positivity)
  refine ⟨4 * K3 + E / 2, by positivity, fun a c ha0 ha1 hc0 hc1 => ?_⟩
  have hy0 : ∀ S, 0 ≤ (![a, c] : Fin 2 → ℝ) S := fun S => by fin_cases S <;> simp [ha0, hc0]
  have hy1 : ∀ S, (![a, c] : Fin 2 → ℝ) S ≤ 1 := fun S => by fin_cases S <;> simp [ha1, hc1]
  have hT := F.abs_one_sub_evalReal_one_sub_sub_le hF hy0 hy1 0
  have hM : (F.meanMatrix *ᵥ ![a, c]) 0 = a + F.meanMatrix 0 1 * c := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hAA]
  -- the Hessian
  have hH1 : F.hessianOne (Pi.single 0 1) 0 = ∑ k, F.coeff 0 k * ((F.exponent 0 k 0 : ℝ) ^ 2 -
      F.exponent 0 k 0) := by
    simp only [hessianOne, Fin.sum_univ_two]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hH2 : F.hessianOne ![a, c] 0 = (F.hessianOne (Pi.single 0 1) 0) * a ^ 2 +
      ∑ k, F.coeff 0 k * (2 * (F.exponent 0 k 0 : ℝ) * F.exponent 0 k 1 * (a * c) +
        ((F.exponent 0 k 1 : ℝ) ^ 2 - F.exponent 0 k 1) * c ^ 2) := by
    rw [hH1, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [hessianOne, Fin.sum_univ_two]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
    ring
  set X : ℝ := ∑ k, F.coeff 0 k * (2 * (F.exponent 0 k 0 : ℝ) * F.exponent 0 k 1 * (a * c) +
        ((F.exponent 0 k 1 : ℝ) ^ 2 - F.exponent 0 k 1) * c ^ 2) with hX
  have hac : 0 ≤ a * c := mul_nonneg ha0 hc0
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun k _ => by
    refine mul_nonneg (F.coeff_nonneg 0 k)
      (add_nonneg (by positivity) (mul_nonneg ?_ (sq_nonneg c)))
    have : (F.exponent 0 k 1 : ℝ) ≤ (F.exponent 0 k 1 : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos (F.exponent 0 k 1) with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ F.exponent 0 k 1 := by exact_mod_cast h
        nlinarith
    linarith
  have hX1 : X ≤ E * (a * c + c ^ 2) := by
    rw [hE, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc (F.coeff 0 k)]
    refine mul_le_mul_of_nonneg_left ?_ (F.coeff_nonneg 0 k)
    have h1 : (0 : ℝ) ≤ F.exponent 0 k 1 := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ F.exponent 0 k 0 := Nat.cast_nonneg _
    nlinarith [mul_nonneg h1 (sq_nonneg c), mul_nonneg (mul_nonneg h2 h1) hac,
      mul_nonneg h1 hac, sq_nonneg c]
  rw [hM, hH2] at hT
  have hS3 : (∑ S, (![a, c] : Fin 2 → ℝ) S) ^ 3 ≤ 4 * (a ^ 3 + c ^ 2) := by
    simp only [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have : c ^ 3 ≤ c ^ 2 := by nlinarith [sq_nonneg c]
    nlinarith [sq_nonneg (a - c), mul_nonneg ha0 hc0, mul_nonneg (mul_nonneg ha0 hc0) ha0,
      mul_nonneg (mul_nonneg ha0 hc0) hc0]
  have hT' := hT.trans (mul_le_mul_of_nonneg_left hS3 hK30)
  have hgoal : |1 - F.evalReal (1 - ![a, c]) 0 -
        (a + F.meanMatrix 0 1 * c - (F.hessianOne (Pi.single 0 1) 0 / 2) * a ^ 2)| ≤
      K3 * (4 * (a ^ 3 + c ^ 2)) + X / 2 := by
    have e : 1 - F.evalReal (1 - ![a, c]) 0 -
        (a + F.meanMatrix 0 1 * c - (F.hessianOne (Pi.single 0 1) 0 / 2) * a ^ 2) =
        (1 - F.evalReal (1 - ![a, c]) 0 - (a + F.meanMatrix 0 1 * c) +
          ((F.hessianOne (Pi.single 0 1) 0) * a ^ 2 + X) / 2) - X / 2 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ X / 2)]
    linarith
  refine hgoal.trans ?_
  nlinarith [mul_nonneg hE0 (add_nonneg hac (sq_nonneg c)), pow_nonneg ha0 3, sq_nonneg c,
    mul_nonneg hK30 (pow_nonneg ha0 3), mul_nonneg hK30 (sq_nonneg c)]

end PricedGrammars.DepthTail
