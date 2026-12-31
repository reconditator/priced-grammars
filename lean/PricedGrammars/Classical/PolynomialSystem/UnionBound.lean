/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.Basic
import PricedGrammars.Classical.PolynomialSystem.ClosedVariableSets
import PricedGrammars.Classical.PolynomialSystem.YaglomCore

/-!
# The union bound for a probabilistic polynomial system

For a probabilistic system `𝔉` and `x`, `y`, `z` in the unit cube with `z ≥ x + y - 1`, one step
gives `𝔉(z) ≥ 𝔉(x) + 𝔉(y) - 1`. The same holds for `n` steps when also `z ≤ x`.

## Main results

* `MonotonePolySystem.evalReal_add_evalReal_sub_one_le` — the union bound for one step.
* `MonotonePolySystem.iterate_add_iterate_sub_one_le` — the union bound for `n` steps.

## Modeling decisions

* In the union bound `x`, `y`, `z` are values of the variables, not complements of values.

## Scope

* Finite probabilistic systems; inequalities only.
-/

@[expose] public section

open scoped Matrix

namespace Real

/-- The union bound is kept by products: if `C ≥ A + B - 1` and `c ≥ a + b - 1` with `A, B ≤ 1`,
`a, b` in the unit interval and `C, c ≥ 0`, then `C c ≥ A a + B b - 1`. -/
theorem mul_add_mul_sub_one_le_mul {A B C a b c : ℝ} (hA1 : A ≤ 1) (hB1 : B ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hC0 : 0 ≤ C) (hc0 : 0 ≤ c)
    (hC : A + B - 1 ≤ C) (hc : a + b - 1 ≤ c) : A * a + B * b - 1 ≤ C * c := by
  by_cases h : A * a + B * b ≤ 1
  · have := mul_nonneg hC0 hc0
    linarith
  · have h' : 1 < A * a + B * b := not_le.1 h
    have h3 : A * a ≤ a := mul_le_of_le_one_left ha0 hA1
    have h4 : B * b ≤ b := mul_le_of_le_one_left hb0 hB1
    have h6 : 0 ≤ a + b - 1 := by linarith
    have h7 : (A + B - 1) * (a + b - 1) ≤ C * c := mul_le_mul hC hc h6 hC0
    have key : (A + B - 1) * (a + b - 1) =
        A * a + B * b - 1 + ((1 - A) * (1 - b) + (1 - B) * (1 - a)) := by ring
    have h8 := mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hb1)
    have h9 := mul_nonneg (sub_nonneg.2 hB1) (sub_nonneg.2 ha1)
    linarith

/-- The union bound is kept by powers: if `x`, `y` lie in the unit interval and `z ≥ x + y - 1`,
`z ≥ 0`, then `x ^ e + y ^ e - 1 ≤ z ^ e`. -/
theorem pow_add_pow_sub_one_le_pow {x y z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz : x + y - 1 ≤ z) (e : ℕ) : x ^ e + y ^ e - 1 ≤ z ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact mul_add_mul_sub_one_le_mul (pow_le_one₀ hx0 hx1) (pow_le_one₀ hy0 hy1) hx0 hx1
      hy0 hy1 (pow_nonneg hz0 e) hz0 ih hz

end Real

namespace Finset

/-- The union bound is kept by monomials: the monomials at `x`, `y`, `z` in the unit cube with
`z i ≥ x i + y i - 1` satisfy the same inequality. -/
theorem prod_pow_add_prod_pow_sub_one_le {ι : Type*} (s : Finset ι) {x y z : ι → ℝ} (e : ι → ℕ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (hz0 : ∀ i, 0 ≤ z i) (hz : ∀ i, x i + y i - 1 ≤ z i) :
    ∏ i ∈ s, x i ^ e i + ∏ i ∈ s, y i ^ e i - 1 ≤ ∏ i ∈ s, z i ^ e i := by
  classical
  refine Finset.induction_on s (by norm_num) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
    mul_comm (x a ^ e a), mul_comm (y a ^ e a), mul_comm (z a ^ e a)]
  exact Real.mul_add_mul_sub_one_le_mul
    (Finset.prod_le_one (fun i _ => pow_nonneg (hx0 i) _) fun i _ => pow_le_one₀ (hx0 i) (hx1 i))
    (Finset.prod_le_one (fun i _ => pow_nonneg (hy0 i) _) fun i _ => pow_le_one₀ (hy0 i) (hy1 i))
    (pow_nonneg (hx0 a) _) (pow_le_one₀ (hx0 a) (hx1 a)) (pow_nonneg (hy0 a) _)
    (pow_le_one₀ (hy0 a) (hy1 a)) (Finset.prod_nonneg fun i _ => pow_nonneg (hz0 i) _)
    (pow_nonneg (hz0 a) _) ih
      (Real.pow_add_pow_sub_one_le_pow (hx0 a) (hx1 a) (hy0 a) (hy1 a) (hz0 a) (hz a) _)

end Finset

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

/-- **The union bound for one step.** For a probabilistic system `𝔉` and points `x`, `y` in the unit
cube and `z ≥ x + y - 1`, `z ≥ 0`: `𝔉(z) ≥ 𝔉(x) + 𝔉(y) - 1`. -/
theorem evalReal_add_evalReal_sub_one_le (hF : F.IsProbabilistic) {x y z : V → ℝ}
    (hx0 : ∀ S, 0 ≤ x S)
    (hx1 : ∀ S, x S ≤ 1) (hy0 : ∀ S, 0 ≤ y S) (hy1 : ∀ S, y S ≤ 1) (hz0 : ∀ S, 0 ≤ z S)
    (hz : ∀ S, x S + y S - 1 ≤ z S) (R : V) :
    F.evalReal x R + F.evalReal y R - 1 ≤ F.evalReal z R := by
  have h1 := IsProbabilistic.sum_coeff_eq_one hF R
  have e : ∀ w : V → ℝ, F.evalReal w R = ∑ k, F.coeff R k * ∏ S, w S ^ F.exponent R k S :=
    fun _ => rfl
  have e2 : F.evalReal x R + F.evalReal y R - 1 = ∑ k, F.coeff R k *
      (∏ S, x S ^ F.exponent R k S + ∏ S, y S ^ F.exponent R k S - 1) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_one, h1]
    rw [e x, e y]
  rw [e2, e z]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (Finset.prod_pow_add_prod_pow_sub_one_le Finset.univ (F.exponent R k) hx0 hx1 hy0 hy1 hz0 hz)
      (F.coeff_nonneg R k)

/-- The iterates of a probabilistic system `𝔉`, started in the unit cube, stay in it. -/
theorem iterate_mem_Icc (hF : F.IsProbabilistic) {x : V → ℝ} (hx0 : ∀ S, 0 ≤ x S)
    (hx1 : ∀ S, x S ≤ 1) (n : ℕ) :
    (∀ S, 0 ≤ F.evalReal^[n] x S) ∧ ∀ S, F.evalReal^[n] x S ≤ 1 :=
  ⟨F.iterate_evalReal_nonneg_of_nonneg hx0 n, F.iterate_evalReal_le_one_of_le_one hF hx0 hx1 n⟩

/-- **The union bound for `n` steps**: for a probabilistic system `𝔉` and `x`, `y`, `z` in the unit
cube with `z ≤ x` and `z ≥ x + y - 1`, `𝔉^n(x) + 𝔉^n(y) - 1 ≤ 𝔉^n(z)`. -/
theorem iterate_add_iterate_sub_one_le (hF : F.IsProbabilistic) {x y z : V → ℝ} (hx0 : ∀ S, 0 ≤ x S)
    (hx1 : ∀ S, x S ≤ 1) (hy0 : ∀ S, 0 ≤ y S) (hy1 : ∀ S, y S ≤ 1) (hz0 : ∀ S, 0 ≤ z S)
    (hzx : ∀ S, z S ≤ x S) (hz : ∀ S, x S + y S - 1 ≤ z S) (n : ℕ) (R : V) :
    F.evalReal^[n] x R + F.evalReal^[n] y R - 1 ≤ F.evalReal^[n] z R := by
  induction n generalizing R with
  | zero => exact hz R
  | succ n ih =>
    obtain ⟨hP0, hP1⟩ := iterate_mem_Icc hF hx0 hx1 n
    obtain ⟨hQ0, hQ1⟩ := iterate_mem_Icc hF hy0 hy1 n
    obtain ⟨hσ0, -⟩ := iterate_mem_Icc hF hz0 (fun S => (hzx S).trans (hx1 S)) n
    have hσP : ∀ S, F.evalReal^[n] z S ≤ F.evalReal^[n] x S :=
      iterate_evalReal_le_iterate_evalReal hz0 hzx n
    simp only [Function.iterate_succ_apply']
    have h1 := evalReal_add_evalReal_sub_one_le hF (x := F.evalReal^[n] x)
      (y := fun S => F.evalReal^[n] z S - F.evalReal^[n] x S + 1) (z := F.evalReal^[n] z) hP0 hP1
      (fun S => by linarith [ih S, hQ0 S]) (fun S => by linarith [hσP S]) hσ0
      (fun S => by linarith) R
    have h2 := F.evalReal_le_evalReal (y := F.evalReal^[n] y)
      (y' := fun S => F.evalReal^[n] z S - F.evalReal^[n] x S + 1) hQ0
      (fun S => by linarith [ih S]) R
    linarith

end MonotonePolySystem
