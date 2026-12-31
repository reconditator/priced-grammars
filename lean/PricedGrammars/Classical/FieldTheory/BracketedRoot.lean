/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Real.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Topology.Algebra.Polynomial

/-!
# Finitely many real algebraic numbers are polynomials in one bracketed root

Finitely many real algebraic numbers lie in one number field inside `ℝ`, which a single real
number generates. After an affine change of variable with rational coefficients that generator lies
strictly between `0` and `1`, and the rational polynomial it is a root of is negative at `0` and
positive at `1`. So the finitely many numbers are named by finitely many rational polynomials: the
one that brackets the root, and one for each number.

## Main results

* `Polynomial.exists_rat_btwn_eval_mul_eval_neg` — an irreducible rational polynomial takes values
  of opposite signs at rational points on either side of each of its real roots, as near to the
  root as a given rational interval around it.
* `Polynomial.exists_bracketed_root_of_isAlgebraic` — for a finite set of real numbers algebraic
  over `ℚ` there are a real `θ` with `0 < θ < 1` and a rational polynomial `p` with `p(0) < 0 <
  p(1)` and `p(θ) = 0` that divides every rational polynomial vanishing at `θ`, such that every
  number of the set is the value at `θ` of a rational polynomial.
* `IsAlgebraic.sqrt` — the square root of a nonnegative algebraic real number is algebraic.

## Modeling decisions

* "Algebraic" is `IsAlgebraic ℚ`; the value of a rational polynomial at a real number is
  `Polynomial.aeval`.
* The set is a `Finset ℝ`; the empty set is allowed.
* The bracket is the interval from `0` to `1`: every rational interval is carried to it by an affine
  map with rational coefficients, and evaluation at `0` and at `1` is evaluation at natural numbers.

## Scope

* The polynomial `p` is not said to have only one root between `0` and `1`.
* Existence only: no bound on the degree or on the coefficients is stated here, and no algorithm
  that finds the polynomials.
* Real numbers only: a complex algebraic number is not treated here.

## Tags

real algebraic number, primitive element, sign change, simple root
-/

@[expose] public section

/-- **The square root of a nonnegative algebraic real number is algebraic.** -/
theorem IsAlgebraic.sqrt {a : ℝ} (ha : IsAlgebraic ℚ a) (h0 : 0 ≤ a) : IsAlgebraic ℚ √a :=
  IsAlgebraic.of_pow two_pos (by rwa [Real.sq_sqrt h0])

namespace Polynomial

/-- **A sign change at each real root.** An irreducible rational polynomial with the real root `α`
takes values of opposite signs at two rational points `a < α < b`, which may be taken inside any
interval `(l, r)` around `α`. -/
theorem exists_rat_btwn_eval_mul_eval_neg {P : ℚ[X]} (hP : Irreducible P) {α : ℝ}
    (hα : aeval α P = 0) {l r : ℝ} (hl : l < α) (hr : α < r) :
    ∃ a b : ℚ, l < a ∧ (a : ℝ) < α ∧ α < b ∧ (b : ℝ) < r ∧ P.eval a * P.eval b < 0 := by
  set Q : ℝ[X] := P.map (algebraMap ℚ ℝ) with hQ
  have hQe : ∀ c : ℚ, Q.eval (c : ℝ) = ((P.eval c : ℚ) : ℝ) := fun c ↦ by
    rw [hQ, eval_map_algebraMap]
    exact (aeval_algebraMap_apply ℝ c P).trans (by simp)
  have hQ0 : Q.eval α = 0 := by rw [hQ, eval_map_algebraMap]; exact hα
  have hd : (derivative Q).eval α ≠ 0 := by
    rw [hQ, derivative_map, eval_map_algebraMap]
    exact hP.separable.aeval_derivative_ne_zero hα
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 hQ0
  have hRα : R.eval α ≠ 0 := by
    intro h
    apply hd
    rw [hR]
    simp [derivative_mul, h]
  have hcont : ContinuousAt (fun x ↦ R.eval x * R.eval α) α :=
    (R.continuous.mul continuous_const).continuousAt
  have hpos : 0 < R.eval α * R.eval α := mul_self_pos.2 hRα
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hpos))
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (max_lt hl (show α - ε < α by linarith))
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_min hr (show α < α + ε by linarith))
  obtain ⟨hal, haε⟩ := max_lt_iff.1 ha1
  obtain ⟨hbr, hbε⟩ := lt_min_iff.1 hb2
  refine ⟨a, b, hal, ha2, hb1, hbr, ?_⟩
  have h1 := hball (y := (a : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h2 := hball (y := (b : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hab : 0 < R.eval (a : ℝ) * R.eval (b : ℝ) := by
    have h3 : 0 < (R.eval (a : ℝ) * R.eval (b : ℝ)) * (R.eval α * R.eval α) := by
      have := mul_pos h1 h2
      nlinarith
    exact (pos_iff_pos_of_mul_pos h3).2 hpos
  have h : ((P.eval a : ℚ) : ℝ) * ((P.eval b : ℚ) : ℝ) < 0 := by
    rw [← hQe, ← hQe, hR]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    have : ((a : ℝ) - α) * (b - α) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith
  exact_mod_cast h

/-- **Finitely many real algebraic numbers are values of rational polynomials at one bracketed
root.** For a finite set `T` of real numbers algebraic over `ℚ` there are a real `θ` strictly
between `0` and `1` and a rational polynomial `p`, negative at `0` and positive at `1`, that
vanishes at `θ` and divides every rational polynomial vanishing at `θ`, such that every number of
`T` is the value at `θ` of a rational polynomial. -/
theorem exists_bracketed_root_of_isAlgebraic (T : Finset ℝ) (hT : ∀ x ∈ T, IsAlgebraic ℚ x) :
    ∃ (θ : ℝ) (p : ℚ[X]), (0 < θ ∧ θ < 1) ∧ p.eval 0 < 0 ∧ 0 < p.eval 1 ∧ aeval θ p = 0 ∧
      (∀ f : ℚ[X], aeval θ f = 0 → p ∣ f) ∧ ∀ x ∈ T, ∃ f : ℚ[X], aeval θ f = x := by
  classical
  let K := IntermediateField.adjoin ℚ (T : Set ℝ)
  have hfd : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ (hT x hx).isIntegral
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hαi : IsIntegral ℚ (α : ℝ) := (IsIntegral.of_finite ℚ α).map K.val
  have hgen : ∀ x ∈ T, ∃ f : ℚ[X], aeval (α : ℝ) f = x := by
    intro x hx
    have hx' : (⟨x, IntermediateField.subset_adjoin ℚ _ hx⟩ : K) ∈ Algebra.adjoin ℚ {α} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsIntegral.of_finite ℚ α).isAlgebraic, hα]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
    obtain ⟨f, hf⟩ := hx'
    exact ⟨f, (aeval_algHom_apply K.val α f).trans (congrArg K.val hf)⟩
  set P := minpoly ℚ (α : ℝ)
  have hroot : aeval (α : ℝ) P = 0 := minpoly.aeval ℚ _
  obtain ⟨a, b, -, haα, hαb, -, hsign⟩ := exists_rat_btwn_eval_mul_eval_neg
    (minpoly.irreducible hαi) hroot (sub_one_lt (α : ℝ)) (lt_add_one (α : ℝ))
  have hab : (0 : ℝ) < b - a := by linarith
  have hba : b - a ≠ 0 := by
    intro h
    rw [← Rat.cast_sub, h, Rat.cast_zero] at hab
    exact lt_irrefl _ hab
  let A : ℚ[X] := C (b - a) * X + C a
  let B : ℚ[X] := C (b - a)⁻¹ * (X - C a)
  let θ : ℝ := ((α : ℝ) - a) / (b - a)
  have hθA : aeval θ A = (α : ℝ) := by
    simp only [A, map_add, map_mul, aeval_C, aeval_X, θ, eq_ratCast, Rat.cast_sub]
    rw [mul_div_cancel₀ _ hab.ne', sub_add_cancel]
  have hBA : B.comp A = X := by
    simp only [A, B, sub_comp, mul_comp, C_comp, X_comp, add_sub_cancel_right, ← mul_assoc,
      ← C_mul, inv_mul_cancel₀ hba]
    simp
  have hdvd : ∀ f : ℚ[X], aeval θ f = 0 → P.comp A ∣ f := by
    intro f hf
    have h1 : aeval (α : ℝ) (f.comp B) = 0 := by
      rw [← hθA, ← aeval_comp, comp_assoc, hBA, comp_X]
      exact hf
    obtain ⟨w, hw⟩ := minpoly.dvd ℚ _ h1
    refine ⟨w.comp A, ?_⟩
    rw [← mul_comp, ← hw, comp_assoc, hBA, comp_X]
  have hPA : aeval θ (P.comp A) = 0 := by rw [aeval_comp, hθA, hroot]
  have hA0 : A.eval 0 = a := by simp [A]
  have hA1 : A.eval 1 = b := by simp [A]
  have hθ : 0 < θ ∧ θ < 1 := ⟨div_pos (by linarith) hab, (div_lt_one hab).2 (by linarith)⟩
  have hgen' : ∀ x ∈ T, ∃ f : ℚ[X], aeval θ f = x := fun x hx ↦ by
    obtain ⟨f, hf⟩ := hgen x hx
    exact ⟨f.comp A, by rw [aeval_comp, hθA, hf]⟩
  rcases mul_neg_iff.1 hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨θ, -(P.comp A), hθ, by simpa [eval_comp, hA0] using h1,
      by simpa [eval_comp, hA1] using h2, by rw [map_neg, hPA, neg_zero],
      fun f hf ↦ neg_dvd.2 (hdvd f hf), hgen'⟩
  · exact ⟨θ, P.comp A, hθ, by simpa [eval_comp, hA0] using h1,
      by simpa [eval_comp, hA1] using h2, hPA, hdvd, hgen'⟩

end Polynomial
