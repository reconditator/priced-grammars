/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.MarkedJacobian
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Rationality of the marked generating function of a right-linear system

Let `𝔉` be a monotone polynomial system on a finite set `V` with mark counts on its monomials
(`MonotonePolySystem.markedEval`), and suppose it is *right-linear*: every monomial with nonzero
coefficient has total degree at most one in the variables. Then the marked system is affine,
`𝔉(X, y) = 𝔉(X, 0) + J(X) y`, with a polynomial matrix `J(X)` that does not depend on `y`. When the
least solution of `𝔉` is `𝟙`, restricting to the emitting coordinates, where `det(1 − J)` is a
unit power series (`MonotonePolySystem.isUnit_det_one_sub_markedJacobian`), Cramer's rule shows
that every coordinate of the formal least solution `h` is rational: `q · h_R = p` for polynomials
`p`, `q` with `q(0) ≠ 0`.

## Main results

* `MonotonePolySystem.markedJacobian_eq_of_linear` — in the right-linear case the Jacobian of the
  marked system does not depend on the point.
* `MonotonePolySystem.markedEval_eq_add_sum_of_linear` — in the right-linear case
  `𝔉(x, y)_R = 𝔉(x, 0)_R + Σ_S J(x, y)(R, S) y_S`.
* `MonotonePolySystem.exists_mul_markedLeastSolution_eq_of_linear` — **rationality**: for a
  right-linear system whose least solution is `𝟙`, every `h_R` satisfies `q · h_R = p` in `ℝ⟦X⟧`
  for some `p, q ∈ ℝ[X]` with `q.coeff 0 ≠ 0`.
* `MonotonePolySystem.exponent_eq_of_linear` — in a monomial of total degree at most one, a
  variable with positive exponent has exponent one and the others zero.

## Modeling decisions

* Right-linearity is read on the monomials with nonzero coefficient; monomials with coefficient
  `0` may have any exponents.
* The denominator is `q = det(1 − J(X)|_E)`, `E` the emitting coordinates, and the numerator is a
  coordinate of `adj(1 − J(X)|_E) b(X)`, where `b(X)` collects the monomials without a variable of
  `E`; the non-emitting variables are `1`
  (`MonotonePolySystem.markedLeastSolution_eq_one_of_not_isEmitting`). At a non-emitting
  coordinate `p = q = 1`.
* `q(0) ≠ 0` is read as `q.coeff 0 ≠ 0`; it comes from the constant coefficient of the unit
  determinant, so no real value of `X` is used.

## Scope

* The hypothesis that the least solution of `𝔉` is `𝟙` is used for the unit determinant and for
  `h = 1` off the emitting coordinates; right-linear systems with another finite least solution are
  not treated here.
* Only one mark variable; the result does not identify a minimal or reduced form of `p / q`.
* Nothing here claims rationality for branching systems; their algebraicity is
  `MonotonePolySystem.isAlgebraic_markedLeastSolution`, which this file does not use.

## Tags

right-linear system, rational generating function, Cramer's rule, formal power series,
monotone polynomial system
-/

@[expose] public section

open PowerSeries

open scoped Matrix

noncomputable section

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} {m : ∀ R, F.Monomial R → ℕ}

/-- In a monomial of total degree at most one with a variable `S` of positive exponent, `S` has
exponent one and every other variable exponent zero. -/
theorem exponent_eq_of_linear {R : V} {k : F.Monomial R} (hlin : ∑ S, F.exponent R k S ≤ 1)
    {S : V} (hS : F.exponent R k S ≠ 0) :
    F.exponent R k S = 1 ∧ ∀ T, T ≠ S → F.exponent R k T = 0 := by
  classical
  have h1 : F.exponent R k S ≤ 1 :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ S)).trans hlin
  refine ⟨by omega, fun T hT ↦ ?_⟩
  have h2 : F.exponent R k S + F.exponent R k T ≤ 1 := by
    rw [← Finset.sum_pair hT.symm]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hlin
  omega

variable [DecidableEq V]

/-- **In the right-linear case the Jacobian does not depend on the point**: when every monomial
with nonzero coefficient has total degree at most one, `J(x, y) = J(x, y')`. -/
theorem markedJacobian_eq_of_linear
    (hlin : ∀ R k, F.coeff R k ≠ 0 → ∑ S, F.exponent R k S ≤ 1)
    {A : Type*} [CommSemiring A] [Algebra ℝ A] (x : A) (y y' : V → A) :
    F.markedJacobian m x y = F.markedJacobian m x y' := by
  ext R S
  simp only [markedJacobian_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hc : F.coeff R k = 0
  · simp [hc]
  by_cases hS : F.exponent R k S = 0
  · simp [hS]
  obtain ⟨hS1, hT0⟩ := exponent_eq_of_linear (hlin R k hc) hS
  have hp : ∀ z : V → A, ∏ T ∈ Finset.univ.erase S, z T ^ F.exponent R k T = 1 := fun z ↦
    Finset.prod_eq_one fun T hT ↦ by rw [hT0 T (Finset.ne_of_mem_erase hT), pow_zero]
  rw [hp, hp, hS1]
  simp

/-- **The right-linear marked system is affine**: when every monomial with nonzero coefficient
has total degree at most one, `𝔉(x, y) = 𝔉(x, 0) + J(x, y) y` in every row. -/
theorem markedEval_eq_add_sum_of_linear
    (hlin : ∀ R k, F.coeff R k ≠ 0 → ∑ S, F.exponent R k S ≤ 1)
    {A : Type*} [CommSemiring A] [Algebra ℝ A] (x : A) (y : V → A) (R : V) :
    F.markedEval m x y R = F.markedEval m x 0 R + ∑ S, F.markedJacobian m x y R S * y S := by
  simp only [markedEval, markedJacobian_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hc : F.coeff R k = 0
  · simp [hc]
  by_cases h0 : ∑ S, F.exponent R k S = 0
  · have hz : ∀ S, F.exponent R k S = 0 := fun S ↦
      (Finset.sum_eq_zero_iff.1 h0) S (Finset.mem_univ S)
    simp [hz]
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨hS1, hT0⟩ := exponent_eq_of_linear (hlin R k hc) hS
  have hprod : ∀ z : V → A, ∏ T, z T ^ F.exponent R k T = z S := fun z ↦ by
    rw [Finset.prod_eq_single S (fun T _ hT ↦ by rw [hT0 T hT, pow_zero]) (by simp), hS1,
      pow_one]
  have hsum : ∑ T, algebraMap ℝ A (F.coeff R k) * x ^ m R k * ((F.exponent R k T : A) *
      (y T ^ (F.exponent R k T - 1) * ∏ U ∈ Finset.univ.erase T, y U ^ F.exponent R k U)) * y T
        = algebraMap ℝ A (F.coeff R k) * x ^ m R k * y S := by
    rw [Finset.sum_eq_single S (fun T _ hT ↦ by rw [hT0 T hT]; simp) (by simp)]
    have hp : ∏ U ∈ Finset.univ.erase S, y U ^ F.exponent R k U = 1 :=
      Finset.prod_eq_one fun U hU ↦ by rw [hT0 U (Finset.ne_of_mem_erase hU), pow_zero]
    rw [hp, hS1]
    simp
  rw [hsum, hprod, hprod]
  simp

omit [DecidableEq V] in
/-- **The formal least solution of a right-linear system is rational.** When every monomial
with nonzero coefficient has total degree at most one in the variables and the least solution of
the system is `𝟙`, every
coordinate of the formal least solution is a quotient `p / q` of polynomials with `q(0) ≠ 0`:
`q · h_R = p` in `ℝ⟦X⟧`. -/
theorem exists_mul_markedLeastSolution_eq_of_linear (h1 : F.leastSolution = 1)
    (hlin : ∀ R k, F.coeff R k ≠ 0 → ∑ S, F.exponent R k S ≤ 1) (R : V) :
    ∃ p q : Polynomial ℝ, q.coeff 0 ≠ 0 ∧ (q : PowerSeries ℝ) * F.markedLeastSolution m R = p := by
  classical
  by_cases hR : F.IsEmitting m R
  swap
  · refine ⟨1, 1, by simp, ?_⟩
    rw [markedLeastSolution_eq_one_of_not_isEmitting hR (congrFun h1 R)]
    simp
  set h := F.markedLeastSolution m with hhdef
  set ι : Polynomial ℝ →+* PowerSeries ℝ := Polynomial.coeToPowerSeries.ringHom with hιdef
  have hι : ∀ c : ℝ, ι (algebraMap ℝ (Polynomial ℝ) c) = algebraMap ℝ (PowerSeries ℝ) c :=
    fun c ↦ by simp [hιdef, Polynomial.algebraMap_eq]
  have hιX : ι Polynomial.X = X := by simp [hιdef]
  have hfix : F.markedEval m X h = h :=
    markedEval_markedLeastSolution_of_ne_top (F := F) (m := m) fun R ↦ by simp [h1]
  have hone : ∀ S, ¬ F.IsEmitting m S → h S = 1 := fun S hS ↦
    markedLeastSolution_eq_one_of_not_isEmitting hS (congrFun h1 S)
  set Jp := F.markedJacobian m (Polynomial.X : Polynomial ℝ) 0 with hJpdef
  have hJ : ∀ i j, F.markedJacobian m X h i j = ι (Jp i j) := fun i j ↦ by
    rw [hJpdef, map_markedJacobian ι hι, hιX, markedJacobian_eq_of_linear hlin X h]
  have hb : ∀ i, F.markedEval m X 0 i = ι (F.markedEval m (Polynomial.X : Polynomial ℝ) 0 i) :=
    fun i ↦ by
      rw [map_markedEval ι hι, hιX]
      congr 1
  set Mp : Matrix {S // F.IsEmitting m S} {S // F.IsEmitting m S} (Polynomial ℝ) :=
    1 - Jp.submatrix Subtype.val Subtype.val with hMpdef
  set bp : {S // F.IsEmitting m S} → Polynomial ℝ := fun i ↦
    F.markedEval m (Polynomial.X : Polynomial ℝ) 0 i +
      ∑ S : {S // ¬ F.IsEmitting m S}, Jp i S with hbpdef
  have hsys : ∀ i, (ι.mapMatrix Mp *ᵥ fun j ↦ h j) i = ι (bp i) := by
    intro i
    have e := markedEval_eq_add_sum_of_linear (m := m) hlin X h i
    rw [congrFun hfix i, ← Fintype.sum_subtype_add_sum_subtype (F.IsEmitting m)] at e
    have e2 : ∑ S : {S // ¬ F.IsEmitting m S}, F.markedJacobian m X h i S * h S
        = ∑ S : {S // ¬ F.IsEmitting m S}, ι (Jp i S) :=
      Finset.sum_congr rfl fun S _ ↦ by rw [hone S S.2, mul_one, hJ]
    rw [e2, hb] at e
    simp only [Matrix.mulVec, dotProduct, hMpdef, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.submatrix_apply, map_sub, sub_mul,
      Finset.sum_sub_distrib, hbpdef, map_add, map_sum]
    simp only [apply_ite ι, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    simp only [hJ] at e
    linear_combination e
  have hM : ι.mapMatrix Mp = 1 - (F.markedJacobian m X h).submatrix Subtype.val Subtype.val := by
    ext i j
    simp [hMpdef, Matrix.one_apply, apply_ite ι, hJ]
  have hunit : IsUnit (ι Mp.det) := by
    rw [RingHom.map_det, hM]
    exact isUnit_det_one_sub_markedJacobian h1
  refine ⟨(Mp.adjugate *ᵥ bp) ⟨R, hR⟩, Mp.det, ?_, ?_⟩
  · have h0 := (PowerSeries.isUnit_iff_constantCoeff.1 hunit).ne_zero
    rwa [← coeff_zero_eq_constantCoeff_apply, hιdef, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeff_coe] at h0
  · have hcr := congrArg (fun v ↦ (ι.mapMatrix Mp).adjugate *ᵥ v) (funext hsys)
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hcr
    have hcr' := congrFun hcr ⟨R, hR⟩
    rw [← RingHom.map_adjugate, ← RingHom.map_det] at hcr'
    have hmv := RingHom.map_mulVec ι Mp.adjugate bp ⟨R, hR⟩
    simp only [Pi.smul_apply, smul_eq_mul] at hcr'
    change ι Mp.det * h R = ι ((Mp.adjugate *ᵥ bp) ⟨R, hR⟩)
    rw [hcr', hmv]
    rfl

end MonotonePolySystem
