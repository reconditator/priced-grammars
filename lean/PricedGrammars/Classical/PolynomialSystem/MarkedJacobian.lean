/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Classical.Order.MonomialBounds

/-!
# Nonsingularity at zero of the marked system on its emitting coordinates

Let `𝔉` be a monotone polynomial system on a finite set `V` whose monomials carry mark counts
(`MonotonePolySystem.markedEval`), let `h` be its formal least solution
(`MonotonePolySystem.markedLeastSolution`) and let `E` be the emitting coordinates
(`MonotonePolySystem.IsEmitting`). This file defines the Jacobian `J(x, y)` of the marked system
in the variables `Y` and proves, for a system whose least solution is `𝟙` (the process dies out),
that `J(0, h(0))` restricted to `E` has spectral radius below one. Hence `1 − J(0, h(0))|_E` is
nonsingular, and the determinant of `1 − J(X, h)|_E`, a power series whose constant coefficient
is `det(1 − J(0, h(0))|_E)`, is a unit of `ℝ⟦X⟧`. Nothing is evaluated at a real value of `X`
other than through the constant coefficient, a ring homomorphism.

## Main definitions

* `MonotonePolySystem.markedJacobian` — the Jacobian of the marked system in a commutative
  `ℝ`-algebra, at a value `x` of the mark variable and a point `y`.

## Main results

* `MonotonePolySystem.map_markedJacobian` — ring homomorphisms compatible with `ℝ` commute with
  it; `MonotonePolySystem.markedJacobian_one`, `MonotonePolySystem.markedJacobian_zero` — at
  `x = 1` it is the Jacobian of the system, at `x = 0` that of the unmarked part.
* `MonotonePolySystem.constantCoeff_det_one_sub_markedJacobian` — for any power-series point `y`
  and any family `e` of variables, the constant coefficient of `det(1 − J(X, y)|_e)` is
  `det(1 − J(0, y(0))|_e)` (no hypothesis).
* `Finset.prod_pow_add_sum_mul_one_sub_lt` — a monomial lies strictly above its tangent plane at
  `q ∈ [0, 1]^V` along `𝟙 − q` when its partial derivative in a variable `S` with positive
  exponent and `q_S < 1` vanishes at `q`.
* `MonotonePolySystem.sum_markedJacobian_mul_add_markedEval_le`,
  `MonotonePolySystem.sum_markedJacobian_mul_add_markedEval_lt` — the tangent bound
  `J(x, q)(𝟙 − q) + 𝔉(x, q) ≤ 𝔉(x, 𝟙)` for `x ≥ 0`, `q ∈ [0, 1]^V`, and its strict form.
* `MonotonePolySystem.spectralRadius_markedJacobian_zero_lt_one` — **the spectral radius of
  `J(0, h(0))` on the emitting coordinates is below one**, when the least solution of `𝔉` is `𝟙`.
* `MonotonePolySystem.det_one_sub_markedJacobian_zero_ne_zero` — under the same hypothesis,
  `det(1 − J(0, h(0))|_E) ≠ 0`.
* `MonotonePolySystem.isUnit_det_one_sub_markedJacobian` — under the same hypothesis,
  `det(1 − J(X, h)|_E)` is a unit of `ℝ⟦X⟧`.

## Modeling decisions

* The Jacobian is the formula of the formal partial derivatives,
  `Σ_k coeff · x^mark · a_S · y_S^{a_S − 1} · Π_{T ≠ S} y_T^{a_T}`, with natural subtraction in
  the exponent, as `MonotonePolySystem.jacobian` writes it; it is defined in every commutative
  `ℝ`-algebra, so that the power-series Jacobian and the real one are related by the constant
  coefficient.
* The emitting coordinates are the subtype `{R // F.IsEmitting m R}`, with a decidability
  instance taken as an argument; the restriction is `Matrix.submatrix` along the inclusion.
* The point `h(0)` is used at every coordinate; at a non-emitting coordinate it is `1`
  (`MonotonePolySystem.markedLeastSolution_eq_one_of_not_isEmitting`), so the Jacobian on `E` is
  the Jacobian in the emitting variables with every other variable set to one.
* The spectral radius of a real matrix is that of its complexification,
  `spectralRadius ℂ (A.map Complex.ofReal)`, valued in `ℝ≥0∞`.
* The radius bound is proved by chained subinvariance
  (`Matrix.spectralRadius_lt_one_of_mulVec_le_of_reach`) with the vector `𝟙 − h(0)`, positive on
  the emitting coordinates: the tangent bound makes it subinvariant, a row is strict where it
  has a marked monomial or a monomial whose derivative vanishes at `h(0)`, and an induction on
  the emitting predicate reaches a strict row from every emitting coordinate.

## Scope

* The hypothesis is that the least solution of `𝔉` is `𝟙`; systems with a least solution
  different from `𝟙` somewhere, finite or not, are not treated, and nothing is claimed at a
  positive real value of `X`.
* Only the emitting coordinates are covered; no bound is claimed for the Jacobian on the other
  coordinates.
* The algebraic consequence (that `h` is algebraic over the rational functions) is not proved
  here.

## References

* N. Chomsky and M.-P. Schützenberger, *The algebraic theory of context-free languages*, in
  Computer Programming and Formal Systems, North-Holland, 1963.
* K. Etessami and M. Yannakakis, *Recursive Markov chains, stochastic grammars, and monotone
  systems of nonlinear equations*, J. ACM 56 (2009).

## Tags

monotone polynomial system, Jacobian, spectral radius, formal power series, determinant,
nonsingularity, subinvariant vector
-/

@[expose] public section

open scoped ENNReal Matrix

open PowerSeries

noncomputable section

namespace Finset

/-- The strict tangent bound: for `q ∈ [0, 1]^V`, if the partial derivative in a variable `S` with
`q_S < 1` and positive exponent vanishes at `q`, the monomial lies, at `𝟙`, strictly above its
tangent plane at `q`. -/
theorem prod_pow_add_sum_mul_one_sub_lt {V : Type*} [Fintype V] [DecidableEq V] {q : V → ℝ}
    (hq0 : ∀ S, 0 ≤ q S) (hq1 : ∀ S, q S ≤ 1) (a : V → ℕ) {S : V} (he : 0 < a S) (hqS : q S < 1)
    (hz : q S ^ (a S - 1) * ∏ T ∈ Finset.univ.erase S, q T ^ a T = 0) :
    ∏ T, q T ^ a T + ∑ T, (a T : ℝ) *
      (q T ^ (a T - 1) * ∏ U ∈ Finset.univ.erase T, q U ^ a U) * (1 - q T) < 1 := by
  set s := Finset.univ.erase S with hs
  have hP : ∏ T, q T ^ a T = 0 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun T ↦ q T ^ a T) (Finset.mem_univ S), ← hs]
    obtain ⟨b, hb⟩ : ∃ b, a S = b + 1 := ⟨a S - 1, by omega⟩
    rw [hb] at hz ⊢
    simp only [Nat.add_sub_cancel] at hz
    rw [pow_succ, mul_comm (q S ^ b) (q S), mul_assoc, hz, mul_zero]
  have hD : ∑ T, (a T : ℝ) *
      (q T ^ (a T - 1) * ∏ U ∈ Finset.univ.erase T, q U ^ a U) * (1 - q T)
      = q S ^ a S * ∑ T ∈ s, (a T : ℝ) *
        (q T ^ (a T - 1) * ∏ U ∈ s.erase T, q U ^ a U) * (1 - q T) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ S), ← hs, hz, mul_zero, zero_mul,
      zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hST : S ∈ Finset.univ.erase T :=
      Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hT).1 h.symm, Finset.mem_univ S⟩
    rw [← Finset.mul_prod_erase _ (fun U ↦ q U ^ a U) hST, Finset.erase_right_comm]
    ring
  have hs1 : ∏ T ∈ s, q T ^ a T + ∑ T ∈ s, (a T : ℝ) *
      (q T ^ (a T - 1) * ∏ U ∈ s.erase T, q U ^ a U) * (1 - q T) ≤ 1 := by
    simpa using prod_pow_add_sum_le s a (a := q) (b := 1) (fun i _ _ ↦ hq0 i) fun i _ _ ↦ hq1 i
  have hs0 : 0 ≤ ∏ T ∈ s, q T ^ a T := Finset.prod_nonneg fun T _ ↦ pow_nonneg (hq0 T) _
  have hpow : q S ^ a S < 1 := pow_lt_one₀ (hq0 S) hqS he.ne'
  rw [hP, hD, zero_add]
  calc q S ^ a S * _ ≤ q S ^ a S * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (hq0 S) _)
    _ < 1 := by rw [mul_one]; exact hpow

end Finset

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] (F : MonotonePolySystem V)
  (m : ∀ R, F.Monomial R → ℕ)

/-- The **Jacobian of the marked system** in a commutative `ℝ`-algebra `A`, at a value `x` of the
mark variable and a point `y ∈ A^V`: the matrix of the formal partial derivatives in the
variables `Y`,
`J(R, S) = Σ_k coeff R k · x ^ m R k · a_S · y_S^{a_S − 1} · Π_{T ≠ S} y_T^{a_T}`
with `a = exponent R k` (natural subtraction in the exponent; a term with `a_S = 0` carries the
factor `0`). -/
def markedJacobian {A : Type*} [CommSemiring A] [Algebra ℝ A] (x : A) (y : V → A) :
    Matrix V V A :=
  Matrix.of fun R S ↦ ∑ k, algebraMap ℝ A (F.coeff R k) * x ^ m R k *
    ((F.exponent R k S : A) *
      (y S ^ (F.exponent R k S - 1) * ∏ T ∈ Finset.univ.erase S, y T ^ F.exponent R k T))

variable {F m}

theorem markedJacobian_apply {A : Type*} [CommSemiring A] [Algebra ℝ A] (x : A) (y : V → A)
    (R S : V) :
    F.markedJacobian m x y R S = ∑ k, algebraMap ℝ A (F.coeff R k) * x ^ m R k *
      ((F.exponent R k S : A) *
        (y S ^ (F.exponent R k S - 1) * ∏ T ∈ Finset.univ.erase S, y T ^ F.exponent R k T)) :=
  rfl

/-- A ring homomorphism compatible with the embeddings of `ℝ` commutes with the Jacobian of the
marked system. -/
theorem map_markedJacobian {A B : Type*} [CommSemiring A] [Algebra ℝ A] [CommSemiring B]
    [Algebra ℝ B] (φ : A →+* B) (hφ : ∀ c : ℝ, φ (algebraMap ℝ A c) = algebraMap ℝ B c)
    (x : A) (y : V → A) (R S : V) :
    φ (F.markedJacobian m x y R S) = F.markedJacobian m (φ x) (fun S ↦ φ (y S)) R S := by
  simp [markedJacobian_apply, map_sum, map_mul, map_pow, map_prod, hφ]

/-- At `x = 1` the Jacobian of the marked system is the Jacobian of the system. -/
theorem markedJacobian_one (y : V → ℝ) : F.markedJacobian m (1 : ℝ) y = F.jacobian y := by
  ext R S
  simp [markedJacobian_apply, jacobian_apply]

/-- At `x = 0` the Jacobian of the marked system is the Jacobian of the system with the marked
monomials deleted. -/
theorem markedJacobian_zero (y : V → ℝ) :
    F.markedJacobian m (0 : ℝ) y = (F.unmarkedPart m).jacobian y := by
  ext R S
  simp only [markedJacobian_apply, jacobian_apply, unmarkedPart, Algebra.algebraMap_self,
    RingHom.id_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : m R k = 0
  · simp [hk]
  · simp [hk, zero_pow hk]

/-- **The constant coefficient of the determinant is the determinant at `X = 0`**: for a vector
`y` of power series and a family `e` of variables, the constant coefficient of
`det(1 − J(X, y)|_e)` is `det(1 − J(0, y(0))|_e)`. -/
theorem constantCoeff_det_one_sub_markedJacobian {W : Type*} [Fintype W] [DecidableEq W]
    (e : W → V) (y : V → PowerSeries ℝ) :
    constantCoeff (1 - (F.markedJacobian m X y).submatrix e e).det
      = (1 - (F.markedJacobian m (0 : ℝ) fun R ↦ constantCoeff (y R)).submatrix e e).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  have h := map_markedJacobian (F := F) (m := m) (constantCoeff (R := ℝ)) (fun c ↦ by simp) X y
    (e i) (e j)
  rw [constantCoeff_X] at h
  simp [Matrix.one_apply, apply_ite, h]

/-! ### The tangent bound at a point of the unit cube -/

/-- The Jacobian of the marked system and the marked system, read along `𝟙 − q`, in one row. -/
theorem sum_markedJacobian_mul_add_markedEval_eq (x : ℝ) (q : V → ℝ) (R : V) :
    ∑ S, F.markedJacobian m x q R S * (1 - q S) + F.markedEval m x q R
      = ∑ k, F.coeff R k * x ^ m R k * (∏ T, q T ^ F.exponent R k T +
        ∑ S, (F.exponent R k S : ℝ) * (q S ^ (F.exponent R k S - 1) *
          ∏ T ∈ Finset.univ.erase S, q T ^ F.exponent R k T) * (1 - q S)) := by
  simp only [markedJacobian_apply, markedEval, Algebra.algebraMap_self, RingHom.id_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, Finset.mul_sum, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ by ring

/-- **The tangent bound of the marked system** at `q ∈ [0, 1]^V` and a mark value `x ≥ 0`:
`J(x, q)(𝟙 − q) + 𝔉(x, q) ≤ 𝔉(x, 𝟙)` in every row. -/
theorem sum_markedJacobian_mul_add_markedEval_le {x : ℝ} (hx : 0 ≤ x) {q : V → ℝ}
    (hq0 : ∀ S, 0 ≤ q S) (hq1 : ∀ S, q S ≤ 1) (R : V) :
    ∑ S, F.markedJacobian m x q R S * (1 - q S) + F.markedEval m x q R
      ≤ F.markedEval m x 1 R := by
  have key : ∀ k : F.Monomial R, ∏ T, q T ^ F.exponent R k T + ∑ S, (F.exponent R k S : ℝ) *
      (q S ^ (F.exponent R k S - 1) * ∏ T ∈ Finset.univ.erase S, q T ^ F.exponent R k T) *
        (1 - q S) ≤ 1 := fun k ↦ by
    simpa using Finset.prod_pow_add_sum_le Finset.univ (F.exponent R k) (a := q) (b := 1)
      (fun i _ _ ↦ hq0 i) fun i _ _ ↦ hq1 i
  rw [sum_markedJacobian_mul_add_markedEval_eq]
  simp only [markedEval, Algebra.algebraMap_self, RingHom.id_apply, Pi.one_apply, one_pow,
    Finset.prod_const_one, mul_one]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right
    (mul_nonneg (F.coeff_nonneg R k) (pow_nonneg hx _)) (key k)

/-- **The strict tangent bound of the marked system**: strict in a row with a monomial of
positive weight `coeff · x^mark` whose partial derivative in a variable `S` with `q_S < 1` and
positive exponent vanishes at `q`. -/
theorem sum_markedJacobian_mul_add_markedEval_lt {x : ℝ} (hx : 0 ≤ x) {q : V → ℝ}
    (hq0 : ∀ S, 0 ≤ q S) (hq1 : ∀ S, q S ≤ 1) {R : V} {k : F.Monomial R} {S : V}
    (hk : 0 < F.coeff R k * x ^ m R k) (he : 0 < F.exponent R k S) (hqS : q S < 1)
    (hz : q S ^ (F.exponent R k S - 1) *
      ∏ T ∈ Finset.univ.erase S, q T ^ F.exponent R k T = 0) :
    ∑ S, F.markedJacobian m x q R S * (1 - q S) + F.markedEval m x q R
      < F.markedEval m x 1 R := by
  have key : ∀ k : F.Monomial R, ∏ T, q T ^ F.exponent R k T + ∑ S, (F.exponent R k S : ℝ) *
      (q S ^ (F.exponent R k S - 1) * ∏ T ∈ Finset.univ.erase S, q T ^ F.exponent R k T) *
        (1 - q S) ≤ 1 := fun k ↦ by
    simpa using Finset.prod_pow_add_sum_le Finset.univ (F.exponent R k) (a := q) (b := 1)
      (fun i _ _ ↦ hq0 i) fun i _ _ ↦ hq1 i
  rw [sum_markedJacobian_mul_add_markedEval_eq]
  simp only [markedEval, Algebra.algebraMap_self, RingHom.id_apply, Pi.one_apply, one_pow,
    Finset.prod_const_one, mul_one]
  refine Finset.sum_lt_sum (fun k _ ↦ mul_le_of_le_one_right
    (mul_nonneg (F.coeff_nonneg R k) (pow_nonneg hx _)) (key k)) ⟨k, Finset.mem_univ k, ?_⟩
  exact mul_lt_of_lt_one_right hk (Finset.prod_pow_add_sum_mul_one_sub_lt hq0 hq1 _ he hqS hz)

/-! ### Nonsingularity at `X = 0` -/

/-- **The Jacobian at `X = 0` on the emitting coordinates has spectral radius below one.** For a
system whose least solution is `𝟙` (the process dies out), the Jacobian of the marked system at
`X = 0` and at the constant coefficients of the formal least solution, restricted to the emitting
coordinates, has spectral radius below one. The non-emitting coordinates of the point are `1`
(`MonotonePolySystem.markedLeastSolution_eq_one_of_not_isEmitting`). -/
theorem spectralRadius_markedJacobian_zero_lt_one [DecidablePred (F.IsEmitting m)]
    (h1 : F.leastSolution = 1) :
    spectralRadius ℂ (((F.markedJacobian m (0 : ℝ)
      fun R ↦ constantCoeff (F.markedLeastSolution m R)).submatrix
        (Subtype.val : {R // F.IsEmitting m R} → V)
        (Subtype.val : {R // F.IsEmitting m R} → V)).map Complex.ofReal) < 1 := by
  set q : V → ℝ := fun R ↦ constantCoeff (F.markedLeastSolution m R) with hqdef
  set J := F.markedJacobian m (0 : ℝ) q with hJdef
  set A : Matrix {R // F.IsEmitting m R} {R // F.IsEmitting m R} ℝ :=
    J.submatrix Subtype.val Subtype.val with hAdef
  have hfin : ∀ R, F.leastSolution R ≠ ⊤ := fun R ↦ by simp [h1]
  have hfix := markedEval_markedLeastSolution_of_ne_top (m := m) hfin
  have hq0 : ∀ R, 0 ≤ q R := fun R ↦ by
    simpa [hqdef, coeff_zero_eq_constantCoeff_apply] using
      coeff_markedLeastSolution_nonneg (F := F) (m := m) R 0
  have hqE : ∀ R, ¬ F.IsEmitting m R → q R = 1 := fun R hR ↦ by
    simp [hqdef, markedLeastSolution_eq_one_of_not_isEmitting hR (congrFun h1 R)]
  have hqlt : ∀ R, F.IsEmitting m R → q R < 1 := fun R hR ↦
    constantCoeff_markedLeastSolution_lt_one h1 hR
  have hq1 : ∀ R, q R ≤ 1 := fun R ↦ by
    by_cases hR : F.IsEmitting m R
    · exact (hqlt R hR).le
    · exact (hqE R hR).le
  have hqfix : ∀ R, F.markedEval m (0 : ℝ) q R = q R := fun R ↦ by
    have h := map_markedEval (F := F) (m := m) (constantCoeff (R := ℝ)) (fun c ↦ by simp) X
      (F.markedLeastSolution m) R
    rw [hfix, constantCoeff_X] at h
    exact h.symm
  have hprob : ∀ R, ∑ k, F.coeff R k = 1 :=
    F.isProbabilistic_iff.1 (F.isProbabilistic_of_leastSolution_eq_one h1)
  have hone : ∀ R, F.markedEval m (0 : ℝ) 1 R ≤ 1 := fun R ↦ by
    rw [← hprob R]
    simp only [markedEval, Algebra.algebraMap_self, RingHom.id_apply, Pi.one_apply, one_pow,
      Finset.prod_const_one, mul_one]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (F.coeff_nonneg R k)
      (pow_le_one₀ le_rfl zero_le_one)
  have hmarked : ∀ R (k : F.Monomial R), 0 < F.coeff R k → 0 < m R k →
      F.markedEval m (0 : ℝ) 1 R < 1 := fun R k hk hm ↦ by
    rw [← hprob R]
    simp only [markedEval, Algebra.algebraMap_self, RingHom.id_apply, Pi.one_apply, one_pow,
      Finset.prod_const_one, mul_one]
    refine Finset.sum_lt_sum (fun k _ ↦ mul_le_of_le_one_right (F.coeff_nonneg R k)
      (pow_le_one₀ le_rfl zero_le_one)) ⟨k, Finset.mem_univ k, ?_⟩
    rw [zero_pow hm.ne', mul_zero]
    exact hk
  have hJnn : ∀ R S, 0 ≤ J R S := fun R S ↦ by
    rw [hJdef, markedJacobian_zero]
    exact (F.unmarkedPart m).jacobian_nonneg hq0 R S
  have hAnn : ∀ i j, 0 ≤ A i j := fun i j ↦ hJnn i j
  set v : {R // F.IsEmitting m R} → ℝ := fun i ↦ 1 - q i with hvdef
  have hv : ∀ i, 0 < v i := fun i ↦ sub_pos.2 (hqlt i i.2)
  have hAv : ∀ i, (A *ᵥ v) i = ∑ S, J i S * (1 - q S) := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, ← Fintype.sum_subtype_add_sum_subtype (F.IsEmitting m)
      (fun S ↦ J i S * (1 - q S))]
    have h0 : ∑ S : {S // ¬ F.IsEmitting m S}, J i S * (1 - q S) = 0 :=
      Finset.sum_eq_zero fun S _ ↦ by rw [hqE S S.2, sub_self, mul_zero]
    rw [h0, add_zero]
    rfl
  have hle : ∀ R, ∑ S, J R S * (1 - q S) + q R ≤ 1 := fun R ↦ by
    have h := sum_markedJacobian_mul_add_markedEval_le (m := m) le_rfl hq0 hq1 R
    rw [hqfix] at h
    exact h.trans (hone R)
  have hsub : ∀ i, (A *ᵥ v) i ≤ v i := fun i ↦ by
    rw [hAv]
    linarith [hle i]
  have hstrict : ∀ i : {R // F.IsEmitting m R}, ∑ S, J i S * (1 - q S) + q i < 1 →
      (A *ᵥ v) i < v i := fun i h ↦ by
    rw [hAv]
    simp only [hvdef]
    linarith
  -- every emitting coordinate reaches a strict row
  have hreach : ∀ R (hR : F.IsEmitting m R), ∃ j : {R // F.IsEmitting m R},
      (j = ⟨R, hR⟩ ∨ A.Reachable ⟨R, hR⟩ j) ∧ (A *ᵥ v) j < v j := by
    intro R hR
    induction hR with
    | @marked R k hk hm =>
      refine ⟨_, Or.inl rfl, hstrict _ ?_⟩
      have h := sum_markedJacobian_mul_add_markedEval_le (m := m) le_rfl hq0 hq1 R
      rw [hqfix] at h
      exact h.trans_lt (hmarked _ k hk hm)
    | @child R S k hk he hS ih =>
      obtain ⟨j, hj, hjs⟩ := ih
      by_cases hm : m R k = 0
      · by_cases hz : q S ^ (F.exponent R k S - 1) *
            ∏ T ∈ Finset.univ.erase S, q T ^ F.exponent R k T = 0
        · refine ⟨_, Or.inl rfl, hstrict _ ?_⟩
          have h := sum_markedJacobian_mul_add_markedEval_lt (m := m) le_rfl hq0 hq1
            (k := k) (by rwa [hm, pow_zero, mul_one]) he (hqlt S hS) hz
          rw [hqfix] at h
          exact h.trans_le (hone R)
        · have hX : 0 < q S ^ (F.exponent R k S - 1) *
              ∏ T ∈ Finset.univ.erase S, q T ^ F.exponent R k T :=
            lt_of_le_of_ne (mul_nonneg (pow_nonneg (hq0 S) _)
              (Finset.prod_nonneg fun T _ ↦ pow_nonneg (hq0 T) _)) (Ne.symm hz)
          have hpos : 0 < A ⟨R, IsEmitting.child k hk he hS⟩ ⟨S, hS⟩ := by
            change 0 < J R S
            rw [hJdef, markedJacobian_apply]
            simp only [Algebra.algebraMap_self, RingHom.id_apply]
            refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k' ↦ F.coeff R k' *
              (0 : ℝ) ^ m R k' * ((F.exponent R k' S : ℝ) * (q S ^ (F.exponent R k' S - 1) *
                ∏ T ∈ Finset.univ.erase S, q T ^ F.exponent R k' T))) (fun k' _ ↦ ?_)
                  (Finset.mem_univ k))
            · simp only [hm, pow_zero, mul_one]
              exact mul_pos hk (mul_pos (Nat.cast_pos.2 he) hX)
            · exact mul_nonneg (mul_nonneg (F.coeff_nonneg R k') (pow_nonneg le_rfl _))
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (hq0 S) _)
                  (Finset.prod_nonneg fun T _ ↦ pow_nonneg (hq0 T) _)))
          refine ⟨j, Or.inr ?_, hjs⟩
          rcases hj with rfl | hj
          · exact Matrix.reachable_of_apply_pos hpos
          · exact (Matrix.reachable_of_apply_pos hpos).trans hAnn hj
      · refine ⟨_, Or.inl rfl, hstrict _ ?_⟩
        have h := sum_markedJacobian_mul_add_markedEval_le (m := m) le_rfl hq0 hq1 R
        rw [hqfix] at h
        exact h.trans_lt (hmarked _ k hk (Nat.pos_of_ne_zero hm))
  rcases isEmpty_or_nonempty {R // F.IsEmitting m R} with hE | hE
  · rw [spectrum.SpectralRadius.of_subsingleton]
    exact zero_lt_one
  · refine Matrix.spectralRadius_lt_one_of_mulVec_le_of_reach hAnn hv hsub fun i ↦ ?_
    obtain ⟨j, hj, hjs⟩ := hreach i.1 i.2
    rcases hj with hj | ⟨k, -, hk⟩
    · exact ⟨j, 0, by simp [hj], hjs⟩
    · exact ⟨j, k, hk, hjs⟩

/-- **`1 − J(0, h(0))` on the emitting coordinates is nonsingular**, for a system whose least
solution is `𝟙`, `h` the formal least solution. -/
theorem det_one_sub_markedJacobian_zero_ne_zero [DecidablePred (F.IsEmitting m)]
    (h1 : F.leastSolution = 1) :
    (1 - (F.markedJacobian m (0 : ℝ)
      fun R ↦ constantCoeff (F.markedLeastSolution m R)).submatrix
        (Subtype.val : {R // F.IsEmitting m R} → V)
        (Subtype.val : {R // F.IsEmitting m R} → V)).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_one_sub_of_summable_pow_entry
    (Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (spectralRadius_markedJacobian_zero_lt_one h1)))).ne_zero

/-- **Nonsingularity at `X = 0`, formally**: for a system whose least solution is `𝟙`, the
determinant of `1 − J(X, h)` restricted to the emitting coordinates, `h` the formal least solution,
is a unit of `ℝ⟦X⟧`; its constant coefficient is `det(1 − J(0, h(0)))` on those coordinates
(`MonotonePolySystem.constantCoeff_det_one_sub_markedJacobian`), which is nonzero. -/
theorem isUnit_det_one_sub_markedJacobian [DecidablePred (F.IsEmitting m)]
    (h1 : F.leastSolution = 1) :
    IsUnit (1 - (F.markedJacobian m X (F.markedLeastSolution m)).submatrix
      (Subtype.val : {R // F.IsEmitting m R} → V)
      (Subtype.val : {R // F.IsEmitting m R} → V)).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_det_one_sub_markedJacobian]
  exact (det_one_sub_markedJacobian_zero_ne_zero h1).isUnit

end MonotonePolySystem
