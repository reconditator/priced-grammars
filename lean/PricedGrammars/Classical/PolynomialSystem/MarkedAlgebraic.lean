/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import PricedGrammars.Classical.PolynomialSystem.MarkedJacobian
import Mathlib.RingTheory.LaurentSeries
import PricedGrammars.Classical.FieldTheory.ExpLogTranscendental
import PricedGrammars.Classical.FieldTheory.JacobianAlgebraic

/-!
# Algebraicity of the marked generating function, and the excluded laws

Let `𝔉` be a monotone polynomial system on a finite set `V` whose least solution is `𝟙` (the
multitype branching process it describes dies out almost surely), with mark counts on its
monomials (`MonotonePolySystem.markedEval`), and let `h` be its formal least solution
(`MonotonePolySystem.markedLeastSolution`). This file proves that every coordinate `h_R` is
algebraic over the polynomials `ℝ[X]` (the commutative, nonnegative form of the
Chomsky–Schützenberger theorem for the marked count), and deduces that no coordinate is the
Poisson generating function at a rate `a > 0` nor the logarithmic one at `0 < c < 1`, as power
series and as coefficient sequences.

## Main results

* `MonotonePolySystem.apply_markedEval_eq_markedJacobian` — a derivation that kills the
  coefficients and the mark variable and sends `y_S` to `δ_{S s}` sends `𝔉(x, y)_R` to
  `J(x, y)(R, s)` (no hypothesis on the system).
* `MonotonePolySystem.isAlgebraic_markedLeastSolution` — **algebraicity**: for a system whose
  least solution is `𝟙` and any mark, `IsAlgebraic ℝ[X] (h R)` for every `R`.
* `MonotonePolySystem.markedLeastSolution_ne_mk_poissonMeasure_real`,
  `MonotonePolySystem.coeff_markedLeastSolution_ne_poissonMeasure_real` — under the same
  hypothesis, for every `a > 0`, `h_R` is not `Σ_k e^{−a} a^k / k! · X^k` and its coefficients are
  not the Poisson masses.
* `MonotonePolySystem.markedLeastSolution_ne_mk_pow_div_neg_mul_log`,
  `MonotonePolySystem.coeff_markedLeastSolution_ne_pow_div_neg_mul_log` — under the same
  hypothesis, for every `0 < c < 1`, `h_R` is not `Σ_{k ≥ 1} c^k / (−k log(1 − c)) · X^k` and its
  coefficients are not the logarithmic masses.

## Modeling decisions

* The emitting coordinates `E` (`MonotonePolySystem.IsEmitting`) carry the variables; every
  other variable is replaced by `1`, its value in `h`
  (`MonotonePolySystem.markedLeastSolution_eq_one_of_not_isEmitting`). The system is presented as
  the square family `Y_i − 𝔉(X, Y)_i` (`i ∈ E`) in `MvPolynomial E ℝ[X]`, with the mark variable
  as the constant `X ∈ ℝ[X]`.
* The solution is `h|_E` read in the Laurent series `ℝ⸨X⸩`, a field containing `ℝ⟦X⟧` through
  the injective coercion; the Jacobian determinant there is the image of the unit
  `det(1 − J(X, h)|_E)` (`MonotonePolySystem.isUnit_det_one_sub_markedJacobian`), hence nonzero,
  and the Jacobian criterion `MvPolynomial.isAlgebraic_of_det_jacobian_ne_zero` applies.
  Algebraicity is carried back to `ℝ⟦X⟧` along the injective `ℝ[X]`-algebra map.
* The excluded laws are those of `ProbabilityTheory.not_isAlgebraic_mk_poissonMeasure_real` and
  `ProbabilityTheory.not_isAlgebraic_mk_pow_div_neg_mul_log`: the Poisson masses
  `(poissonMeasure a).real {k}` and the logarithmic masses `c^k / (−k log(1 − c))` (`0` at
  `k = 0`).

## Scope

* The hypothesis is that the least solution of `𝔉` is `𝟙`; systems whose least solution differs
  from `𝟙` somewhere are not treated.
* Algebraicity is over `ℝ[X]` (equivalently over the rational functions); no degree bound and no
  explicit annihilating polynomial is given.
* The excluded laws are the two named families; other transcendental laws are excluded through
  the algebraicity theorem only when their transcendence is proved elsewhere.
* Nothing here identifies the coefficients of `h_R` with the law of a count of a branching
  process.

## References

* N. Chomsky and M.-P. Schützenberger, *The algebraic theory of context-free languages*, in
  Computer Programming and Formal Systems, North-Holland, 1963.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009.

## Tags

algebraic power series, Jacobian criterion, monotone polynomial system, generating function,
Poisson law, logarithmic law, transcendence
-/

@[expose] public section

open PowerSeries

noncomputable section

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}
  {m : ∀ R, F.Monomial R → ℕ}

/-- **A derivation of the marked system is its Jacobian column**: a derivation `D` that kills
the coefficients and the mark variable `x`, and sends `y_S` to `1` at `S = s` and to `0`
elsewhere, sends `𝔉(x, y)_R` to `J(x, y)(R, s)`. -/
theorem apply_markedEval_eq_markedJacobian [DecidableEq V] {B A : Type*} [CommSemiring B]
    [CommRing A] [Algebra ℝ A] [Algebra B A] (D : Derivation B A A) {x : A} {y : V → A} {s : V}
    (hc : ∀ c : ℝ, D (algebraMap ℝ A c) = 0) (hx : D x = 0)
    (hy : ∀ S, D (y S) = if S = s then 1 else 0) (R : V) :
    D (F.markedEval m x y R) = F.markedJacobian m x y R s := by
  simp only [markedEval, markedJacobian_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hQ : D (∏ T ∈ Finset.univ.erase s, y T ^ F.exponent R k T) = 0 :=
    Finset.prod_induction _ (fun z ↦ D z = 0)
      (fun u v hu hv ↦ by rw [Derivation.leibniz, hu, hv, smul_zero, smul_zero, add_zero])
      (Derivation.map_one_eq_zero D) fun T hT ↦ by
        rw [Derivation.leibniz_pow, hy, if_neg (Finset.ne_of_mem_erase hT), smul_zero, smul_zero]
  have hcx : D (algebraMap ℝ A (F.coeff R k) * x ^ m R k) = 0 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, hx, hc]
    simp
  rw [← Finset.mul_prod_erase Finset.univ (fun T ↦ y T ^ F.exponent R k T) (Finset.mem_univ s),
    Derivation.leibniz, hcx, smul_zero, add_zero, Derivation.leibniz, hQ, smul_zero, zero_add,
    Derivation.leibniz_pow, hy, if_pos rfl]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
  ring

/-- **The formal least solution is algebraic.** For a system whose least solution is
`𝟙` (the process dies out) and any mark, every coordinate of the formal least solution is
algebraic over the polynomials `ℝ[X]`. -/
theorem isAlgebraic_markedLeastSolution (h1 : F.leastSolution = 1) (R : V) :
    IsAlgebraic (Polynomial ℝ) (F.markedLeastSolution m R) := by
  classical
  by_cases hR : F.IsEmitting m R
  swap
  · rw [markedLeastSolution_eq_one_of_not_isEmitting hR (congrFun h1 R)]
    exact isAlgebraic_one
  set h := F.markedLeastSolution m with hhdef
  set φ : PowerSeries ℝ →ₐ[Polynomial ℝ] LaurentSeries ℝ :=
    { toRingHom := HahnSeries.ofPowerSeries ℤ ℝ, commutes' := fun _ ↦ rfl } with hφdef
  rw [← isAlgebraic_algHom_iff φ HahnSeries.ofPowerSeries_injective]
  set yv : V → MvPolynomial {S // F.IsEmitting m S} (Polynomial ℝ) := fun S ↦
    if hS : F.IsEmitting m S then MvPolynomial.X ⟨S, hS⟩ else 1 with hyv
  set x₀ : MvPolynomial {S // F.IsEmitting m S} (Polynomial ℝ) :=
    MvPolynomial.C Polynomial.X with hx₀
  set P : {S // F.IsEmitting m S} → MvPolynomial {S // F.IsEmitting m S} (Polynomial ℝ) :=
    fun i ↦ MvPolynomial.X i - F.markedEval m x₀ yv i with hP
  set η : {S // F.IsEmitting m S} → LaurentSeries ℝ := fun i ↦ φ (h i) with hη
  have hfix : F.markedEval m X h = h :=
    markedEval_markedLeastSolution_of_ne_top (F := F) (m := m) fun R ↦ by simp [h1]
  have hφc : ∀ c : ℝ, φ (algebraMap ℝ (PowerSeries ℝ) c) = algebraMap ℝ (LaurentSeries ℝ) c :=
    fun _ ↦ rfl
  have hac : ∀ c : ℝ, MvPolynomial.aeval η (algebraMap ℝ
      (MvPolynomial {S // F.IsEmitting m S} (Polynomial ℝ)) c)
        = algebraMap ℝ (LaurentSeries ℝ) c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ℝ (Polynomial ℝ)
      (MvPolynomial {S // F.IsEmitting m S} (Polynomial ℝ)), AlgHom.commutes, ← φ.commutes,
      ← IsScalarTower.algebraMap_apply, hφc]
  have hyev : ∀ S, MvPolynomial.aeval η (yv S) = φ (h S) := fun S ↦ by
    by_cases hS : F.IsEmitting m S
    · simp [hyv, hS, hη]
    · simp [hyv, hS, hhdef, markedLeastSolution_eq_one_of_not_isEmitting hS (congrFun h1 S)]
  have hxev : MvPolynomial.aeval η x₀ = φ X := by
    rw [hx₀, MvPolynomial.aeval_C]
    exact congrArg (HahnSeries.ofPowerSeries ℤ ℝ) (Polynomial.coe_X)
  have hmev : ∀ i : V, MvPolynomial.aeval η (F.markedEval m x₀ yv i) = φ (h i) := fun i ↦ by
    have e1 := map_markedEval (F := F) (m := m) (MvPolynomial.aeval η).toRingHom hac x₀ yv i
    have e2 := map_markedEval (F := F) (m := m) φ.toRingHom hφc X h i
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1 e2
    rw [e1, hxev]
    simp only [hyev]
    rw [← e2, congrFun hfix i]
  have hPz : ∀ i, MvPolynomial.aeval η (P i) = 0 := fun i ↦ by
    simp only [hP, map_sub, MvPolynomial.aeval_X, hmev]
    exact sub_self _
  have hJ : ∀ i j : {S // F.IsEmitting m S},
      MvPolynomial.aeval η (MvPolynomial.pderiv j (P i))
        = φ ((1 - (F.markedJacobian m X h).submatrix Subtype.val Subtype.val) i j) := by
    intro i j
    have hD := apply_markedEval_eq_markedJacobian (F := F) (m := m) (MvPolynomial.pderiv j)
      (x := x₀) (y := yv) (s := j.val) (fun c ↦ by simp [MvPolynomial.algebraMap_apply])
      (by simp [hx₀]) (fun S ↦ ?_) i
    · have e1 := map_markedJacobian (F := F) (m := m) (MvPolynomial.aeval η).toRingHom hac x₀ yv
        i j
      have e2 := map_markedJacobian (F := F) (m := m) φ.toRingHom hφc X h i j
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1 e2
      simp only [hP, map_sub, MvPolynomial.pderiv_X, hD, e1, hxev, hyev, ← e2, Matrix.sub_apply,
        Matrix.submatrix_apply, Matrix.one_apply, Pi.single_apply]
      split_ifs <;> simp
    · by_cases hS : F.IsEmitting m S
      · simp only [hyv, hS, dif_pos, MvPolynomial.pderiv_X, Pi.single_apply, Subtype.ext_iff]
      · have hne : S ≠ j.val := fun e ↦ hS (e ▸ j.2)
        simp [hyv, hS, hne]
  have hdet : (Matrix.of fun i j ↦ MvPolynomial.aeval η (MvPolynomial.pderiv j (P i))).det ≠ 0 := by
    have hM : (Matrix.of fun i j ↦ MvPolynomial.aeval η (MvPolynomial.pderiv j (P i)))
        = φ.toRingHom.mapMatrix (1 - (F.markedJacobian m X h).submatrix Subtype.val
          Subtype.val) := by
      ext i j
      simp [hJ]
    rw [hM, ← RingHom.map_det]
    exact ((isUnit_det_one_sub_markedJacobian h1).map φ.toRingHom).ne_zero
  exact MvPolynomial.isAlgebraic_of_det_jacobian_ne_zero η P hPz hdet ⟨R, hR⟩

open ProbabilityTheory in
/-- **No coordinate of the formal least solution is a Poisson generating function**: for a system
whose least solution is `𝟙`, and every rate `a > 0`, `h_R ≠ Σ_k e^{−a} a^k / k! · X^k`. Here `h` is
the formal least solution. -/
theorem markedLeastSolution_ne_mk_poissonMeasure_real (h1 : F.leastSolution = 1) (R : V)
    {a : NNReal} (ha : 0 < a) :
    F.markedLeastSolution m R ≠ PowerSeries.mk fun k : ℕ ↦ (poissonMeasure a).real {k} :=
  fun e ↦ not_isAlgebraic_mk_poissonMeasure_real ha (e ▸ isAlgebraic_markedLeastSolution h1 R)

open ProbabilityTheory in
/-- **No coordinate of the formal least solution has the Poisson masses as coefficients**: for a
system whose least solution is `𝟙`, and every rate `a > 0`, the coefficient sequence of `h_R` is not
`k ↦ e^{−a} a^k / k!`. Here `h` is the formal least solution. -/
theorem coeff_markedLeastSolution_ne_poissonMeasure_real (h1 : F.leastSolution = 1) (R : V)
    {a : NNReal} (ha : 0 < a) :
    (fun k ↦ PowerSeries.coeff k (F.markedLeastSolution m R))
      ≠ fun k : ℕ ↦ (poissonMeasure a).real {k} :=
  fun e ↦ markedLeastSolution_ne_mk_poissonMeasure_real (m := m) h1 R ha (by
    ext k
    simpa using congrFun e k)

/-- **No coordinate of the formal least solution is a logarithmic generating function**: for a
system whose least solution is `𝟙`, and every `0 < c < 1`,
`h_R ≠ Σ_{k ≥ 1} c^k / (−k log(1 − c)) · X^k`. Here `h` is the formal least solution. -/
theorem markedLeastSolution_ne_mk_pow_div_neg_mul_log (h1 : F.leastSolution = 1) (R : V)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    F.markedLeastSolution m R ≠ PowerSeries.mk fun k : ℕ ↦ c ^ k / (-(k : ℝ) * Real.log (1 - c)) :=
  fun e ↦ ProbabilityTheory.not_isAlgebraic_mk_pow_div_neg_mul_log hc0 hc1
    (e ▸ isAlgebraic_markedLeastSolution h1 R)

/-- **No coordinate of the formal least solution has the logarithmic masses as coefficients**: for a
system whose least solution is `𝟙`, and every `0 < c < 1`, the coefficient sequence of `h_R` is not
`k ↦ c^k / (−k log(1 − c))` (which is `0` at `k = 0`). Here `h` is the formal least solution. -/
theorem coeff_markedLeastSolution_ne_pow_div_neg_mul_log (h1 : F.leastSolution = 1) (R : V)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (fun k ↦ PowerSeries.coeff k (F.markedLeastSolution m R))
      ≠ fun k : ℕ ↦ c ^ k / (-(k : ℝ) * Real.log (1 - c)) :=
  fun e ↦ markedLeastSolution_ne_mk_pow_div_neg_mul_log (m := m) h1 R hc0 hc1 (by
    ext k
    simpa using congrFun e k)

end MonotonePolySystem
