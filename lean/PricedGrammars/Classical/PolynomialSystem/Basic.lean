/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Order.FixedPoints
public import PricedGrammars.Classical.NonnegMatrix.FrobeniusNormalForm

/-!
# Monotone polynomial systems

A *monotone polynomial system* (a monotone system of polynomial equations) on a finite set `V`
of variables is a fixed-point equation `Y = 𝔉(Y)` in which every coordinate `𝔉_R` is a
polynomial with nonnegative coefficients. It is *probabilistic* when `𝔉(𝟙) = 𝟙`: then `𝔉` is
the offspring generating function of a multitype Galton–Watson process with types `V` and
finitely supported offspring, a monomial `c · Π_S Y_S^{a_S}` saying that an individual of type
`R` has, with probability `c`, exactly `a_S` children of each type `S`.

This file sets up the objects: the system, its evaluation on `[0, ∞]^V` and in real arithmetic,
the iteration from zero, the least solution, the Jacobian and the mean matrix `𝔉′(𝟙)`, the
components of the dependency graph and the final components.

## Main definitions

* `MonotonePolySystem V` — finitely many monomials per coordinate, each a nonnegative real
  coefficient and a vector of natural exponents.
* `MonotonePolySystem.eval` — `𝔉` on `[0, ∞]^V`; `MonotonePolySystem.evalReal` — `𝔉` in real
  arithmetic.
* `MonotonePolySystem.IsProbabilistic` — `𝔉(𝟙) = 𝟙` in real arithmetic.
* `MonotonePolySystem.iterate` — the iteration `𝔉^n(0)` in `[0, ∞]^V`.
* `MonotonePolySystem.leastSolution` — the least fixed point of `𝔉` in `[0, ∞]^V`.
* `MonotonePolySystem.jacobian` — the Jacobian `𝔉′(y)` at a real point;
  `MonotonePolySystem.meanMatrix` — the mean matrix `𝔉′(𝟙)`.
* `MonotonePolySystem.IsComponent`, `MonotonePolySystem.IsFinalComponent` — the strongly
  connected components of the dependency graph, and those on which every monomial carries
  exactly one variable of the component.

## Main results

* `MonotonePolySystem.eval_mono` — `𝔉` is monotone on `[0, ∞]^V`.
* `MonotonePolySystem.evalReal_le_evalReal` — in real arithmetic `𝔉` is monotone on the nonnegative
  orthant.
* `MonotonePolySystem.isProbabilistic_iff` — probabilistic means that the coefficients of every
  coordinate sum to one.
* `MonotonePolySystem.eval_ofReal` — on `[0, ∞)^V` the evaluation in `[0, ∞]` is the real one.
* `MonotonePolySystem.jacobian_one` — the Jacobian at `𝟙` is the mean matrix.
* `MonotonePolySystem.meanMatrix_pos_iff` — the mean matrix has a positive `(R, S)` entry exactly
  when some monomial of `𝔉_R` with positive coefficient contains `Y_S`: its digraph is the
  dependency graph.

## Modeling decisions

* A coordinate is a finite sum of monomials indexed by a finite type `Monomial R`, each with a
  real coefficient `coeff R k ≥ 0` and an exponent vector `exponent R k : V → ℕ`, rather than an
  `MvPolynomial`. The least-solution theory only evaluates, compares and differentiates
  monomials one at a time, which a plain finite sum does directly; and a branching mechanism
  given as a finite list of offspring options, each with a weight and a vector of offspring
  counts, is an instance as it stands (one monomial per option), with no merging of options that
  share an offspring vector. Two monomials with the same exponent vector are allowed.
* Coefficients are finite nonnegative reals. `eval` reads them in `[0, ∞]` through
  `ENNReal.ofReal`, with `0 · ∞ = 0` and `y^0 = 1`; `evalReal` is the same formula in `ℝ`.
* A coordinate with no monomial is the zero polynomial.
* `IsProbabilistic` is `𝔉(𝟙) = 𝟙` read in real arithmetic, i.e. the coefficients of each
  coordinate sum to one (`isProbabilistic_iff`).
* The least solution is `OrderHom.lfp` of `𝔉` on the complete lattice `[0, ∞]^V`; that it is
  also the supremum of the iteration from zero is proved in
  `PricedGrammars.Classical.PolynomialSystem.LeastSolution`.
* The Jacobian at `y` is written out as the formula of the partial derivatives,
  `Σ_k coeff · a_S · y_S^{a_S − 1} · Π_{T ≠ S} y_T^{a_T}`, with natural subtraction in the
  exponent (a term with `a_S = 0` carries the factor `0`), so it is the derivative at every
  point of `[0, ∞)^V`, zero coordinates included. The mean matrix is `Σ_k coeff · a_S`.
* The dependency graph has an edge `R → S` when some monomial of `𝔉_R` with positive coefficient
  contains `Y_S`; it is the digraph of positive entries of the mean matrix
  (`meanMatrix_pos_iff`), so the components are the strongly connected classes
  `Matrix.sccClass` of the mean matrix (acyclic singletons included), stored as `Finset`s.
* A component `C` is *final* when every monomial with positive coefficient of every coordinate of
  `C` has exponents summing to exactly one over `C`: every individual of a type in `C` has, with
  probability one, exactly one child with a type in `C`; children with types outside `C` are
  allowed. This is the classical notion of a final class of a multitype branching process. The
  stronger reading "`𝔉_R` is a convex combination of the variables of `C` alone" is not used: a
  component of the weaker kind already has least solution `0`
  (`MonotonePolySystem.leastSolution_eq_zero_of_isFinalComponent`), so excluding only the stronger
  kind would not exclude it.

## Scope

* Only finitely many monomials per coordinate and finite coefficients: power series systems and
  infinite coefficients are not covered.
* The final-component notion is stated for every system, but it carries its probabilistic
  meaning only when the system is probabilistic.
* No result about the least solution beyond its definition is proved here.

## Tags

monotone polynomial system, probabilistic polynomial system, least fixed point, mean matrix,
branching process, generating function
-/

@[expose] public section

open scoped ENNReal

/-- A **monotone polynomial system** on a set `V` of variables: every coordinate `𝔉_R` is a finite
sum of monomials `coeff R k · Π_S Y_S ^ exponent R k S` with nonnegative real coefficients. -/
structure MonotonePolySystem (V : Type*) where
  /-- The monomials of the coordinate `R`. -/
  Monomial : V → Type*
  /-- Each coordinate has finitely many monomials. -/
  monomialFintype : ∀ R, Fintype (Monomial R)
  /-- The coefficient of a monomial. -/
  coeff : ∀ R, Monomial R → ℝ
  /-- Coefficients are nonnegative. -/
  coeff_nonneg : ∀ R k, 0 ≤ coeff R k
  /-- The exponent of the variable `S` in a monomial. -/
  exponent : ∀ R, Monomial R → V → ℕ

namespace MonotonePolySystem

attribute [instance] monomialFintype

variable {V : Type*} (F : MonotonePolySystem V)

/-- The **mean matrix** `𝔉′(𝟙)`: `M(R, S) = Σ_k coeff R k · exponent R k S`, the expected number
of children of type `S` of an individual of type `R` when the system is probabilistic. -/
noncomputable def meanMatrix : Matrix V V ℝ :=
  Matrix.of fun R S => ∑ k, F.coeff R k * (F.exponent R k S : ℝ)

theorem meanMatrix_nonneg (R S : V) : 0 ≤ F.meanMatrix R S :=
  Finset.sum_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k) (Nat.cast_nonneg _)

/-- **The digraph of the mean matrix is the dependency graph**: `M(R, S) > 0` exactly when some
monomial of `𝔉_R` with positive coefficient contains `Y_S`. -/
theorem meanMatrix_pos_iff (R S : V) :
    0 < F.meanMatrix R S ↔ ∃ k, 0 < F.coeff R k ∧ 0 < F.exponent R k S := by
  simp only [meanMatrix, Matrix.of_apply]
  rw [Finset.sum_pos_iff_of_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k) (Nat.cast_nonneg _)]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun k => ?_
  constructor
  · intro h
    have hc := F.coeff_nonneg R k
    refine ⟨lt_of_le_of_ne hc fun h0 => by simp [← h0] at h, ?_⟩
    rcases Nat.eq_zero_or_pos (F.exponent R k S) with h0 | h0
    · simp [h0] at h
    · exact h0
  · rintro ⟨hc, he⟩
    exact mul_pos hc (Nat.cast_pos.2 he)

variable [Fintype V]

/-- The system `𝔉` evaluated on `[0, ∞]^V`:
`𝔉(Y)_R = Σ_k coeff R k · Π_S Y_S ^ exponent R k S`. -/
noncomputable def eval (Y : V → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑ k, ENNReal.ofReal (F.coeff R k) * ∏ S, Y S ^ F.exponent R k S

/-- The system `𝔉` evaluated in real arithmetic. -/
noncomputable def evalReal (y : V → ℝ) (R : V) : ℝ :=
  ∑ k, F.coeff R k * ∏ S, y S ^ F.exponent R k S

/-- The system is **probabilistic** when `𝔉(𝟙) = 𝟙`: it is the offspring generating function of a
multitype Galton–Watson process with finitely supported offspring. -/
def IsProbabilistic : Prop :=
  F.evalReal 1 = 1

/-- **`𝔉` is monotone on `[0, ∞]^V`.** -/
theorem eval_mono : Monotone F.eval := fun _ _ hYZ _ =>
  Finset.sum_le_sum fun _ _ => mul_le_mul_right
    (Finset.prod_le_prod' fun S _ => pow_le_pow_left' (hYZ S) _) _

/-- The system as an order homomorphism of `[0, ∞]^V`. -/
noncomputable def evalHom : (V → ℝ≥0∞) →o (V → ℝ≥0∞) :=
  ⟨F.eval, F.eval_mono⟩

/-- The **iteration from zero**, `𝔉^n(0)` in `[0, ∞]^V`. -/
noncomputable def iterate (n : ℕ) : V → ℝ≥0∞ :=
  F.eval^[n] 0

/-- The **least solution**: the least fixed point of `𝔉` in `[0, ∞]^V`. -/
noncomputable def leastSolution : V → ℝ≥0∞ :=
  OrderHom.lfp F.evalHom

theorem evalHom_apply (Y : V → ℝ≥0∞) : F.evalHom Y = F.eval Y := rfl

/-- A system is probabilistic exactly when the coefficients of every coordinate sum to one. -/
theorem isProbabilistic_iff : F.IsProbabilistic ↔ ∀ R, ∑ k, F.coeff R k = 1 := by
  simp only [IsProbabilistic, funext_iff, evalReal, Pi.one_apply, one_pow,
    Finset.prod_const_one, mul_one]

theorem evalReal_nonneg {y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (R : V) : 0 ≤ F.evalReal y R :=
  Finset.sum_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k)
    (Finset.prod_nonneg fun S _ => pow_nonneg (hy S) _)

/-- The real system is monotone on the nonnegative orthant. -/
theorem evalReal_le_evalReal {F : MonotonePolySystem V} {y y' : V → ℝ}
    (hy : ∀ S, 0 ≤ y S) (hyy : ∀ S, y S ≤ y' S) (R : V) : F.evalReal y R ≤ F.evalReal y' R :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun S _ => pow_nonneg (hy S) _)
      fun S _ => pow_le_pow_left₀ (hy S) (hyy S) _) (F.coeff_nonneg R k)

/-- **On `[0, ∞)^V` the evaluation in `[0, ∞]` is the real one.** -/
theorem eval_ofReal {y : V → ℝ} (hy : ∀ S, 0 ≤ y S) :
    F.eval (fun S => ENNReal.ofReal (y S)) = fun R => ENNReal.ofReal (F.evalReal y R) := by
  funext R
  rw [eval, evalReal, ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k)
    (Finset.prod_nonneg fun S _ => pow_nonneg (hy S) _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_mul (F.coeff_nonneg R k),
    ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (hy S) _]
  simp_rw [ENNReal.ofReal_pow (hy _)]

section Jacobian

variable [DecidableEq V]

/-- The **Jacobian** `𝔉′(y)` at a real point `y`:
`J(R, S) = Σ_k coeff R k · a_S · y_S^{a_S − 1} · Π_{T ≠ S} y_T^{a_T}` with `a = exponent R k`,
the matrix of partial derivatives of the real system at `y`. -/
noncomputable def jacobian (y : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S => ∑ k, F.coeff R k * ((F.exponent R k S : ℝ) *
    (y S ^ (F.exponent R k S - 1) * ∏ T ∈ Finset.univ.erase S, y T ^ F.exponent R k T))

theorem jacobian_apply (y : V → ℝ) (R S : V) :
    F.jacobian y R S = ∑ k, F.coeff R k * ((F.exponent R k S : ℝ) *
      (y S ^ (F.exponent R k S - 1) * ∏ T ∈ Finset.univ.erase S, y T ^ F.exponent R k T)) :=
  rfl

/-- At a nonnegative point the Jacobian is entrywise nonnegative. -/
theorem jacobian_nonneg {y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (R S : V) : 0 ≤ F.jacobian y R S :=
  Finset.sum_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k) (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg (hy S) _) (Finset.prod_nonneg fun T _ => pow_nonneg (hy T) _)))

/-- **The Jacobian at `𝟙` is the mean matrix.** -/
theorem jacobian_one : F.jacobian 1 = F.meanMatrix := by
  ext R S
  simp [jacobian_apply, meanMatrix]

/-- A **component** of the system: a strongly connected class of its dependency graph (the digraph
of the mean matrix), acyclic singletons included. -/
def IsComponent (C : Finset V) : Prop :=
  ∃ R, (C : Set V) = F.meanMatrix.sccClass R

/-- A **final component**: a component `C` such that every monomial with positive coefficient of
every coordinate of `C` has exponents summing to exactly one over `C`. For a probabilistic system:
every individual of a type in `C` has, with probability one, exactly one child with a type in
`C`. -/
def IsFinalComponent (C : Finset V) : Prop :=
  F.IsComponent C ∧ ∀ R ∈ C, ∀ k, 0 < F.coeff R k → ∑ S ∈ C, F.exponent R k S = 1

end Jacobian

end MonotonePolySystem
