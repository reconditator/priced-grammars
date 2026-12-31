/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import PricedGrammars.DerivationLaw.BranchingProcess.TiltOperator

/-!
# The Jacobian of a positive monomial fixed-point system, and its nonnegativity

The tree system `y = s · F(y)` attached to a finite skeleton is the operator
`Skeleton.tiltOp a s`, whose `R`-th coordinate is `∑_p a(p) · s · ∏_T y(T) ^ c_p(T)`. This
module defines the matrix of partial derivatives of that
system, rewrites it at a strictly positive point as a diagonal conjugate of the mean matrix
`Skeleton.tiltMean`, and shows that it is entrywise nonnegative on the closed positive
orthant when the coefficients and the size variable are nonnegative.

## Main definitions

* `censusJacobian a s y` — the matrix `J(R,S) = ∑_p a(p)·s·(∏_T y(T)^{c_p(T)})·c_p(S)/y(S)`,
  the matrix of partial derivatives of `y ↦ tiltOp a s y`.

## Main results

* `censusJacobian_eq_tiltMean` — at a strictly positive `y`, entrywise
  `J(R,S) = y(R) · tiltMean a s y (R,S) / y(S)`, i.e. `J = diag(y) · M · diag(y)⁻¹` with
  `M = tiltMean a s y`.
* `censusJacobian_nonneg` — for nonnegative coefficients `a`, a nonnegative size variable `s`
  and a nonnegative vector `y`, every entry of `censusJacobian G a s y` is nonnegative.

## Modeling decisions

* The coefficient family `a : ∀ R, G.Production R → ℝ` is arbitrary real data on the productions.
  It is a coefficient system in the weighted-grammar sense, not a probability row: nothing
  here requires the coefficients of a rule to sum to one, and no law is computed from it
  except through `censusJacobian_eq_tiltMean`, which relates the Jacobian to `tiltMean`, the
  mean matrix of `Skeleton.tiltProb` (the row `a(p)·s·∏_T y(T)^{c_p(T)} / y(R)`
  computed from `a`, `s` and `y`); that row is a rewriting device, not the pricing output of
  a charge and a share vector.
* `s` is a scalar size variable marking one factor per production used, so `tiltOp a s` is
  the size-marked generating-function system; `c_p(S)` is `G.mult R p S`.
* The Jacobian divides by `y(S)`. The diagonal-conjugate rewriting carries the hypothesis that
  `y` is strictly positive; with real division a zero `y(S)` gives the entry `0`, so
  nonnegativity holds on the closed orthant.

## Scope

* The module does not prove that `censusJacobian` is the differential of `tiltOp a s`.
* Only the rewriting and entrywise nonnegativity are stated: nothing here concerns spectral
  radii, fixed points or critical values of the size variable, expands a solution branch near a
  critical point, or describes the logarithmic derivative or the computed production law
  `Skeleton.tiltProb` along a branch.

## Tags

monomial system, skeleton, Jacobian, diagonal conjugation, nonnegativity
-/

@[expose] public section
section JacobianDefinition

open scoped Topology Asymptotics

open Filter Matrix

namespace PricedGrammars

namespace Skeleton



variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The Jacobian of the system -/

/-- **The Jacobian of the system** `y ↦ tiltOp a s y` at the size variable `s`:
`J(R,S) = ∑_p a(p)·s·(∏_T y(T)^{c_p(T)})·c_p(S)/y(S)`. JUNK VALUE: `0` in the column of a coordinate
`y(S) = 0`. -/
noncomputable def censusJacobian (a : ∀ R, G.Production R → ℝ) (s : ℝ) (y : V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun R S =>
    ∑ p : G.Production R, a R p * s * (∏ T, y T ^ G.mult R p T) * (G.mult R p S : ℝ) / y S

/-! ### Elementary rewriting -/

/-- **The Jacobian is the diagonal conjugate of the mean matrix**: at a strictly positive `y`,
`J = diag(y) · M · diag(y)⁻¹` with `M` the tilted mean matrix `tiltMean a s y`. -/
lemma censusJacobian_eq_tiltMean {a : ∀ R, G.Production R → ℝ} {s : ℝ} {y : V → ℝ}
    (hy : ∀ T, 0 < y T) (R S : V) :
    censusJacobian G a s y R S = y R * G.tiltMean a s y R S / y S := by
  have hyR : y R ≠ 0 := (hy R).ne'
  have hyS : y S ≠ 0 := (hy S).ne'
  simp only [censusJacobian, Matrix.of_apply, Skeleton.tiltMean,
    Skeleton.meanMatrix, Skeleton.tiltProb, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  field_simp

end Skeleton

end PricedGrammars

end JacobianDefinition

section JacobianNonneg

open scoped Topology Asymptotics

open Filter Asymptotics Matrix

namespace PricedGrammars

namespace Skeleton

open Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Nonnegativity of the Jacobian -/

/-- The Jacobian is entrywise nonnegative on the nonnegative orthant. Here the coefficients `a` and
the size variable `s` are nonnegative. -/
lemma censusJacobian_nonneg {a : ∀ R, G.Production R → ℝ} {s : ℝ} {y : V → ℝ}
    (ha : ∀ R p, 0 ≤ a R p) (hs : 0 ≤ s) (hy : ∀ T, 0 ≤ y T) (R S : V) :
    0 ≤ censusJacobian G a s y R S :=
  Finset.sum_nonneg fun p _ =>
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ha R p) hs)
      (Finset.prod_nonneg fun T _ => pow_nonneg (hy T) _)) (Nat.cast_nonneg _)) (hy S)

end Skeleton

end PricedGrammars

end JacobianNonneg
