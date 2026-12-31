/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusJacobian

/-!
# The Jacobian of the tilt iteration, and the census Jacobian is that Jacobian

The module defines the entrywise derivative formula of the tilt operator `T_z` of a skeleton
`G` at a coordinate vector (`Skeleton.tiltJacobian`), shows how a multiplier `z` folds
into its coefficients, and identifies the Jacobian `J(s, y)` of the system `y = s·F(y)`
(`Skeleton.censusJacobian`, with `F` the skeleton's power products with coefficients `a`) with
that matrix: the two definitions differ only in the order of the factors.

## Main definitions

* `Skeleton.tiltJacobian` — the entrywise derivative of the tilt operator at a coordinate
  vector, defined by its formula.

## Main results

The tilt Jacobian:

* `Skeleton.tiltJacobian_apply` — the defining formula, unfolded.
* `Skeleton.tiltJacobian_mul_one` — the Jacobian at multiplier `z` is the Jacobian at
  multiplier `1` with `z` folded into the coefficients. No hypothesis.

The census Jacobian:

* `censusJacobian_eq_tiltJacobian` — the census Jacobian equals `Skeleton.tiltJacobian`,
  for every coefficient family `a`, parameter `s` and point `y` (no hypothesis).

## Modeling decisions

* The system is a skeleton `G` with real coefficients `a R p` on its productions and a
  real parameter `s`; `y` is the unknown vector. Everything is real-valued.
* The tilt operator is the one of
  `PricedGrammars.DerivationLaw.BranchingProcess.TiltOperator`; its input row `prob`
  is an arbitrary real row, not the pricing output of a charge and a share vector.
* `tiltJacobian` is *defined* by the derivative formula
  `∂T_z(Z)(R)/∂Z(S) = Σ_p prob(p|R)·z·c_p(S)·Π_T Z(T)^{c_p(T)} / Z(S)` rather than obtained by
  differentiating; no differentiation is carried out. Division by `Z(S) = 0` is Lean's
  (`a / 0 = 0`).

## Scope

* That `tiltJacobian` is the derivative of the tilt operator is not proved; the module proves
  only algebraic identities between definitions.
* No derivative of the Jacobian along a curve, no similarity to a tilted mean matrix, no
  statement about the spectral radius or positivity, and no convergence or convergence rate of
  the tilt iteration is proved here.

## Tags

tilt operator, Jacobian, monomial system, skeleton
-/

@[expose] public section
section TiltJacobian

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

open PricedGrammars

open PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The Jacobian of the tilt iteration -/

/-- **The Jacobian of the tilt operator** at a coordinate vector: the entrywise
derivative of `T_z` in the coordinate `Z(S)`. JUNK VALUE: `0` in the column of a coordinate
`Z(S) = 0`. -/
noncomputable def tiltJacobian (prob : ∀ R, G.Production R → ℝ) (z : ℝ) (Z : V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun R S =>
    ∑ p : G.Production R,
      prob R p * z * (G.mult R p S : ℝ) * (∏ T, (Z T) ^ (G.mult R p T)) / Z S

/-- The tilt Jacobian, unfolded: the entrywise derivative of the tilt operator at
a coordinate vector. -/
theorem tiltJacobian_apply (prob : ∀ R, G.Production R → ℝ) (z : ℝ) (Z : V → ℝ) (R S : V) :
    tiltJacobian G prob z Z R S
      = ∑ p : G.Production R,
        prob R p * z * (G.mult R p S : ℝ) * (∏ T, (Z T) ^ (G.mult R p T)) / Z S := rfl

end Skeleton

open scoped ENNReal in
/-- The tilt Jacobian at a multiplier `z` is the tilt Jacobian at multiplier one with `z` folded
into the coefficients. -/
theorem Skeleton.tiltJacobian_mul_one {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (a : G.ProdFun) (z : ℝ) (Y : V → ℝ) :
    PricedGrammars.Skeleton.tiltJacobian G (fun T p ↦ z * a T p) (1 : ℝ) Y =
    PricedGrammars.Skeleton.tiltJacobian G a z Y := by
  ext R S
  simp only [Skeleton.tiltJacobian_apply]
  exact Finset.sum_congr rfl fun p _ => by ring

end PricedGrammars

end TiltJacobian

section CensusTiltJacobian

open scoped Topology

open Filter Matrix

namespace PricedGrammars

namespace CensusJacobianRay

open Skeleton Skeleton

variable {V : Type*} [Fintype V]

variable (G : Skeleton V)

/-! ### The Jacobian is the tilt Jacobian -/

/-- **The census Jacobian is the tilt Jacobian.** The two definitions
differ only in the order of the factors. -/
lemma censusJacobian_eq_tiltJacobian (a : ∀ R, G.Production R → ℝ) (s : ℝ) (y : V → ℝ) :
    censusJacobian G a s y = Skeleton.tiltJacobian G a s y := by
  funext R S
  rw [censusJacobian, Matrix.of_apply, Skeleton.tiltJacobian_apply]
  exact Finset.sum_congr rfl fun p _ => by ring

end CensusJacobianRay

end PricedGrammars

end CensusTiltJacobian
