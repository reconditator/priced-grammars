/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.Classical.NonnegMatrix.WeightNorm
public import PricedGrammars.Classical.Order.TsumMax
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.Solver.IterationCount

/-!
# The solver calculus of the charged operator at shares at trial states

`PricedGrammars.ChargedOperator.ChargedSolve` defines the operator `Φ_{γ,m}` at a general
charge `γ` and general unnormalised shares `m`, its tangent map `D_x` at any state and the solver
Jacobian `J = D_{Γ̄}` at the from-zero solve. This file names the objects a certified solver
talks about at a *trial state* — any nonnegative vector on the rules — with no probability row
anywhere: residual and error vectors, the relative error and its weighted norm, the tangent constant
and the affine tangent map, the ratios of a trial state to a reference state, the two remainders,
the Newton step and its iteration, the floor modulus, inexact inner solves, the partial derivatives
of the operator in the charge and share coordinates, the step count of the one-bit ladder, the
induced operator norm, the entrywise bracket of the charged assignment between two states, and the
scalar constants of a solve.

## Main definitions

* `IsTrialState`, `Skeleton.IsStrictSupersolution` — nonnegative states;
  nonnegative states strictly above their image at every rule.
* `Skeleton.residual`, `errorVec`, `relError`, `errorNorm` — `e_x = x − Φ(x)`,
  `ξ_x = x − Γ̄`, `ξ^rel_R = ξ_x(R)/Γ̄(R)`, `ξ^rel_∞ = ‖ξ_x‖_{Γ̄}` (the norm is
  `Matrix.weightedSupNorm` of `WeightNorm`).
* `Skeleton.tangentConst`, `Skeleton.tangentAffine`, `Skeleton.solverConst` —
  `Φ^lin_y(0)(R) = (Φ(y)(R)²/n_R)·Σ_p m_p·γ_p/γ_y(p)²`, `Φ^lin_y(z) = Φ^lin_y(0) + D_y z`, and
  `Φ^lin_Γ̄(0)`.
* `Skeleton.prodRatio`, `Skeleton.ruleRatio`, `Skeleton.bundleShare` —
  `t_p = γ_{Γ̄}(p)/γ_x(p)`, `υ_R = Φ(x)(R)/Γ̄(R)`, `ω_p = (γ_{Γ̄}(p) − γ_p)/γ_{Γ̄}(p)`.
* `Skeleton.remainder`, `Skeleton.errorSource` — `rem_x` and `src_x`.
* `Skeleton.newtonStep`, `Skeleton.newtonIter` — `x⁺ = (I − D_x)⁻¹ Φ^lin_x(0)` and
  its iterates.
* `Skeleton.chargedFloorModulus` — `υ_min = min_R Φ(0)(R)/Γ̄(R)`.
* `Skeleton.IsInexactSolve`, `Skeleton.inexactDefect` — `x⁺ = Φ^lin_x(0) + D_x x⁺ + v`.
* `Skeleton.chargePartial`, `Skeleton.sharePartial`,
  `Skeleton.chargeDifferential`, `Skeleton.shareDifferential` — the partial
  derivatives of `Φ_{γ,m}(y)(R)` in `γ_p` and `m_p` (`p` a production of `R`) and the directional
  derivatives they assemble.
* `stepCount` — `⌈log₂(ln(1 + 1/ε)/ln(1 + 1/μ₀))⌉⁺`; the envelope `η(2μ − η)/(2μ + 1)` is
  `PricedGrammars.onebitEnvelope` of `OneBitEnvelope`.
* `solvedChargeOpNorm`, `Skeleton.newtonLipschitz` — the operator norm induced by
    `‖·‖_{Γ̄}`, and
  `‖(I − D_x)⁻¹‖_{Γ̄}`.
* `Skeleton.bracketUpper`, `Skeleton.bracketLower`, `Skeleton.bracketMatrix`,
  `Skeleton.bracketMatrixLower` — the entrywise enclosures
  `m_p·y(R)/(n_R·γ_x(p)) ≤ · ≤ m_p·x(R)/(n_R·γ_y(p))` of the charged assignment from a bracket
  `y ≤ Γ̄ ≤ x`, and the mean matrices built from them.
* `Skeleton.depthMax` — the largest productive depth (`Skeleton.depth`, the stage at which the
  productivity iteration admits a rule). (`max_R Γ̄(R)` is
  `Real.vectorMax`, declared in
  `PricedGrammars.Classical.Order.TsumMax`. The other structural
  constants are defined elsewhere: `n_max` is `Skeleton.maxDeg` and
  `|c|_max = max_p Σ_S c_p(S)` is `Skeleton.maxMult`, both of `ProductiveDepth`; `m_min` is
  `Skeleton.minMult` of `StepAtSharesPersistence`; `γ_min` is `Skeleton.leastCharge` of
  `PositiveCharge`.)

## Main results

Definitional lemmas: unfolding equations, the expanded form of the affine tangent map, the
iteration steps, the Newton step as the solution of `z = Φ^lin_x(z)` where `I − D_x` is
invertible, the defect reading of an inexact solve, and the partial derivatives at a fixed point.
Beyond those:

* `stepCount_le_logbPos_add` — for every start `μ₀ ≥ 0` and `0 < ε ≤ 1/2`, the step count is at
  most `max 0 (log₂ μ₀) + log₂ ln(1/ε) + 3`, the degenerate start `μ₀ = 0` included.
* `stepCount_errorNorm_le_logbPos_add` — the same bound with the start a weighted error norm
  `errorNorm Γ x`, with no further hypothesis.
* `weightedSupNorm_mulVec_le` — at a positive weight `Γ`, `‖A·v‖_Γ ≤ ‖A‖_Γ·‖v‖_Γ`.
* `errorNorm_eq_of_le_of_eq` — at `0 < Γ ≤ x` and `μ ≥ 0`, a relative error at most `μ` at every
  rule and equal to `μ` at some rule gives `errorNorm Γ x = μ`.
* `Skeleton.tangentConst_nonneg` — at a nonnegative function in place of the charge and
  nonnegative shares the tangent constant is nonnegative at every state.

## Modeling decisions

* **Trial states are vectors on the rules.** Every object reads a state `x : V → ℝ` through the
  production charge `γ_x(p) = γ_p + Σ_S c_p(S)·x(S)` and `Φ_{γ,m}(x)`; no row of numbers indexed by
  productions is ever an argument except the charge `γ` and the unnormalised shares `m`. The
  skeleton's `cost` field is never read.
* **The reference state is an argument.** Error, ratios, remainders, floor modulus and the
  bracket take the reference state `Γ` (or the bracket ends) explicitly. The intended reading is
  the fixed point, `Γ = chargedLfp γ m`, where `J = solverJacobian γ m`; statements supply
  that instance or a fixed-point hypothesis. `solverConst γ m` is fixed at
  `chargedLfp γ m`, as the
  Jacobian is.
* **Division conventions.** Lean's `a / 0 = 0` throughout: a production with vanishing production
  charge contributes `0` to `Φ^lin_y(0)` and to the partials; in the two remainders each quotient by
  a vanishing production charge reads `0`; `ξ^rel_R`, `υ_R` and the floor ratio are `0` where
  `Γ̄(R) = 0`.
* **The Newton step uses the matrix inverse.** `newtonStep γ m x` is `(1 − D_x)⁻¹ *ᵥ Φ^lin_x(0)`
  with Mathlib's `Matrix.inv`. JUNK VALUE: `0` when `det (1 − D_x)` is not a unit. Where the
  determinant is a unit the value is the solution of `z = Φ^lin_x(z)` whether or not `ρ(D_x) < 1`;
  statements that need the spectral condition carry it as a hypothesis.
* **Minima and maxima over rules** are real infima and suprema over the finite type
  (`⨅ R`, `⨆ R`). JUNK VALUE: `0` on an empty rule type.
* **Partials at a general state.** `chargePartial γ m y p = Φ(y)(R)²·m_p/(n_R·γ_y(p)²)` and
  `sharePartial γ m y p = −Φ(y)(R)²/(n_R·γ_y(p))` are the derivatives of the harmonic mean at a
  positive charge, positive unnormalised shares and a nonnegative state
  (`SolveSensitivity.fderiv_chargedPhiAtShares_joint`); at a fixed point they read
  `Γ̄(R)²·m_p/(n_R·γ_{Γ̄}(p)²)` and `−Γ̄(R)²/(n_R·γ_{Γ̄}(p))`
  (`chargePartial_of_isNonnegFixedPoint`). The partial of `Φ(y)(R)` in a coordinate of another rule
  is zero and is not a separate object; the differentials sum over the productions of `R` only.
* **Step count.** `stepCount μ₀ ε` is the natural ceiling of the real expression. JUNK VALUES: it
  is `0` whenever the real expression is `≤ 0`, and Lean's `Real.log` (of the absolute value,
  `log 0 = 0`) and `/ 0 = 0` conventions apply outside `μ₀ > 0`, `ε > 0`.

## Scope

Objects, definitional and elementary lemmas, and the five statements listed above. Nothing here
proves the tangent envelope or the master identity, that the Newton step decreases or converges, the
one-bit bound, any spectral-radius bound, positivity of the floor modulus, that the bracket encloses
the charged assignment at a fixed point, or that the partials are derivatives. No probability row is
formed or edited; the bracket enclosures are formulas in the two bracketing states.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

/-! ### Scalars and norms independent of the grammar -/

/-- **The operator norm induced by the weighted norm** `‖A‖_v = max_R (Σ_S |A[R,S]|·v(S))/v(R)`:
the weighted norm, against `v`, of the vector `R ↦ Σ_S |A[R,S]|·v(S)`. It inherits the truncation
and empty-type conventions of `Matrix.weightedSupNorm`. -/
noncomputable def solvedChargeOpNorm {V : Type*} [Fintype V] (v : V → ℝ) (A : Matrix V V ℝ) : ℝ :=
  Matrix.weightedSupNorm v fun R => ∑ S, |A R S| * v S

/-- Unfolding `solvedChargeOpNorm`. -/
lemma solvedChargeOpNorm_eq {V : Type*} [Fintype V] (Γ : V → ℝ) (A : Matrix V V ℝ) :
    solvedChargeOpNorm Γ A = Matrix.weightedSupNorm Γ (fun R => ∑ S, |A R S| * Γ S) := rfl

/-- **The step count of the one-bit ladder**
`steps(μ₀, ε) = ⌈log₂(ln(1 + 1/ε)/ln(1 + 1/μ₀))⌉⁺`. JUNK VALUES: `0` whenever the real
expression is `≤ 0`; outside `μ₀ > 0`, `ε > 0` Lean's conventions `log |t|`, `log 0 = 0` and
`/ 0 = 0` apply. -/
noncomputable def stepCount (μ₀ ε : ℝ) : ℕ :=
  ⌈Real.logb 2 (Real.log (1 + 1 / ε) / Real.log (1 + 1 / μ₀))⌉₊

/-- Unfolding `stepCount`. -/
lemma stepCount_eq (μ₀ ε : ℝ) :
    stepCount μ₀ ε = ⌈Real.logb 2 (Real.log (1 + 1 / ε) / Real.log (1 + 1 / μ₀))⌉₊ := rfl

/-- **Trial state**: a nonnegative vector on the rules. -/
def IsTrialState {V : Type*} (x : V → ℝ) : Prop :=
  ∀ R, 0 ≤ x R

/-- **The error** `ξ_x = x − Γ` of a state `x` against a reference state `Γ`. -/
def errorVec {V : Type*} (Γ x : V → ℝ) : V → ℝ :=
  fun R => x R - Γ R

/-- The entries of the error. -/
@[simp]
lemma errorVec_apply {V : Type*} (Γ x : V → ℝ) (R : V) : errorVec Γ x R = x R - Γ R := rfl

/-- **The relative error** `ξ^rel_R = (x(R) − Γ(R))/Γ(R)` of a state `x` against a reference state
`Γ`. JUNK VALUE: `0` where `Γ(R) = 0`. -/
noncomputable def relError {V : Type*} (Γ x : V → ℝ) (R : V) : ℝ :=
  (x R - Γ R) / Γ R

/-- Unfolding the relative error. -/
@[simp]
lemma relError_apply {V : Type*} (Γ x : V → ℝ) (R : V) : relError Γ x R = (x R - Γ R) / Γ R :=
  rfl

/-- **The error in the weighted norm** `ξ^rel_∞ = ‖x − Γ‖_Γ` of a state `x` against a reference
state `Γ`: the largest `|x(R) − Γ(R)|/Γ(R)`. JUNK VALUES: a rule with `Γ(R) ≤ 0` enters as `0`, and
the norm is `0` on an empty rule type. -/
noncomputable def errorNorm {V : Type*} [Fintype V] (Γ x : V → ℝ) : ℝ :=
  Matrix.weightedSupNorm Γ (errorVec Γ x)

/-- Unfolding the error norm. -/
lemma errorNorm_eq {V : Type*} [Fintype V] (Γ x : V → ℝ) :
    errorNorm Γ x = Matrix.weightedSupNorm Γ (errorVec Γ x) := rfl

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Strict supersolutions and the residual -/

/-- **Strict supersolution** of `Φ_{γ,m}`: a nonnegative state with `Φ_{γ,m}(x)(R) < x(R)` at
every rule. -/
def IsStrictSupersolution (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) : Prop :=
  (∀ R, 0 ≤ x R) ∧ ∀ R, G.chargedPhiAtShares γ m x R < x R

/-- A strict supersolution is a supersolution. -/
lemma IsStrictSupersolution.isSupersolution {γ m : ∀ R, G.Production R → ℝ} {x : V → ℝ}
    (h : G.IsStrictSupersolution γ m x) : G.IsSupersolution γ m x :=
  ⟨h.1, fun R => (h.2 R).le⟩

/-- **The residual** `e_x = x − Φ_{γ,m}(x)` of a state. -/
noncomputable def residual (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) : V → ℝ :=
  fun R => x R - G.chargedPhiAtShares γ m x R

/-- The entries of the residual. -/
@[simp]
lemma residual_apply (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) (R : V) :
    G.residual γ m x R = x R - G.chargedPhiAtShares γ m x R := rfl

/-! ### The tangent constant and the affine tangent map -/

/-- **The tangent constant** at a state `y`:
`Φ^lin_y(0)(R) = (Φ_{γ,m}(y)(R)²/n_R)·Σ_p m_p·γ_p/γ_y(p)²`. JUNK VALUES (Lean's `a / 0 = 0`): a
production with `γ_y(p) = 0` contributes `0`. -/
noncomputable def tangentConst (γ m : ∀ R, G.Production R → ℝ) (y : V → ℝ) : V → ℝ :=
  fun R => (G.chargedPhiAtShares γ m y R) ^ 2 / (G.n R : ℝ) *
    ∑ p : G.Production R, m R p * γ R p / (G.prodCharge γ y p) ^ 2

/-- The entries of the tangent constant. -/
@[simp]
lemma tangentConst_apply (γ m : ∀ R, G.Production R → ℝ) (y : V → ℝ) (R : V) :
    G.tangentConst γ m y R = (G.chargedPhiAtShares γ m y R) ^ 2 / (G.n R : ℝ) *
      ∑ p : G.Production R, m R p * γ R p / (G.prodCharge γ y p) ^ 2 := rfl

variable {G} in
/-- The finite tangent constant is nonnegative at a nonnegative function in place of the charge and
nonnegative shares. -/
theorem tangentConst_nonneg {γ m : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) (hm : ∀ R p, 0 ≤ m R p)
    (x : V → ℝ) (R : V) : 0 ≤ G.tangentConst γ m x R := by
  rw [tangentConst_apply]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Finset.sum_nonneg fun p _ =>
    div_nonneg (mul_nonneg (hm R p) (hγ R p)) (sq_nonneg _))

/-- **The constant at the fixed point** `Φ^lin_Γ̄(0)`, at the from-zero solve
`Γ̄ = chargedLfp γ m` (inheriting its junk value). -/
noncomputable def solverConst (γ m : ∀ R, G.Production R → ℝ) : V → ℝ :=
  G.tangentConst γ m (G.chargedLfp γ m)

/-- **The affine tangent map** at a state `y`: `Φ^lin_y(z) = Φ^lin_y(0) + D_y z`, with `Φ^lin_y(0)`
the tangent constant and `D_y` the tangent map at `y`. -/
noncomputable def tangentAffine (γ m : ∀ R, G.Production R → ℝ) (y z : V → ℝ) : V → ℝ :=
  G.tangentConst γ m y + (G.tangentMap γ m y).mulVec z

/-- Unfolding the affine tangent map. -/
lemma tangentAffine_eq (γ m : ∀ R, G.Production R → ℝ) (y z : V → ℝ) :
    G.tangentAffine γ m y z = G.tangentConst γ m y + (G.tangentMap γ m y).mulVec z := rfl

/-- **The expanded affine tangent map**:
`Φ^lin_y(z)(R) = (Φ_{γ,m}(y)(R)²/n_R)·Σ_p m_p·γ_z(p)/γ_y(p)²`, with no hypothesis (both sides
use `a / 0 = 0` production by production). -/
lemma tangentAffine_apply (γ m : ∀ R, G.Production R → ℝ) (y z : V → ℝ) (R : V) :
    G.tangentAffine γ m y z R = (G.chargedPhiAtShares γ m y R) ^ 2 / (G.n R : ℝ) *
      ∑ p : G.Production R, m R p * G.prodCharge γ z p / (G.prodCharge γ y p) ^ 2 := by
  simp only [tangentAffine, Pi.add_apply, tangentConst_apply, Matrix.mulVec, dotProduct,
    tangentMap_apply, prodCharge]
  simp only [mul_add, add_div, Finset.mul_sum, Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => ?_
  ring

/-! ### Ratios of a trial state to a reference state -/

/-- **The production ratio** `t_p = γ_Γ(p)/γ_x(p)` of the production charges at the reference `Γ`
and at the state `x`. JUNK VALUE: `0` where `γ_x(p) = 0`. -/
noncomputable def prodRatio (γ : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) {R : V} (p : G.Production R)
    : ℝ :=
  G.prodCharge γ Γ p / G.prodCharge γ x p

/-- Unfolding the production ratio. -/
@[simp]
lemma prodRatio_apply (γ : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) {R : V} (p : G.Production R) :
    G.prodRatio γ Γ x p = G.prodCharge γ Γ p / G.prodCharge γ x p := rfl

/-- **The rule ratio** `υ_R = Φ_{γ,m}(x)(R)/Γ(R)`. JUNK VALUE: `0` where `Γ(R) = 0`. -/
noncomputable def ruleRatio (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (R : V) : ℝ :=
  G.chargedPhiAtShares γ m x R / Γ R

/-- Unfolding the rule ratio. -/
@[simp]
lemma ruleRatio_apply (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (R : V) :
    G.ruleRatio γ m Γ x R = G.chargedPhiAtShares γ m x R / Γ R := rfl

/-- **The bundle share** `ω_p = (γ_Γ(p) − γ_p)/γ_Γ(p)`: the part of the production charge at `Γ`
carried by the references. JUNK VALUE: `0` where `γ_Γ(p) = 0`. -/
noncomputable def bundleShare (γ : ∀ R, G.Production R → ℝ) (Γ : V → ℝ) {R : V} (p : G.Production R)
    : ℝ :=
  (G.prodCharge γ Γ p - γ R p) / G.prodCharge γ Γ p

/-- Unfolding the bundle share. -/
@[simp]
lemma bundleShare_apply (γ : ∀ R, G.Production R → ℝ) (Γ : V → ℝ) {R : V} (p : G.Production R) :
    G.bundleShare γ Γ p = (G.prodCharge γ Γ p - γ R p) / G.prodCharge γ Γ p := rfl

/-! ### Remainders -/

/-- **The remainder** at a state `x` against a reference `Γ`:
`rem_x(R) = (1/n_R)·Σ_p m_p·γ_x(p)·(Φ_{γ,m}(x)(R)/γ_x(p) − Γ(R)/γ_Γ(p))²`. JUNK VALUES:
Lean's `a / 0 = 0` in every quotient. -/
noncomputable def remainder (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) : V → ℝ :=
  fun R => 1 / (G.n R : ℝ) * ∑ p : G.Production R, m R p * G.prodCharge γ x p *
    (G.chargedPhiAtShares γ m x R / G.prodCharge γ x p - Γ R / G.prodCharge γ Γ p) ^ 2

/-- The entries of the remainder. -/
lemma remainder_apply (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (R : V) :
    G.remainder γ m Γ x R = 1 / (G.n R : ℝ) * ∑ p : G.Production R, m R p * G.prodCharge γ x p *
      (G.chargedPhiAtShares γ m x R / G.prodCharge γ x p - Γ R / G.prodCharge γ Γ p) ^ 2 := rfl

/-- **The fixed-point-weighted error source** at a state `x` against a reference `Γ`:
`src_x(R) = (1/n_R)·Σ_p m_p·γ_Γ(p)·(Φ_{γ,m}(x)(R)/γ_x(p) − Γ(R)/γ_Γ(p))²`. JUNK VALUES as for
`remainder`. -/
noncomputable def errorSource (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) : V → ℝ :=
  fun R => 1 / (G.n R : ℝ) * ∑ p : G.Production R, m R p * G.prodCharge γ Γ p *
    (G.chargedPhiAtShares γ m x R / G.prodCharge γ x p - Γ R / G.prodCharge γ Γ p) ^ 2

/-- The entries of the error source. -/
lemma errorSource_apply (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (R : V) :
    G.errorSource γ m Γ x R = 1 / (G.n R : ℝ) * ∑ p : G.Production R, m R p * G.prodCharge γ Γ p *
      (G.chargedPhiAtShares γ m x R / G.prodCharge γ x p - Γ R / G.prodCharge γ Γ p) ^ 2 := rfl

/-! ### Floor modulus -/

/-- **The floor modulus** `υ_min = min_R Φ_{γ,m}(0)(R)/Γ(R)` against a reference `Γ`, as a real
infimum over the rules. JUNK VALUES: a ratio is `0` where `Γ(R) = 0`; the modulus is `0` on an
empty rule type. -/
noncomputable def chargedFloorModulus (γ m : ∀ R, G.Production R → ℝ) (Γ : V → ℝ) : ℝ :=
  ⨅ R, G.chargedPhiAtShares γ m 0 R / Γ R

/-- Unfolding the floor modulus. -/
lemma chargedFloorModulus_eq (γ m : ∀ R, G.Production R → ℝ) (Γ : V → ℝ) :
    G.chargedFloorModulus γ m Γ = ⨅ R, G.chargedPhiAtShares γ m 0 R / Γ R := rfl

/-! ### Partial derivatives in the charge and share coordinates -/

/-- **The charge partial** `∂_{γ_p}Φ_{γ,m}(y)(R) = Φ_{γ,m}(y)(R)²·m_p/(n_R·γ_y(p)²)` for a
production `p` of `R` (the partial in a coordinate of another rule is zero). JUNK VALUE: `0`
where `γ_y(p) = 0`. -/
noncomputable def chargePartial (γ m : ∀ R, G.Production R → ℝ) (y : V → ℝ) {R : V} (p :
    G.Production R) :
    ℝ :=
  (G.chargedPhiAtShares γ m y R) ^ 2 * m R p / ((G.n R : ℝ) * (G.prodCharge γ y p) ^ 2)

/-- Unfolding the charge partial. -/
lemma chargePartial_apply (γ m : ∀ R, G.Production R → ℝ) (y : V → ℝ) {R : V} (p : G.Production R) :
    G.chargePartial γ m y p =
      (G.chargedPhiAtShares γ m y R) ^ 2 * m R p / ((G.n R : ℝ) * (G.prodCharge γ y p) ^ 2) := rfl

/-- **The share partial** `∂_{m_p}Φ_{γ,m}(y)(R) = −Φ_{γ,m}(y)(R)²/(n_R·γ_y(p))` for a
production `p` of `R` (the partial in a coordinate of another rule is zero). JUNK VALUE: `0`
where `γ_y(p) = 0`. -/
noncomputable def sharePartial (γ m : ∀ R, G.Production R → ℝ) (y : V → ℝ) {R : V} (p : G.Production
    R) :
    ℝ :=
  -((G.chargedPhiAtShares γ m y R) ^ 2 / ((G.n R : ℝ) * G.prodCharge γ y p))

/-- Unfolding the share partial. -/
lemma sharePartial_apply (γ m : ∀ R, G.Production R → ℝ) (y : V → ℝ) {R : V} (p : G.Production R) :
    G.sharePartial γ m y p = -((G.chargedPhiAtShares γ m y R) ^ 2 / ((G.n R : ℝ)
        * G.prodCharge γ y p)) :=
  rfl

/-- At a nonnegative fixed point `Γ` the charge partial reads `Γ(R)²·m_p/(n_R·γ_Γ(p)²)`. -/
lemma chargePartial_of_isNonnegFixedPoint {γ m : ∀ R, G.Production R → ℝ} {Γ : V → ℝ}
    (h : G.IsNonnegFixedPoint γ m Γ) {R : V} (p : G.Production R) :
    G.chargePartial γ m Γ p = (Γ R) ^ 2 * m R p / ((G.n R : ℝ) * (G.prodCharge γ Γ p) ^ 2) := by
  rw [chargePartial_apply, h.2 R]

/-- At a nonnegative fixed point `Γ` the share partial reads `−Γ(R)²/(n_R·γ_Γ(p))`. -/
lemma sharePartial_of_isNonnegFixedPoint {γ m : ∀ R, G.Production R → ℝ} {Γ : V → ℝ}
    (h : G.IsNonnegFixedPoint γ m Γ) {R : V} (p : G.Production R) :
    G.sharePartial γ m Γ p = -((Γ R) ^ 2 / ((G.n R : ℝ) * G.prodCharge γ Γ p)) := by
  rw [sharePartial_apply, h.2 R]

/-- **The charge differential** `∂_γΦ_{γ,m}(y)·dγ`, the rule-wise sum
`R ↦ Σ_{p∈R} ∂_{γ_p}Φ_{γ,m}(y)(R)·dγ_p`. -/
noncomputable def chargeDifferential (γ m : ∀ R, G.Production R → ℝ) (y : V → ℝ)
    (dγ : ∀ R, G.Production R → ℝ) : V → ℝ :=
  fun R => ∑ p : G.Production R, G.chargePartial γ m y p * dγ R p

/-- The entries of the charge differential. -/
@[simp]
lemma chargeDifferential_apply (γ m : ∀ R, G.Production R → ℝ) (y : V → ℝ) (dγ : ∀ R, G.Production R
    → ℝ)
    (R : V) :
    G.chargeDifferential γ m y dγ R = ∑ p : G.Production R, G.chargePartial γ m y p * dγ R p := rfl

/-- **The share differential** `∂_mΦ_{γ,m}(y)·dm`, the rule-wise sum
`R ↦ Σ_{p∈R} ∂_{m_p}Φ_{γ,m}(y)(R)·dm_p`. -/
noncomputable def shareDifferential (γ m : ∀ R, G.Production R → ℝ) (y : V → ℝ)
    (dm : ∀ R, G.Production R → ℝ) : V → ℝ :=
  fun R => ∑ p : G.Production R, G.sharePartial γ m y p * dm R p

/-- The entries of the share differential. -/
@[simp]
lemma shareDifferential_apply (γ m : ∀ R, G.Production R → ℝ) (y : V → ℝ) (dm : ∀ R, G.Production R
    → ℝ)
    (R : V) :
    G.shareDifferential γ m y dm R = ∑ p : G.Production R, G.sharePartial γ m y p * dm R p := rfl

/-! ### The bracket of the charged assignment between two states -/

/-- **The upper bracket row** from states `y ≤ x`: `m_p·x(R)/(n_R·γ_y(p))`. It is a formula in
the two states. JUNK VALUE: `0` where `n_R·γ_y(p) = 0`. -/
noncomputable def bracketUpper (γ m : ∀ R, G.Production R → ℝ) (y x : V → ℝ) : ∀ R, G.Production R
    → ℝ :=
  fun R p => m R p * x R / ((G.n R : ℝ) * G.prodCharge γ y p)

/-- **The lower bracket row** from states `y ≤ x`: `m_p·y(R)/(n_R·γ_x(p))`. JUNK VALUE: `0`
where `n_R·γ_x(p) = 0`. -/
noncomputable def bracketLower (γ m : ∀ R, G.Production R → ℝ) (y x : V → ℝ) : ∀ R, G.Production R
    → ℝ :=
  fun R p => m R p * y R / ((G.n R : ℝ) * G.prodCharge γ x p)

/-- Unfolding the upper bracket row. -/
@[simp]
lemma bracketUpper_apply (γ m : ∀ R, G.Production R → ℝ) (y x : V → ℝ) (R : V) (p : G.Production R)
    :
    G.bracketUpper γ m y x R p = m R p * x R / ((G.n R : ℝ) * G.prodCharge γ y p) := rfl

/-- Unfolding the lower bracket row. -/
@[simp]
lemma bracketLower_apply (γ m : ∀ R, G.Production R → ℝ) (y x : V → ℝ) (R : V) (p : G.Production R)
    :
    G.bracketLower γ m y x R p = m R p * y R / ((G.n R : ℝ) * G.prodCharge γ x p) := rfl

/-- **The upper bracket matrix** `M̄[R,S] = Σ_p (m_p·x(R)/(n_R·γ_y(p)))·c_p(S)`: the
`meanMatrix` of the upper bracket row. -/
noncomputable def bracketMatrix (γ m : ∀ R, G.Production R → ℝ) (y x : V → ℝ) : Matrix V V ℝ :=
  G.meanMatrix (G.bracketUpper γ m y x)

/-- **The lower bracket matrix** `M̲[R,S] = Σ_p (m_p·y(R)/(n_R·γ_x(p)))·c_p(S)`. -/
noncomputable def bracketMatrixLower (γ m : ∀ R, G.Production R → ℝ) (y x : V → ℝ) : Matrix V V ℝ :=
  G.meanMatrix (G.bracketLower γ m y x)

/-! ### Structural constants -/

/-- **The largest productive depth** `depth_max = max_R depth(R)` (`0` on an empty rule type). JUNK
VALUE: a rule that is not productive enters with depth `0`. -/
noncomputable def depthMax : ℕ :=
  Finset.univ.sup G.depth

/-- Every productive depth is at most the largest one. -/
lemma depth_le_depthMax (R : V) : G.depth R ≤ G.depthMax :=
  Finset.le_sup (f := G.depth) (Finset.mem_univ R)

/-! ### Newton step, inexact solves -/

section Newton

variable [DecidableEq V]

/-- **The Newton step** `x⁺ = (I − D_x)⁻¹ Φ^lin_x(0)` at a state `x`, with Mathlib's matrix inverse.
Where `det (I − D_x)` is a unit it is the solution of `z = Φ^lin_x(z)`
(`newtonStep_eq_tangentAffine`), whether or not `ρ(D_x) < 1`. JUNK VALUE: `0` where `det (I − D_x)`
is not a unit (Mathlib's inverse is then `0`). -/
noncomputable def newtonStep (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) : V → ℝ :=
  (1 - G.tangentMap γ m x)⁻¹.mulVec (G.tangentConst γ m x)

/-- Unfolding the Newton step. -/
lemma newtonStep_eq (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) :
    G.newtonStep γ m x = (1 - G.tangentMap γ m x)⁻¹.mulVec (G.tangentConst γ m x) := rfl

/-- Where `I − D_x` is invertible, `D_x` the tangent map and `Φ^lin_x` the affine tangent map at
`x`, the Newton step solves `z = Φ^lin_x(z)`. -/
lemma newtonStep_eq_tangentAffine {γ m : ∀ R, G.Production R → ℝ} {x : V → ℝ}
    (h : IsUnit (1 - G.tangentMap γ m x).det) :
    G.newtonStep γ m x = G.tangentAffine γ m x (G.newtonStep γ m x) := by
  have hk : (1 - G.tangentMap γ m x).mulVec (G.newtonStep γ m x) = G.tangentConst γ m x := by
    rw [newtonStep_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hk
  rw [tangentAffine_eq, ← hk, sub_add_cancel]

/-- **The Newton iteration** from `x₀`: `x_{j+1} = x_j⁺`. -/
noncomputable def newtonIter (γ m : ∀ R, G.Production R → ℝ) (x₀ : V → ℝ) (j : ℕ) : V → ℝ :=
  (G.newtonStep γ m)^[j] x₀

/-- The Newton iteration starts at `x₀`. -/
@[simp]
lemma newtonIter_zero (γ m : ∀ R, G.Production R → ℝ) (x₀ : V → ℝ) :
    G.newtonIter γ m x₀ 0 = x₀ := rfl

/-- One step of the Newton iteration. -/
lemma newtonIter_succ (γ m : ∀ R, G.Production R → ℝ) (x₀ : V → ℝ) (j : ℕ) :
    G.newtonIter γ m x₀ (j + 1) = G.newtonStep γ m (G.newtonIter γ m x₀ j) :=
  Function.iterate_succ_apply' _ _ _

/-- **The Lipschitz constant of an inexact solve** `‖(I − D_x)⁻¹‖_Γ` against a reference
`Γ`. It inherits the junk values of the matrix inverse and of `solvedChargeOpNorm`. -/
noncomputable def newtonLipschitz (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) : ℝ :=
  solvedChargeOpNorm Γ (1 - G.tangentMap γ m x)⁻¹

/-- Unfolding the Lipschitz constant. -/
lemma newtonLipschitz_eq (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) :
    G.newtonLipschitz γ m Γ x = solvedChargeOpNorm Γ (1 - G.tangentMap γ m x)⁻¹ := rfl

end Newton

/-- **Inexact inner solve** at a state `x`: the returned point `x⁺` satisfies
`x⁺ = Φ^lin_x(0) + D_x x⁺ + v`, with `v` its defect, `Φ^lin_x(0)` the tangent constant and `D_x` the
tangent map at `x`. No supersolution hypothesis is built in. -/
def IsInexactSolve (γ m : ∀ R, G.Production R → ℝ) (x xp v : V → ℝ) : Prop :=
  xp = G.tangentAffine γ m x xp + v

/-- **The defect** of a returned point `x⁺` at `x`: `x⁺ − Φ^lin_x(x⁺)`. -/
noncomputable def inexactDefect (γ m : ∀ R, G.Production R → ℝ) (x xp : V → ℝ) : V → ℝ :=
  xp - G.tangentAffine γ m x xp

end Skeleton

open Skeleton in
/-- Every entry of a vector on a finite type is at most its largest entry. -/
theorem ChargedRate.le_vectorMax {V : Type*} [Finite V] (Γ : V → ℝ) (R : V) : Γ R ≤
    Real.vectorMax Γ :=
  le_ciSup (Set.finite_range Γ).bddAbove R

/-- **The step count is bounded by the logarithmic expression at every nonnegative start**:
`max 0 (log₂ μ₀) + log₂ ln(1/ε) + 3`, for `μ₀ ≥ 0` and `0 < ε ≤ 1/2`. The bound
`IterationCount.iterCount_le_logbPos_add` needs a positive start; at the degenerate start `μ₀ = 0`
the count itself is `0` and the right-hand side is positive, so the inequality persists. -/
theorem stepCount_le_logbPos_add {μ₀ ε : ℝ} (h0 : (0 : ℝ) ≤ μ₀) (hε0 : (0 : ℝ) < ε)
    (hε : ε ≤ (1 / 2 : ℝ)) : (↑(PricedGrammars.stepCount μ₀ ε) : ℝ) ≤ Max.max (0 : ℝ)
    (Real.logb (2 : ℝ) μ₀) + Real.logb (2 : ℝ) (Real.log ((1 : ℝ) / ε)) + (3 : ℝ) := by
  rcases eq_or_lt_of_le h0 with h | hpos
  · -- degenerate start: the count is `0` and the right-hand side is at least `2`
    have hzero : stepCount μ₀ ε = 0 := by
      rw [stepCount_eq, ← h]
      simp
    have hlow : (1 : ℝ) / 2 ≤ Real.log (1 / ε) := by
      have h2 := Real.log_two_gt_d9
      have hmono : Real.log 2 ≤ Real.log (1 / ε) := by
        refine Real.log_le_log (by norm_num) ?_
        rw [le_div_iff₀ hε0]
        linarith
      linarith
    have hbig : (-1 : ℝ) ≤ Real.logb 2 (Real.log (1 / ε)) := by
      have hstep := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num) hlow
      have hhalf : Real.logb 2 ((1 : ℝ) / 2) = -1 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
      rw [hhalf] at hstep
      exact hstep
    have hmax : (0 : ℝ) ≤ max 0 (Real.logb 2 μ₀) := le_max_left _ _
    rw [hzero]
    push_cast
    linarith
  · exact IterationCount.iterCount_le_logbPos_add hpos hε0 hε

/-- **The step count from a weighted error norm.** The start of the count is a weighted sup-norm,
hence nonnegative, so the nonnegative-start bound `max 0 (log₂ μ₀) + log₂ ln(1/ε) + 3` applies at
`μ₀ = errorNorm Γ x` for all vectors `Γ` and `x`, at `0 < ε ≤ 1/2`. -/
theorem stepCount_errorNorm_le_logbPos_add {V : Type*} [Fintype V] (Γ x : V → ℝ) {ε : ℝ}
    (hε0 : (0 : ℝ) < ε) (hε : ε ≤ (1 / 2 : ℝ)) : (↑(PricedGrammars.stepCount
    (PricedGrammars.errorNorm Γ x) ε) : ℝ) ≤ Max.max (0 : ℝ) (Real.logb (2 : ℝ)
    (PricedGrammars.errorNorm Γ x)) + Real.logb (2 : ℝ) (Real.log ((1 : ℝ) / ε)) +
    (3 : ℝ) :=
  stepCount_le_logbPos_add (Matrix.weightedSupNorm_nonneg _ _) hε0 hε

open scoped BigOperators Matrix in
/-- **The induced operator norm is nonnegative.** -/
theorem solvedChargeOpNorm_nonneg {V : Type*} [Fintype V] (Γ : V → ℝ) (A : Matrix V V ℝ) : (0 : ℝ)
    ≤
    PricedGrammars.solvedChargeOpNorm Γ A :=
  Matrix.weightedSupNorm_nonneg _ _

open scoped BigOperators Matrix in
/-- **The induced operator norm bounds the stretch of the weighted sup-norm**:
`‖A·v‖_Γ ≤ ‖A‖_Γ·‖v‖_Γ` at a positive `Γ`. -/
theorem weightedSupNorm_mulVec_le {V : Type*} [Fintype V] {Γ : V → ℝ} (hΓ : ∀ (R : V), (0 : ℝ)
    < Γ R)
    (A : Matrix V V ℝ) (v : V → ℝ) : Matrix.weightedSupNorm Γ (A.mulVec v) ≤
    PricedGrammars.solvedChargeOpNorm Γ A * Matrix.weightedSupNorm Γ
        v := by
  refine (Matrix.weightedSupNorm_le_iff hΓ
    (mul_nonneg (solvedChargeOpNorm_nonneg Γ A) (Matrix.weightedSupNorm_nonneg Γ v))).2 fun R
        => ?_
  have hrow : ∑ S, |A R S| * Γ S ≤ solvedChargeOpNorm Γ A * Γ R := by
    refine le_trans (le_abs_self _) ?_
    rw [solvedChargeOpNorm_eq]
    exact Matrix.abs_le_weightedSupNorm_mul Γ (fun R => ∑ S, |A R S| * Γ S) (hΓ R)
  calc |(A *ᵥ v) R| = |∑ S, A R S * v S| := rfl
    _ ≤ ∑ S, |A R S * v S| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S, |A R S| * |v S| := Finset.sum_congr rfl fun S _ => abs_mul _ _
    _ ≤ ∑ S, |A R S| * (Matrix.weightedSupNorm Γ v * Γ S) :=
        Finset.sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_left (Matrix.abs_le_weightedSupNorm_mul Γ v (hΓ S)) (abs_nonneg _)
    _ = Matrix.weightedSupNorm Γ v * ∑ S, |A R S| * Γ S := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ ≤ Matrix.weightedSupNorm Γ v * (solvedChargeOpNorm Γ A * Γ R) :=
        mul_le_mul_of_nonneg_left hrow (Matrix.weightedSupNorm_nonneg Γ v)
    _ = solvedChargeOpNorm Γ A * Matrix.weightedSupNorm Γ v * Γ R := by ring

/-- **The error norm at an attained cap.** If `0 < Γ`, `Γ ≤ x`, `0 ≤ μ`, the relative error is
at most `μ` at every rule and equal to `μ` at some rule, then `errorNorm Γ x = μ`. -/
theorem errorNorm_eq_of_le_of_eq {V : Type*} [Fintype V] {Γ x : V → ℝ} {μ : ℝ}
    (hΓ : ∀ (R : V), (0 : ℝ) < Γ R) (hΓx : ∀ (R : V), Γ R ≤ x R) (hμ : (0 : ℝ) ≤ μ)
    (hcap : ∀ (R : V), x R - Γ R ≤ μ * Γ R) (hatt : ∃ R, x R - Γ R = μ * Γ R) :
    PricedGrammars.errorNorm Γ x = μ := by
  rw [errorNorm_eq]
  apply le_antisymm
  · rw [Matrix.weightedSupNorm_le_iff hΓ hμ]
    intro R
    rw [errorVec_apply, abs_of_nonneg (sub_nonneg.mpr (hΓx R))]
    exact hcap R
  · obtain ⟨R, hR⟩ := hatt
    have h := Matrix.div_le_weightedSupNorm Γ (errorVec Γ x) R
    rw [errorVec_apply, abs_of_nonneg (sub_nonneg.mpr (hΓx R)), hR,
      mul_div_assoc, div_self (hΓ R).ne', mul_one] at h
    exact h

end PricedGrammars
