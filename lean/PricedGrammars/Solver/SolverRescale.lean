/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Solver.SolverCalculus
import PricedGrammars.Pricing.ChargeRescale

/-!
# Rescaling a charge in the solver calculus

Multiplying a charge `γ`, a state `x` and a reference `Γ̄` by one scalar `a` moves every object of
the solver calculus by a fixed power of `a`: the tangent constant, the Newton step (and every
Newton iterate), the residual, the error vector, the error source and the remainder have degree
one, while the tangent map, the relative error, the error norm and the weighted sup-norm of the
residual have degree zero. The identities hold at a general real function `γ` in place of the
charge, general unnormalised shares and every state; no fixed point, positivity of `γ` or
trial-state hypothesis is used.

## Main results

* `ChargeRescale.tangentConst_smul_smul` — `k^{aγ}_{ax} = a·k^γ_x`, at every `a ≠ 0`.
* `ChargeRescale.newtonStep_smul_smul`, `ChargeRescale.newtonIter_smul_smul` — the Newton step
  and the Newton iteration from `a·x₀` at `a·γ` are `a` times those from `x₀` at `γ`, at every
  `a ≠ 0` and every index.
* `ChargeRescale.residual_smul_smul`, `ChargeRescale.errorVec_smul_smul` — the residual and the
  error vector have degree one, at every `a`.
* `ChargeRescale.errorSource_smul_smul`, `ChargeRescale.remainder_smul_smul` — the error source
  and the remainder have degree one, at every `a ≠ 0`.
* `ChargeRescale.weightedSupNorm_smul_smul`, `ChargeRescale.errorNorm_smul_smul`,
  `ChargeRescale.relError_smul_smul` — the weighted sup-norm and the error norm are invariant at
  every `a > 0`, the relative error at every `a ≠ 0`.
* `ChargeRescale.solverCalculus_smul_smul` — the ten identities together, at `λ > 0`, with the
  rescaled charge and states written as pointwise products.

## Modeling decisions

* **Rescaling is scalar multiplication of functions**, as in `ChargeRescale`: a rescaled charge is
  `a • γ`, a rescaled state `a • x`, a rescaled reference `a • Γ̄`. The bundled statement writes
  them as `fun R p => lam * γ R p` and `fun R => lam * x R`, which are the same functions.
* **The reference is rescaled with the state.** The error vector, error source, remainder, error
  norm and relative error compare a state with a reference `Γ̄`; both are multiplied by `a`, which
  is the rescaling under which, at `a > 0`, a nonnegative fixed point at `γ` goes to one at `a • γ`
  (`ChargeRescale.isNonnegFixedPoint_smul_iff`).
* **Junk values.** Lean's `a / 0 = 0` and `0⁻¹ = 0` make every identity hold also where a production
  charge vanishes and where `I − D_x` is not invertible (the Newton step is then `0` on
  both sides); this is why no positivity hypothesis appears.

## Scope

Algebraic identities only. Nothing here proves a bound, a convergence statement or a property of
any iterate; the identities transport such statements between a charge and its rescalings, but no
transported statement is proved in this file. The degree-zero identities for the norms need
`a > 0`; the identities of degree one for the tangent constant, the Newton step, the error source
and the remainder need `a ≠ 0`.

## Tags

rescaling, homogeneity, charge, Newton step, residual, error norm
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ChargeRescale

open Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The tangent constant has degree one**: `k^{aγ}_{ax} = a·k^γ_x`, at every `a ≠ 0` and every
state. -/
theorem tangentConst_smul_smul (γ m : G.ProdFun) (x : V → ℝ) {a : ℝ} (ha : a ≠ 0) :
    G.tangentConst (a • γ) m (a • x) = a • G.tangentConst γ m x := by
  funext R
  change _ = a * G.tangentConst γ m x R
  rw [tangentConst_apply, tangentConst_apply, Skeleton.chargedPhiAtShares_smul_smul]
  have hsum : ∑ p : G.Production R, m R p * (a • γ) R p / G.prodCharge (a • γ) (a • x) p ^ 2
      = a⁻¹ * ∑ p : G.Production R, m R p * γ R p / G.prodCharge γ x p ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [prodCharge_smul_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_pow,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv, pow_two a, mul_inv]
    field_simp
  rw [hsum, Pi.smul_apply, smul_eq_mul, mul_pow]
  field_simp

/-- **The Newton step has degree one**: `N^{aγ}(ax) = a·N^γ(x)`, at every `a ≠ 0`. -/
theorem newtonStep_smul_smul [DecidableEq V] (γ m : G.ProdFun) (x : V → ℝ) {a : ℝ}
    (ha : a ≠ 0) : G.newtonStep (a • γ) m (a • x) = a • G.newtonStep γ m x := by
  rw [newtonStep_eq, newtonStep_eq, tangentMap_smul_smul G γ m x ha,
    tangentConst_smul_smul G γ m x ha, Matrix.mulVec_smul]

/-- **The Newton iteration scales step for step**: the iterate of index `j` from `a·x₀` at `a·γ`
is `a` times the iterate of index `j` from `x₀` at `γ`, at every `a ≠ 0`. -/
theorem newtonIter_smul_smul [DecidableEq V] (γ m : G.ProdFun) (x₀ : V → ℝ) {a : ℝ}
    (ha : a ≠ 0) (j : ℕ) : G.newtonIter (a • γ) m (a • x₀) j = a • G.newtonIter γ m x₀ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [newtonIter_succ, newtonIter_succ, ih, newtonStep_smul_smul G γ m _ ha]

/-- **The residual has degree one**: `e^{aγ}_{ax} = a·e^γ_x`, at every `a`. -/
theorem residual_smul_smul (γ m : G.ProdFun) (x : V → ℝ) (a : ℝ) :
    G.residual (a • γ) m (a • x) = a • G.residual γ m x := by
  funext R
  simp only [residual_apply, Skeleton.chargedPhiAtShares_smul_smul, Pi.smul_apply, smul_eq_mul,
    mul_sub]

omit [Fintype V] in
/-- **The error vector has degree one**: `ξ(aΓ, ax) = a·ξ(Γ, x)`, at every `a`. -/
theorem errorVec_smul_smul (Γ x : V → ℝ) (a : ℝ) :
    errorVec (a • Γ) (a • x) = a • errorVec Γ x := by
  funext R
  simp only [errorVec_apply, Pi.smul_apply, smul_eq_mul, mul_sub]

/-- **The error source has degree one**: `src^{aγ}_{ax}` against `a·Γ` is `a·src^γ_x` against `Γ`,
at every `a ≠ 0`. -/
theorem errorSource_smul_smul (γ m : G.ProdFun) (Γ x : V → ℝ) {a : ℝ} (ha : a ≠ 0) :
    G.errorSource (a • γ) m (a • Γ) (a • x) = a • G.errorSource γ m Γ x := by
  funext R
  change _ = a * G.errorSource γ m Γ x R
  rw [errorSource_apply, errorSource_apply, Skeleton.chargedPhiAtShares_smul_smul,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [prodCharge_smul_smul, prodCharge_smul_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_div_mul_left _ _ ha, mul_div_mul_left _ _ ha]
  ring

/-- **The remainder has degree one**: `rem^{aγ}_{ax}` against `a·Γ` is `a·rem^γ_x` against `Γ`, at
every `a ≠ 0`. -/
theorem remainder_smul_smul (γ m : G.ProdFun) (Γ x : V → ℝ) {a : ℝ} (ha : a ≠ 0) :
    G.remainder (a • γ) m (a • Γ) (a • x) = a • G.remainder γ m Γ x := by
  funext R
  change _ = a * G.remainder γ m Γ x R
  rw [remainder_apply, remainder_apply, Skeleton.chargedPhiAtShares_smul_smul,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [prodCharge_smul_smul, prodCharge_smul_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_div_mul_left _ _ ha, mul_div_mul_left _ _ ha]
  ring

omit [Fintype V] in
/-- **The relative error is invariant**: `η(aΓ, ax) = η(Γ, x)` at every rule, at every `a ≠ 0`. -/
theorem relError_smul_smul (Γ x : V → ℝ) {a : ℝ} (ha : a ≠ 0) (R : V) :
    relError (a • Γ) (a • x) R = relError Γ x R := by
  rw [relError_apply, relError_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_sub, mul_div_mul_left _ _ ha]

/-- **The weighted sup-norm is invariant under a common positive rescaling**:
`‖a·v‖_{a·y} = ‖v‖_y` at every `a > 0`. -/
theorem weightedSupNorm_smul_smul (y v : V → ℝ) {a : ℝ} (ha : 0 < a) :
    Matrix.weightedSupNorm (a • y) (a • v) = Matrix.weightedSupNorm y v := by
  unfold Matrix.weightedSupNorm
  congr 2
  funext R
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos ha,
    mul_div_mul_left _ _ ha.ne']

/-- **The error norm is invariant**: `‖ax − aΓ‖_{aΓ} = ‖x − Γ‖_Γ` at every `a > 0`. -/
theorem errorNorm_smul_smul (Γ x : V → ℝ) {a : ℝ} (ha : 0 < a) :
    errorNorm (a • Γ) (a • x) = errorNorm Γ x := by
  rw [errorNorm_eq, errorNorm_eq, errorVec_smul_smul, weightedSupNorm_smul_smul Γ _ ha]

/-- **The solver calculus under a rescaled charge**, at `λ > 0`, with the charge, the state and
the reference all multiplied by `λ`: the tangent map is unchanged; the tangent constant, every
Newton iterate, the residual, the error vector, the error source and the remainder are multiplied
by `λ`; the error norm, the relative error and the weighted sup-norm of the residual are
unchanged. -/
theorem solverCalculus_smul_smul [DecidableEq V] (γ m : G.ProdFun) (Γ : V → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (x : V → ℝ) :
    G.tangentMap (fun R p => lam * γ R p) m (fun R => lam * x R) = G.tangentMap γ m x ∧
      G.tangentConst (fun R p => lam * γ R p) m (fun R => lam * x R) =
        (fun R => lam * G.tangentConst γ m x R) ∧
      (∀ j : ℕ, G.newtonIter (fun R p => lam * γ R p) m (fun R => lam * x R) j =
        (fun R => lam * G.newtonIter γ m x j R)) ∧
      G.residual (fun R p => lam * γ R p) m (fun R => lam * x R) =
        (fun R => lam * G.residual γ m x R) ∧
      errorVec (fun R => lam * Γ R) (fun R => lam * x R) = (fun R => lam * errorVec Γ x R) ∧
      G.errorSource (fun R p => lam * γ R p) m (fun R => lam * Γ R) (fun R => lam * x R) =
        (fun R => lam * G.errorSource γ m Γ x R) ∧
      G.remainder (fun R p => lam * γ R p) m (fun R => lam * Γ R) (fun R => lam * x R) =
        (fun R => lam * G.remainder γ m Γ x R) ∧
      errorNorm (fun R => lam * Γ R) (fun R => lam * x R) = errorNorm Γ x ∧
      (∀ R, relError (fun R => lam * Γ R) (fun R => lam * x R) R = relError Γ x R) ∧
      Matrix.weightedSupNorm (fun R => lam * Γ R)
          (G.residual (fun R p => lam * γ R p) m (fun R => lam * x R)) =
        Matrix.weightedSupNorm Γ (G.residual γ m x) :=
  ⟨tangentMap_smul_smul G γ m x hlam.ne', tangentConst_smul_smul G γ m x hlam.ne',
    newtonIter_smul_smul G γ m x hlam.ne', residual_smul_smul G γ m x lam,
    errorVec_smul_smul Γ x lam, errorSource_smul_smul G γ m Γ x hlam.ne',
    remainder_smul_smul G γ m Γ x hlam.ne', errorNorm_smul_smul Γ x hlam,
    relError_smul_smul Γ x hlam.ne',
    (congrArg (Matrix.weightedSupNorm (lam • Γ)) (residual_smul_smul G γ m x lam)).trans
      (weightedSupNorm_smul_smul Γ _ hlam)⟩

end ChargeRescale

end PricedGrammars
