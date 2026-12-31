/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Matrix.Mul
public import PricedGrammars.ChargedOperator.HarmonicPolicyJacobian

/-!
# The PI-Newton truncation ladder and the one-bit certificate profile

Objects for the ξ^rel-graded one-bit analysis of PI-Newton on the charged operator `Φ`, at the
step charge `1 + κ_p` with an arbitrary nonnegative surcharge `κ_p = G.cost R p` and equal shares
(the operator `Φ` of `PricedGrammars.Skeleton.Basic`; the surcharge rides inside the
production charges
`γ_x`). The Engel-form Cauchy–Schwarz inequality the analysis reads is
`Finset.sq_sum_le_sum_mul_sum_div` of
`PricedGrammars.Classical.Order.EngelCauchySchwarz`.

For a state `x` and a fixed point `Γ̄` of `Φ`, the truncation ladder is `L₀ = 0`,
`L_{k+1} = G-quad + A_q·L_k`, where `G-quad(R) = n_R·Σ_p (q_p − P_p)²·γ_Γ̄(p)` with `q = hq x` the
harmonic policy at `x` and `P` the harmonic law at `Γ̄`, and `A_q` is the linear part of the policy
evaluation frozen at `x`. The one-bit target is `2e⁺ ≤ μΓ̄` for the successor error, with
`e = x − Γ̄`.

## Main definitions

* `onebitLadder` — the truncation ladder `L_k` above.
* `aqApply`, `aqIter` — one application and the iterates of the `A_q`-action
  `v ↦ n_R·Σ_p q_p²·Σ_S c_p(S)·v(S)`, the linear part of the policy
  evaluation at the harmonic policy frozen at `x`.
* `certProfileTwo` — the certificate profile `Ψ₂ = max(e − μΓ̄/2, e − Je, 0)` of the one-bit
  target `2e⁺ ≤ μΓ̄`, `J` the solver Jacobian at `Γ̄`.

## Main results

None: this module defines objects only.

## Modeling decisions

* The charge is the step charge: the production charge is `γ_x(p) = 1 + κ_p + Σ_S c_p(S)·x(S)`
  (`stepProdCharge`) with `κ_p ≥ 0` the skeleton's `cost` field, and `Φ` is the equal-share
  charged operator `n_R / Σ_p γ_x(p)⁻¹`. The harmonic policy `q = hq x` is read off `x` by
  the same formula.
* The ladder, the `A_q`-action and the profile are defined for arbitrary real vectors `Γ`, `x`
  and an arbitrary real `μ`; no fixed-point or supersolution hypothesis enters a definition.
* Everything is real-valued and componentwise on a finite rule type.
* The ladder is the object named, not the PI-Newton step itself. The `A_q`-action is identified with
  a matrix action in `PricedGrammars.Solver.LadderMatrixAction`.

## Scope

* Definitions only. No bound on the ladder (in particular no one-bit bound
  `2·L_k ≤ μ·Γ̄` and no envelope `μ²/(2μ+1)`), no bound on the certificate profile, and no
  identification of the ladder's supremum with the successor error is proved in this module.
* Everything is at the step charge `1 + κ_p` with equal shares; a general positive charge or a
  general share vector is not covered by this file.

## Tags

skeleton, Newton iteration, policy iteration, Cauchy–Schwarz, one-bit
-/

@[expose] public section

open scoped BigOperators

open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The truncation ladder -/

/-- The PI-Newton truncation ladder: `L₀ = 0`, `L_{k+1} = G-quad + A_q·L_k`, with
`G-quad(R) = n_R·Σ_p (q_p − P_p)²·γ_Γ(p)` at the harmonic policy `q` of `x` and the harmonic law `P`
of `Γ`, and `A_q` the linear part of the policy evaluation at `q`. Here the charge is the step
charge and the shares are equal. -/
noncomputable def onebitLadder (Γ x : V → ℝ) : ℕ → V → ℝ
  | 0 => fun _ => 0
  | (k+1) => fun R =>
      (G.n R : ℝ) * ∑ p : G.Production R, (G.hq x p - G.P Γ p)^2 * G.stepProdCharge Γ p
        + (G.n R : ℝ) * ∑ p : G.Production R, (G.hq x p)^2
            * ∑ S, (G.mult R p S : ℝ) * onebitLadder Γ x k S

/-! ### The PI-Newton evaluation iterates -/

/-- One application of the `A_q`-action
`v ↦ n_R·Σ_p q_p²·Σ_S c_p(S)·v(S)` — the linear part of the policy
evaluation at the harmonic policy frozen at `x`. -/
noncomputable def aqApply (x v : V → ℝ) : V → ℝ := fun R =>
  (G.n R : ℝ) * ∑ p : G.Production R, (G.hq x p)^2
    * ∑ S, (G.mult R p S : ℝ) * v S

/-- The action `aqApply` of the linear part `A_q` of the policy evaluation, at the harmonic policy
of `x` (step charge, equal shares), iterated `k` times from `v`. -/
noncomputable def aqIter (x v : V → ℝ) : ℕ → V → ℝ
  | 0 => v
  | (k+1) => G.aqApply x (aqIter x v k)

/-- The **certificate profile** `Ψ₂ = max(e − μΓ/2, e − Je, 0)` of the one-bit target `2e⁺ ≤ μΓ`, at
the error `e = x − Γ` and the solver Jacobian `J` at `Γ`. Here the charge is the step charge and the
shares are equal. -/
noncomputable def certProfileTwo (Γ x : V → ℝ) (μ : ℝ) : V → ℝ := fun R =>
  max (x R - Γ R - μ * Γ R / 2)
    (max (x R - Γ R - (G.jacMatrix Γ *ᵥ fun S => x S - Γ S) R) 0)

end Skeleton

end PricedGrammars
