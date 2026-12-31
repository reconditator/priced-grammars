/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.HarmonicPolicyJacobian
public import PricedGrammars.Classical.NonnegMatrix.Basic

/-!
# The affine data of a policy evaluation, and the policy value

The affine data of a *policy evaluation* `T_a(y)(R) = n_R·Σ_p a_p²·γ_y(p)` on a finite skeleton,
where `γ_y(p) = 1 + κ_p + Σ_S c_p(S)·y(S)` is the production charge at the step charge (`κ_p ≥ 0`),
split into its linear part `polMatrix a` and its affine constant `polConst a`; the same data at the
**harmonic policy** of a state; the policy value, the Neumann solve of the policy-evaluation system
there; and the policy-iteration trajectory.

## Main definitions

* `polMatrix`, `polConst` — the matrix `A_a[R,S] = n_R·Σ_p a_p²·c_p(S)` and the
  vector `c_a(R) = n_R·Σ_p a_p²·(1+κ_p)`. The matrix generalizes the solver Jacobian
  `Skeleton.jacMatrix` of `HarmonicPolicyJacobian`, the case `a = P` (`polMatrix_P`, `rfl`).
* `hqMatrix`, `hqConst` — the same data at the harmonic policy `q_x` of the
  current state.
* `policyValue` — the Neumann solve `x⁺ = Σ_k A_q^k·c_q` of the policy-evaluation system
  `y = c_q + A_q·y` at the harmonic policy of `x`.
* `piIter` — the policy-iteration trajectory `x_k = (x ↦ x⁺)^[k] x₀`.

## Main results

* `Skeleton.polMatrix_apply`, `Skeleton.polMatrix_P` — the entrywise formula of
  the linear part, and the solver Jacobian `Skeleton.jacMatrix` of `HarmonicPolicyJacobian` as
  the linear part at `a = P`.
* `Skeleton.ratio_mem` — the contraction ratio `1 − 1/x_max` lies in `[0, 1)` for
  `x_max ≥ 1`.
* `Skeleton.piIter_zero` — the trajectory starts at `x₀`.

## Modeling decisions

* The charge is the step charge `1 + κ_p` of `Skeleton` (`κ_p ≥ 0`). The harmonic policy
  `q_x(p) = Φ(x)(R)/(n_R·γ_x(p))` is `Skeleton.hq`, computed from the state `x` by that
  formula, with every production of a rule entering alike.
* All vectors are `ℝ`-valued.
* `policyValue` is `Matrix.neumannSolve`, defined for every matrix; that it solves the system
  needs summability of the powers of `A_q`, which is not proved here.

## Scope

* Every object is at the step charge `1 + κ_p` with the harmonic (equal-share) policy; a general
  charge or a general share vector is not covered here.
* Definitions only, with their unfolding and the range of the contraction ratio: nothing here
  proves that a supersolution makes the Neumann series converge, that the policy value solves
  the policy-evaluation system or bounds the from-zero solve, or anything about the trajectory
  beyond its start. No rate of convergence and no spectral bound is stated.

## Tags

skeleton, policy evaluation, harmonic policy, Neumann series, policy iteration
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The affine data of a policy evaluation -/

/-- **Linear part of a policy evaluation.** For a coefficient family `a`,
`A_a[R,S] = n_R·Σ_p a_p²·c_p(S)`. At `a = P` this is `jacMatrix`. -/
noncomputable def polMatrix (a : ∀ R : V, G.Production R → ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S =>
    (G.n R : ℝ) * ∑ p : G.Production R, a R p ^ 2 * (G.mult R p S : ℝ)

/-- Entrywise formula for the linear part `A_a` of a policy evaluation. -/
lemma polMatrix_apply (a : ∀ R : V, G.Production R → ℝ) (R S : V) :
    G.polMatrix a R S
      = (G.n R : ℝ) * ∑ p : G.Production R, a R p ^ 2 * (G.mult R p S : ℝ) := rfl

/-- **Affine constant of a policy evaluation.**
`c_a(R) = n_R·Σ_p a_p²·(1+κ_p)`. -/
noncomputable def polConst (a : ∀ R : V, G.Production R → ℝ) (R : V) : ℝ :=
  (G.n R : ℝ) * ∑ p : G.Production R, a R p ^ 2 * (1 + G.cost R p)

/-- The solver Jacobian at a state is the matrix `A_a` of the policy evaluation at `a = P`, the
harmonic assignment at that state. Here the charge is the step charge and the shares are equal. -/
lemma polMatrix_P (x : V → ℝ) :
    G.polMatrix (fun _ p => G.P x p) = G.jacMatrix x := rfl

/-! ### The harmonic policy at the current state -/

/-- The linear part `A_q` of the policy evaluation at the harmonic policy `q_x` of the current state
`x`. Here the charge is the step charge and the shares are equal. -/
noncomputable def hqMatrix (x : V → ℝ) : Matrix V V ℝ :=
  G.polMatrix fun _ p => G.hq x p

/-- The affine constant `c_q` of the policy evaluation at the harmonic policy `q_x` of the current
state `x`. Here the charge is the step charge and the shares are equal. -/
noncomputable def hqConst (x : V → ℝ) : V → ℝ :=
  G.polConst fun _ p => G.hq x p

/-! ### The policy value -/

variable {x : V → ℝ}

/-- **The policy value** `x⁺ = Σ_k A_q^k·c_q` — the Neumann solve of the policy-evaluation system at
the harmonic policy of `x`, with matrix `A_q = hqMatrix x` and constant `c_q = hqConst x`. Here the
charge is the step charge and the shares are equal. JUNK VALUE: `0` at a rule where the series is
not summable. -/
noncomputable def policyValue [DecidableEq V] (x : V → ℝ) : V → ℝ :=
  neumannSolve (G.hqMatrix x) (G.hqConst x)

/-! ### The contraction ratio

With a ceiling `x_max ≥ 1` for a state, `1 − 1/x_max` is the contraction factor a
supersolution's linear part is measured against. -/

/-- The contraction ratio `1 − 1/x_max` is in `[0, 1)` for `x_max ≥ 1`. -/
lemma ratio_mem {xmax : ℝ} (hmax : (1 : ℝ) ≤ xmax) :
    0 ≤ 1 - 1 / xmax ∧ 1 - 1 / xmax < 1 := by
  have h0 : (0 : ℝ) < xmax := by linarith
  have h1 : 1 / xmax ≤ 1 := (div_le_one h0).2 hmax
  have h2 : 0 < 1 / xmax := by positivity
  exact ⟨by linarith, by linarith⟩

/-! ### The policy-iteration trajectory -/

/-- **The policy-iteration trajectory** `x_k = (x ↦ x⁺)^[k] x₀`. -/
noncomputable def piIter [DecidableEq V] (x₀ : V → ℝ) (k : ℕ) : V → ℝ :=
  (G.policyValue)^[k] x₀

/-- The policy-iteration trajectory starts at `x₀`. -/
@[simp] lemma piIter_zero [DecidableEq V] (x₀ : V → ℝ) : G.piIter x₀ 0 = x₀ := rfl

end Skeleton

end PricedGrammars
