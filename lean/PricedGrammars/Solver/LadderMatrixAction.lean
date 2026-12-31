/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Solver.OneBit
public import PricedGrammars.Solver.PolicyEvaluation

/-!
# The ladder action as a matrix action

`PricedGrammars.Solver.OneBit` builds the truncation ladder of the harmonic policy `q = hq x` from
the action `aqApply` of its evaluation system's linear part and the iterated action `aqIter`. This
file identifies that action with the action of the matrix `A_q = hqMatrix x` of
`PricedGrammars.Solver.PolicyEvaluation`, and the iterated action with the action of the matrix
powers.

## Main results

* `Skeleton.aqApply_eq_hqMatrix_mulVec` — for every state `x` and every vector `v`,
  `aqApply x v = hqMatrix x *ᵥ v`.
* `Skeleton.aqIter_eq_pow_mulVec` — for every `k`, the `k`-fold iterated action is the
  action of `(hqMatrix x) ^ k`.

## Modeling decisions

* The policy `q = hq x` is the harmonic policy at the state `x`, the formula `Φ(x)(R)/(n_R·γ_x(p))`
  at equal shares and the step charge `1 + cost`; `A_q = hqMatrix x` is the linear part of its
  evaluation system.
* Both identities are exact and hold for every real state `x` and vector `v`; no
  supersolution, fixed-point or positivity hypothesis is used.

## Scope

* Everything is at the step charge `1 + cost` and at equal shares.
* Only the algebraic identification of the action is proved; summability of the powers of
  `A_q`, convergence of the ladder and any cap on a Newton error are not treated here.

## Tags

skeleton, Newton iteration, policy evaluation, Neumann series
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The ladder is the Neumann partial sum -/

/-- The action `aqApply` of the linear part `A_q` of the policy evaluation, at the harmonic policy
of a state `x` (step charge, equal shares), is the matrix action of `hqMatrix x`. -/
lemma aqApply_eq_hqMatrix_mulVec (x v : V → ℝ) (R : V) :
    G.aqApply x v R = (G.hqMatrix x *ᵥ v) R := by
  have hmv : (G.hqMatrix x *ᵥ v) R
      = (G.n R : ℝ) * ∑ p : G.Production R,
          G.hq x p ^ 2 * ∑ S, (G.mult R p S : ℝ) * v S := by
    rw [hqMatrix]
    simp only [Matrix.mulVec_apply_eq_sum, polMatrix_apply, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hmv, aqApply]

/-- The `k`-fold action `aqIter` of the linear part `A_q` of the policy evaluation, at the harmonic
policy of a state `x` (step charge, equal shares), is the action of the matrix power
`(hqMatrix x)^k`. -/
lemma aqIter_eq_pow_mulVec [DecidableEq V] (x v : V → ℝ) (k : ℕ) (R : V) :
    G.aqIter x v k R = ((G.hqMatrix x ^ k) *ᵥ v) R := by
  induction k generalizing R with
  | zero => simp [aqIter]
  | succ k ih =>
      have hstep : G.aqIter x v (k + 1) R = G.aqApply x (G.aqIter x v k) R := rfl
      rw [hstep, G.aqApply_eq_hqMatrix_mulVec]
      have hfun : G.aqIter x v k = fun S => ((G.hqMatrix x ^ k) *ᵥ v) S :=
        funext fun S => ih S
      rw [hfun, pow_succ', ← Matrix.mulVec_mulVec]

end Skeleton

end PricedGrammars
