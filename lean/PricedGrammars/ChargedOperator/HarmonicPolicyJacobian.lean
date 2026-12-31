/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import PricedGrammars.Skeleton.ProductiveDepth
import PricedGrammars.Skeleton.DepthDecreasingProduction

/-!
# Solver acceleration — the harmonic policy, the closed-form Jacobian, and the κ-fence step

Objects of the accelerated-solver theory for the charged operator
`Φ(x)(R) = n_R / Σ_p γ_x(p)⁻¹` of a skeleton, at EQUAL SHARES and the STEP
CHARGE `γ_x(p) = 1 + κ_p + Σ_S c_p(S)·x(S)`, with an arbitrary nonnegative
traversal cost `κ_p = G.cost R p`: the harmonic policy at an arbitrary state, the closed form
of the solver Jacobian `J`, and the combinatorial lemma behind the κ-fence.

## Main definitions

* `hq` — the harmonic policy `q_{x,p} = Φ(x)(R)/(n_R·γ_x(p))` at an arbitrary
  state (the variational minimizer).
* `jacMatrix` — the closed form `J[R,S] = n_R·Σ_p P(p|R)²·c_p(S)` of the solver
  Jacobian at `x`.

## Main results

* `hq_eq_P` — at a fixed point the harmonic policy is the harmonic assignment `P`.
* `exists_production_avoiding_subset` — in a productive skeleton every nonempty set of rules has a
  member with a production avoiding the set (the minimal-depth witness).

## Modeling decisions

* The operator is the equal-share charged operator `G.Φ` with the step-charge
  production charge `stepProdCharge`; `G.cost` enters `Φ`, `hq` and `jacMatrix` only
  through `γ_x(p)`; every statement holds for every nonnegative cost, including `cost = 0`.
* The harmonic assignment `P(p|R) = Γ̄(R)/(n_R·γ_Γ̄(p))` is the pricing output at equal shares,
  and `hq` agrees with it at a fixed point (`hq_eq_P`).
* `jacMatrix` is defined at an arbitrary `x`; its reading as the solver's linearization is meant
  at a fixed point. No derivative statement is made in this file.
* Fixed points are taken as hypotheses (`IsFixedPoint Γ`).

## Scope

* Everything here is at equal shares and the step charge `1 + cost`. The general-charge,
  share-weighted forms of the rate and the floor modulus are in
  `PricedGrammars.ChargedOperator.ChargedRate`, not here.
* No spectral bound on `J`, no concavity or scaling inequality for `Φ`, no convergence rate and
  no identification of `J` with a derivative is proved in this module.
* `exists_production_avoiding_subset` is a statement on productions only; no spectral bound is drawn
  from it here.

## Tags

skeleton, charged operator, policy iteration, Jacobian, κ-fence
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The harmonic policy at an arbitrary state -/

/-- The harmonic policy at state `x` (the variational minimizer):
`q_{x,p} = Φ(x)(R)/(n_R·γ_x(p))`. At a fixed point this is `P`. -/
noncomputable def hq (x : V → ℝ) {R : V} (p : G.Production R) : ℝ :=
  G.Φ x R / ((G.n R : ℝ) * G.stepProdCharge x p)

/-- At a fixed point the harmonic policy is the harmonic assignment. -/
lemma hq_eq_P {Γ : V → ℝ} (hfix : G.IsFixedPoint Γ) {R : V} (p : G.Production R) :
    G.hq Γ p = G.P Γ p := by
  simp only [hq, P, hfix R]

/-! ### The solver Jacobian: closed form -/

/-- **The solver Jacobian (closed form)**, `J[R,S] = n_R·Σ_p P(p|R)²·c_p(S)` with `P` the
harmonic assignment at `x` — the mean matrix with probabilities squared. It is defined at every
`x`; its reading as the solver's linearization is meant at a fixed point. -/
noncomputable def jacMatrix (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S =>
    (G.n R : ℝ) * ∑ p : G.Production R, G.P x p ^ 2 * (G.mult R p S : ℝ)

/-- Entrywise formula for the solver Jacobian `J` at a state `x`, at equal shares and the step
charge `1 + cost`. -/
lemma jacMatrix_apply (x : V → ℝ) (R S : V) :
    G.jacMatrix x R S
      = (G.n R : ℝ) * ∑ p : G.Production R, G.P x p ^ 2 * (G.mult R p S : ℝ) := rfl

/-! ### The κ-fence: the combinatorial heart -/

/-- **A production that avoids a set of rules.** In a productive skeleton, every nonempty set `C` of
rules contains a rule with a production avoiding `C` entirely: the witness production of a
minimal-depth member. -/
theorem exists_production_avoiding_subset (hG : G.Productive) {C : Finset V}
    (hC : C.Nonempty) :
    ∃ R ∈ C, ∃ p : G.Production R, ∀ S, G.mult R p S ≠ 0 → S ∉ C := by
  obtain ⟨R, hRC, hmin⟩ := C.exists_min_image G.depth hC
  refine ⟨R, hRC, G.witnessProduction hG R, fun S hS hSC => ?_⟩
  exact absurd (G.witnessProduction_spec hG S hS)
    (not_lt.mpr (hmin S hSC))

end Skeleton

end PricedGrammars
