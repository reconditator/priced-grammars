/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import PricedGrammars.ChargedOperator.ProductionCharge
public import PricedGrammars.Classical.Calculus.RowFunctionals
public import PricedGrammars.Solver.PolicyEvaluation
import Mathlib.Analysis.Calculus.Deriv.Inv
import PricedGrammars.ChargedOperator.ProductionChargePositive

/-!
# The harmonic policy at a charge, the differential of the charged production charge, and the
Jacobian at a general charge

A *policy* at a rule `R` is a nonnegative family `a` on the productions of `R` with
`Σ_p a_p = 1`. At the charge `γ` and a state `y`, the charged production charge of a production is
`γ_y(p) = γ_p + Σ_S c_p(S)·y(S)`, and the **harmonic policy**
`q^γ_{y,p} = Φ_γ(y)(R)/(n_R·γ_y(p))` prices each production in inverse proportion to it. This
module defines the harmonic policy at a general charge, differentiates the charged production charge
and its reciprocal in the state — the first steps towards differentiating the charged operator `Φ_γ`
— and names the solver Jacobian at a general charge,

* `chargedJacMatrix γ x = A_{q^γ_x}`, i.e. `J^γ[R,S] = n_R·Σ_p (q^γ_{x,p})²·c_p(S)`,

recording that at the step charge `1 + κ` it returns the basic object `hqMatrix x`. The production
charge is differentiated at every state; its reciprocal at a nonnegative state under a positive
charge (`0 < γ`), where the production charge is positive.

## Main definitions

* `Skeleton.chargedHq` — the harmonic policy `q^γ_y` at the charge `γ`.
* `Skeleton.chargedJacMatrix` — the Jacobian `J^γ_x` at the charge `γ`.

## Main results

### The differential of the charged production charge

* `Skeleton.hasFDerivAt_prodCharge` — the charged production charge is affine in the state,
  hence differentiable everywhere, with differential the multiplicity row of the production.
* `Skeleton.hasFDerivAt_inv_prodCharge` — its reciprocal is differentiable at a nonnegative
  state under a positive charge.

### The Jacobian at a charge

* `Skeleton.chargedJacMatrix_apply` — the entrywise formula above.
* `Skeleton.chargedJacMatrix_stepCharge` — at the step charge, and with no hypothesis,
  the charged Jacobian is `hqMatrix x`.

## Modeling decisions

* **The charge axis, not a second skeleton.** The charge `γ` is an arbitrary function on the
  productions; the production charge is `Skeleton.prodCharge` and the operator
  `Skeleton.chargedPhi`, both at that charge on one skeleton.
* **Differentials are Fréchet derivatives** in the state `y : V → ℝ` (`HasFDerivAt`).
* **The Jacobian is formed at the harmonic policy, not at the charged assignment.** The basic
  `jacMatrix x` squares the assignment `P x` (with the traversal charge `1 + κ` hardwired), and
  `P x` agrees with the harmonic policy `hq x` only at a fixed point. The charge-general name
  squares the harmonic policy `chargedHq γ x` instead; its agreement with `hqMatrix`, the basic
  object built the same way, is definitional.
* The Jacobian is the policy matrix `polMatrix` of the row family `chargedHq γ x`; no positivity
  or normalisation of that family is assumed by the definition.

## Scope

* Only the production charge and its reciprocal are differentiated. No differential of `Φ_γ` itself,
  no policy evaluation at a charge, no identification of the harmonic policy as the unique
  minimising policy, no Newton step and no rescaling of a step or a trajectory is stated here.
* No statement about continuous or higher differentiability appears here.
* The step-charge agreement proved here is with `hqMatrix`, not with `jacMatrix`. The two
  basic matrices differ off fixed points: a rule `R` with one production `p`, `c_p(R) = 1`
  and `κ_p = 0` has `hq x p = 1` but `P x p = x R/(1 + x R)`, so at `x = 0` the `(R,R)`
  entries are `1` and `0`.
* No affine splitting of the charged operator and no differential or spectral statement about
  `chargedJacMatrix` is made here.

## Tags

harmonic policy, charge, charged production charge, Fréchet derivative, Jacobian
-/

@[expose] public section
section ProductionChargeDifferential

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The harmonic policy at a charge -/

/-- **The harmonic policy at the charge `γ`**: `q^γ_{y,p} = Φ_γ(y)(R)/(n_R·γ_y(p))`, the
coefficient family that prices a production in inverse proportion to its charged production
charge. JUNK VALUE: `0` where `γ_y(p) = 0`. -/
noncomputable def chargedHq (γ : ∀ R, G.Production R → ℝ) (y : V → ℝ) {R : V} (p : G.Production R) :
    ℝ :=
  G.chargedPhi γ y R / ((G.n R : ℝ) * G.prodCharge γ y p)

/-! ### The differential of the charged production charge -/

/-- The charged production charge is affine in the state, hence differentiable everywhere, with
differential the multiplicity row of the production. -/
lemma hasFDerivAt_prodCharge (γ : ∀ R, G.Production R → ℝ) (y : V → ℝ) {R : V} (p : G.Production R)
    :
    HasFDerivAt (fun z : V → ℝ => G.prodCharge γ z p)
      (rowCLM fun S => (G.mult R p S : ℝ)) y := by
  have hterm : ∀ S : V, HasFDerivAt (fun z : V → ℝ => (G.mult R p S : ℝ) * z S)
      ((G.mult R p S : ℝ) • (ContinuousLinearMap.proj S : (V → ℝ) →L[ℝ] ℝ)) y := by
    intro S
    have h1 : HasFDerivAt (fun z : V → ℝ => z S)
        (ContinuousLinearMap.proj S : (V → ℝ) →L[ℝ] ℝ) y :=
      (ContinuousLinearMap.proj S : (V → ℝ) →L[ℝ] ℝ).hasFDerivAt
    exact h1.const_mul _
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset V)) fun S _ => hterm S
  exact hsum.const_add (γ R p)

section Differential

variable {γ : ∀ R, G.Production R → ℝ} {y : V → ℝ}

/-- The reciprocal charged production charge, differentiated at a nonnegative state under a positive
charge (where the production charge is positive, hence nonzero). -/
lemma hasFDerivAt_inv_prodCharge (hγ : ∀ R (p : G.Production R), 0 < γ R p) (hy : ∀ S, 0 ≤ y S)
    {R : V} (p : G.Production R) :
    HasFDerivAt (fun z : V → ℝ => (G.prodCharge γ z p)⁻¹)
      ((-(G.prodCharge γ y p ^ 2)⁻¹) • rowCLM fun S => (G.mult R p S : ℝ)) y :=
  (hasDerivAt_inv (prodCharge_pos_of_pos_charge hγ hy p).ne').comp_hasFDerivAt y
    (G.hasFDerivAt_prodCharge γ y p)

end Differential

end Skeleton

end PricedGrammars

end ProductionChargeDifferential

section ChargedJacobian

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The charged Jacobian -/

/-- **The Jacobian at the charge `γ`**: `J^γ_x[R,S] = n_R·Σ_p (q^γ_{x,p})²·c_p(S)`, the linear
part of the policy evaluation at the harmonic policy `q^γ_x` of the state `x`. -/
noncomputable def chargedJacMatrix (γ : ∀ R, G.Production R → ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  G.polMatrix fun _R p => G.chargedHq γ x p

/-- Entrywise formula for the charged Jacobian. -/
lemma chargedJacMatrix_apply (γ : ∀ R, G.Production R → ℝ) (x : V → ℝ) (R S : V) :
    G.chargedJacMatrix γ x R S
      = (G.n R : ℝ) * ∑ p : G.Production R, G.chargedHq γ x p ^ 2 * (G.mult R p S : ℝ) := rfl

/-! ### The step charge -/

/-- At the step charge the charged Jacobian is `hqMatrix`, with no hypothesis. -/
lemma chargedJacMatrix_stepCharge (x : V → ℝ) :
    G.chargedJacMatrix G.stepCharge x = G.hqMatrix x := rfl


end Skeleton

end PricedGrammars

end ChargedJacobian
