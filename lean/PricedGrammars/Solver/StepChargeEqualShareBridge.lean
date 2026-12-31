/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.StepAtSharesPersistence
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.CertificateFrameShares
public import PricedGrammars.Solver.PolicyEvaluation
public import PricedGrammars.Solver.TruncatedNeumannSum
import PricedGrammars.ChargedOperator.ConcaveUniqueness
import PricedGrammars.Solver.LadderMatrixAction
import PricedGrammars.Solver.TangentCalculus

/-!
# The charged solver frame at the step charge and equal shares, and the harmonic policy at a fixed
  point

The solver calculus and the bounded-depth certificate frame are stated at a general charge `γ` and
general shares `m` (`SolverCalculus`, `CertificateFrameShares`). The charged operator `Φ` of
`Basic`, the action `A_q = hqMatrix x`, the certificate profile `certProfileTwo` and the ladder
`truncSum`/`aqIter` are the same objects at the step charge `1 + cost` and equal shares `m ≡ 1`.
This module states that identification. At a fixed point `Γ̄` of `Φ`, moreover, the harmonic policy
read at `Γ̄` is the harmonic assignment itself, so the linear part `A_{q_Γ̄}` of its policy
evaluation is the Jacobian `J` of `Φ` at `Γ̄`; this lets a bound stated for policy matrices be read
at a fixed point as a bound on the Jacobian.

## Main results

### The harmonic policy at a fixed point

* `Skeleton.hqMatrix_fixedPoint_eq_jacMatrix` — at a fixed point `Γ̄`,
  `A_{q_Γ̄} = J(Γ̄)`.

### The charged frame at the step charge and equal shares

* `chargedPhiAtShares_stepCharge_equalShares` — `Φ_{1+cost, 1} = Φ`;
  `PhiAtShares_eq_chargedPhiAtShares_stepCharge` — the same at every `m`.
* `stepChargedLfp_eq_chargedLfp`, `stepChargedLfpAtShares_eq_chargedLfp` — the solves from zero of
  the harmonic map, at equal shares and at `m`, are the charged solves at the step charge.
* `isNonnegFixedPoint_stepCharge_equalShares_iff`,
  `isSupersolution_stepCharge_equalShares_iff`, `isStrictSupersolution_stepCharge_equalShares_iff` —
  the charged predicates are the harmonic ones.
* `tangentMap_stepCharge_equalShares` — `D_x = hqMatrix x` at every state.
* `residual_stepCharge_equalShares` — `e_x = x − Φ(x)`.
* `chargedCertProfile_stepCharge_equalShares` — at a fixed point `Γ̄` the profile is
  `certProfileTwo Γ x (errorNorm Γ x)`.
* `chargedDepthSlack_stepCharge_equalShares` — at a fixed point `Γ̄`, the depth-`K` slack is
  `truncSum x (x − Φ x) K + aqIter x Ψ₂ K − Ψ₂`.

## Modeling decisions

* **Grammar and operator.** A `Skeleton` on a finite rule type; `Φ` is the harmonic-mean map at the
  step charge `1 + κ_p` with the flat share, `J` its Jacobian (`Skeleton.jacMatrix`) and `A_{q_y}`
  the linear part of the policy evaluation at the harmonic policy read at `y` (`Skeleton.hqMatrix`).
  Both matrices are real matrices indexed by the rules, compared componentwise.
* The certificate profile fixes its scale at `errorNorm Γ x`, while `certProfileTwo` takes the
  scale as an argument; the bridge instantiates the argument at `errorNorm Γ x`, and a caller at
  a prescribed scale supplies `errorNorm Γ x = μ` separately.
* The fixed-point hypothesis on `Γ̄` enters only through `J = tangentMap γ m Γ`, which is the
  Jacobian `jacMatrix Γ` of the charged operator at a fixed point.

## Scope

* Only the identification at the one charge `1 + cost`, for the certificate frame at the one share
  vector `m ≡ 1` and for the operator and its solve from zero at every `m`. Nothing
  is transferred at other charges or shares, and no statement about the frame itself (soundness,
  signs of defects) is made here.
* The policy-Jacobian identity is stated at fixed points only; away from a fixed point nothing here
  compares the policy matrix and the Jacobian.

## Tags

harmonic policy, Jacobian, fixed point, policy iteration, step charge, equal shares, certificate
-/

@[expose] public section
section PolicyJacobianAtFixedPoint

open scoped BigOperators Topology

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

variable {Γ x y : V → ℝ}

omit [DecidableEq V] in
/-- At a fixed point `Γ` of the operator `Φ` at the step charge and equal shares, the harmonic
policy is the harmonic assignment, so the policy matrix at `Γ` is the Jacobian. -/
theorem hqMatrix_fixedPoint_eq_jacMatrix (hfix : G.IsFixedPoint Γ) :
    G.hqMatrix Γ = G.jacMatrix Γ := by
  rw [hqMatrix, ← G.polMatrix_P Γ]
  congr 1
  funext R p
  exact G.hq_eq_P hfix p

end Skeleton

end PricedGrammars

end PolicyJacobianAtFixedPoint

section StepChargeBridge

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- At the step charge and equal shares the charged operator at shares is `Φ`. -/
theorem chargedPhiAtShares_stepCharge_equalShares (x : V → ℝ) :
    G.chargedPhiAtShares G.stepCharge G.equalShares x = G.Φ x :=
  funext fun R => G.PhiAtShares_one_eq_Phi x R

/-- **The harmonic map at shares is the charged map at the step charge.** -/
theorem PhiAtShares_eq_chargedPhiAtShares_stepCharge (m : G.ProdFun) :
    G.PhiAtShares m = G.chargedPhiAtShares G.stepCharge m := by
  funext x R
  simp only [PhiAtShares, chargedPhiAtShares, stepProdCharge, prodCharge, stepCharge,
    div_eq_mul_inv]

/-- **The harmonic solve from zero is the charged solve at the step charge and equal shares.** -/
theorem stepChargedLfp_eq_chargedLfp :
    G.stepChargedLfp = G.chargedLfp G.stepCharge G.equalShares := by
  funext R
  rw [stepChargedLfp, chargedLfp, funext G.chargedPhiAtShares_stepCharge_equalShares]

/-- **The harmonic solve at shares is the charged solve at the step charge.** -/
theorem stepChargedLfpAtShares_eq_chargedLfp (m : G.ProdFun) :
    G.stepChargedLfpAtShares m = G.chargedLfp G.stepCharge m := by
  funext R
  rw [stepChargedLfpAtShares, chargedLfp, PhiAtShares_eq_chargedPhiAtShares_stepCharge]

/-- At the step charge and equal shares a nonnegative fixed point of the charged operator is a
nonnegative fixed point of `Φ`. -/
theorem isNonnegFixedPoint_stepCharge_equalShares_iff (Γ : V → ℝ) :
    G.IsNonnegFixedPoint G.stepCharge G.equalShares Γ ↔ (∀ R,
        0 ≤ Γ R) ∧ G.IsFixedPoint Γ := by
  rw [IsNonnegFixedPoint, chargedPhiAtShares_stepCharge_equalShares]
  rfl

/-- At the step charge and equal shares a supersolution is a nonnegative state with
`Φ x ≤ x`. -/
theorem isSupersolution_stepCharge_equalShares_iff (x : V → ℝ) :
    G.IsSupersolution G.stepCharge G.equalShares x ↔ (∀ R, 0 ≤ x R) ∧ ∀ R, G.Φ x R ≤ x R := by
  rw [IsSupersolution, chargedPhiAtShares_stepCharge_equalShares]

/-- At the step charge and equal shares a strict supersolution is a nonnegative state with
`Φ x < x`. -/
theorem isStrictSupersolution_stepCharge_equalShares_iff (x : V → ℝ) :
    G.IsStrictSupersolution G.stepCharge G.equalShares x ↔
      (∀ R, 0 ≤ x R) ∧ ∀ R, G.Φ x R < x R := by
  rw [IsStrictSupersolution, chargedPhiAtShares_stepCharge_equalShares]

/-- At the step charge and equal shares the tangent map at any state is `hqMatrix`. -/
theorem tangentMap_stepCharge_equalShares (x : V → ℝ) :
    G.tangentMap G.stepCharge G.equalShares x = G.hqMatrix x := by
  rw [tangentMap_equalShares, chargedJacMatrix_stepCharge]

/-- At the step charge and equal shares the residual is `x − Φ x`. -/
theorem residual_stepCharge_equalShares (x : V → ℝ) (R : V) :
    G.residual G.stepCharge G.equalShares x R = x R - G.Φ x R := by
  rw [residual_apply, chargedPhiAtShares_stepCharge_equalShares]

/-- At the step charge and equal shares, against a fixed point `Γ`, the certificate profile is
`certProfileTwo Γ x (errorNorm Γ x)`. -/
theorem chargedCertProfile_stepCharge_equalShares {Γ : V → ℝ} (hΓ : G.IsFixedPoint Γ)
    (x : V → ℝ) :
    G.chargedCertProfile G.stepCharge G.equalShares Γ x = G.certProfileTwo Γ x (errorNorm Γ x) := by
  funext R
  rw [chargedCertProfile_apply, tangentMap_stepCharge_equalShares,
    Skeleton.hqMatrix_fixedPoint_eq_jacMatrix G hΓ]
  rfl

/-- At the step charge and equal shares, against a fixed point `Γ`, the slack of the depth-`K` test
at `R` is `truncSum x (x − Φ x) K R + aqIter x Ψ₂ K R − Ψ₂ R` with
`Ψ₂ = certProfileTwo Γ x (errorNorm Γ x)`. -/
theorem chargedDepthSlack_stepCharge_equalShares [DecidableEq V] {Γ : V → ℝ}
    (hΓ : G.IsFixedPoint Γ) (x : V → ℝ) (K : ℕ) (R : V) :
    G.chargedDepthSlack G.stepCharge G.equalShares Γ x K R =
      G.truncSum x (fun S => x S - G.Φ x S) K R +
        G.aqIter x (G.certProfileTwo Γ x (errorNorm Γ x)) K R -
        G.certProfileTwo Γ x (errorNorm Γ x) R := by
  have hr : G.residual G.stepCharge G.equalShares x = fun S => x S - G.Φ x S :=
    funext (G.residual_stepCharge_equalShares x)
  rw [chargedDepthSlack_eq, chargedDepthOp_apply, G.chargedCertProfile_stepCharge_equalShares hΓ,
    chargedTruncSum_eq, tangentMap_stepCharge_equalShares, hr, truncSum_eq_sum_pow_mulVec,
    aqIter_eq_pow_mulVec]

end Skeleton

end PricedGrammars

end StepChargeBridge
