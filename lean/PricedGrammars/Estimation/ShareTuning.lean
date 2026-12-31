/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Calculus.MomentObjective
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Pricing.ShareGauge
public import PricedGrammars.Pricing.ShareSoftmax
public import PricedGrammars.Pricing.ZeroChargeChart
public import PricedGrammars.Solver.SolverCalculus
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# Tuning in share-logit coordinates

A tuning run moves share logits `η` (one real number per production), reads the shares
`σ(η)_p = n_R·e^{η_p}/Σ_{q∈R} e^{η_q}` through the `softmaxShare`, and takes the
from-zero solve `Γ̄_{γ,σ(η)}` of those shares at a fixed charge `γ`. Targets are solved-charge
vectors `Γ̄^tgt` (`Estar` in the statements); the run compares the from-zero solve with the target.
This file names the objects such a run talks about: the moment map, the solver visitation, the
solved-charge residual and least-squares objective, the Jacobian, gradient and Hessians, the
closed-form sensitivity of the solve along a logit direction, the gauge (per-rule logit shifts), the
rank and gain of the Jacobian on the gauge quotient, the Levenberg–Marquardt step (Gauss–Newton at
zero damping), the Armijo test and search, the iterations, and the linearised iteration driven by an
external evaluation-noise sequence.

## Main definitions

* `Skeleton.statMomentMap` — `η ↦ φ^y(η)`, the accumulated value of a signed
  per-production statistic `y` under the chart output `P_{γ,σ(η)}`.
* `Skeleton.solverVisitation`, `Skeleton.meanTreeLawVisitation` —
  `u_s = (I − Jᵀ)⁻¹ 𝟙_s` with `J` the solver Jacobian, and `v_s = Σ_k (Mᵀ)^k 𝟙_s` with `M` the
  mean matrix of the pricing.
* `Skeleton.logitSource` — `P(p|R)·(Γ̄(p) − Γ̄(R))` at the from-zero solve.
* `Skeleton.IsSolvedChargeTarget`, `Skeleton.solvedChargeResidual`,
  `Skeleton.solvedChargeObjective` — `Γ̄^tgt > 0`, `e_η = Γ̄(η) − Γ̄^tgt`,
  `Obj(η) = ½‖e_η‖²` (the last two are the `LeastSquares.residual`, `LeastSquares.objective`
  at the
  moment map).
* `Skeleton.prodBasis`, `Skeleton.residualJacobian`,
  `Skeleton.objectiveGradient`, `Skeleton.objectiveHessian`,
  `Skeleton.momentHessian`, `Skeleton.statJacobian` — the coordinate directions of
  the logit space, `J_res = ∂Γ̄/∂η`, `∇Obj`, `∇²Obj`, `∇²Γ̄(R)` and `∂φ^y/∂η`, read off Mathlib's
  `fderiv` in flat production coordinates `Σ R, G.Production R`.
* `Skeleton.softmaxDifferential`, `Skeleton.solveTangent`,
  `Skeleton.logitTangent` — `Dσ(η)·dη`, `(I − J)⁻¹(∂_γΦ(Γ̄)·dγ + ∂_mΦ(Γ̄)·dm)`, and its
  reading along `dm = Dσ(η)·dη`.
* `Skeleton.IsBoundedModGauge`, `Skeleton.gaugeProjector` — sequences bounded modulo
  the gauge, and the orthogonal projector onto the gauge directions. The moment map
  `Skeleton.momentMap`, the gauge shifts and the gauge-fixed directions are in
  `PricedGrammars.Pricing.ShareGauge`.
* `Skeleton.quotientGainSet`, `Skeleton.quotientMinGain`,
  `Skeleton.IsQuotientFullRank` — squared gains of a matrix on gauge-fixed directions,
  `σ_J`, and injectivity of `J_res` on gauge-fixed directions.
* `Skeleton.gaugeFixedSolve`, `Skeleton.lmDirection`, `Skeleton.lmStep` — the
  gauge-fixed solve and the damped Gauss–Newton (Levenberg–Marquardt) step with gain `α` and
  damping `μ`.
* `Skeleton.IsArmijo`, `Skeleton.armijoExponent` — the sufficient-decrease test and
  the first backtracking exponent passing it.
* `Skeleton.lmIter`, `Skeleton.lmArmijoIter`, `Skeleton.noisyIterate` — the
  fixed-gain and Armijo-searched iterations under a damping rule, and the linearised iteration
  about a logit vector under a noise sequence.
* the logits `log m` of a share vector are `PricedGrammars.Pricing.ShareSoftmax`'s
  `Skeleton.shareLogits`.

## Main results

Definitional lemmas: unfolding equations and the recursion equations of the iterations;
together with
`Skeleton.meanTreeLawVisitation_eq_neumannSolve`, which names the tree-law visitation of a priced
grammar's own charge and shares by the Neumann solve of its transposed mean matrix.

* `Skeleton.softmaxShare_eq_iff_isGaugeShift` — two logit vectors give the same shares
  exactly when the second is a per-rule constant shift of the first.

## Modeling decisions

* **Pricing coordinates.** Every object reads a logit vector through `softmaxShare` and the
  from-zero solve through `chargedLfp`; a target is a solved-charge vector (or,
  through `expectedCharge` and `chartInv` of the pricing module, the expected charges and shares
  read from an external law by the chart). No probability row is an argument or a result, except the
  statistic readings, which read the chart output `chart γ (softmaxShare η)` as a law. The charge
  `γ` is a separate production function at every object, never the skeleton's `cost` field, and is
  general.
* **Coordinates.** Logits live in `G.ProdFun` (a finite product of sup-normed spaces, where
  Mathlib's `fderiv` applies); matrices are indexed by the flat production
  type `Σ R, G.Production R`, with `Sigma.curry`/`Sigma.uncurry` between the two. Inner products,
  transposes and norms in the steps and in the gain set are the flat dot products.
* **Derivatives with junk.** `residualJacobian`, `objectiveGradient`, `objectiveHessian`,
  `momentHessian` and `statJacobian` are entries of Mathlib's `fderiv`. JUNK VALUE: `0` at a point
  where the map is not differentiable (for the Hessians: where the inner partial is not
  differentiable in the outer variable). That the moment map is differentiable at every logit vector
  of an admissible grammar is a theorem of another module (`Skeleton.contDiff_momentMap_cutIf`), not
  part of the definitions.
* **Decidable equality is an argument.** The coordinate directions and the matrix inverses need
  `DecidableEq (Σ R, G.Production R)`; the productions carry no decidable equality, so the instance
  is
  a section argument (a caller may pass the classical one). The gauge projector needs
  `DecidableEq V`.
* **Gauge-fixed solves.** Wherever the Jacobian annihilates the gauge directions, so do the
  Gauss–Newton and Newton matrices, which are then singular as soon as some rule has a
  production. Every step solves `(A + Π)·z = b` instead, with `Π` the orthogonal projector onto
  the gauge directions (`gaugeFixedSolve`). Where `b` is orthogonal to the gauge and `A` is
  symmetric and annihilates the gauge, this is the minimum-norm solution of `A·z = b`, and for
  damping `μ > 0` it agrees with the classical `(JᵀJ + μ·I)⁻¹` step; neither fact is part of the
  definition, and neither is proved here. JUNK VALUE:
  `0` where `det (A + Π)` is not a unit (Mathlib's `Matrix.inv`). Gauss–Newton is the damping
  `μ = 0` instance of `lmStep`.
* **Steps use the algorithmic gradient.** `lmDirection` uses `J_resᵀ·e_η` (the quantity a solver
  computes), not `objectiveGradient`, the partials of `Obj`. The two agree where the moment map
  is differentiable (the `LeastSquares.hasFDerivAt_objective`).
* **The Armijo search without a termination proof.** `armijoExponent` is `sInf` of the
  exponents `k` at which the step `β^k` passes the test. JUNK VALUE: `0` when no exponent
  passes (Lean's `sInf ∅ = 0` on `ℕ`). The damping is a rule `ℕ → G.ProdFun → ℝ` of the round
  and the current logits, so a constant floor `μ ≥ μ₀` and a residual-proportional damping are
  both instances.
* **Solver visitation.** `solverVisitation γ m s` is `(1 − Jᵀ)⁻¹ *ᵥ 𝟙_s` with Mathlib's
  inverse. JUNK VALUE: `0` where `det (1 − Jᵀ)` is not a unit; it inherits the junk value of
  `chargedLfp` through `J`. `meanTreeLawVisitation` is the `Matrix.neumannSolve` of the
  transposed mean matrix at the from-zero solve. JUNK VALUE: `0` at coordinates whose series
  is not summable.
* **The statistic moment map** reads the expected charge of the law with the statistic
  in the charge slot: `φ^y = Σ_k M^k d^y` of the chart output. It inherits the junk values of
  `chart` and `expectedCharge`.
* **Closed-form sensitivity.** `solveTangent` uses Mathlib's inverse of `1 − J`. JUNK VALUE:
  `0` where `det (1 − J)` is not a unit. `softmaxDifferential η dη` is the explicit derivative
  `σ_p·(dη_p − n_R⁻¹·Σ_q σ_q·dη_q)`.
* **Gain on the gauge quotient.** `quotientGainSet J` collects `‖Jv‖²/‖v‖²` over nonzero
  gauge-fixed `v`; `quotientMinGain` is the square root of its real infimum. JUNK VALUE: `0`
  when the set is empty (every rule has at most one production: no tuning freedom) and
  `Real.sqrt` of the infimum otherwise.
* **Noise is external.** `noisyIterate` is a deterministic function of a given sequence
  `ξ : ℕ → V → ℝ` of evaluation errors: the linearised iteration
  `δ_{t+1} = δ_t − α·(JᵀJ + μ·I + Π)⁻¹·Jᵀ(J·δ_t + ξ_t)` about a logit vector. It models a
  hypothetical noisy evaluation of the from-zero solve for a statement; no object here draws
  from its own iterate.
* **Logits of shares.** `shareLogits m = log m` (Lean's `Real.log`, so `log 0 = 0` at a
  vanishing share; the `softmaxShare_log_eq` recovers `m` on strictly positive share
  vectors).
* **Cut pricings.** At a component-supplied charge every object is instantiated on the cut
  skeleton (whose production type is the skeleton's own), so no separate cut version is built.

## Scope

Objects, definitional lemmas and the results listed above. Nothing here proves that the moment
map is differentiable or analytic, a closed form of `residualJacobian`, the gradient or Hessian
estimates,
the rank of the Jacobian, that the steps decrease the objective, that the Armijo search
terminates, that the iterations converge or stay bounded modulo the gauge, the boundary
behaviour, or any rate. Safety of an iterate is not a separate object: every logit vector's
shares are a strictly positive share vector (the `softmaxShare_pos`,
`softmaxShare_isShareNormalized`).

## Tags

share logits, softmax, moment map, Gauss–Newton, Levenberg–Marquardt, Armijo, gauge
-/

@[expose] public section

open scoped BigOperators Matrix

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The target and the objective -/

/-- **A solved-charge target**: a strictly positive vector `Γ̄^tgt`. It is
`PricedGrammars.ZeroCharge.PosState`, by definition. -/
def IsSolvedChargeTarget (Estar : V → ℝ) : Prop :=
  ZeroCharge.PosState Estar

/-- **The solved-charge residual** `e_η = Γ̄(η) − Γ̄^tgt`: the `LeastSquares.residual` of the moment
map `Γ̄` at logits `η`, against a target `Γ̄^tgt`. -/
noncomputable def solvedChargeResidual (γ : G.ProdFun) (Estar : V → ℝ) (η : G.ProdFun) : V → ℝ :=
  LeastSquares.residual (fun R η' => G.momentMap γ η' R) Estar η

/-- The entries of the solved-charge residual. -/
@[simp]
lemma solvedChargeResidual_apply (γ : G.ProdFun) (Estar : V → ℝ) (η : G.ProdFun) (R : V) :
    G.solvedChargeResidual γ Estar η R = G.momentMap γ η R - Estar R := rfl

/-- **The moment-fit objective** `Obj(η) = ½·Σ_R (Γ̄(η)(R) − Γ̄^tgt(R))²`: the
`LeastSquares.objective` of the moment map `Γ̄` at logits `η`, against a target `Γ̄^tgt`. -/
noncomputable def solvedChargeObjective (γ : G.ProdFun) (Estar : V → ℝ) (η : G.ProdFun) : ℝ :=
  LeastSquares.objective (fun R η' => G.momentMap γ η' R) Estar η

/-- Unfolding the moment-fit objective. -/
lemma solvedChargeObjective_eq (γ : G.ProdFun) (Estar : V → ℝ) (η : G.ProdFun) :
    G.solvedChargeObjective γ Estar η = (1 / 2) * ∑ R,
        (G.solvedChargeResidual γ Estar η R) ^ 2 := rfl

/-! ### The gauge -/

/-- The entries of a gauge shift. -/
@[simp]
lemma gaugeShift_apply (η : G.ProdFun) (c : V → ℝ) (R : V) (p : G.Production R) :
    G.gaugeShift η c R p = η R p + c R := rfl

/-- Every logit vector is gauge-related to itself (the zero shift). -/
lemma isGaugeShift_refl (η : G.ProdFun) : G.IsGaugeShift η η :=
  ⟨0, funext fun R => funext fun p => (add_zero (η R p)).symm⟩

/-- **Bounded modulo the gauge**: some gauge shift of every term of the sequence has all its
entries in `[−C, C]`, for one `C`. -/
def IsBoundedModGauge (seq : ℕ → G.ProdFun) : Prop :=
  ∃ C : ℝ, ∀ t, ∃ c : V → ℝ, ∀ R (p : G.Production R), |G.gaugeShift (seq t) c R p| ≤ C

/-! ### The explicit share differential of the softmax -/

/-- **The softmax differential** `Dσ(η)·dη`: `σ_p·(dη_p − n_R⁻¹·Σ_{q∈R} σ_q·dη_q)` with
`σ = softmaxShare η`. Here `η` are logits, `dη` is a direction in the logits and `n_R` is the number
of productions of `R`. -/
noncomputable def softmaxDifferential (η dη : G.ProdFun) : G.ProdFun :=
  fun R p => G.softmaxShare η R p *
    (dη R p - (∑ q : G.Production R, G.softmaxShare η R q * dη R q) / (G.n R : ℝ))

/-- The entries of the softmax differential. -/
@[simp]
lemma softmaxDifferential_apply (η dη : G.ProdFun) (R : V) (p : G.Production R) :
    G.softmaxDifferential η dη R p = G.softmaxShare η R p *
      (dη R p - (∑ q : G.Production R, G.softmaxShare η R q * dη R q) / (G.n R : ℝ)) := rfl

/-- **The logit source** `P(p|R)·(Γ̄(p) − Γ̄(R))` at a charge `γ` and shares `m`, read at the
from-zero solve `Γ̄ = chargedLfp γ m`, with `P` the pricing output and `Γ̄(p)` the production
charges at `Γ̄`. -/
noncomputable def logitSource (γ m : G.ProdFun) : G.ProdFun :=
  fun R p => G.pricingOutput γ m (G.chargedLfp γ m) R p *
    (G.prodChargeFun γ (G.chargedLfp γ m) R p - G.chargedLfp γ m R)

/-- The entries of the logit source. -/
lemma logitSource_apply (γ m : G.ProdFun) (R : V) (p : G.Production R) :
    G.logitSource γ m R p = G.pricingOutput γ m (G.chargedLfp γ m) R p *
      (G.prodChargeFun γ (G.chargedLfp γ m) R p - G.chargedLfp γ m R) := rfl

section Visitation

variable [DecidableEq V]

/-! ### Tree-law visitations -/

/-- **The solver visitation** `u_s = (I − Jᵀ)⁻¹·𝟙_s` from a start `s`, with `J` the solver Jacobian
at a charge `γ` and shares `m`. JUNK VALUE: `0` where `det (1 − Jᵀ)` is not a unit. -/
noncomputable def solverVisitation (γ m : G.ProdFun) (s : V) : V → ℝ :=
  (1 - (G.solverJacobian γ m)ᵀ)⁻¹ *ᵥ Pi.single s 1

/-- Unfolding the solver visitation. -/
lemma solverVisitation_eq (γ m : G.ProdFun) (s : V) :
    G.solverVisitation γ m s = (1 - (G.solverJacobian γ m)ᵀ)⁻¹ *ᵥ Pi.single s 1 := rfl

/-- **The tree-law visitation** `Gr_M(s, ·) = Σ_k (Mᵀ)^k·𝟙_s` from a start `s`, with `M` the mean
matrix of the pricing output at the from-zero solve. JUNK VALUE: `0` at coordinates whose series is
not summable (the `Matrix.neumannSolve`). -/
noncomputable def meanTreeLawVisitation (γ m : G.ProdFun) (s : V) : V → ℝ :=
  (G.meanMat γ m (G.chargedLfp γ m))ᵀ.neumannSolve (Pi.single s 1)

/-- Unfolding the tree-law visitation. -/
lemma meanTreeLawVisitation_eq (γ m : G.ProdFun) (s : V) :
    G.meanTreeLawVisitation γ m s
        = (G.meanMat γ m (G.chargedLfp γ m))ᵀ.neumannSolve (Pi.single s 1) :=
  rfl

/-- **The statistic moment map** of a signed per-production statistic `y`: the accumulated value
`φ^y(η) = Σ_k M^k·d^y` of `y` under the chart output `chart γ (softmaxShare η)` at a charge `γ` and
logits `η` (the `expectedCharge` with `y` in the charge slot). Here `M` is the mean matrix of the
chart output and `d^y` the expected value of `y` at one node. It inherits the junk values of `chart`
and `expectedCharge`. -/
noncomputable def statMomentMap (γ y η : G.ProdFun) : V → ℝ :=
  G.expectedCharge y (G.chart γ (G.softmaxShare η))

/-- Unfolding the statistic moment map. -/
lemma statMomentMap_eq (γ y η : G.ProdFun) :
    G.statMomentMap γ y η = G.expectedCharge y (G.chart γ (G.softmaxShare η)) := rfl

/-! ### The closed-form sensitivity of the solve -/

/-- **The solve tangent** at a charge `γ` and shares `m`, along a charge direction `dγ` and a share
direction `dm`: `(I − J)⁻¹·(∂_γΦ(Γ̄)·dγ + ∂_mΦ(Γ̄)·dm)` at the from-zero solve `Γ̄`, read with the
charge and share differentials, `J` the solver Jacobian. JUNK VALUE: `0` where `det (1 − J)` is not
a unit. -/
noncomputable def solveTangent (γ m dγ dm : G.ProdFun) : V → ℝ :=
  (1 - G.solverJacobian γ m)⁻¹ *ᵥ
    (G.chargeDifferential γ m (G.chargedLfp γ m) dγ +
      G.shareDifferential γ m (G.chargedLfp γ m) dm)

/-- Unfolding the solve tangent. -/
lemma solveTangent_eq (γ m dγ dm : G.ProdFun) :
    G.solveTangent γ m dγ dm = (1 - G.solverJacobian γ m)⁻¹ *ᵥ
      (G.chargeDifferential γ m (G.chargedLfp γ m) dγ +
        G.shareDifferential γ m (G.chargedLfp γ m) dm) := rfl

/-- **The logit tangent** at a charge `γ` and logits `η` along `dη`: the solve tangent at the
softmax shares along the share direction `Dσ(η)·dη`, the charge held fixed. -/
noncomputable def logitTangent (γ η dη : G.ProdFun) : V → ℝ :=
  G.solveTangent γ (G.softmaxShare η) 0 (G.softmaxDifferential η dη)

/-- Unfolding the logit tangent. -/
lemma logitTangent_eq (γ η dη : G.ProdFun) :
    G.logitTangent γ η dη =
      G.solveTangent γ (G.softmaxShare η) 0 (G.softmaxDifferential η dη) := rfl

/-- The charge differential along the zero charge direction vanishes, so the logit tangent is the
resolvent `(I − J)⁻¹` of the solver Jacobian `J` applied to the share differential alone. -/
lemma logitTangent_eq_shareDifferential (γ η dη : G.ProdFun) :
    G.logitTangent γ η dη = (1 - G.solverJacobian γ (G.softmaxShare η))⁻¹ *ᵥ
      G.shareDifferential γ (G.softmaxShare η) (G.chargedLfp γ (G.softmaxShare η))
        (G.softmaxDifferential η dη) := by
  have h0 : G.chargeDifferential γ (G.softmaxShare η) (G.chargedLfp γ (G.softmaxShare η)) 0
      = 0 := by
    funext R
    simp [chargeDifferential]
  rw [logitTangent_eq, solveTangent_eq, h0, zero_add]

/-! ### The gauge projector -/

/-- **The gauge projector** `Π`, the orthogonal projector (flat dot product) onto the per-rule
shifts: `Π[a, b] = n_R⁻¹` when `a` and `b` are productions of the same rule `R`, `n_R` its number of
productions, and `0` otherwise. -/
noncomputable def gaugeProjector : Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ :=
  Matrix.of fun a b => if a.1 = b.1 then ((G.n a.1 : ℝ))⁻¹ else 0

/-- The entries of the gauge projector. -/
lemma gaugeProjector_apply (a b : Σ R : V, G.Production R) :
    G.gaugeProjector a b = if a.1 = b.1 then ((G.n a.1 : ℝ))⁻¹ else 0 := rfl

end Visitation

/-! ### Flat coordinates, Jacobians and Hessians -/

section Flat

variable [DecidableEq (Σ R : V, G.Production R)]

/-- **The coordinate direction** of a production `a = ⟨R, p⟩` in the logit space: `1` at `a`,
`0` elsewhere. -/
noncomputable def prodBasis (a : Σ R : V, G.Production R) : G.ProdFun :=
  Sigma.curry (Pi.single a (1 : ℝ))

/-- Unfolding a coordinate direction. -/
lemma prodBasis_eq (a : Σ R : V, G.Production R) :
    G.prodBasis a = Sigma.curry (Pi.single a (1 : ℝ)) := rfl

/-- **The residual Jacobian** `J_res = ∂Γ̄/∂η`, entry `(S, a)` the derivative of the solved charge
`Γ̄(η)(S)` of a rule `S` along the coordinate direction of a production `a`. JUNK VALUE: the zero
matrix where the moment map is not differentiable at `η` (Mathlib's `fderiv`). -/
noncomputable def residualJacobian (γ η : G.ProdFun) : Matrix V (Σ R : V, G.Production R) ℝ :=
  Matrix.of fun S a => fderiv ℝ (G.momentMap γ) η (G.prodBasis a) S

/-- The entries of the residual Jacobian. -/
lemma residualJacobian_apply (γ η : G.ProdFun) (S : V) (a : Σ R : V, G.Production R) :
    G.residualJacobian γ η S a = fderiv ℝ (G.momentMap γ) η (G.prodBasis a) S := rfl

/-- **The gradient of the moment-fit objective** in flat coordinates: entry `a` the derivative
of `Obj` along the coordinate direction of `a`. JUNK VALUE: `0` where `Obj` is not differentiable.
-/
noncomputable def objectiveGradient (γ : G.ProdFun) (Estar : V → ℝ) (η : G.ProdFun) :
    (Σ R : V, G.Production R) → ℝ :=
  fun a => fderiv ℝ (G.solvedChargeObjective γ Estar) η (G.prodBasis a)

/-- The entries of the objective gradient. -/
lemma objectiveGradient_apply (γ : G.ProdFun) (Estar : V → ℝ) (η : G.ProdFun)
    (a : Σ R : V, G.Production R) :
    G.objectiveGradient γ Estar η a
        = fderiv ℝ (G.solvedChargeObjective γ Estar) η (G.prodBasis a) :=
  rfl

/-- **The Hessian of the moment-fit objective** in flat coordinates: entry `(a, b)` the derivative
along `a` of the partial of `Obj` along `b`. JUNK VALUE: the partial along `b` reads `0` where its
derivative does not exist, and the entry is `0` where that partial is not differentiable. -/
noncomputable def objectiveHessian (γ : G.ProdFun) (Estar : V → ℝ) (η : G.ProdFun) :
    Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ :=
  Matrix.of fun a b =>
    fderiv ℝ (fun η' => fderiv ℝ (G.solvedChargeObjective γ Estar) η' (G.prodBasis b)) η
      (G.prodBasis a)

/-- The entries of the objective Hessian. -/
lemma objectiveHessian_apply (γ : G.ProdFun) (Estar : V → ℝ) (η : G.ProdFun)
    (a b : Σ R : V, G.Production R) :
    G.objectiveHessian γ Estar η a b =
      fderiv ℝ (fun η' => fderiv ℝ (G.solvedChargeObjective γ Estar) η' (G.prodBasis b)) η
        (G.prodBasis a) := rfl

/-- **The Hessian of the from-zero solve at one rule** `∇²Γ̄(R)` in flat coordinates: entry `(a, b)`
the derivative along `a` of the partial of `Γ̄(·)(R)` along `b`. JUNK VALUE: the partial along `b`
reads `0` where its derivative does not exist, and the entry is `0` where that partial is not
differentiable. -/
noncomputable def momentHessian (γ η : G.ProdFun) (R : V) :
    Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ :=
  Matrix.of fun a b =>
    fderiv ℝ (fun η' => fderiv ℝ (fun η'' => G.momentMap γ η'' R) η' (G.prodBasis b)) η
      (G.prodBasis a)

/-- The entries of the Hessian of the from-zero solve at one rule. -/
lemma momentHessian_apply (γ η : G.ProdFun) (R : V) (a b : Σ R : V, G.Production R) :
    G.momentHessian γ η R a b =
      fderiv ℝ (fun η' => fderiv ℝ (fun η'' => G.momentMap γ η'' R) η' (G.prodBasis b)) η
        (G.prodBasis a) := rfl

/-! ### Rank and gain on the gauge quotient -/

/-- **The squared gains on gauge-fixed directions** of a matrix `J`: the quotients
`(Jv·Jv)/(v·v)` over nonzero flat vectors `v` whose logit reading is gauge-fixed. -/
def quotientGainSet (J : Matrix V (Σ R : V, G.Production R) ℝ) : Set ℝ :=
  {t | ∃ v : (Σ R : V, G.Production R) → ℝ, v ≠ 0 ∧ G.IsGaugeFixed (Sigma.curry v) ∧
    t = ((J *ᵥ v) ⬝ᵥ (J *ᵥ v)) / (v ⬝ᵥ v)}

/-- **The least gain on the gauge quotient** `σ_J` of the residual Jacobian: the square root of
the real infimum of its squared gains on gauge-fixed directions. JUNK VALUE: `0` when there is
no nonzero gauge-fixed direction (Lean's `sInf ∅ = 0`). -/
noncomputable def quotientMinGain (γ η : G.ProdFun) : ℝ :=
  Real.sqrt (sInf (G.quotientGainSet (G.residualJacobian γ η)))

/-- **Full column rank on the gauge quotient**: the residual Jacobian kills no nonzero
gauge-fixed direction. -/
def IsQuotientFullRank (γ η : G.ProdFun) : Prop :=
  ∀ v : (Σ R : V, G.Production R) → ℝ, G.IsGaugeFixed (Sigma.curry v) →
    G.residualJacobian γ η *ᵥ v = 0 → v = 0

/-! ### The Armijo test and search -/

/-- **The Armijo test** with constant `c` for the step `t` along `Δ` from `η`:
`Obj(η + t·Δ) ≤ Obj(η) + c·t·(∇Obj·Δ)`, with `Obj` the moment-fit objective and the directional term
in flat coordinates. -/
def IsArmijo (γ : G.ProdFun) (Estar : V → ℝ) (c : ℝ) (η Δ : G.ProdFun) (t : ℝ) : Prop :=
  G.solvedChargeObjective γ Estar (η + t • Δ) ≤
    G.solvedChargeObjective γ Estar η + c * t * (G.objectiveGradient γ Estar η ⬝ᵥ Sigma.uncurry Δ)

/-- **The Armijo exponent** with constant `c` and backtracking ratio `β`: the least `k` at which
the step `β^k` along `Δ` passes the Armijo test. JUNK VALUE: `0` when no exponent passes. -/
noncomputable def armijoExponent (γ : G.ProdFun) (Estar : V → ℝ) (c β : ℝ) (η Δ : G.ProdFun) :
    ℕ :=
  sInf {k : ℕ | G.IsArmijo γ Estar c η Δ (β ^ k)}

/-- Unfolding the Armijo exponent. -/
lemma armijoExponent_eq (γ : G.ProdFun) (Estar : V → ℝ) (c β : ℝ) (η Δ : G.ProdFun) :
    G.armijoExponent γ Estar c β η Δ = sInf {k : ℕ | G.IsArmijo γ Estar c η Δ (β ^ k)} := rfl

section RuleEq

variable [DecidableEq V]

/-- **The statistic Jacobian** `∂φ^y/∂η`, entry `(S, a)` the derivative of the statistic moment map
`φ^y(η)(S)` at a rule `S` along the coordinate direction of a production `a`. JUNK VALUE: the zero
matrix where the statistic moment map is not differentiable. -/
noncomputable def statJacobian (γ y η : G.ProdFun) : Matrix V (Σ R : V, G.Production R) ℝ :=
  Matrix.of fun S a => fderiv ℝ (G.statMomentMap γ y) η (G.prodBasis a) S

/-- The entries of the statistic Jacobian. -/
lemma statJacobian_apply (γ y η : G.ProdFun) (S : V) (a : Σ R : V, G.Production R) :
    G.statJacobian γ y η S a = fderiv ℝ (G.statMomentMap γ y) η (G.prodBasis a) S := rfl

/-! ### Gauge-fixed solves -/

/-- **The gauge-fixed solve** of `A·z = b`: `(A + Π)⁻¹·b`, with `Π` the gauge projector, read back
in the logit space. JUNK VALUE: `0` where `det (A + Π)` is not a unit. -/
noncomputable def gaugeFixedSolve (A : Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ)
    (b : (Σ R : V, G.Production R) → ℝ) : G.ProdFun :=
  Sigma.curry ((A + G.gaugeProjector)⁻¹ *ᵥ b)

/-- Unfolding the gauge-fixed solve. -/
lemma gaugeFixedSolve_eq (A : Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ)
    (b : (Σ R : V, G.Production R) → ℝ) :
    G.gaugeFixedSolve A b = Sigma.curry ((A + G.gaugeProjector)⁻¹ *ᵥ b) := rfl

/-! ### Second-order steps -/

/-- **The Levenberg–Marquardt direction** at damping `μ`: `−(J_resᵀJ_res + μ·I + Π)⁻¹·J_resᵀ·e_η`,
the gauge-fixed solve of the damped normal equations. Here `J_res` is the residual Jacobian, `e_η`
the solved-charge residual and `Π` the gauge projector. -/
noncomputable def lmDirection (γ : G.ProdFun) (Estar : V → ℝ) (μ : ℝ) (η : G.ProdFun) :
    G.ProdFun :=
  -G.gaugeFixedSolve ((G.residualJacobian γ η)ᵀ * G.residualJacobian γ η + μ • 1)
    ((G.residualJacobian γ η)ᵀ *ᵥ G.solvedChargeResidual γ Estar η)

/-- Unfolding the Levenberg–Marquardt direction. -/
lemma lmDirection_eq (γ : G.ProdFun) (Estar : V → ℝ) (μ : ℝ) (η : G.ProdFun) :
    G.lmDirection γ Estar μ η =
      -G.gaugeFixedSolve ((G.residualJacobian γ η)ᵀ * G.residualJacobian γ η + μ • 1)
        ((G.residualJacobian γ η)ᵀ *ᵥ G.solvedChargeResidual γ Estar η) := rfl

/-- **The Levenberg–Marquardt step** with damping `μ` and gain `α`: `η + α·Δ_LM`, with `Δ_LM` the
Levenberg–Marquardt direction at the logits `η`. -/
noncomputable def lmStep (γ : G.ProdFun) (Estar : V → ℝ) (μ α : ℝ) (η : G.ProdFun) :
    G.ProdFun :=
  η + α • G.lmDirection γ Estar μ η

/-- Unfolding the Levenberg–Marquardt step. -/
lemma lmStep_eq (γ : G.ProdFun) (Estar : V → ℝ) (μ α : ℝ) (η : G.ProdFun) :
    G.lmStep γ Estar μ α η = η + α • G.lmDirection γ Estar μ η := rfl

/-! ### Iterations -/

/-- **The fixed-gain Levenberg–Marquardt iteration** from `η₀` under a damping rule
`damp t η` (a function of the round and the current logits) and gain `α`:
`η_{t+1} = lmStep (damp t η_t) α η_t`. Damping `0` gives the gain-`α` Gauss–Newton iteration. -/
noncomputable def lmIter (γ : G.ProdFun) (Estar : V → ℝ) (damp : ℕ → G.ProdFun → ℝ) (α : ℝ)
    (η₀ : G.ProdFun) : ℕ → G.ProdFun
  | 0 => η₀
  | t + 1 => G.lmStep γ Estar (damp t (lmIter γ Estar damp α η₀ t)) α
      (lmIter γ Estar damp α η₀ t)

/-- The fixed-gain iteration starts at `η₀`. -/
@[simp]
lemma lmIter_zero (γ : G.ProdFun) (Estar : V → ℝ) (damp : ℕ → G.ProdFun → ℝ) (α : ℝ)
    (η₀ : G.ProdFun) : G.lmIter γ Estar damp α η₀ 0 = η₀ := rfl

/-- One round of the fixed-gain iteration. -/
lemma lmIter_succ (γ : G.ProdFun) (Estar : V → ℝ) (damp : ℕ → G.ProdFun → ℝ) (α : ℝ)
    (η₀ : G.ProdFun) (t : ℕ) :
    G.lmIter γ Estar damp α η₀ (t + 1) =
      G.lmStep γ Estar (damp t (G.lmIter γ Estar damp α η₀ t)) α (G.lmIter γ Estar damp α η₀ t) :=
  rfl

/-- **The Armijo-searched Levenberg–Marquardt iteration** from `η₀` under a damping rule, with
Armijo constant `c` and backtracking ratio `β`: the direction `Δ_t = lmDirection (damp t η_t) η_t`
and `η_{t+1} = η_t + β^{k_t}·Δ_t`, `k_t` the Armijo exponent. -/
noncomputable def lmArmijoIter (γ : G.ProdFun) (Estar : V → ℝ) (damp : ℕ → G.ProdFun → ℝ)
    (c β : ℝ) (η₀ : G.ProdFun) : ℕ → G.ProdFun
  | 0 => η₀
  | t + 1 =>
      lmArmijoIter γ Estar damp c β η₀ t +
        β ^ G.armijoExponent γ Estar c β (lmArmijoIter γ Estar damp c β η₀ t)
            (G.lmDirection γ Estar (damp t (lmArmijoIter γ Estar damp c β η₀ t))
              (lmArmijoIter γ Estar damp c β η₀ t)) •
          G.lmDirection γ Estar (damp t (lmArmijoIter γ Estar damp c β η₀ t))
            (lmArmijoIter γ Estar damp c β η₀ t)

/-- The Armijo-searched iteration starts at `η₀`. -/
@[simp]
lemma lmArmijoIter_zero (γ : G.ProdFun) (Estar : V → ℝ) (damp : ℕ → G.ProdFun → ℝ) (c β : ℝ)
    (η₀ : G.ProdFun) : G.lmArmijoIter γ Estar damp c β η₀ 0 = η₀ := rfl

/-- One round of the Armijo-searched iteration. -/
lemma lmArmijoIter_succ (γ : G.ProdFun) (Estar : V → ℝ) (damp : ℕ → G.ProdFun → ℝ) (c β : ℝ)
    (η₀ : G.ProdFun) (t : ℕ) :
    G.lmArmijoIter γ Estar damp c β η₀ (t + 1) =
      G.lmArmijoIter γ Estar damp c β η₀ t +
        β ^ G.armijoExponent γ Estar c β (G.lmArmijoIter γ Estar damp c β η₀ t)
            (G.lmDirection γ Estar (damp t (G.lmArmijoIter γ Estar damp c β η₀ t))
              (G.lmArmijoIter γ Estar damp c β η₀ t)) •
          G.lmDirection γ Estar (damp t (G.lmArmijoIter γ Estar damp c β η₀ t))
            (G.lmArmijoIter γ Estar damp c β η₀ t) := rfl

/-- **The linearised iteration under evaluation noise** about the logits `ηc`, with damping `μ`,
gain `α`, start `δ₀` and a given error sequence `ξ`: with `J = residualJacobian γ ηc` and `Π` the
gauge projector, `δ_{t+1} = δ_t − α·(JᵀJ + μ·I + Π)⁻¹·Jᵀ·(J·δ_t + ξ_t)`. The noise is an argument;
nothing here draws it. -/
noncomputable def noisyIterate (γ ηc : G.ProdFun) (μ α : ℝ) (δ₀ : G.ProdFun)
    (ξ : ℕ → V → ℝ) : ℕ → G.ProdFun
  | 0 => δ₀
  | t + 1 =>
      noisyIterate γ ηc μ α δ₀ ξ t -
        α • G.gaugeFixedSolve ((G.residualJacobian γ ηc)ᵀ * G.residualJacobian γ ηc + μ • 1)
          ((G.residualJacobian γ ηc)ᵀ *ᵥ
            (G.residualJacobian γ ηc *ᵥ Sigma.uncurry (noisyIterate γ ηc μ α δ₀ ξ t) + ξ t))

/-- The linearised iteration starts at `δ₀`. -/
@[simp]
lemma noisyIterate_zero (γ ηc : G.ProdFun) (μ α : ℝ) (δ₀ : G.ProdFun) (ξ : ℕ → V → ℝ) :
    G.noisyIterate γ ηc μ α δ₀ ξ 0 = δ₀ := rfl

end RuleEq

end Flat

end Skeleton

/-! ### The tree-law visitation of a priced grammar -/

namespace Skeleton

/-- The tree-law visitation, read in pricing coordinates, of a priced grammar's charge and shares is
the Neumann solve of its own transposed mean matrix at the one-hot source of the start. -/
theorem meanTreeLawVisitation_eq_neumannSolve {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (P : G.PricedGrammar) (s : V) :
    G.meanTreeLawVisitation P.charge P.shares s = P.meanMatᵀ.neumannSolve (Pi.single s 1) := by
  rw [G.meanTreeLawVisitation_eq P.charge P.shares s,
      ChargedLfp.chargedLfp_eq_solvedCharge G P]
  rfl

/-- **The softmax fibres are the gauge orbits.** Two logit vectors give the same shares exactly
when the second is a per-rule constant shift of the first. -/
theorem softmaxShare_eq_iff_isGaugeShift {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (η η' : G.ProdFun) : G.softmaxShare η =
    G.softmaxShare η' ↔ G.IsGaugeShift η η' := by
  rw [eq_comm, softmaxShare_eq_iff_exists_const]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, funext fun R => funext fun p => hc R p⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun R p => rfl⟩

end Skeleton

end PricedGrammars
