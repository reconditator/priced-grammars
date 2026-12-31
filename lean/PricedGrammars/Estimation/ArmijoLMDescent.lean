/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareTuning
public import PricedGrammars.Pricing.ChartCoordinates
public import PricedGrammars.Pricing.GatedShare
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.LinearAlgebra.GaussNewtonCondition
import PricedGrammars.Estimation.GaugeFixedIteration
import PricedGrammars.Estimation.GaussNewtonLocalConvergence
import PricedGrammars.Estimation.LogitChartAnalytic
import PricedGrammars.Estimation.ShareRunBoundary
import PricedGrammars.Estimation.ShareRunGradient
import PricedGrammars.Estimation.SolvedChargeObjectiveGradient
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The Armijo-searched Levenberg–Marquardt iteration: descent, stationary cluster points, and the
  two-way outcome

The Levenberg–Marquardt direction at a positive damping `μ` solves the damped gauge-fixed normal
equations `(J_resᵀJ_res + μ·I + Π)·z = J_resᵀ·e_η` and moves along `−z`. The damped normal matrix
is invertible for `μ > 0` and its solve is at most its right-hand side divided by `μ`; those facts
are proved in `PricedGrammars.Estimation.GaugeFixedIteration` (e.g.
`Skeleton.isUnit_det_normalMatrix_of_pos` and `Skeleton.mul_norm_normalSolve_le`) and
are used here. The module establishes, in three steps of one story:

1. the direction is a descent direction of the moment-fit objective, the Armijo search terminates,
   and the objective never increases along the Armijo-searched iteration (positive damping);
2. with the damping held in a window `0 < μ₀ ≤ damp ≤ μ₁`, every cluster point of the iteration is
   a zero of the objective gradient, and a zero of the solved-charge residual where the residual
   Jacobian has full row rank;
3. with the same window, on the priced skeleton of an admissible grammar the run does exactly one
   of two things, and every iterate prices safely. Either the logits stay inside a fixed window
   modulo the per-rule shift that leaves the shares alone — then step 2 applies, and neither of its
   conclusions needs the boundedness as a hypothesis. Or the logits leave every such window — then
   the shares still settle along a subsequence: they converge to a gated point of the closed share
   simplex, the moment image converges with them, and the gradient entry of every production whose
   share has vanished dies off. The mechanism is that the line search never lets the objective
   rise, one cap on the objective caps every solved charge, and a capped solved charge
   forbids the blow-up that an unproductive surviving support would force. Exactly one of the two
   holds because the first says the run is window-bounded and the second says it is not.

## Main results

### Descent (damping `damp t η > 0` at every round)

* `Skeleton.contDiff_solvedChargeObjective`, `Skeleton.continuous_objectiveGradient` —
  a `C¹` moment map gives a `C¹` moment-fit objective and a continuous objective gradient.
* `Skeleton.fderiv_solvedChargeObjective_sigmaCurry` — the derivative of the moment-fit objective
  along a flat direction is the flat dot product with the objective gradient.
* `Skeleton.mul_norm_lmDirection_le` — the Levenberg–Marquardt direction is at most
  `‖J_resᵀ·e_η‖/μ` long.
* `Skeleton.objectiveGradient_dotProduct_lmDirection_le` — where the moment map is differentiable,
  the slope of the objective along the direction `Δ` is at most `−μ·‖Δ‖²`.
* `Skeleton.objectiveGradient_dotProduct_lmDirection_nonpos`,
  `Skeleton.lmDirection_eq_zero_of_dotProduct_eq_zero` — where the moment map is differentiable, the
  slope along the direction is at most zero, and the direction vanishes when its slope does.
* `Skeleton.exists_isArmijo_pow`, `Skeleton.isArmijo_armijoExponent` — where the moment map is
  differentiable, at an Armijo constant `c < 1` and a backtracking ratio `0 < β < 1`, the Armijo
  search terminates and its exponent passes the test.
* `Skeleton.antitone_solvedChargeObjective_lmArmijoIter` — the moment-fit objective is antitone
  along the Armijo-searched iteration at any positive damping rule, for a moment map differentiable
  everywhere, `0 < c < 1` and `0 < β < 1`.
* `Skeleton.cutIf_antitone_solvedChargeObjective_lmArmijoIter` — the same on the priced skeleton of
  an admissible grammar, either arm, at a damping rule bounded below by a positive constant and with
  no hypothesis on the moment map.

### Stationary cluster points (damping in `[μ₀, μ₁]`, `μ₀ > 0`)

* `Skeleton.solvedChargeResidual_eq_zero_of_rank` — a zero of the objective gradient where the
  moment map is differentiable and the residual Jacobian has full row rank is a zero of the
  solved-charge residual.
* `Skeleton.objectiveGradient_eq_zero_of_mapClusterPt` — every cluster point of the iteration is a
  zero of the objective gradient, for a `C¹` moment map, an Armijo constant `0 < c < 1` and a
  backtracking ratio `0 < β < 1`. The route is the classical one: the Armijo decreases are summable
  because the objective is nonnegative, the accepted steps shrink to zero along a subsequence
  converging to a non-stationary point, and the rejected step just before each accepted one
  contradicts the mean value theorem in the limit, since `c < 1`.
* `Skeleton.cutIf_lmArmijoIter_clusterPt` — on the priced skeleton of an admissible grammar, either
  arm, with `0 < c < 1` and `0 < β < 1`: every cluster point is stationary, with zero residual under
  full row rank.

### The two-way outcome (damping in `[μ₀, μ₁]`, `μ₀ > 0`, Armijo backtracking)

* `Skeleton.cutIf_lmArmijoIter_descent_xor_safe` — on the priced skeleton of an admissible grammar,
  either arm, with an Armijo constant and a backtracking ratio in `(0,1)`: the objective does not
  rise, exactly one of the two outcomes holds, and every iterate prices safely.

## Modeling decisions

* **Pricing coordinates.** The iteration moves share logits, reads the moment map (the
  from-zero solve at the shares) and measures it against a target vector. No probability row is an
  argument or a result; the pricing of each iterate is the output at the from-zero solve.
* **Flat Euclidean lengths.** Lengths of flat vectors are read through `WithLp.toLp 2`.
* **The damping bounds are used where stated.** The lower bound `damp t η > 0` alone gives the
  monotone decrease; the upper bound is what makes the cluster points stationary and the limit
  points of a window-bounded run stationary. With the damping bounded only below these conclusions
  fail (`Skeleton.exists_damp_nonstationary_clusterPt`, in `Witness/UnboundedDampingWitness`).
* **The target vector is arbitrary.** No positivity is asked of the vector the residual is measured
  against.
* **No boundedness of the iterates is assumed.** The cluster-point statements are about the raw
  iterates; where there is no cluster point they are vacuous.
* **The window is read modulo the gauge.** Raw boundedness of the logits is not a chart-invariant
  condition, so "bounded" always means bounded after some per-rule shift.

## Scope

* The descent is monotone, not claimed strict; nothing says the objective values converge to a
  minimum or that the objective reaches its infimum.
* Nothing proves that a cluster point exists, nor anything about the iterates' size beyond the
  two-way outcome.
* The second outcome describes a subsequence, not the whole run: no uniqueness of the limit share
  vector is claimed, and the limit is not claimed stationary.
* No rate of convergence appears anywhere.

## Tags

Levenberg–Marquardt, Armijo, line search, descent, damped normal equations, dichotomy, gauge,
closed share simplex, stationary point, cluster point, global convergence

-/

@[expose] public section
section ArmijoDescent

open scoped Matrix Topology

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Skeleton V}
  [DecidableEq (Σ R : V, H.Production R)]

/-! ### The damped normal matrix -/

/-! ### Regularity of the objective -/

omit [DecidableEq V] [DecidableEq (Σ R : V, H.Production R)] in
/-- A `C¹` moment map gives a `C¹` moment-fit objective. -/
theorem contDiff_solvedChargeObjective {γ : H.ProdFun} (hW : ContDiff ℝ 1 (H.momentMap γ))
    (Estar : V → ℝ) : ContDiff ℝ 1 (H.solvedChargeObjective γ Estar) := by
  have hR : ∀ R, ContDiff ℝ 1 (fun η => H.momentMap γ η R) := fun R => contDiff_pi.1 hW R
  have heq : H.solvedChargeObjective γ Estar =
      fun η => (1 / 2) * ∑ R, (H.momentMap γ η R - Estar R) ^ 2 := rfl
  rw [heq]
  exact contDiff_const.mul (ContDiff.sum fun R _ => ((hR R).sub contDiff_const).pow 2)

omit [DecidableEq V] in
/-- A `C¹` moment map gives a continuous objective gradient. -/
theorem continuous_objectiveGradient {γ : H.ProdFun}
    (hW : ContDiff ℝ 1 (H.momentMap γ)) (Estar : V → ℝ) :
    Continuous (H.objectiveGradient γ Estar) := by
  have hc := (contDiff_solvedChargeObjective hW Estar).continuous_fderiv one_ne_zero
  exact continuous_pi fun a => hc.clm_apply continuous_const

/-! ### The derivative along a flat direction -/

omit [DecidableEq V] in
/-- The derivative of the moment-fit objective along a flat direction `x` is the flat dot
product of the objective gradient with `x`. -/
theorem fderiv_solvedChargeObjective_sigmaCurry (γ : H.ProdFun) (Estar : V → ℝ) (η : H.ProdFun)
    (x : (Σ R : V, H.Production R) → ℝ) :
    fderiv ℝ (H.solvedChargeObjective γ Estar) η (Sigma.curry x) =
      H.objectiveGradient γ Estar η ⬝ᵥ x := by
  rw [sigmaCurry_eq_sum_prodBasis, map_sum, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, objectiveGradient_apply, mul_comm]

/-! ### The Levenberg–Marquardt direction -/

/-- The Levenberg–Marquardt direction at a positive damping `μ` is at most
`‖J_resᵀ·e_η‖/μ` long: `μ·‖Δ‖ ≤ ‖J_resᵀ·e_η‖`. -/
theorem mul_norm_lmDirection_le (γ : H.ProdFun) (Estar : V → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (η : H.ProdFun) :
    μ * ‖WithLp.toLp 2 (Sigma.uncurry (H.lmDirection γ Estar μ η))‖ ≤
      ‖WithLp.toLp 2 ((H.residualJacobian γ η)ᵀ *ᵥ H.solvedChargeResidual γ Estar η)‖ := by
  have hu : Sigma.uncurry (H.lmDirection γ Estar μ η) =
      -(((H.residualJacobian γ η)ᵀ * H.residualJacobian γ η + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ
        ((H.residualJacobian γ η)ᵀ *ᵥ H.solvedChargeResidual γ Estar η)) := rfl
  rw [hu, WithLp.toLp_neg, norm_neg]
  exact mul_norm_normalSolve_le _ hμ _

/-- The slope of the moment-fit objective along the Levenberg–Marquardt direction at a positive
damping `μ` is at most `−μ·‖Δ‖²`, where the moment map is differentiable. -/
theorem objectiveGradient_dotProduct_lmDirection_le (γ : H.ProdFun) (Estar : V → ℝ) {μ : ℝ}
    (hμ : 0 < μ) {η : H.ProdFun} (hd : DifferentiableAt ℝ (H.momentMap γ) η) :
    H.objectiveGradient γ Estar η ⬝ᵥ Sigma.uncurry (H.lmDirection γ Estar μ η) ≤
      -(μ * (Sigma.uncurry (H.lmDirection γ Estar μ η) ⬝ᵥ
        Sigma.uncurry (H.lmDirection γ Estar μ η))) := by
  have hu : Sigma.uncurry (H.lmDirection γ Estar μ η) =
      -(((H.residualJacobian γ η)ᵀ * H.residualJacobian γ η + μ • 1 + H.gaugeProjector)⁻¹ *ᵥ
        ((H.residualJacobian γ η)ᵀ *ᵥ H.solvedChargeResidual γ Estar η)) := rfl
  rw [objectiveGradient_eq_transpose_mulVec Estar hd, hu, dotProduct_neg,
    neg_dotProduct, dotProduct_neg, neg_neg]
  exact neg_le_neg (mul_dotProduct_normalSolve_le _ hμ _)

/-- The slope of the moment-fit objective along the Levenberg–Marquardt direction at a positive
damping is at most zero, where the moment map is differentiable. -/
theorem objectiveGradient_dotProduct_lmDirection_nonpos (γ : H.ProdFun) (Estar : V → ℝ) {μ : ℝ}
    (hμ : 0 < μ) {η : H.ProdFun} (hd : DifferentiableAt ℝ (H.momentMap γ) η) :
    H.objectiveGradient γ Estar η ⬝ᵥ Sigma.uncurry (H.lmDirection γ Estar μ η) ≤ 0 := by
  have h := objectiveGradient_dotProduct_lmDirection_le γ Estar hμ hd
  have := Matrix.GaussNewton.dotProduct_self_nonneg (Sigma.uncurry (H.lmDirection γ Estar μ η))
  nlinarith

/-- A Levenberg–Marquardt direction at a positive damping with zero slope is zero, where the moment
map is differentiable. -/
theorem lmDirection_eq_zero_of_dotProduct_eq_zero (γ : H.ProdFun) (Estar : V → ℝ) {μ : ℝ}
    (hμ : 0 < μ) {η : H.ProdFun} (hd : DifferentiableAt ℝ (H.momentMap γ) η)
    (h0 : H.objectiveGradient γ Estar η ⬝ᵥ Sigma.uncurry (H.lmDirection γ Estar μ η) = 0) :
    H.lmDirection γ Estar μ η = 0 := by
  have h := objectiveGradient_dotProduct_lmDirection_le γ Estar hμ hd
  have hn := Matrix.GaussNewton.dotProduct_self_nonneg (Sigma.uncurry (H.lmDirection γ Estar μ η))
  rw [h0] at h
  have hz : Sigma.uncurry (H.lmDirection γ Estar μ η) ⬝ᵥ
      Sigma.uncurry (H.lmDirection γ Estar μ η) = 0 := by
    by_contra hne
    have : 0 < μ * (Sigma.uncurry (H.lmDirection γ Estar μ η) ⬝ᵥ
        Sigma.uncurry (H.lmDirection γ Estar μ η)) := mul_pos hμ (lt_of_le_of_ne hn (Ne.symm hne))
    linarith
  have hu := dotProduct_self_eq_zero.1 hz
  funext R p
  exact congrFun hu ⟨R, p⟩

/-! ### Termination of the Armijo search -/

omit [DecidableEq V] in
/-- **The Armijo test passes for small steps along a strict descent direction.** If the
moment-fit objective is differentiable at `η` with negative slope along `Δ` and `c < 1`, the
test passes at every small enough positive step. -/
theorem eventually_isArmijo (γ : H.ProdFun) (Estar : V → ℝ) {c : ℝ} (hc1 : c < 1)
    {η Δ : H.ProdFun} (hg : DifferentiableAt ℝ (H.solvedChargeObjective γ Estar) η)
    (hneg : H.objectiveGradient γ Estar η ⬝ᵥ Sigma.uncurry Δ < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), H.IsArmijo γ Estar c η Δ t := by
  set D := H.objectiveGradient γ Estar η ⬝ᵥ Sigma.uncurry Δ with hD
  have hDeq : fderiv ℝ (H.solvedChargeObjective γ Estar) η Δ = D := by
    have h := fderiv_solvedChargeObjective_sigmaCurry γ Estar η (Sigma.uncurry Δ)
    rwa [Sigma.curry_uncurry] at h
  have hline : HasDerivAt (fun t : ℝ => η + t • Δ) Δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Δ).const_add η
  have hcomp : HasDerivAt (fun t : ℝ => H.solvedChargeObjective γ Estar (η + t • Δ)) D 0 := by
    have hg' : HasFDerivAt (H.solvedChargeObjective γ Estar) (fderiv ℝ
        (H.solvedChargeObjective γ Estar) η)
        (η + (0 : ℝ) • Δ) := by simpa using hg.hasFDerivAt
    have h := hg'.comp_hasDerivAt (0 : ℝ) hline
    rw [hDeq] at h
    exact h
  have hslope := hcomp.tendsto_slope_zero_right
  have hlt : D < c * D := by nlinarith
  have hev := hslope.eventually (gt_mem_nhds hlt)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  have htpos' : (0 : ℝ) < t := htpos
  unfold IsArmijo
  rw [← hD]
  have := (inv_mul_lt_iff₀ htpos').1 ht
  nlinarith

/-- **The Armijo search terminates** along a Levenberg–Marquardt direction at a positive damping,
where the moment map is differentiable: some power `β^k` of a ratio `β ∈ (0,1)` passes the test
with a constant `c < 1`. -/
theorem exists_isArmijo_pow (γ : H.ProdFun) (Estar : V → ℝ) {μ c β : ℝ} (hμ : 0 < μ)
    (hc1 : c < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {η : H.ProdFun}
    (hd : DifferentiableAt ℝ (H.momentMap γ) η) :
    ∃ k : ℕ, H.IsArmijo γ Estar c η (H.lmDirection γ Estar μ η) (β ^ k) := by
  rcases (objectiveGradient_dotProduct_lmDirection_nonpos γ Estar hμ hd).lt_or_eq with hneg | h0
  · have hg : DifferentiableAt ℝ (H.solvedChargeObjective γ Estar) η :=
      (hasFDerivAt_solvedChargeObjective Estar hd).differentiableAt
    have hev := eventually_isArmijo γ Estar hc1 hg hneg
    have hpow : Tendsto (fun k : ℕ => β ^ k) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1,
        Eventually.of_forall fun k => pow_pos hβ0 k⟩
    exact (hpow.eventually hev).exists
  · refine ⟨0, ?_⟩
    have hz := lmDirection_eq_zero_of_dotProduct_eq_zero γ Estar hμ hd h0
    unfold IsArmijo
    rw [h0, hz, smul_zero, add_zero, mul_zero, add_zero]

/-- The Armijo exponent of a constant `c < 1` and a backtracking ratio `β ∈ (0,1)` passes the Armijo
test along a Levenberg–Marquardt direction at a positive damping, where the moment map is
differentiable. -/
theorem isArmijo_armijoExponent (γ : H.ProdFun) (Estar : V → ℝ) {μ c β : ℝ} (hμ : 0 < μ)
    (hc1 : c < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {η : H.ProdFun}
    (hd : DifferentiableAt ℝ (H.momentMap γ) η) :
    H.IsArmijo γ Estar c η (H.lmDirection γ Estar μ η)
      (β ^ H.armijoExponent γ Estar c β η (H.lmDirection γ Estar μ η)) :=
  Nat.sInf_mem (exists_isArmijo_pow γ Estar hμ hc1 hβ0 hβ1 hd)

/-! ### Monotone decrease -/

/-- One round of the Armijo-searched iteration does not increase the moment-fit objective. Here the
damping rule is positive, the moment map is differentiable everywhere, and the Armijo constant and
the backtracking ratio lie in `(0,1)`. -/
theorem solvedChargeObjective_lmArmijoIter_succ_le (γ : H.ProdFun) (Estar : V → ℝ)
    {damp : ℕ → H.ProdFun → ℝ} (hdamp : ∀ t η, 0 < damp t η) {c β : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hd : ∀ η, DifferentiableAt ℝ (H.momentMap γ) η)
    (η₀ : H.ProdFun) (t : ℕ) :
    H.solvedChargeObjective γ Estar (H.lmArmijoIter γ Estar damp c β η₀ (t + 1)) ≤
      H.solvedChargeObjective γ Estar (H.lmArmijoIter γ Estar damp c β η₀ t) := by
  set η := H.lmArmijoIter γ Estar damp c β η₀ t
  have hA := isArmijo_armijoExponent γ Estar (hdamp t η) hc1 hβ0 hβ1 (hd η)
  have hslope := objectiveGradient_dotProduct_lmDirection_nonpos γ Estar (hdamp t η) (hd η)
  rw [lmArmijoIter_succ]
  unfold IsArmijo at hA
  have hk : 0 < β ^ H.armijoExponent γ Estar c β η (H.lmDirection γ Estar (damp t η) η) :=
    pow_pos hβ0 _
  have : 0 ≤ c * β ^ H.armijoExponent γ Estar c β η (H.lmDirection γ Estar (damp t η) η) :=
    (mul_pos hc0 hk).le
  nlinarith

/-- **The moment-fit objective is antitone along the Armijo-searched Levenberg–Marquardt iteration**
at any positive damping rule, where the moment map is differentiable everywhere. Here the Armijo
constant and the backtracking ratio lie in `(0,1)`. -/
theorem antitone_solvedChargeObjective_lmArmijoIter (γ : H.ProdFun) (Estar : V → ℝ)
    {damp : ℕ → H.ProdFun → ℝ} (hdamp : ∀ t η, 0 < damp t η) {c β : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hd : ∀ η, DifferentiableAt ℝ (H.momentMap γ) η)
    (η₀ : H.ProdFun) :
    Antitone (fun t => H.solvedChargeObjective γ Estar (H.lmArmijoIter γ Estar damp c β η₀ t)) :=
  antitone_nat_of_succ_le fun t =>
    solvedChargeObjective_lmArmijoIter_succ_le γ Estar hdamp hc0 hc1 hβ0 hβ1 hd η₀ t

/-- **The moment-fit objective is antitone along the Armijo-searched Levenberg–Marquardt iteration
on the priced skeleton of an admissible grammar**, either arm, at any damping rule bounded below by
a positive constant. Here the Armijo constant and the backtracking ratio lie in `(0,1)`. -/
theorem cutIf_antitone_solvedChargeObjective_lmArmijoIter {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (Estar : V → ℝ)
    {damp : ℕ → G.ProdFun → ℝ} {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hdamp : ∀ t η, μ₀ ≤ damp t η)
    {c β : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (η₀ : G.ProdFun) :
    Antitone (fun t => (G.cutIf cut).solvedChargeObjective γ Estar
      ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ t)) :=
  antitone_solvedChargeObjective_lmArmijoIter (H := G.cutIf cut) γ Estar
    (fun t η => hμ₀.trans_le (hdamp t η)) hc0 hc1 hβ0 hβ1
    (fun η => ((contDiff_momentMap_cutIf hadm cut (n := 1)).differentiable
      one_ne_zero) η) η₀

end Skeleton

end PricedGrammars

end ArmijoDescent

section ClusterPointStationarity

open scoped Matrix Topology

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Skeleton V}
  [DecidableEq (Σ R : V, H.Production R)]

omit [DecidableEq V] in
/-- **Full row rank at a stationary point gives a zero residual.** Where the moment map is
differentiable, the objective gradient vanishes and the residual Jacobian has rank `|V|`, the
solved-charge residual vanishes. -/
theorem solvedChargeResidual_eq_zero_of_rank {γ : H.ProdFun} {Estar : V → ℝ} {η : H.ProdFun}
    (hd : DifferentiableAt ℝ (H.momentMap γ) η) (hg : H.objectiveGradient γ Estar η = 0)
    (hrank : (H.residualJacobian γ η).rank = Fintype.card V) :
    H.solvedChargeResidual γ Estar η = 0 := by
  rw [objectiveGradient_eq_transpose_mulVec Estar hd] at hg
  have hA : (H.residualJacobian γ η)ᵀ.rank = Fintype.card V := by
    rw [Matrix.rank_transpose]
    exact hrank
  have hker := LinearMap.finrank_range_add_finrank_ker (H.residualJacobian γ η)ᵀ.mulVecLin
  rw [← Matrix.rank, hA, Module.finrank_fintype_fun_eq_card] at hker
  have h0 : Module.finrank ℝ (LinearMap.ker (H.residualJacobian γ η)ᵀ.mulVecLin) = 0 := by
    omega
  have hbot := Submodule.finrank_eq_zero.1 h0
  have hmem : H.solvedChargeResidual γ Estar η ∈ LinearMap.ker (H.residualJacobian γ
      η)ᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hg
  rw [hbot] at hmem
  exact (Submodule.mem_bot ℝ).1 hmem

/-- **The accepted Armijo steps times their slopes tend to zero.** Along the Armijo-searched
Levenberg–Marquardt iteration at a positive damping rule, `0 < c < 1` and `0 < β < 1`, with the
moment map differentiable everywhere, the accepted step length times the slope of the moment-fit
objective along the direction tends to `0`. -/
theorem tendsto_armijoStep_mul_slope_lmArmijoIter (γ : H.ProdFun) (Estar : V → ℝ)
    {damp : ℕ → H.ProdFun → ℝ} (hdamp : ∀ t η, 0 < damp t η) {c β : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hd : ∀ η, DifferentiableAt ℝ (H.momentMap γ) η)
    (η₀ : H.ProdFun) :
    Tendsto (fun t =>
      let η := H.lmArmijoIter γ Estar damp c β η₀ t
      let D := H.lmDirection γ Estar (damp t η) η
      β ^ H.armijoExponent γ Estar c β η D *
        (H.objectiveGradient γ Estar η ⬝ᵥ Sigma.uncurry D)) atTop (𝓝 0) := by
  set u := H.lmArmijoIter γ Estar damp c β η₀ with hu
  set g := H.solvedChargeObjective γ Estar with hgdef
  set grad := H.objectiveGradient γ Estar with hgraddef
  set Δ : ℕ → H.ProdFun := fun t => H.lmDirection γ Estar (damp t (u t)) (u t) with hΔdef
  set e : ℕ → ℕ := fun t => H.armijoExponent γ Estar c β (u t) (Δ t) with hedef
  set s : ℕ → ℝ := fun t => -(grad (u t) ⬝ᵥ Sigma.uncurry (Δ t)) with hsdef
  have hs0 : ∀ t, 0 ≤ s t := fun t => neg_nonneg.2
    (objectiveGradient_dotProduct_lmDirection_nonpos γ Estar (hdamp t (u t)) (hd (u t)))
  have hsucc : ∀ t, u (t + 1) = u t + β ^ e t • Δ t := fun t =>
    H.lmArmijoIter_succ γ Estar damp c β η₀ t
  -- the Armijo decreases
  have hdec : ∀ t, c * (β ^ e t * s t) ≤ g (u t) - g (u (t + 1)) := by
    intro t
    have hA : g (u t + β ^ e t • Δ t) ≤
        g (u t) + c * β ^ e t * (grad (u t) ⬝ᵥ Sigma.uncurry (Δ t)) :=
      isArmijo_armijoExponent γ Estar (hdamp t (u t)) hc1 hβ0 hβ1 (hd (u t))
    rw [← hsucc t] at hA
    linarith [show c * β ^ e t * (grad (u t) ⬝ᵥ Sigma.uncurry (Δ t)) =
      -(c * (β ^ e t * s t)) by rw [hsdef]; ring]
  have hg0 : ∀ η, 0 ≤ g η := fun η => by
    rw [hgdef, solvedChargeObjective_eq]
    positivity
  have hsum : ∀ n, ∑ i ∈ Finset.range n, c * (β ^ e i * s i) ≤ g (u 0) - g (u n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [hdec n]
  have hsumm : Summable (fun t => c * (β ^ e t * s t)) :=
    summable_of_sum_range_le
      (fun t => mul_nonneg hc0.le (mul_nonneg (pow_pos hβ0 _).le (hs0 t)))
      (fun n => (hsum n).trans (show g (u 0) - g (u n) ≤ g (u 0) by linarith [hg0 (u n)]))
  have hlim0 : Tendsto (fun t => β ^ e t * s t) atTop (𝓝 0) := by
    have h := hsumm.tendsto_atTop_zero.const_mul c⁻¹
    rw [mul_zero] at h
    exact h.congr fun t => inv_mul_cancel_left₀ hc0.ne' _
  have h := hlim0.neg
  rw [neg_zero] at h
  refine h.congr fun t => ?_
  change -(β ^ e t * s t) = β ^ e t * (grad (u t) ⬝ᵥ Sigma.uncurry (Δ t))
  rw [hsdef]
  ring

/-- **The damped normal solve is continuous.** For a `C¹` moment map the vector
`(J_resᵀ·J_res + μ·1 + Π_gauge)⁻¹ ∇g(η)` depends continuously on the pair `(η, μ)` at every pair
with `μ > 0`, `∇g` the objective gradient. -/
theorem continuousAt_normalSolve_objectiveGradient {γ : H.ProdFun}
    (hW : ContDiff ℝ 1 (H.momentMap γ)) (Estar : V → ℝ) {q : H.ProdFun × ℝ} (hq : 0 < q.2) :
    ContinuousAt (fun q : H.ProdFun × ℝ =>
      ((H.residualJacobian γ q.1)ᵀ * H.residualJacobian γ q.1 + q.2 • 1 + H.gaugeProjector)⁻¹ *ᵥ
        H.objectiveGradient γ Estar q.1) q := by
  set M : H.ProdFun × ℝ → Matrix (Σ R : V, H.Production R) (Σ R : V, H.Production R) ℝ := fun q =>
    (H.residualJacobian γ q.1)ᵀ * H.residualJacobian γ q.1 + q.2 • 1 + H.gaugeProjector with hMdef
  have hJc : Continuous (fun η => H.residualJacobian γ η) := by
    have hf := hW.continuous_fderiv one_ne_zero
    refine continuous_matrix fun S a => ?_
    exact (continuous_apply S).comp (hf.clm_apply continuous_const)
  have hMc : Continuous M := by
    have h1 : Continuous (fun q : H.ProdFun × ℝ => H.residualJacobian γ q.1) :=
      hJc.comp continuous_fst
    exact ((h1.matrix_transpose.matrix_mul h1).add (continuous_snd.smul continuous_const)).add
      continuous_const
  have hdet : IsUnit (M q).det := isUnit_det_normalMatrix_of_pos _ hq
  have hinv : ContinuousAt (fun q => (M q)⁻¹) q := by
    refine (continuousAt_matrix_inv _ ?_).comp hMc.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet.ne_zero
  have hgradc : Continuous (fun q : H.ProdFun × ℝ => H.objectiveGradient γ Estar q.1) :=
    (continuous_objectiveGradient hW Estar).comp continuous_fst
  exact ((continuous_fst.matrix_mulVec continuous_snd).continuousAt).comp
    (hinv.prodMk hgradc.continuousAt)

omit [DecidableEq V] in
/-- **The mean value theorem for the moment-fit objective on a segment.** Where the moment map is
differentiable everywhere, for every step `r > 0` along a direction `D` from `η` some `θ ∈ (0, r)`
has `∇g(η + θ·D) · D = (g(η + r·D) − g(η)) / r`, `g` the moment-fit objective. -/
theorem exists_objectiveGradient_dotProduct_eq_slope (γ : H.ProdFun) (Estar : V → ℝ)
    (hd : ∀ η, DifferentiableAt ℝ (H.momentMap γ) η) (η D : H.ProdFun) {r : ℝ} (hr : 0 < r) :
    ∃ θ ∈ Set.Ioo 0 r, H.objectiveGradient γ Estar (η + θ • D) ⬝ᵥ Sigma.uncurry D =
      (H.solvedChargeObjective γ Estar (η + r • D) - H.solvedChargeObjective γ Estar η) / r := by
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => H.solvedChargeObjective γ Estar (η + θ • D))
      (H.objectiveGradient γ Estar (η + θ • D) ⬝ᵥ Sigma.uncurry D) θ := by
    intro θ
    have hline : HasDerivAt (fun θ : ℝ => η + θ • D) D θ := by
      simpa using ((hasDerivAt_id θ).smul_const D).const_add η
    have h := (hasFDerivAt_solvedChargeObjective Estar (hd (η + θ • D))).differentiableAt
      |>.hasFDerivAt.comp_hasDerivAt θ hline
    have h2 := fderiv_solvedChargeObjective_sigmaCurry γ Estar (η + θ • D) (Sigma.uncurry D)
    rw [Sigma.curry_uncurry] at h2
    rwa [h2] at h
  obtain ⟨θ, hθ, hθeq⟩ := exists_hasDerivAt_eq_slope
    (fun θ : ℝ => H.solvedChargeObjective γ Estar (η + θ • D)) _ hr
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
  refine ⟨θ, hθ, ?_⟩
  rw [hθeq]
  simp

/-- **Every cluster point of the Armijo-searched iteration is stationary** under a damping rule
bounded above and below by positive constants, for a `C¹` moment map. Here the Armijo constant and
the backtracking ratio lie in `(0,1)`. -/
theorem objectiveGradient_eq_zero_of_mapClusterPt {γ : H.ProdFun}
    (hW : ContDiff ℝ 1 (H.momentMap γ)) (Estar : V → ℝ) {damp : ℕ → H.ProdFun → ℝ}
    {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hdamp : ∀ t η, damp t η ∈ Set.Icc μ₀ μ₁) {c β : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (η₀ ηl : H.ProdFun)
    (hcl : MapClusterPt ηl atTop (H.lmArmijoIter γ Estar damp c β η₀)) :
    H.objectiveGradient γ Estar ηl = 0 := by
  have hd : ∀ η, DifferentiableAt ℝ (H.momentMap γ) η := fun η => hW.differentiable one_ne_zero η
  have hgradc : Continuous (H.objectiveGradient γ Estar) := continuous_objectiveGradient hW Estar
  by_contra hne
  set u := H.lmArmijoIter γ Estar damp c β η₀ with hu
  set g := H.solvedChargeObjective γ Estar with hgdef
  set grad := H.objectiveGradient γ Estar with hgraddef
  set μs : ℕ → ℝ := fun t => damp t (u t) with hμs
  set Δ : ℕ → H.ProdFun := fun t => H.lmDirection γ Estar (μs t) (u t) with hΔdef
  set e : ℕ → ℕ := fun t => H.armijoExponent γ Estar c β (u t) (Δ t) with hedef
  set M : H.ProdFun × ℝ → Matrix (Σ R : V, H.Production R) (Σ R : V, H.Production R) ℝ := fun q =>
    (H.residualJacobian γ q.1)ᵀ * H.residualJacobian γ q.1 + q.2 • 1 + H.gaugeProjector with hMdef
  set Z : H.ProdFun × ℝ → (Σ R : V, H.Production R) → ℝ := fun q => (M q)⁻¹ *ᵥ grad q.1 with hZdef
  have hΔZ : ∀ t, Sigma.uncurry (Δ t) = -Z (u t, μs t) := by
    intro t
    have h1 : Sigma.uncurry (Δ t) = -((M (u t, μs t))⁻¹ *ᵥ
        ((H.residualJacobian γ (u t))ᵀ *ᵥ H.solvedChargeResidual γ Estar (u t))) := rfl
    rw [h1, ← objectiveGradient_eq_transpose_mulVec Estar (hd (u t))]
  set s : ℕ → ℝ := fun t => grad (u t) ⬝ᵥ Z (u t, μs t) with hsdef
  have hslope : ∀ t, grad (u t) ⬝ᵥ Sigma.uncurry (Δ t) = -s t := fun t => by
    rw [hΔZ t, dotProduct_neg]
  have hlim0 : Tendsto (fun t => β ^ e t * s t) atTop (𝓝 0) := by
    have h := (tendsto_armijoStep_mul_slope_lmArmijoIter γ Estar
      (damp := damp) (fun t η => hμ₀.trans_le (hdamp t η).1) hc0 hc1 hβ0 hβ1 hd η₀).neg
    rw [neg_zero] at h
    refine h.congr fun t => ?_
    change -(β ^ e t * (grad (u t) ⬝ᵥ Sigma.uncurry (Δ t))) = β ^ e t * s t
    rw [hslope, mul_neg, neg_neg]
  -- a subsequence along which the iterates and the damping converge
  obtain ⟨φ, hφ, hφt⟩ := hcl.tendsto_subseq
  obtain ⟨μst, hμst, ψ, hψ, hψt⟩ := (isCompact_Icc (a := μ₀) (b := μ₁)).tendsto_subseq
    (x := fun k => μs (φ k)) (fun k => hdamp _ _)
  set χ := φ ∘ ψ with hχ
  have hχm : StrictMono χ := hφ.comp hψ
  have hut : Tendsto (fun k => u (χ k)) atTop (𝓝 ηl) := hφt.comp hψ.tendsto_atTop
  have hμt : Tendsto (fun k => μs (χ k)) atTop (𝓝 μst) := hψt
  have hqt : Tendsto (fun k => (u (χ k), μs (χ k))) atTop (𝓝 (ηl, μst)) := hut.prodMk_nhds hμt
  -- continuity of the solve
  have hμst0 : 0 < μst := hμ₀.trans_le hμst.1
  have hZt : Tendsto (fun k => Z (u (χ k), μs (χ k))) atTop (𝓝 (Z (ηl, μst))) :=
    (continuousAt_normalSolve_objectiveGradient hW Estar (q := (ηl, μst)) hμst0).tendsto.comp hqt
  have hdot : Continuous (fun p : ((Σ R : V, H.Production R) → ℝ) × ((Σ R : V, H.Production R) → ℝ)
      =>
      p.1 ⬝ᵥ p.2) := continuous_fst.dotProduct continuous_snd
  have hgt : Tendsto (fun k => grad (u (χ k))) atTop (𝓝 (grad ηl)) :=
    (hgradc.tendsto ηl).comp hut
  have hst' := (hdot.tendsto (grad ηl, Z (ηl, μst))).comp (hgt.prodMk_nhds hZt)
  simp only [Function.comp_def] at hst'
  have hst : Tendsto (fun k => s (χ k)) atTop (𝓝 (grad ηl ⬝ᵥ Z (ηl, μst))) := hst'
  -- the limit slope is positive
  have hMZ : M (ηl, μst) *ᵥ Z (ηl, μst) = grad ηl := normalMatrix_mulVec_normalSolve _ hμst0 _
  have hZne : Z (ηl, μst) ≠ 0 := fun h0 => hne (by rw [← hMZ, h0, mulVec_zero])
  have hZZ : 0 < Z (ηl, μst) ⬝ᵥ Z (ηl, μst) :=
    lt_of_le_of_ne (Matrix.GaussNewton.dotProduct_self_nonneg _)
      (fun h => hZne (dotProduct_self_eq_zero.1 h.symm))
  have hslim0 : 0 < (grad ηl ⬝ᵥ Z (ηl, μst)) := lt_of_lt_of_le (mul_pos hμst0 hZZ)
    (mul_dotProduct_normalSolve_le (H := H) (H.residualJacobian γ ηl) hμst0 (grad ηl))
  -- the accepted steps shrink to zero
  have hαs' := hlim0.comp hχm.tendsto_atTop
  simp only [Function.comp_def] at hαs'
  have hαs : Tendsto (fun k => β ^ e (χ k) * s (χ k)) atTop (𝓝 0) := hαs'
  have hspos : ∀ᶠ k in atTop, 0 < s (χ k) := hst.eventually (lt_mem_nhds hslim0)
  have hα : Tendsto (fun k => β ^ e (χ k)) atTop (𝓝 0) := by
    have h := hαs.div hst hslim0.ne'
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [hspos] with k hk
    exact mul_div_cancel_right₀ _ hk.ne'
  have hen : ∀ᶠ k in atTop, e (χ k) ≠ 0 := by
    filter_upwards [hα.eventually (gt_mem_nhds one_pos)] with k hk h0
    rw [h0, pow_zero] at hk
    exact lt_irrefl _ hk
  -- the rejected steps
  set τ : ℕ → ℝ := fun k => β ^ (e (χ k) - 1) with hτdef
  have hτpos : ∀ k, 0 < τ k := fun k => pow_pos hβ0 _
  have hτ : Tendsto τ atTop (𝓝 0) := by
    have h := hα.div_const β
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [hen] with k hk
    rw [hτdef]
    dsimp only
    rw [div_eq_iff hβ0.ne', ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
  have hrej : ∀ᶠ k in atTop,
      g (u (χ k)) + c * τ k * (grad (u (χ k)) ⬝ᵥ Sigma.uncurry (Δ (χ k))) <
        g (u (χ k) + τ k • Δ (χ k)) := by
    filter_upwards [hen] with k hk
    have hlt : e (χ k) - 1 < sInf {j : ℕ | H.IsArmijo γ Estar c (u (χ k)) (Δ (χ k)) (β ^ j)} := by
      rw [← armijoExponent_eq]
      exact Nat.sub_lt (Nat.pos_of_ne_zero hk) one_pos
    have hn := Nat.notMem_of_lt_sInf hlt
    exact lt_of_not_ge hn
  -- the mean value theorem on each rejected step
  have hMVT : ∀ k, ∃ θ ∈ Set.Ioo 0 (τ k),
      grad (u (χ k) + θ • Δ (χ k)) ⬝ᵥ Sigma.uncurry (Δ (χ k)) =
        (g (u (χ k) + τ k • Δ (χ k)) - g (u (χ k))) / τ k := fun k =>
    exists_objectiveGradient_dotProduct_eq_slope γ Estar hd _ _ (hτpos k)
  choose θ hθmem hθeq using hMVT
  have hθ : Tendsto θ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hτ
      (fun k => (hθmem k).1.le) (fun k => (hθmem k).2.le)
  -- limits along the subsequence
  have hcurry : Continuous (fun x : (Σ R : V, H.Production R) → ℝ => (Sigma.curry x : H.ProdFun)) :=
    continuous_pi fun R => continuous_pi fun p => continuous_apply _
  have hΔt : Tendsto (fun k => Δ (χ k)) atTop (𝓝 (Sigma.curry (-Z (ηl, μst)))) := by
    have h : Tendsto (fun k => Sigma.curry (-Z (u (χ k), μs (χ k))) : ℕ → H.ProdFun) atTop
        (𝓝 (Sigma.curry (-Z (ηl, μst)))) := (hcurry.tendsto _).comp hZt.neg
    refine h.congr fun k => ?_
    rw [← hΔZ, Sigma.curry_uncurry]
  have hξ : Tendsto (fun k => u (χ k) + θ k • Δ (χ k)) atTop (𝓝 ηl) := by
    have h := hut.add (hθ.smul hΔt)
    rwa [zero_smul, add_zero] at h
  have hlhs : Tendsto (fun k => grad (u (χ k) + θ k • Δ (χ k)) ⬝ᵥ Sigma.uncurry (Δ (χ k))) atTop
      (𝓝 (-(grad ηl ⬝ᵥ Z (ηl, μst)))) := by
    have h1 := (hgradc.tendsto ηl).comp hξ
    have h2 : Tendsto (fun k => Sigma.uncurry (Δ (χ k))) atTop (𝓝 (-Z (ηl, μst))) := by
      refine hZt.neg.congr fun k => ?_
      rw [hΔZ]
    have h := (hdot.tendsto (grad ηl, -Z (ηl, μst))).comp (h1.prodMk_nhds h2)
    rw [← dotProduct_neg]
    exact h
  have hrhs : Tendsto (fun k => -c * s (χ k)) atTop (𝓝 (-c * (grad ηl ⬝ᵥ Z (ηl, μst)))) :=
    hst.const_mul (-c)
  have hle : ∀ᶠ k in atTop, -c * s (χ k) ≤
      grad (u (χ k) + θ k • Δ (χ k)) ⬝ᵥ Sigma.uncurry (Δ (χ k)) := by
    filter_upwards [hrej] with k hk
    rw [hθeq k, le_div_iff₀ (hτpos k)]
    rw [hslope] at hk
    linarith
  have hlim := le_of_tendsto_of_tendsto hrhs hlhs hle
  linarith [mul_pos (sub_pos.2 hc1) hslim0]

/-- **Cluster points on the priced skeleton of an admissible grammar.** Either arm, under a damping
rule bounded above and below by positive constants, every cluster point of the Armijo-searched
Levenberg–Marquardt iteration is a zero of the objective gradient, and where the residual Jacobian
has full row rank there the solved-charge residual vanishes. Here the Armijo constant and the
backtracking ratio lie in `(0,1)`. -/
theorem cutIf_lmArmijoIter_clusterPt {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (Estar : V → ℝ)
    {damp : ℕ → G.ProdFun → ℝ} {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hdamp : ∀ t η, μ₀ ≤ damp t η)
    (hdamp₁ : ∀ t η, damp t η ≤ μ₁) {c β : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (η₀ : G.ProdFun) :
    ∀ ηl : G.ProdFun,
      MapClusterPt ηl atTop ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) →
      (G.cutIf cut).objectiveGradient γ Estar ηl = 0 ∧
      (((G.cutIf cut).residualJacobian γ ηl).rank = Fintype.card V →
        (G.cutIf cut).solvedChargeResidual γ Estar ηl = 0) := by
  intro ηl hcl
  have hW := contDiff_momentMap_cutIf hadm cut (n := 1)
  have h0 := objectiveGradient_eq_zero_of_mapClusterPt (H := G.cutIf cut) hW Estar hμ₀
    (fun t η => ⟨hdamp t η, hdamp₁ t η⟩) hc0 hc1 hβ0 hβ1 η₀ ηl hcl
  exact ⟨h0, fun hr =>
      solvedChargeResidual_eq_zero_of_rank (hW.differentiable one_ne_zero ηl) h0 hr⟩

end Skeleton

end PricedGrammars

end ClusterPointStationarity

section TwoWayOutcome

open scoped Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The two-way outcome of the run, with the monotone decrease and safety.** On the priced
skeleton of an admissible grammar, either arm, at every real target vector, with damping in a window
`0 < μ₀ ≤ damp ≤ μ₁`, Armijo constant `c ∈ (0,1)` and backtracking ratio `β ∈ (0,1)`, from any
start: the moment-fit objective does not rise along the run; exactly one of

* the run is bounded modulo the gauge and every limit point is stationary, with zero residual where
  the residual Jacobian has full row rank, and
* the run is not bounded modulo the gauge, and along a subsequence the shares converge to a gated
  point of the closed share simplex, the moment image converges, and the gradient entry of every
  production whose limiting share vanishes tends to zero;

and every iterate prices safely (its from-zero solves are a fixed point and its priced law
is proper, strictly positive and subcritical). -/
theorem cutIf_lmArmijoIter_descent_xor_safe {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (Estar : V → ℝ)
    {damp : ℕ → G.ProdFun → ℝ} {μ₀ μ₁ : ℝ} (hμ₀ : 0 < μ₀) (hdamp : ∀ t η, μ₀ ≤ damp t η)
    (hdamp₁ : ∀ t η, damp t η ≤ μ₁) {c β : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (η₀ : G.ProdFun) :
    Antitone (fun t => (G.cutIf cut).solvedChargeObjective γ Estar
      ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ t)) ∧
    Xor
      ((G.cutIf cut).IsBoundedModGauge
          ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) ∧
        ∀ ηl : G.ProdFun,
          MapClusterPt ηl atTop ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) →
          (G.cutIf cut).objectiveGradient γ Estar ηl = 0 ∧
          (((G.cutIf cut).residualJacobian γ ηl).rank = Fintype.card V →
            (G.cutIf cut).solvedChargeResidual γ Estar ηl = 0))
      (¬ (G.cutIf cut).IsBoundedModGauge
          ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ mbar : G.ProdFun,
          (G.cutIf cut).IsGatedClosedShare mbar ∧
          (∀ R (p : G.Production R), Tendsto (fun k => (G.cutIf cut).softmaxShare
            ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ (φ k)) R p) atTop
              (𝓝 (mbar R p))) ∧
          (∃ Γl : V → ℝ, ∀ R, Tendsto (fun k => (G.cutIf cut).momentMap γ
            ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ (φ k)) R) atTop
              (𝓝 (Γl R))) ∧
          ∀ R (p : G.Production R), mbar R p = 0 →
            Tendsto (fun k => (G.cutIf cut).objectiveGradient γ Estar
              ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ (φ k)) ⟨R, p⟩) atTop
              (𝓝 0)) ∧
    ∀ t, (G.cutIf cut).IsNonnegFixedPoint γ
          ((G.cutIf cut).softmaxShare
            ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ t))
          ((G.cutIf cut).chargedLfp γ ((G.cutIf cut).softmaxShare
            ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ t))) ∧
        G.IsProperLaw (G.drawnChart cut γ ((G.cutIf cut).softmaxShare
          ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ t))) ∧
        G.IsPositiveLaw (G.drawnChart cut γ ((G.cutIf cut).softmaxShare
          ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ t))) ∧
        G.IsSubcriticalLaw (G.drawnChart cut γ ((G.cutIf cut).softmaxShare
          ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ t))) := by
  have hanti := cutIf_antitone_solvedChargeObjective_lmArmijoIter hadm cut Estar hμ₀ hdamp
    hc0 hc1 hβ0 hβ1 η₀
  refine ⟨hanti, ?_, fun t =>
    ⟨isNonnegFixedPoint_softmaxShare G s hadm cut
        ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ t),
      drawnChart_safe hadm cut ⟨G.softmaxShare_pos _, G.softmaxShare_isShareNormalized _⟩⟩⟩
  have hG := G.cutIf_productive cut hadm.productive
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  have hcap : ∀ t, (G.cutIf cut).solvedChargeObjective γ Estar
      ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ t) ≤
      (G.cutIf cut).solvedChargeObjective γ Estar
        ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀ 0) :=
    fun t => hanti (Nat.zero_le t)
  by_cases hb : (G.cutIf cut).IsBoundedModGauge
      ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀)
  · exact Or.inl ⟨⟨hb, cutIf_lmArmijoIter_clusterPt hadm cut Estar hμ₀ hdamp hdamp₁
      hc0 hc1 hβ0 hβ1 η₀⟩, fun hr => hr.1 hb⟩
  · obtain ⟨φ, hφ, mbar, hgated, htend, -, Γl, hΓl⟩ :=
      exists_subseq_boundary_of_not_isBoundedModGauge hG hγ Estar hcap hb
    exact Or.inr ⟨⟨hb, φ, hφ, mbar, hgated, htend, ⟨Γl, hΓl⟩, fun R p hp =>
      tendsto_objectiveGradient_zero_of_tendsto_softmaxShare_zero hG hγ Estar
        (fun k => hcap (φ k)) (hp ▸ htend R p)⟩, fun hl => hb hl.1⟩

end Skeleton

end PricedGrammars

end TwoWayOutcome
