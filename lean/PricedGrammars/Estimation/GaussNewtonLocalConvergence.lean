/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareTuning
public import PricedGrammars.Pricing.ChartCoordinates
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.LinearAlgebra.DotProductNorm
import PricedGrammars.Classical.LinearAlgebra.GaussNewtonCondition
import PricedGrammars.Classical.Probability.ContractionChebyshev
import PricedGrammars.Estimation.GaugeFixedIteration
import PricedGrammars.Estimation.LogitChartAnalytic
import PricedGrammars.Estimation.MomentMapDerivative
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Local convergence of the second-order tuning iterations

At an admissible grammar, about logits `ηtrue` where the residual Jacobian has full column rank on
the gauge quotient, with target `Γ̄^tgt = Γ̄(ηtrue)`, the gauge-fixed Gauss–Newton iteration
converges to the gauge orbit of `ηtrue` quadratically, the Levenberg–Marquardt iteration with
damping `O(‖e‖)` superlinearly, and the undamped iteration with gain `α ∈ (0, 1]` linearly, with a
factor eventually at most `1 − α + ε` for every `ε > 0`; every iterate prices safely. The generic
tools of such an analysis (uniform coercivity, the gauge-fixed distance, an iteration scheme with
second-order contraction) are proved here too.

## Main results

* `Skeleton.residualJacobian_mulVec` — the residual Jacobian applied to a flat direction is
  the derivative of the from-zero solve along it.
* `Skeleton.fderiv_momentMap_gaugeShift`, `residualJacobian_gaugeShift`,
  `solvedChargeResidual_gaugeShift`, `lmStep_gaugeShift` — the step commutes with the gauge.
* `Skeleton.isClosed_gaugeOrbit`, `exists_mem_gaugeOrbit_infDist_eq`,
  `infDist_gaugeShift`, `infDist_convex_le` — the geometry of the distance to the gauge orbit.
* `Skeleton.exists_coercive_near`, `exists_taylor_near` — near `ηtrue`, uniform coercivity of the
  gauge-fixed normal form where the from-zero solve is `C¹` and the residual Jacobian has full rank
  on the gauge quotient, and a second-order Taylor bound where the solve is `C²`.
* `Skeleton.infDist_lmStep_le_of_near`, `exists_infDist_lmStep_quadratic` — one full step from near
  the orbit, with damping at most a constant times the residual, lands within `C·d²` of the orbit,
  `d` the distance before it.
* `Skeleton.lmIter_infDist_bounds` — under such a step estimate the iteration stays near the orbit
  and contracts.
* `Skeleton.cutIf_lmIter_localConvergence` — the convergence of the three iterations and the safe
  pricing of every iterate, at an admissible grammar, on either arm.
* `Skeleton.lmIter_of_solvedChargeResidual_eq_zero` — a start with zero residual is a fixed
  point of the Levenberg–Marquardt iteration, at every damping rule and gain.
* `Skeleton.eventually_coercive` — a continuous family of matrices injective at a point is
  uniformly injective near it.
* `Skeleton.norm_le_two_mul_infDist_gaugeOrbit` — a gauge-fixed displacement is at most
  twice the distance to the gauge orbit.
* `Skeleton.exists_limit_of_step_bounds` — the iteration scheme: steps bounded by a
  potential that contracts to second order converge, with the tail bounded by the potential.

## Modeling decisions

* **Distance to the orbit.** Convergence is measured by `Metric.infDist` to the gauge orbit in
  the sup norm of the logit space; the orbit is closed and the distance is attained.
* **The neighbourhood** is `{η | d(η) < r'}`, open and gauge-invariant, with `r'` chosen after the
  damping constant `K` (it does not depend on the gain).
* **Smoothness** of the solved charges in the logits is the analyticity at an admissible
  grammar; only `C²` is used.

## Scope

Local statements only, under full column rank on the gauge quotient at `ηtrue` and with the exact
target `Γ̄(ηtrue)`; the rank-deficient case is not treated.
-/

@[expose] public section

open Matrix Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-! ### Flat directions and the derivative of the from-zero solve -/

section Flat

variable [DecidableEq (Σ R : V, H.Production R)]

/-- A flat vector read in the logit space is the combination of the coordinate directions with
its entries. -/
theorem sigmaCurry_eq_sum_prodBasis (x : (Σ R : V, H.Production R) → ℝ) :
    Sigma.curry x = ∑ a, x a • H.prodBasis a := by
  funext R p
  simp only [Finset.sum_apply, Pi.smul_apply, prodBasis_eq, Sigma.curry, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨R, p⟩]
  · simp
  · intro b _ hb
    rw [Pi.single_apply, if_neg (Ne.symm hb), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The residual Jacobian applied to a flat direction** is the derivative of the from-zero solve
along the logit reading of that direction. -/
theorem residualJacobian_mulVec (γ η : H.ProdFun) (x : (Σ R : V, H.Production R) → ℝ) :
    H.residualJacobian γ η *ᵥ x = fderiv ℝ (H.momentMap γ) η (Sigma.curry x) := by
  rw [sigmaCurry_eq_sum_prodBasis, map_sum]
  funext S
  simp only [mulVec, dotProduct, residualJacobian_apply, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

end Flat

/-! ### The gauge -/

section Gauge

/-- A gauge shift adds the shift of the zero logits. -/
theorem gaugeShift_eq_add (η : H.ProdFun) (c : V → ℝ) :
    H.gaugeShift η c = η + H.gaugeShift 0 c := by
  funext R p
  simp

/-- The derivative of the from-zero solve does not see the gauge. -/
theorem fderiv_momentMap_gaugeShift (γ η : H.ProdFun) (c : V → ℝ) :
    fderiv ℝ (H.momentMap γ) (H.gaugeShift η c) = fderiv ℝ (H.momentMap γ) η := by
  have h : (fun x => H.momentMap γ (x + H.gaugeShift 0 c)) = H.momentMap γ := by
    funext x
    rw [← gaugeShift_eq_add, momentMap_gaugeShift]
  rw [gaugeShift_eq_add, ← fderiv_comp_add_right, h]

/-- The residual Jacobian does not see the gauge. -/
theorem residualJacobian_gaugeShift [DecidableEq (Σ R : V, H.Production R)] (γ η : H.ProdFun)
    (c : V → ℝ) : H.residualJacobian γ (H.gaugeShift η c) = H.residualJacobian γ η := by
  ext S a
  rw [residualJacobian_apply, residualJacobian_apply, fderiv_momentMap_gaugeShift]

/-- The solved-charge residual does not see the gauge. -/
theorem solvedChargeResidual_gaugeShift (γ : H.ProdFun) (Estar : V
    → ℝ) (η : H.ProdFun) (c : V → ℝ) :
    H.solvedChargeResidual γ Estar (H.gaugeShift η c) = H.solvedChargeResidual γ Estar η := by
  funext R
  rw [solvedChargeResidual_apply, solvedChargeResidual_apply, momentMap_gaugeShift]

/-- **The Levenberg–Marquardt step commutes with the gauge.** -/
theorem lmStep_gaugeShift [DecidableEq V] [DecidableEq (Σ R : V, H.Production R)] (γ : H.ProdFun)
    (Estar : V → ℝ) (μ α : ℝ) (η : H.ProdFun) (c : V → ℝ) :
    H.lmStep γ Estar μ α (H.gaugeShift η c) = H.gaugeShift (H.lmStep γ Estar μ α η) c := by
  have hdir : H.lmDirection γ Estar μ (H.gaugeShift η c) = H.lmDirection γ Estar μ η := by
    rw [lmDirection_eq, lmDirection_eq,
        residualJacobian_gaugeShift, solvedChargeResidual_gaugeShift]
  rw [lmStep_eq, lmStep_eq, hdir]
  funext R p
  simp only [Pi.add_apply, Pi.smul_apply, gaugeShift_apply, smul_eq_mul]
  ring

/-- **A step with gain `α` is the convex combination** of the current logits and the full step:
`η + α·Δ = (1 − α)·η + α·(η + Δ)`. -/
theorem lmStep_eq_convex [DecidableEq V] [DecidableEq (Σ R : V, H.Production R)] (γ : H.ProdFun)
    (Estar : V → ℝ) (μ α : ℝ) (η : H.ProdFun) :
    H.lmStep γ Estar μ α η = (1 - α) • η + α • H.lmStep γ Estar μ 1 η := by
  rw [lmStep_eq, lmStep_eq, one_smul, smul_add, sub_smul, one_smul]
  abel

end Gauge

/-! ### The gauge orbit -/

section Orbit

variable (H) (ηtrue : H.ProdFun)

/-- The gauge orbit of `ηtrue` is the set of logits whose differences with `ηtrue` are constant
on every rule. -/
theorem gaugeOrbit_eq :
    {η | H.IsGaugeShift ηtrue η} =
      ⋂ R, ⋂ p : H.Production R, ⋂ q : H.Production R, {η | η R p - ηtrue R p = η R q - ηtrue R q}
          := by
  ext η
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · rintro ⟨c, rfl⟩ R p q
    simp
  · intro h
    classical
    refine ⟨fun R => if hR : Nonempty (H.Production R) then η R hR.some - ηtrue R hR.some else 0,
        ?_⟩
    funext R p
    have hR : Nonempty (H.Production R) := ⟨p⟩
    rw [gaugeShift_apply, dif_pos hR, h R hR.some p]
    ring

/-- The gauge orbit is closed. -/
theorem isClosed_gaugeOrbit : IsClosed {η | H.IsGaugeShift ηtrue η} := by
  rw [gaugeOrbit_eq]
  refine isClosed_iInter fun R => isClosed_iInter fun p => isClosed_iInter fun q => ?_
  exact isClosed_eq (by fun_prop) (by fun_prop)

/-- The gauge orbit contains `ηtrue`. -/
theorem mem_gaugeOrbit_self : ηtrue ∈ {η | H.IsGaugeShift ηtrue η} :=
  H.isGaugeShift_refl ηtrue

variable {H ηtrue}

/-- The gauge orbit is stable under gauge shifts. -/
theorem gaugeShift_mem_gaugeOrbit {η : H.ProdFun} (hη : H.IsGaugeShift ηtrue η) (c : V → ℝ) :
    H.IsGaugeShift ηtrue (H.gaugeShift η c) := by
  obtain ⟨c₀, rfl⟩ := hη
  refine ⟨c₀ + c, ?_⟩
  funext R p
  simp only [gaugeShift_apply, Pi.add_apply]
  ring

/-- The distance to the gauge orbit is attained. -/
theorem exists_mem_gaugeOrbit_infDist_eq (η : H.ProdFun) :
    ∃ o, H.IsGaugeShift ηtrue o ∧
      Metric.infDist η {η | H.IsGaugeShift ηtrue η} = dist η o :=
  (isClosed_gaugeOrbit H ηtrue).exists_infDist_eq_dist ⟨ηtrue, mem_gaugeOrbit_self H ηtrue⟩ η

/-- The distance to the gauge orbit does not see the gauge. -/
theorem infDist_gaugeShift (η : H.ProdFun) (c : V → ℝ) :
    Metric.infDist (H.gaugeShift η c) {η | H.IsGaugeShift ηtrue η} =
      Metric.infDist η {η | H.IsGaugeShift ηtrue η} := by
  have key : ∀ (ζ : H.ProdFun) (c : V → ℝ),
      Metric.infDist (H.gaugeShift ζ c) {η | H.IsGaugeShift ηtrue η} ≤
        Metric.infDist ζ {η | H.IsGaugeShift ηtrue η} := by
    intro ζ c
    obtain ⟨o, ho, hdist⟩ := exists_mem_gaugeOrbit_infDist_eq (ηtrue := ηtrue) ζ
    rw [hdist]
    refine (Metric.infDist_le_dist_of_mem (show H.gaugeShift o c ∈ {η | H.IsGaugeShift ηtrue η}
      from gaugeShift_mem_gaugeOrbit ho c)).trans (le_of_eq ?_)
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    funext R p
    simp
  refine le_antisymm (key η c) ?_
  have h := key (H.gaugeShift η c) (-c)
  have hback : H.gaugeShift (H.gaugeShift η c) (-c) = η := by
    funext R p
    simp
  rwa [hback] at h

/-- **The distance to the gauge orbit is convex** along segments. -/
theorem infDist_convex_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : H.ProdFun) :
    Metric.infDist ((1 - α) • x + α • y) {η | H.IsGaugeShift ηtrue η} ≤
      (1 - α) * Metric.infDist x {η | H.IsGaugeShift ηtrue η} +
        α * Metric.infDist y {η | H.IsGaugeShift ηtrue η} := by
  obtain ⟨o₁, ⟨c₁, rfl⟩, h₁⟩ := exists_mem_gaugeOrbit_infDist_eq (ηtrue := ηtrue) x
  obtain ⟨o₂, ⟨c₂, rfl⟩, h₂⟩ := exists_mem_gaugeOrbit_infDist_eq (ηtrue := ηtrue) y
  rw [h₁, h₂]
  have hmem : (1 - α) • H.gaugeShift ηtrue c₁ + α • H.gaugeShift ηtrue c₂ ∈
      {η | H.IsGaugeShift ηtrue η} := by
    refine ⟨(1 - α) • c₁ + α • c₂, ?_⟩
    funext R p
    simp only [Pi.add_apply, Pi.smul_apply, gaugeShift_apply, smul_eq_mul]
    ring
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have hsplit : (1 - α) • x + α • y -
      ((1 - α) • H.gaugeShift ηtrue c₁ + α • H.gaugeShift ηtrue c₂) =
      (1 - α) • (x - H.gaugeShift ηtrue c₁) + α • (y - H.gaugeShift ηtrue c₂) := by
    rw [smul_sub, smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg hα0]

end Orbit

/-! ### Sup norms and Euclidean lengths -/

section Norms

/-- A sup norm is at most the Euclidean length. -/
theorem norm_le_norm_toLp {κ : Type*} [Fintype κ] (x : κ → ℝ) : ‖x‖ ≤ ‖WithLp.toLp 2 x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-- The Euclidean length is at most `√(card)` times the sup norm. -/
theorem norm_toLp_le_sqrt_card_mul {κ : Type*} [Fintype κ] (x : κ → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ Real.sqrt (Fintype.card κ) * ‖x‖ := by
  have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt (Fintype.card κ) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_toLp_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc x ⬝ᵥ x = ∑ i, x i * x i := rfl
      _ ≤ ∑ _i : κ, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := norm_le_pi_norm x i
          rw [Real.norm_eq_abs] at h
          nlinarith [abs_nonneg (x i), abs_mul_abs_self (x i)]
      _ = (Fintype.card κ : ℝ) * ‖x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).mp hsq

/-- The sup norm of the logit reading of a flat vector is at most its Euclidean length. -/
theorem norm_sigmaCurry_le (x : (Σ R : V, H.Production R) → ℝ) :
    ‖(Sigma.curry x : H.ProdFun)‖ ≤ ‖WithLp.toLp 2 x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun R => ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun p => ?_
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) ⟨R, p⟩

/-- The Euclidean length of the flat reading of logits is at most `√N` times their sup norm, `N` the
number of productions. -/
theorem norm_toLp_sigmaUncurry_le (v : H.ProdFun) :
    ‖WithLp.toLp 2 (Sigma.uncurry v)‖ ≤
      Real.sqrt (Fintype.card (Σ R : V, H.Production R)) * ‖v‖ := by
  refine (norm_toLp_le_sqrt_card_mul _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
  exact (norm_le_pi_norm (v a.1) a.2).trans (norm_le_pi_norm v a.1)

end Norms

/-! ### Local estimates at a logit vector of full rank -/

section Local

variable [DecidableEq V] [DecidableEq (Σ R : V, H.Production R)] {γ : H.ProdFun}

omit [DecidableEq V] [DecidableEq (Σ R : V, H.Production R)] in
/-- Scaling a flat vector scales the quadratic form of any matrix by the square. -/
theorem dotProduct_mulVec_smul {m : Type*} [Fintype m] (A : Matrix m (Σ R : V, H.Production R) ℝ)
    (c : ℝ) (x : (Σ R : V, H.Production R) → ℝ) :
    (A *ᵥ (c • x)) ⬝ᵥ (A *ᵥ (c • x)) = c ^ 2 * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- **Coercivity near a logit vector of full rank.** If the from-zero solve is `C¹` in the logits
and the residual Jacobian at `ηtrue` kills no nonzero gauge-fixed direction, then near `ηtrue` the
gauge-fixed normal form `(J x)·(J x) + (Π x)·(Π x)`, with `J` the residual Jacobian at the nearby
logits and `Π` the gauge projector, is bounded below by a positive multiple of `x·x`, and
`(J x)·(J x)` above by a multiple of `x·x`, uniformly. -/
theorem exists_coercive_near (hW : ContDiff ℝ 1 (H.momentMap γ)) (ηtrue : H.ProdFun)
    (hrank : H.IsQuotientFullRank γ ηtrue) :
    ∃ r > 0, ∃ lam > 0, ∃ L ≥ 0, ∀ η, dist η ηtrue < r → ∀ x : (Σ R : V, H.Production R) → ℝ,
      lam * (x ⬝ᵥ x) ≤ (H.residualJacobian γ η *ᵥ x) ⬝ᵥ (H.residualJacobian γ η *ᵥ x) +
          (H.gaugeProjector *ᵥ x) ⬝ᵥ (H.gaugeProjector *ᵥ x) ∧
        (H.residualJacobian γ η *ᵥ x) ⬝ᵥ (H.residualJacobian γ η *ᵥ x) ≤ L * (x ⬝ᵥ x) := by
  -- continuity of the Jacobian
  have hJc : Continuous fun η => H.residualJacobian γ η := by
    refine continuous_matrix fun S a => ?_
    simp only [residualJacobian_apply]
    exact (continuous_apply S).comp ((hW.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  set F : H.ProdFun × ((Σ R : V, H.Production R) → ℝ) → ℝ := fun p =>
    (H.residualJacobian γ p.1 *ᵥ p.2) ⬝ᵥ (H.residualJacobian γ p.1 *ᵥ p.2) with hFdef
  set Gplus : H.ProdFun × ((Σ R : V, H.Production R) → ℝ) → ℝ := fun p =>
    F p + (H.gaugeProjector *ᵥ p.2) ⬝ᵥ (H.gaugeProjector *ᵥ p.2) with hGplusdef
  have hJx : Continuous fun p : H.ProdFun × ((Σ R : V, H.Production R) → ℝ) =>
      H.residualJacobian γ p.1 *ᵥ p.2 :=
    (hJc.comp continuous_fst).matrix_mulVec continuous_snd
  have hFc : Continuous F := hJx.dotProduct hJx
  have hPx : Continuous fun p : H.ProdFun × ((Σ R : V, H.Production R) → ℝ) =>
      H.gaugeProjector *ᵥ p.2 := continuous_const.matrix_mulVec continuous_snd
  have hGplusc : Continuous Gplus := hFc.add (hPx.dotProduct hPx)
  -- the unit sphere
  set K := {x : (Σ R : V, H.Production R) → ℝ | x ⬝ᵥ x = 1} with hKdef
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
    · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, Real.sqrt_le_one]
      have h1 : v a * v a ≤ v ⬝ᵥ v :=
        Finset.single_le_sum (f := fun b => v b * v b) (fun b _ => mul_self_nonneg (v b))
          (Finset.mem_univ a)
      rw [hv] at h1
      nlinarith
  -- positive lower bound and upper bound at `ηtrue` on the sphere
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ x ∈ K, m ≤ Gplus (ηtrue, x) := by
    rcases K.eq_empty_or_nonempty with hE | hne
    · exact ⟨1, one_pos, fun x hx => by rw [hE] at hx; exact absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hne
        (hGplusc.comp (Continuous.prodMk_right ηtrue)).continuousOn
      refine ⟨Gplus (ηtrue, x₀), ?_, fun x hx => hmin hx⟩
      have h1 := Matrix.GaussNewton.dotProduct_self_nonneg (H.residualJacobian γ ηtrue *ᵥ x₀)
      have h2 := Matrix.GaussNewton.dotProduct_self_nonneg (H.gaugeProjector *ᵥ x₀)
      rcases (add_nonneg h1 h2).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hJ0 : (H.residualJacobian γ ηtrue *ᵥ x₀) ⬝ᵥ
            (H.residualJacobian γ ηtrue *ᵥ x₀) = 0 := by linarith
        have hP0 : (H.gaugeProjector *ᵥ x₀) ⬝ᵥ (H.gaugeProjector *ᵥ x₀) = 0 := by linarith
        rw [dotProduct_self_eq_zero] at hJ0 hP0
        have hx0 := hrank x₀ ((gaugeProjector_mulVec_eq_zero_iff H x₀).mp hP0) hJ0
        rw [hx0] at hx₀
        simp [hKdef] at hx₀
  obtain ⟨M, hMK⟩ : ∃ M, ∀ x ∈ K, F (ηtrue, x) ≤ M := by
    obtain ⟨M, hM⟩ := (hKc.image (hFc.comp (Continuous.prodMk_right ηtrue))).isBounded.bddAbove
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  -- uniformity near `ηtrue`
  have hev : ∀ᶠ η in 𝓝 ηtrue, ∀ x ∈ K, m / 2 < Gplus (η, x) ∧ F (η, x) < M + 1 := by
    refine hKc.eventually_forall_of_forall_eventually fun x hx => ?_
    have h1 : ∀ᶠ p in 𝓝 (ηtrue, x), m / 2 < Gplus p :=
      continuous_const.continuousAt.eventually_lt hGplusc.continuousAt (by linarith [hmK x hx])
    have h2 : ∀ᶠ p in 𝓝 (ηtrue, x), F p < M + 1 :=
      hFc.continuousAt.eventually_lt continuous_const.continuousAt (by linarith [hMK x hx])
    exact h1.and h2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r, hr, m / 2, by linarith, max (M + 1) 0, le_max_right _ _, fun η hη x => ?_⟩
  have hball' := hball hη
  -- scale to the sphere
  by_cases hx : x = 0
  · subst hx
    simp
  have hpos : 0 < x ⬝ᵥ x := Matrix.GaussNewton.dotProduct_self_pos hx
  set c := (Real.sqrt (x ⬝ᵥ x))⁻¹ with hc
  have hc2 : c ^ 2 * (x ⬝ᵥ x) = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have huK : c • x ∈ K := by
    change (c • x) ⬝ᵥ (c • x) = 1
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hc2]
  obtain ⟨hlo, hhi⟩ := hball' (c • x) huK
  simp only [hGplusdef, hFdef, dotProduct_mulVec_smul] at hlo hhi
  have hc2pos : 0 < c ^ 2 := by
    have : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
    positivity
  have hxx : x ⬝ᵥ x = (c ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hc2)
  constructor
  · rw [hxx, ← div_eq_mul_inv, div_le_iff₀ hc2pos]
    nlinarith [hlo]
  · rw [hxx]
    have : (H.residualJacobian γ η *ᵥ x) ⬝ᵥ (H.residualJacobian γ η *ᵥ x) ≤ (M + 1) / c ^ 2 := by
      rw [le_div_iff₀ hc2pos]
      linarith
    calc _ ≤ (M + 1) / c ^ 2 := this
      _ ≤ max (M + 1) 0 * (c ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hc2pos.le)

omit [DecidableEq V] [DecidableEq (Σ R : V, H.Production R)] in
/-- **Second-order Taylor bound near a point.** If the from-zero solve is `C²` in the logits, then
for some constant `L₂ ≥ 0`, near `ηtrue`, the first-order expansion at logits `η` errs by at most
`L₂·‖η' − η‖²` at logits `η'`. -/
theorem exists_taylor_near (hW : ContDiff ℝ 2 (H.momentMap γ)) (ηtrue : H.ProdFun) :
    ∃ r > 0, ∃ L₂ ≥ 0, ∀ η η', dist η ηtrue < r → dist η' ηtrue < r →
      ‖H.momentMap γ η' - H.momentMap γ η - fderiv ℝ (H.momentMap γ) η (η' - η)‖ ≤
        L₂ * ‖η' - η‖ ^ 2 := by
  have hC1 : ContDiff ℝ 1 (fderiv ℝ (H.momentMap γ)) := hW.fderiv_right (by norm_num)
  obtain ⟨Kl, t, ht, hlip⟩ := (hC1.contDiffAt (x := ηtrue)).exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨r, hr, Kl, Kl.coe_nonneg, fun η η' hη hη' => ?_⟩
  set s := Metric.ball ηtrue r ∩ Metric.closedBall η ‖η' - η‖ with hsdef
  have hs : Convex ℝ s := (convex_ball _ _).inter (convex_closedBall _ _)
  have hηs : η ∈ s := ⟨hη, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hη's : η' ∈ s := ⟨hη', by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  have hD : Differentiable ℝ (H.momentMap γ) := hW.differentiable (by norm_num)
  have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := H.momentMap γ) (f' := fderiv ℝ (H.momentMap γ)) (φ := fderiv ℝ (H.momentMap γ) η)
    (C := Kl * ‖η' - η‖) (fun z _ => (hD z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => ?_) hηs hη's
  · refine h.trans (le_of_eq ?_)
    ring
  · have hzt : z ∈ t := hball hz.1
    have hηt : η ∈ t := hball hη
    refine (hlip.norm_sub_le hzt hηt).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ Kl.coe_nonneg
    have := hz.2
    rwa [Metric.mem_closedBall, dist_eq_norm] at this

/-- **One full Levenberg–Marquardt step near the solution is quadratic** (the core estimate). At `η
= ηtrue + v` let the gauge-fixed normal form `(J x)·(J x) + (Π x)·(Π x)` be at least `lam·(x·x)`
with `lam > 0` and `(J x)·(J x)` at most `L·(x·x)`, with `J` the residual Jacobian and `Π` the gauge
projector, and the first-order expansion of the solved charges at `η` err at `ηtrue` by at most
`L₂·‖v‖²`. Then for constants `L, L₂, K ≥ 0`, `‖v‖ ≤ 1` and damping `0 ≤ μ ≤ K·‖e_η‖`, `e_η` the
solved-charge residual for the target `Γ̄^tgt = Γ̄(ηtrue)`, the full step lands within `C·‖v‖²` of
the gauge orbit of `ηtrue`, with `C = (K·(√L·√N + L₂)·√N + √L·√|V|·L₂)/lam`, `N` the number of
productions and `|V|` that of rules. -/
theorem infDist_lmStep_le_of_near
    {ηtrue v : H.ProdFun} {lam L L₂ K μ : ℝ} (hlam : 0 < lam) (hL₂ : 0 ≤ L₂)
    (hK : 0 ≤ K)
    (hcoer : ∀ x : (Σ R : V, H.Production R) → ℝ,
      lam * (x ⬝ᵥ x) ≤ (H.residualJacobian γ (ηtrue + v) *ᵥ x) ⬝ᵥ
          (H.residualJacobian γ (ηtrue + v) *ᵥ x) +
          (H.gaugeProjector *ᵥ x) ⬝ᵥ (H.gaugeProjector *ᵥ x) ∧
        (H.residualJacobian γ (ηtrue + v) *ᵥ x) ⬝ᵥ (H.residualJacobian γ (ηtrue + v) *ᵥ x) ≤
          L * (x ⬝ᵥ x))
    (htaylor : ‖H.momentMap γ ηtrue - H.momentMap γ (ηtrue + v) -
        fderiv ℝ (H.momentMap γ) (ηtrue + v) (ηtrue - (ηtrue + v))‖ ≤
          L₂ * ‖ηtrue - (ηtrue + v)‖ ^ 2)
    (hv1 : ‖v‖ ≤ 1) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ K * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (ηtrue + v)‖) :
    Metric.infDist (H.lmStep γ (H.momentMap γ ηtrue) μ 1 (ηtrue + v))
        {η | H.IsGaugeShift ηtrue η} ≤
      (K * (Real.sqrt L * Real.sqrt (Fintype.card (Σ R : V, H.Production R)) + L₂) *
          Real.sqrt (Fintype.card (Σ R : V, H.Production R)) +
        Real.sqrt L * Real.sqrt (Fintype.card V) * L₂) / lam * ‖v‖ ^ 2 := by
  set sN := Real.sqrt (Fintype.card (Σ R : V, H.Production R)) with hsN
  set sV := Real.sqrt (Fintype.card V) with hsV
  set η := ηtrue + v with hηdef
  set J := H.residualJacobian γ η with hJdef
  set x := Sigma.uncurry v with hxdef
  set e := H.solvedChargeResidual γ (H.momentMap γ ηtrue) η with hedef
  set ρ := e - J *ᵥ x with hρdef
  have hJx : J *ᵥ x = fderiv ℝ (H.momentMap γ) η v := by
    rw [hJdef, residualJacobian_mulVec, hxdef, Sigma.curry_uncurry]
  have hsub : ηtrue - η = -v := by rw [hηdef]; abel
  have hρ : ‖ρ‖ ≤ L₂ * ‖v‖ ^ 2 := by
    have hρeq : ρ = -(H.momentMap γ ηtrue - H.momentMap γ η -
        fderiv ℝ (H.momentMap γ) η (ηtrue - η)) := by
      rw [hρdef, hJx, hsub, map_neg]
      funext S
      simp only [hedef, Pi.sub_apply, Pi.neg_apply, solvedChargeResidual_apply]
      ring
    rw [hρeq, norm_neg, hsub]
    have h := htaylor
    rwa [hsub, norm_neg] at h
  -- invertibility of the damped normal matrix at `η`
  have hrankη : ∀ w : (Σ R : V, H.Production R) → ℝ, H.IsGaugeFixed (Sigma.curry w) → J *ᵥ w = 0 →
      w = 0 := by
    intro w hw hJw
    have h := (hcoer w).1
    rw [hJw, (gaugeProjector_mulVec_eq_zero_iff H w).mpr hw] at h
    simp only [dotProduct_zero, add_zero] at h
    have hww : w ⬝ᵥ w ≤ 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    exact dotProduct_self_eq_zero.mp
      (le_antisymm hww (Matrix.GaussNewton.dotProduct_self_nonneg w))
  have hM := isUnit_det_normalMatrix J hrankη hμ0
  set M := Jᵀ * J + μ • 1 + H.gaugeProjector with hMdef
  set y := M⁻¹ *ᵥ (μ • x - Jᵀ *ᵥ ρ) with hydef
  set z := (1 + μ)⁻¹ • (H.gaugeProjector *ᵥ x) with hzdef
  have hMy : M *ᵥ y = μ • x - Jᵀ *ᵥ ρ := by
    rw [hydef, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  have hMexp : ∀ w, M *ᵥ w = Jᵀ *ᵥ (J *ᵥ w) + μ • w + H.gaugeProjector *ᵥ w := by
    intro w
    rw [hMdef, add_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec]
  have hMz : M *ᵥ z = H.gaugeProjector *ᵥ x := by
    rw [hzdef, mulVec_smul, hMexp,
      mulVec_gaugeProjector_mulVec_eq_zero J (sum_residualJacobian γ η) x, mulVec_zero,
      zero_add, gaugeProjector_mulVec_mulVec]
    rw [show μ • H.gaugeProjector *ᵥ x + H.gaugeProjector *ᵥ x =
        (1 + μ) • H.gaugeProjector *ᵥ x by rw [add_smul, one_smul, add_comm], smul_smul,
      inv_mul_cancel₀ (by linarith : (1 : ℝ) + μ ≠ 0), one_smul]
  have hsol : M⁻¹ *ᵥ (Jᵀ *ᵥ e) = x - z - y := by
    have hMs : M *ᵥ (x - z - y) = Jᵀ *ᵥ e := by
      rw [mulVec_sub, mulVec_sub, hMz, hMy, hMexp]
      have he : e = J *ᵥ x + ρ := by rw [hρdef]; abel
      rw [he, mulVec_add]
      abel
    rw [← hMs, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  -- the full step
  set c' : V → ℝ := fun R => (1 + μ)⁻¹ * ((∑ p : H.Production R, x ⟨R, p⟩) / (H.n R : ℝ)) with hc'
  have hstep : H.lmStep γ (H.momentMap γ ηtrue) μ 1 η - H.gaugeShift ηtrue c' = Sigma.curry y := by
    rw [lmStep_eq, lmDirection_eq, gaugeFixedSolve_eq, ← hJdef, ← hedef, ← hMdef, hsol]
    funext R p
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, gaugeShift_apply,
      smul_eq_mul, Sigma.curry, hzdef, hc', hηdef, hxdef]
    rw [gaugeProjector_mulVec_apply]
    simp only [Sigma.uncurry]
    ring
  have hmem : H.gaugeShift ηtrue c' ∈ {η | H.IsGaugeShift ηtrue η} := ⟨c', rfl⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  rw [dist_eq_norm, hstep]
  refine (norm_sigmaCurry_le y).trans ?_
  -- the bound on `y`
  set ny := ‖WithLp.toLp 2 y‖ with hny
  set nx := ‖WithLp.toLp 2 x‖ with hnx
  set nρ := ‖WithLp.toLp 2 ρ‖ with hnρ
  have hnx0 : 0 ≤ nx := norm_nonneg _
  have hJx' : ‖WithLp.toLp 2 (J *ᵥ x)‖ ≤ Real.sqrt L * nx :=
    norm_toLp_le_of_dotProduct_le (hcoer x).2
  have hlamy : lam * ny ≤ μ * nx + Real.sqrt L * nρ :=
    norm_normalSolve_le_of_coercive J H.gaugeProjector hμ0 (by rw [← hMdef, hMy])
      (by rw [dotProduct_gaugeProjector_mulVec]; exact (hcoer y).1) (hcoer y).2
  -- the sizes of `x`, `ρ` and `μ` in terms of `‖v‖`
  have hxv : nx ≤ sN * ‖v‖ := norm_toLp_sigmaUncurry_le v
  have hρv : nρ ≤ sV * (L₂ * ‖v‖ ^ 2) :=
    (norm_toLp_le_sqrt_card_mul ρ).trans (mul_le_mul_of_nonneg_left hρ (Real.sqrt_nonneg _))
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hvv : ‖v‖ ^ 2 ≤ ‖v‖ := by nlinarith
  have he : ‖e‖ ≤ (Real.sqrt L * sN + L₂) * ‖v‖ := by
    have hesplit : e = J *ᵥ x + ρ := by rw [hρdef]; abel
    rw [hesplit]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖J *ᵥ x‖ ≤ Real.sqrt L * (sN * ‖v‖) :=
      (norm_le_norm_toLp _).trans (hJx'.trans
        (mul_le_mul_of_nonneg_left hxv (Real.sqrt_nonneg _)))
    have h2 : ‖ρ‖ ≤ L₂ * ‖v‖ := hρ.trans (mul_le_mul_of_nonneg_left hvv hL₂)
    nlinarith
  have hμv : μ ≤ K * ((Real.sqrt L * sN + L₂) * ‖v‖) :=
    hμ.trans (mul_le_mul_of_nonneg_left he hK)
  have hsL := Real.sqrt_nonneg L
  have hsN0 : 0 ≤ sN := Real.sqrt_nonneg _
  have hsV0 : 0 ≤ sV := Real.sqrt_nonneg _
  have hfinal : lam * ny ≤ (K * (Real.sqrt L * sN + L₂) * sN + Real.sqrt L * sV * L₂) *
      ‖v‖ ^ 2 := by
    have h1 : μ * nx ≤ K * ((Real.sqrt L * sN + L₂) * ‖v‖) * (sN * ‖v‖) :=
      mul_le_mul hμv hxv hnx0 (mul_nonneg hK (mul_nonneg (by positivity) hv0))
    have h2 : Real.sqrt L * nρ ≤ Real.sqrt L * (sV * (L₂ * ‖v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hρv hsL
    calc lam * ny ≤ μ * nx + Real.sqrt L * nρ := hlamy
      _ ≤ K * ((Real.sqrt L * sN + L₂) * ‖v‖) * (sN * ‖v‖) +
          Real.sqrt L * (sV * (L₂ * ‖v‖ ^ 2)) := add_le_add h1 h2
      _ = (K * (Real.sqrt L * sN + L₂) * sN + Real.sqrt L * sV * L₂) * ‖v‖ ^ 2 := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
  linarith

/-- **Quadratic contraction towards the gauge orbit.** If the solved charges are `C²` in the logits
and the residual Jacobian at `ηtrue` has full column rank on the gauge quotient, then for every `K ≥
0` there are `r > 0` and `C ≥ 0` such that from every logit vector within `r` of the gauge orbit of
`ηtrue`, the full Levenberg–Marquardt step (target `Γ̄(ηtrue)`) with any damping `0 ≤ μ ≤ K·‖e_η‖`,
`e_η` the solved-charge residual, lands within `C·d²` of the orbit, `d` the current distance. -/
theorem exists_infDist_lmStep_quadratic (hW : ContDiff ℝ 2 (H.momentMap γ))
    (ηtrue : H.ProdFun)
    (hrank : H.IsQuotientFullRank γ ηtrue) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r > 0, ∃ C ≥ 0, ∀ η, Metric.infDist η {η | H.IsGaugeShift ηtrue η} < r →
      ∀ μ, 0 ≤ μ → μ ≤ K * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ →
        Metric.infDist (H.lmStep γ (H.momentMap γ ηtrue) μ 1 η) {η | H.IsGaugeShift ηtrue η} ≤
          C * Metric.infDist η {η | H.IsGaugeShift ηtrue η} ^ 2 := by
  obtain ⟨r₁, hr₁, lam, hlam, L, hL, hco⟩ :=
    exists_coercive_near (hW.of_le (by norm_num)) ηtrue hrank
  obtain ⟨r₂, hr₂, L₂, hL₂, hta⟩ := exists_taylor_near hW ηtrue
  refine ⟨min (min r₁ r₂) 1, lt_min (lt_min hr₁ hr₂) one_pos,
    (K * (Real.sqrt L * Real.sqrt (Fintype.card (Σ R : V, H.Production R)) + L₂) *
          Real.sqrt (Fintype.card (Σ R : V, H.Production R)) +
        Real.sqrt L * Real.sqrt (Fintype.card V) * L₂) / lam, by positivity,
    fun η hη μ hμ0 hμ => ?_⟩
  obtain ⟨o, ⟨c, rfl⟩, hd⟩ := exists_mem_gaugeOrbit_infDist_eq (ηtrue := ηtrue) η
  set v := η - H.gaugeShift ηtrue c with hvdef
  have hηeq : η = H.gaugeShift (ηtrue + v) c := by
    funext R p
    simp [hvdef]
    ring
  have hdv : Metric.infDist η {η | H.IsGaugeShift ηtrue η} = ‖v‖ := by
    rw [hd, dist_eq_norm]
  have hvr : ‖v‖ < min (min r₁ r₂) 1 := by rw [← hdv]; exact hη
  have hdist : dist (ηtrue + v) ηtrue < min (min r₁ r₂) 1 := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hvr
  have h₁ : dist (ηtrue + v) ηtrue < r₁ :=
    lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ : dist (ηtrue + v) ηtrue < r₂ :=
    lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _))
  have h₂' : dist ηtrue ηtrue < r₂ := by rw [dist_self]; exact hr₂
  have hv1 : ‖v‖ ≤ 1 := (lt_of_lt_of_le hvr (min_le_right _ _)).le
  have hμ' : μ ≤ K * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (ηtrue + v)‖ := by
    rw [hηeq, solvedChargeResidual_gaugeShift] at hμ
    exact hμ
  rw [hdv]
  conv_lhs => rw [hηeq, lmStep_gaugeShift, infDist_gaugeShift]
  exact infDist_lmStep_le_of_near hlam hL₂ hK (hco (ηtrue + v) h₁)
    (hta (ηtrue + v) ηtrue h₂ h₂') hv1 hμ0 hμ'

/-- **The iteration stays near the orbit and contracts.** Under a quadratic step estimate valid
within `r` of the gauge orbit of `ηtrue` (for a constant `C ≥ 0`, the full step with damping in
`[0, K·‖e‖]` lands within `C·d²` of the orbit, `d` the distance before it and `e` the solved-charge
residual for the target `Γ̄(ηtrue)`), a radius `r' ≤ r` with `C·r' ≤ 1/2`, a damping rule within
`[0, K·‖e‖]` and a gain `β ∈ (0, 1]`, the iteration started within `r'` of the orbit stays there,
and its distances `d_t` to the orbit satisfy at every round `d_{t+1} ≤ (1 − β)·d_t + β·C·d_t²` and
`d_{t+1} ≤ (1 − β/2)·d_t`. -/
theorem lmIter_infDist_bounds {ηtrue : H.ProdFun} {K r C r' : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ η, Metric.infDist η {η | H.IsGaugeShift ηtrue η} < r →
      ∀ μ, 0 ≤ μ → μ ≤ K * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ →
        Metric.infDist (H.lmStep γ (H.momentMap γ ηtrue) μ 1 η) {η | H.IsGaugeShift ηtrue η} ≤
          C * Metric.infDist η {η | H.IsGaugeShift ηtrue η} ^ 2)
    (hr'r : r' ≤ r) (hCr' : C * r' ≤ 1 / 2) {damp : ℕ → H.ProdFun → ℝ}
    (hdamp : ∀ t η, 0 ≤ damp t η ∧
      damp t η ≤ K * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {η₀ : H.ProdFun}
    (hη₀ : Metric.infDist η₀ {η | H.IsGaugeShift ηtrue η} < r') (t : ℕ) :
    Metric.infDist (H.lmIter γ (H.momentMap γ ηtrue) damp β η₀ t)
        {η | H.IsGaugeShift ηtrue η} < r' ∧
      Metric.infDist (H.lmIter γ (H.momentMap γ ηtrue) damp β η₀ (t + 1))
          {η | H.IsGaugeShift ηtrue η} ≤
        (1 - β) * Metric.infDist (H.lmIter γ (H.momentMap γ ηtrue) damp β η₀ t)
            {η | H.IsGaugeShift ηtrue η} +
          β * C * Metric.infDist (H.lmIter γ (H.momentMap γ ηtrue) damp β η₀ t)
            {η | H.IsGaugeShift ηtrue η} ^ 2 ∧
      Metric.infDist (H.lmIter γ (H.momentMap γ ηtrue) damp β η₀ (t + 1))
          {η | H.IsGaugeShift ηtrue η} ≤
        (1 - β / 2) * Metric.infDist (H.lmIter γ (H.momentMap γ ηtrue) damp β η₀ t)
            {η | H.IsGaugeShift ηtrue η} := by
  set O := {η | H.IsGaugeShift ηtrue η} with hO
  set ζ := H.lmIter γ (H.momentMap γ ηtrue) damp β η₀ with hζ
  have one_round : ∀ t, Metric.infDist (ζ t) O < r' →
      Metric.infDist (ζ (t + 1)) O ≤
          (1 - β) * Metric.infDist (ζ t) O + β * C * Metric.infDist (ζ t) O ^ 2 ∧
        Metric.infDist (ζ (t + 1)) O ≤ (1 - β / 2) * Metric.infDist (ζ t) O := by
    intro t ht
    have hd0 : 0 ≤ Metric.infDist (ζ t) O := Metric.infDist_nonneg
    have h1 : Metric.infDist (ζ (t + 1)) O ≤
        (1 - β) * Metric.infDist (ζ t) O + β * C * Metric.infDist (ζ t) O ^ 2 := by
      rw [hζ, lmIter_succ, lmStep_eq_convex, ← hζ]
      refine (infDist_convex_le hβ0.le hβ1 _ _).trans ?_
      have h := hstep (ζ t) (lt_of_lt_of_le ht hr'r) (damp t (ζ t)) (hdamp t (ζ t)).1
        (hdamp t (ζ t)).2
      nlinarith
    refine ⟨h1, h1.trans ?_⟩
    have hCd : C * Metric.infDist (ζ t) O ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left ht.le hC).trans hCr'
    nlinarith [mul_le_mul_of_nonneg_left hCd (mul_nonneg hβ0.le hd0)]
  have hall : ∀ t, Metric.infDist (ζ t) O < r' := by
    intro t
    induction t with
    | zero => exact hη₀
    | succ t ih =>
      have h := (one_round t ih).2
      have hd0 : 0 ≤ Metric.infDist (ζ t) O := Metric.infDist_nonneg
      nlinarith
  exact ⟨hall t, one_round t (hall t)⟩

/-- A nonnegative sequence contracting by a fixed factor `q ∈ [0, 1)` tends to `0`. -/
theorem tendsto_zero_of_contract {d : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hd0 : ∀ t, 0 ≤ d t) (hstep : ∀ t, d (t + 1) ≤ q * d t) : Tendsto d atTop (𝓝 0) := by
  have hle : ∀ t, d t ≤ q ^ t * d 0 := Real.contract_le_pow hq0 hstep
  have hlim : Tendsto (fun t => q ^ t * d 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (d 0)
  exact squeeze_zero hd0 hle hlim

end Local

/-! ### The admissible grammar, on either arm -/

section Accepted

variable [DecidableEq V]

/-- **Local convergence of the second-order iterations at an admissible grammar**, on either arm
(the priced skeleton `G.cutIf cut`), about logits `ηtrue` at which the residual Jacobian
has full column rank on the gauge quotient, with target `Γ̄^tgt = Γ̄(ηtrue)`. For every gain
`α ∈ (0, 1]` and damping constant `K ≥ 0` there is an open, gauge-invariant set `U ∋ ηtrue` such
that from every start in `U`, with `d_t` the sup-norm distance of the `t`-th iterate to the gauge
orbit of `ηtrue`:

* the undamped Gauss–Newton iteration (gain one) has `d_t → 0` and `d_{t+1} ≤ C·d_t²`;
* every Levenberg–Marquardt iteration (gain one) with damping `0 ≤ μ_t ≤ K·‖e_{η_t}‖` has
  `d_t → 0` and `d_{t+1} ≤ e_t·d_t` with `e_t → 0`;
* the undamped iteration with gain `α` has `d_t → 0` and, for every `ε > 0`, eventually
  `d_{t+1} ≤ (1 − α + ε)·d_t`;
* every iterate of every damping rule and gain prices safely: the solved charges at its shares are
  a fixed point and the drawn rows are proper, strictly positive and subcritical. -/
theorem cutIf_lmIter_localConvergence (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun)
    (hrank : (G.cutIf cut).IsQuotientFullRank γ ηtrue) (α K : ℝ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hK : 0 ≤ K) :
    ∃ U : Set G.ProdFun, IsOpen U ∧ ηtrue ∈ U ∧
      (∀ η c, η ∈ U → (G.cutIf cut).gaugeShift η c ∈ U) ∧
      ∀ η₀ ∈ U,
        (Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) 1 η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηtrue η}) atTop (𝓝 0) ∧
          ∃ C : ℝ, ∀ t, Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) 1 η₀ (t + 1))
              {η | (G.cutIf cut).IsGaugeShift ηtrue η} ≤
            C * Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηtrue η} ^ 2) ∧
        (∀ damp : ℕ → G.ProdFun → ℝ, (∀ t η, 0 ≤ damp t η ∧
            damp t η ≤ K * ‖(G.cutIf cut).solvedChargeResidual γ
              ((G.cutIf cut).momentMap γ ηtrue) η‖) →
          Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηtrue η}) atTop (𝓝 0) ∧
          ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ t, Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ (t + 1))
              {η | (G.cutIf cut).IsGaugeShift ηtrue η} ≤
            e t * Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηtrue η}) ∧
        (Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
            ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) α η₀ t)
            {η | (G.cutIf cut).IsGaugeShift ηtrue η}) atTop (𝓝 0) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) α η₀ (t + 1))
              {η | (G.cutIf cut).IsGaugeShift ηtrue η} ≤
            (1 - α + ε) * Metric.infDist ((G.cutIf cut).lmIter γ
              ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) α η₀ t)
              {η | (G.cutIf cut).IsGaugeShift ηtrue η}) ∧
        ∀ (damp : ℕ → G.ProdFun → ℝ) (α' : ℝ) (t : ℕ),
          (G.cutIf cut).IsNonnegFixedPoint γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))
              ((G.cutIf cut).chargedLfp γ
                ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                  ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))) ∧
            G.IsProperLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))) ∧
            G.IsPositiveLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))) ∧
            G.IsSubcriticalLaw (G.drawnChart cut γ
              ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
                ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t))) := by
  have hW : ContDiff ℝ 2 ((G.cutIf cut).momentMap γ) :=
    contDiff_momentMap_cutIf hadm cut
  obtain ⟨r, hr, C, hC, hstep⟩ :=
    exists_infDist_lmStep_quadratic (H := G.cutIf cut) hW ηtrue hrank hK
  set O := {η | (G.cutIf cut).IsGaugeShift ηtrue η} with hO
  set r' := min r (1 / (2 * C + 2)) with hr'def
  have hr' : 0 < r' := lt_min hr (by positivity)
  have hr'r : r' ≤ r := min_le_left _ _
  have hCr' : C * r' ≤ 1 / 2 := by
    have h1 : r' ≤ 1 / (2 * C + 2) := min_le_right _ _
    have h2 : C * r' ≤ C * (1 / (2 * C + 2)) := mul_le_mul_of_nonneg_left h1 hC
    refine h2.trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hzero : ∀ (t : ℕ) (η : G.ProdFun), 0 ≤ (fun (_ : ℕ) (_ : G.ProdFun) => (0 : ℝ)) t η ∧
      (fun (_ : ℕ) (_ : G.ProdFun) =>
          (0 : ℝ)) t η ≤ K * ‖(G.cutIf cut).solvedChargeResidual γ
        ((G.cutIf cut).momentMap γ ηtrue) η‖ :=
    fun _ _ => ⟨le_refl 0, mul_nonneg hK (norm_nonneg _)⟩
  refine ⟨{η | Metric.infDist η O < r'}, isOpen_lt (Metric.continuous_infDist_pt _)
    continuous_const, ?_, fun η c hη => ?_, fun η₀ hη₀ => ?_⟩
  · have h0 : Metric.infDist ηtrue O = 0 :=
      Metric.infDist_zero_of_mem (mem_gaugeOrbit_self (G.cutIf cut) ηtrue)
    change Metric.infDist ηtrue O < r'
    rw [h0]
    exact hr'
  · exact lt_of_eq_of_lt
      (infDist_gaugeShift (H := G.cutIf cut) (ηtrue := ηtrue) η c) hη
  have hη₀' : Metric.infDist η₀ O < r' := hη₀
  -- convergence from the contraction
  have hconv : ∀ (damp : ℕ → G.ProdFun → ℝ), (∀ t η, 0 ≤ damp t η ∧
      damp t η ≤ K * ‖(G.cutIf cut).solvedChargeResidual γ
        ((G.cutIf cut).momentMap γ ηtrue) η‖) → ∀ β : ℝ, 0 < β → β ≤ 1 →
      Tendsto (fun t => Metric.infDist ((G.cutIf cut).lmIter γ
        ((G.cutIf cut).momentMap γ ηtrue) damp β η₀ t) O) atTop (𝓝 0) := by
    intro damp hdamp β hβ0 hβ1
    exact tendsto_zero_of_contract (q := 1 - β / 2) (by linarith) (by linarith)
      (fun t => Metric.infDist_nonneg)
      (fun t => (lmIter_infDist_bounds hC hstep hr'r hCr' hdamp hβ0 hβ1 hη₀' t).2.2)
  refine ⟨⟨hconv _ hzero 1 one_pos le_rfl, C, fun t => ?_⟩, fun damp hdamp => ?_, ?_, ?_⟩
  · -- Gauss–Newton: quadratic
    have h := (lmIter_infDist_bounds (damp := fun _ _ => 0) hC hstep hr'r hCr' hzero one_pos
      le_rfl hη₀' t).2.1
    rw [sub_self, zero_mul, zero_add, one_mul] at h
    exact h
  · -- Levenberg–Marquardt: superlinear
    refine ⟨hconv damp hdamp 1 one_pos le_rfl, fun t => C * Metric.infDist
      ((G.cutIf cut).lmIter γ ((G.cutIf cut).momentMap γ ηtrue) damp 1 η₀ t) O,
      ?_, fun t => ?_⟩
    · simpa using (hconv damp hdamp 1 one_pos le_rfl).const_mul C
    · have h := (lmIter_infDist_bounds hC hstep hr'r hCr' hdamp one_pos le_rfl hη₀' t).2.1
      rw [sub_self, zero_mul, zero_add, one_mul] at h
      refine h.trans (le_of_eq ?_)
      ring
  · -- gain `α`: linear with factor `1 − α`
    refine ⟨hconv _ hzero α hα0 hα1, fun ε hε => ?_⟩
    have hlim := hconv _ hzero α hα0 hα1
    have hpos : 0 < ε / (α * C + 1) := div_pos hε (by positivity)
    filter_upwards [(tendsto_order.1 hlim).2 _ hpos] with t ht
    have h := (lmIter_infDist_bounds (damp := fun _ _ => 0) hC hstep hr'r hCr' hzero hα0 hα1
      hη₀' t).2.1
    have hd0 : 0 ≤ Metric.infDist ((G.cutIf cut).lmIter γ
        ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) α η₀ t) O :=
      Metric.infDist_nonneg
    have hαC : α * C * Metric.infDist ((G.cutIf cut).lmIter γ
        ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) α η₀ t) O ≤ ε := by
      have h1 : α * C * Metric.infDist ((G.cutIf cut).lmIter γ
          ((G.cutIf cut).momentMap γ ηtrue) (fun _ _ => 0) α η₀ t) O ≤
          α * C * (ε / (α * C + 1)) :=
        mul_le_mul_of_nonneg_left ht.le (by positivity)
      refine h1.trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hαC hd0]
  · -- safety of every iterate
    intro damp α' t
    have hm : G.IsShareVector ((G.cutIf cut).softmaxShare ((G.cutIf cut).lmIter γ
        ((G.cutIf cut).momentMap γ ηtrue) damp α' η₀ t)) :=
      ⟨(G.cutIf cut).softmaxShare_pos _,
        (G.cutIf cut).softmaxShare_isShareNormalized _⟩
    exact ⟨ChargedLfp.isNonnegFixedPoint_chargedLfp
        hadm.charge_pos
      ((G.cutIf cut).softmaxShare_pos _) (G.cutIf_productive cut hadm.productive),
      drawnChart_safe hadm cut hm⟩

/-- The residual Jacobian is continuous in the logits where the from-zero solve is `C¹`. -/
theorem continuous_residualJacobian {V : Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} [DecidableEq ((R : V) × H.Production R)]
    {γ : H.ProdFun} (hW : ContDiff ℝ (1 : WithTop ℕ∞) (H.momentMap γ)) : Continuous fun η ↦
    H.residualJacobian
    γ η := by
  refine continuous_matrix fun S a => ?_
  simp only [residualJacobian_apply]
  exact (continuous_apply S).comp ((hW.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- The gauge-fixed vectors are closed. -/
theorem isClosed_isGaugeFixed {V : Type*} [Fintype V] {H : PricedGrammars.Skeleton V}
:
    IsClosed {v | H.IsGaugeFixed v} := by
  have : {v : H.ProdFun | H.IsGaugeFixed v} = ⋂ R, {v : H.ProdFun | ∑ p : H.Production R, v R p = 0}
      := by
    ext v
    rw [Set.mem_iInter]
    rfl
  rw [this]
  refine isClosed_iInter fun R => isClosed_eq ?_ continuous_const
  fun_prop

/-- **Radii for the iterations.** For a nonnegative function `Φ` continuous at `x₀` with
`Φ(x₀) = 0`, constants `ρ, β > 0`, `A, K_E, B, M ≥ 0`, there are radii `0 < r₁` and `0 < r < ρ`
with: within `r`, `dist + (A + K_E)·Φ < ρ` and `B·Φ ≤ β`; within `r₁`, `dist + A·Φ·M < r` and
`B·Φ ≤ β`. -/
theorem exists_radii {X : Type*} [PseudoMetricSpace X] {Φ : X → ℝ} {x₀ : X}
    (hΦ0 : ∀ (x : X), (0 : ℝ) ≤ Φ x) (hΦc : ContinuousAt Φ x₀) (hΦx : Φ x₀ = (0 : ℝ))
    {ρ A KE B β M : ℝ} (hρ : (0 : ℝ) < ρ) (hA : (0 : ℝ) ≤ A) (hKE : (0 : ℝ) ≤ KE) (hB : (0 : ℝ) ≤ B)
    (hβ : (0 : ℝ) < β) (hM : (0 : ℝ) ≤ M) : ∃ r > (0 : ℝ), r < ρ ∧ ∃ r₁ > (0 : ℝ), (∀ (x : X),
    Dist.dist x x₀ < r → Dist.dist x x₀ + (A + KE) * Φ x < ρ ∧ B * Φ x ≤ β) ∧ ∀ (x : X), Dist.dist x
    x₀ < r₁ → Dist.dist x x₀ + A * Φ x * M < r ∧ B * Φ x ≤ β := by
  set φ := min (β / (B + 1)) (ρ / (2 * (A + KE) + 2)) with hφ
  have hφ0 : 0 < φ := lt_min (by positivity) (by positivity)
  have hsmall : ∀ y, 0 ≤ y → y < φ → B * y ≤ β := fun y hy0 hy => by
    have h1 : y ≤ β / (B + 1) := hy.le.trans (min_le_left _ _)
    have : B * y ≤ B * (β / (B + 1)) := mul_le_mul_of_nonneg_left h1 hB
    refine this.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp hΦc φ hφ0
  set r := min δ₁ (ρ / 2) with hr
  have hr0 : 0 < r := lt_min hδ₁ (by positivity)
  have hrρ : r < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hΦr : ∀ x, dist x x₀ < r → Φ x < φ := fun x hx => by
    have := h₁ (lt_of_lt_of_le hx (min_le_left _ _))
    rw [Real.dist_eq, hΦx, sub_zero, abs_of_nonneg (hΦ0 x)] at this
    exact this
  set φ₂ := min φ (r / (2 * A * M + 2)) with hφ₂
  have hφ₂0 : 0 < φ₂ := lt_min hφ0 (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp hΦc φ₂ hφ₂0
  refine ⟨r, hr0, hrρ, min δ₂ (r / 2), lt_min hδ₂ (by positivity), fun x hx => ?_,
    fun x hx => ?_⟩
  · have hΦx' := hΦr x hx
    refine ⟨?_, hsmall _ (hΦ0 x) hΦx'⟩
    have h1 : Φ x ≤ ρ / (2 * (A + KE) + 2) := hΦx'.le.trans (min_le_right _ _)
    have h2 : (A + KE) * Φ x ≤ (A + KE) * (ρ / (2 * (A + KE) + 2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (A + KE) * (ρ / (2 * (A + KE) + 2)) < ρ / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : dist x x₀ < ρ / 2 := lt_of_lt_of_le hx (min_le_right _ _)
    linarith
  · have hΦx' : Φ x < φ₂ := by
      have := h₂ (lt_of_lt_of_le hx (min_le_left _ _))
      rw [Real.dist_eq, hΦx, sub_zero, abs_of_nonneg (hΦ0 x)] at this
      exact this
    refine ⟨?_, hsmall _ (hΦ0 x) (lt_of_lt_of_le hΦx' (min_le_left _ _))⟩
    have h1 : Φ x ≤ r / (2 * A * M + 2) := hΦx'.le.trans (min_le_right _ _)
    have h2 : A * Φ x * M ≤ A * (r / (2 * A * M + 2)) * M := by gcongr
    have h3 : A * (r / (2 * A * M + 2)) * M < r / 2 := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hA hM]
    have h4 : dist x x₀ < r / 2 := lt_of_lt_of_le hx (min_le_right _ _)
    linarith

/-- A Levenberg–Marquardt step at zero residual does not move, at every damping and gain. -/
theorem lmStep_of_solvedChargeResidual_eq_zero {V : Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} [DecidableEq ((R : V) × H.Production R)]
    [DecidableEq V] (γ : H.ProdFun) (Estar : V → ℝ) (μ α : ℝ) {η : H.ProdFun}
    (h : H.solvedChargeResidual γ Estar η = (0 : V → ℝ)) : H.lmStep γ Estar μ α η = η := by
  rw [lmStep_eq, lmDirection_eq, gaugeFixedSolve_eq, h, Matrix.mulVec_zero, Matrix.mulVec_zero]
  funext R p
  simp

/-- **A Levenberg–Marquardt step with gain one is gauge-fixed** where the damping is positive at
nonzero residual. -/
theorem isGaugeFixed_lmStep_sub {V : Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} [DecidableEq V]
    [DecidableEq ((R : V) × H.Production R)] {γ : H.ProdFun}
    (Estar : V → ℝ) {μ : ℝ} (η : H.ProdFun)
    (hμ : H.solvedChargeResidual γ Estar η ≠ (0 : V → ℝ) → (0 : ℝ)
        < μ) : H.IsGaugeFixed (H.lmStep γ Estar
    μ (1 : ℝ) η - η) := by
  by_cases he : H.solvedChargeResidual γ Estar η = 0
  · rw [lmStep_of_solvedChargeResidual_eq_zero γ Estar μ 1 he, sub_self]
    intro R
    simp
  · set J := H.residualJacobian γ η with hJdef
    obtain ⟨hPi, -⟩ := normalSolve_spec J (sum_residualJacobian γ η) (hμ he).le
      (isUnit_det_normalMatrix_of_pos J (hμ he))
      (gaugeProjector_mulVec_transpose_mulVec J (sum_residualJacobian γ η)
        (H.solvedChargeResidual γ Estar η))
    have hgf := (gaugeProjector_mulVec_eq_zero_iff H _).mp hPi
    rw [lmStep_eq, lmDirection_eq, gaugeFixedSolve_eq, one_smul, add_sub_cancel_left]
    intro R
    have := hgf R
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_eq_zero]
    exact this

/-- **Uniform injectivity near a point.** A continuous family of real matrices that is injective at
`x₀` is uniformly injective near `x₀`: for some `lam > 0`, `lam·(β·β) ≤ (C x β)·(C x β)` for every
`β` and every `x` near `x₀`. -/
theorem eventually_coercive {X : Type*} [TopologicalSpace X] {m : Type*} {ι : Type*} [Fintype m]
    [Fintype ι] {C : X → Matrix m ι ℝ} (hC : Continuous C) {x₀ : X}
    (hinj : ∀ (β : ι → ℝ), (C x₀).mulVec β = (0 : m → ℝ) → β = (0 : ι → ℝ)) : ∃ lam > (0 : ℝ), ∀ᶠ (x
    : X) in nhds x₀, ∀ (β : ι → ℝ), lam * β ⬝ᵥ β ≤ (C x).mulVec β ⬝ᵥ (C x).mulVec β := by
  set F : X × (ι → ℝ) → ℝ := fun p => (C p.1 *ᵥ p.2) ⬝ᵥ (C p.1 *ᵥ p.2) with hFdef
  have hCx : Continuous fun p : X × (ι → ℝ) => C p.1 *ᵥ p.2 :=
    (hC.comp continuous_fst).matrix_mulVec continuous_snd
  have hF : Continuous F := hCx.dotProduct hCx
  set K := {β : ι → ℝ | β ⬝ᵥ β = 1} with hKdef
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
    · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, Real.sqrt_le_one]
      have h1 : v a * v a ≤ v ⬝ᵥ v :=
        Finset.single_le_sum (f := fun b => v b * v b) (fun b _ => mul_self_nonneg (v b))
          (Finset.mem_univ a)
      rw [hv] at h1
      nlinarith
  obtain ⟨m0, hm0, hmK⟩ : ∃ m0 > 0, ∀ β ∈ K, m0 ≤ F (x₀, β) := by
    rcases K.eq_empty_or_nonempty with hE | hne
    · exact ⟨1, one_pos, fun x hx => by rw [hE] at hx; exact absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨β₀, hβ₀, hmin⟩ := hKc.exists_isMinOn hne
        (hF.comp (Continuous.prodMk_right x₀)).continuousOn
      refine ⟨F (x₀, β₀), ?_, fun β hβ => hmin hβ⟩
      rcases (Matrix.GaussNewton.dotProduct_self_nonneg (C x₀ *ᵥ β₀)).lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 := hinj β₀ (dotProduct_self_eq_zero.mp h.symm)
        rw [h0] at hβ₀
        simp [hKdef] at hβ₀
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ β ∈ K, m0 / 2 < F (x, β) := by
    refine hKc.eventually_forall_of_forall_eventually fun β hβ => ?_
    exact hF.continuousAt.eventually (lt_mem_nhds (by linarith [hmK β hβ]))
  refine ⟨m0 / 2, by linarith, hev.mono fun x hx β => ?_⟩
  by_cases hβ : β = 0
  · subst hβ
    simp
  have hpos : 0 < β ⬝ᵥ β := Matrix.GaussNewton.dotProduct_self_pos hβ
  set c := (Real.sqrt (β ⬝ᵥ β))⁻¹ with hc
  have hc2 : c ^ 2 * (β ⬝ᵥ β) = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have huK : c • β ∈ K := by
    change (c • β) ⬝ᵥ (c • β) = 1
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hc2]
  have h := hx (c • β) huK
  simp only [hFdef, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
  have hc2pos : 0 < c ^ 2 := by
    have : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
    positivity
  have hββ : β ⬝ᵥ β = (c ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hc2)
  rw [hββ, ← div_eq_mul_inv, div_le_iff₀ hc2pos]
  nlinarith [h]

/-- **Steps bounded by a contracting potential converge.** In a complete normed space, for a
nonnegative potential `Φ` and constants `A, B ≥ 0`, let a sequence satisfy, while it stays within
`r` of `xs`, `‖x_{t+1} − x_t‖ ≤ A·Φ(x_t)` and `Φ(x_{t+1}) ≤ q·Φ(x_t) + B·Φ(x_t)²` (`0 ≤ q < 1`), and
let the start be close enough: `B·Φ(x₀) ≤ (1 − q)/2` and `dist(x₀, xs) + A·Φ(x₀)·2/(1 − q) < r`.
Then the sequence stays within `r`, the potential contracts by `(1 + q)/2` at every step, and the
sequence converges to a limit `xl` with `‖x_t − xl‖ ≤ A·Φ(x_t)·2/(1 − q)`. -/
theorem exists_limit_of_step_bounds {X : Type*} [NormedAddCommGroup X] [CompleteSpace X] {Φ : X → ℝ}
    (hΦ0 : ∀ (x : X), (0 : ℝ) ≤ Φ x) {x : ℕ → X} {xs : X} {r A B q : ℝ} (hA : (0 : ℝ) ≤ A)
    (hB : (0 : ℝ) ≤ B) (hq0 : (0 : ℝ) ≤ q) (hq1 : q < (1 : ℝ))
    (hstep : ∀ (t : ℕ), Dist.dist (x t) xs < r → ‖x (t + (1 : ℕ)) - x t‖ ≤ A * Φ (x t) ∧ Φ (x (t +
    (1 : ℕ))) ≤ q * Φ (x t) + B * Φ (x t) ^ (2 : ℕ))
    (hsmall : B * Φ (x (0 : ℕ)) ≤ ((1 : ℝ) - q) / (2 : ℝ))
    (hstart : Dist.dist (x (0 : ℕ)) xs + A * Φ (x (0 : ℕ)) * ((2 : ℝ) / ((1 : ℝ) - q)) < r) : (∀ (t
    : ℕ), Dist.dist (x t) xs < r) ∧ (∀ (t : ℕ), Φ (x (t + (1 : ℕ))) ≤ ((1 : ℝ) + q) / (2 : ℝ) * Φ (x
    t)) ∧ ∃ xl, Filter.Tendsto x Filter.atTop (nhds xl) ∧ ∀ (t : ℕ), ‖x t - xl‖ ≤ A * Φ (x t) * ((2
    : ℝ) / ((1 : ℝ) - q)) := by
  set ρ := (1 + q) / 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have h1ρ : 1 / (1 - ρ) = 2 / (1 - q) := by
    rw [hρ]
    field_simp
    ring
  set Φ₀ := Φ (x 0) with hΦ₀
  have hΦ₀0 : 0 ≤ Φ₀ := hΦ0 _
  -- the invariant
  have hinv : ∀ t, dist (x t) xs ≤ dist (x 0) xs + A * Φ₀ * ((1 - ρ ^ t) / (1 - ρ)) ∧
      Φ (x t) ≤ ρ ^ t * Φ₀ := by
    intro t
    induction t with
    | zero => exact ⟨by simp, by simp [hΦ₀]⟩
    | succ t ih =>
      obtain ⟨hd, hΦ⟩ := ih
      have hρt : ρ ^ t ≤ 1 := pow_le_one₀ hρ0 hρ1.le
      have hfrac : (1 - ρ ^ t) / (1 - ρ) ≤ 1 / (1 - ρ) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 t]) (by linarith)
      have hr : dist (x t) xs < r := by
        refine lt_of_le_of_lt hd (lt_of_le_of_lt ?_ hstart)
        rw [← h1ρ]
        gcongr
      obtain ⟨hs1, hs2⟩ := hstep t hr
      have hΦt0 := hΦ0 (x t)
      have hΦle : Φ (x t) ≤ Φ₀ := hΦ.trans (by nlinarith)
      have hBΦ : B * Φ (x t) ≤ (1 - q) / 2 := (mul_le_mul_of_nonneg_left hΦle hB).trans hsmall
      have hnext : Φ (x (t + 1)) ≤ ρ * Φ (x t) := by
        have : q * Φ (x t) + B * Φ (x t) ^ 2 ≤ ρ * Φ (x t) := by
          rw [hρ, sq]
          nlinarith
        exact hs2.trans this
      constructor
      · calc dist (x (t + 1)) xs ≤ dist (x (t + 1)) (x t) + dist (x t) xs := dist_triangle _ _ _
          _ ≤ A * Φ (x t) + (dist (x 0) xs + A * Φ₀ * ((1 - ρ ^ t) / (1 - ρ))) := by
              rw [dist_eq_norm]
              exact add_le_add hs1 hd
          _ ≤ A * (ρ ^ t * Φ₀) + (dist (x 0) xs + A * Φ₀ * ((1 - ρ ^ t) / (1 - ρ))) := by
              gcongr
          _ = dist (x 0) xs + A * Φ₀ * ((1 - ρ ^ (t + 1)) / (1 - ρ)) := by
              have : (1 - ρ) ≠ 0 := by linarith
              field_simp
              ring
      · calc Φ (x (t + 1)) ≤ ρ * Φ (x t) := hnext
          _ ≤ ρ * (ρ ^ t * Φ₀) := mul_le_mul_of_nonneg_left hΦ hρ0
          _ = ρ ^ (t + 1) * Φ₀ := by ring
  have hin : ∀ t, dist (x t) xs < r := by
    intro t
    have hd := (hinv t).1
    have hρt : 0 ≤ ρ ^ t := pow_nonneg hρ0 t
    have hfrac : (1 - ρ ^ t) / (1 - ρ) ≤ 1 / (1 - ρ) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    refine lt_of_le_of_lt hd (lt_of_le_of_lt ?_ hstart)
    rw [← h1ρ]
    gcongr
  have hcontr : ∀ t, Φ (x (t + 1)) ≤ ρ * Φ (x t) := by
    intro t
    obtain ⟨-, hs2⟩ := hstep t (hin t)
    have hρt : ρ ^ t ≤ 1 := pow_le_one₀ hρ0 hρ1.le
    have hΦle : Φ (x t) ≤ Φ₀ := (hinv t).2.trans (by nlinarith)
    have hBΦ : B * Φ (x t) ≤ (1 - q) / 2 := (mul_le_mul_of_nonneg_left hΦle hB).trans hsmall
    have hΦt0 := hΦ0 (x t)
    have : q * Φ (x t) + B * Φ (x t) ^ 2 ≤ ρ * Φ (x t) := by
      rw [hρ, sq]
      nlinarith
    exact hs2.trans this
  refine ⟨hin, hcontr, ?_⟩
  -- the steps are geometric from any start
  have htail : ∀ t k, dist (x (t + k)) (x (t + k + 1)) ≤ A * Φ (x t) * ρ ^ k := by
    intro t k
    have hΦk : Φ (x (t + k)) ≤ ρ ^ k * Φ (x t) := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc Φ (x (t + (k + 1))) = Φ (x (t + k + 1)) := by rw [add_assoc]
          _ ≤ ρ * Φ (x (t + k)) := hcontr _
          _ ≤ ρ * (ρ ^ k * Φ (x t)) := mul_le_mul_of_nonneg_left ih hρ0
          _ = ρ ^ (k + 1) * Φ (x t) := by ring
    rw [dist_comm, dist_eq_norm]
    calc ‖x (t + k + 1) - x (t + k)‖ ≤ A * Φ (x (t + k)) := (hstep _ (hin _)).1
      _ ≤ A * (ρ ^ k * Φ (x t)) := mul_le_mul_of_nonneg_left hΦk hA
      _ = A * Φ (x t) * ρ ^ k := by ring
  have hcauchy : CauchySeq x := by
    refine cauchySeq_of_le_geometric ρ (A * Φ₀) hρ1 fun n => ?_
    have := htail 0 n
    simpa using this
  obtain ⟨xl, hxl⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨xl, hxl, fun t => ?_⟩
  have hshift : Tendsto (fun k => x (t + k)) atTop (𝓝 xl) :=
    hxl.comp (tendsto_add_atTop_iff_nat t |>.mpr tendsto_id |>.congr fun k => by
      simp [add_comm])
  have h := dist_le_of_le_geometric_of_tendsto₀ ρ (A * Φ (x t)) hρ1 (fun k => by
    simpa [add_assoc] using htail t k) hshift
  rw [← dist_eq_norm]
  simp only [add_zero] at h
  rw [div_eq_mul_one_div, h1ρ] at h
  exact h

/-- **A gauge-fixed displacement is at most twice the distance to the gauge orbit**: for
gauge-fixed `v`, `‖v‖ ≤ 2·dist(η + v, orbit of η)` in the sup norm. -/
theorem norm_le_two_mul_infDist_gaugeOrbit {V : Type*} [Fintype V]
    {H : PricedGrammars.Skeleton V} {v : H.ProdFun} (hv : H.IsGaugeFixed v)
    (η : H.ProdFun) : ‖v‖ ≤ (2 : ℝ) * Metric.infDist (η + v) {η' | H.IsGaugeShift η η'} := by
  obtain ⟨o, ⟨c, rfl⟩, hd⟩ := exists_mem_gaugeOrbit_infDist_eq (ηtrue := η) (η + v)
  rw [hd, dist_eq_norm]
  set m := ‖η + v - H.gaugeShift η c‖ with hmdef
  have hm0 : 0 ≤ m := norm_nonneg _
  have hm : ∀ R (p : H.Production R), |v R p - c R| ≤ m := fun R p => by
    have h := (norm_le_pi_norm ((η + v - H.gaugeShift η c) R) p).trans
      (norm_le_pi_norm (η + v - H.gaugeShift η c) R)
    rw [Real.norm_eq_abs] at h
    have heq : (η + v - H.gaugeShift η c) R p = v R p - c R := by
      simp only [Pi.sub_apply, Pi.add_apply, gaugeShift_apply]
      ring
    rw [heq] at h
    exact h
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun R =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  rw [Real.norm_eq_abs]
  have hsum : ∑ q : H.Production R, v R q = 0 := hv R
  have h2 := abs_le.mp (hm R p)
  rcases le_or_gt 0 (c R) with hc | hc
  · obtain ⟨q, hq⟩ : ∃ q, v R q ≤ 0 := by
      by_contra h
      push Not at h
      have : 0 < ∑ q : H.Production R, v R q := Finset.sum_pos (fun q _ => h q) ⟨p, Finset.mem_univ
          _⟩
      linarith
    have h1 := abs_le.mp (hm R q)
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨q, hq⟩ : ∃ q, 0 ≤ v R q := by
      by_contra h
      push Not at h
      have : ∑ q : H.Production R, v R q < 0 := Finset.sum_neg (fun q _ => h q) ⟨p, Finset.mem_univ
          _⟩
      linarith
    have h1 := abs_le.mp (hm R q)
    rw [abs_le]
    constructor <;> linarith

/-- **Zero residual is a fixed point of the Levenberg–Marquardt iteration**, at every damping rule
and gain: the normal-equation right-hand side vanishes, so does the step. -/
theorem lmIter_of_solvedChargeResidual_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {H : PricedGrammars.Skeleton V} [DecidableEq ((R : V) × H.Production R)]
    (γ : H.ProdFun) (Estar : V → ℝ) (damp : ℕ → H.ProdFun → ℝ) (α : ℝ) {η₀ : H.ProdFun}
    (h : H.solvedChargeResidual γ Estar η₀ = (0 : V
        → ℝ)) (t : ℕ) : H.lmIter γ Estar damp α η₀ t = η₀ :=
    by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lmIter_succ, ih, lmStep_eq, lmDirection_eq, gaugeFixedSolve_eq, h, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
    funext R p
    simp

end Accepted

end Skeleton

end PricedGrammars
