/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareTuning
public import PricedGrammars.Pricing.GatedShare
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Estimation.ArmijoLMDescent
import PricedGrammars.Estimation.LogitChartAnalytic

/-!
# Damping bounded only below stalls the Armijo-searched Levenberg–Marquardt iteration, with one rule
  refuting both arms at once

The Armijo-searched Levenberg–Marquardt iteration `lmArmijoIter` takes a damping rule
`damp t η` of the round and the current logits. A lower bound `damp ≥ μ₀ > 0` alone does not make
limit points stationary: a damping that grows fast enough shrinks the directions so much that the
iterates never leave a small closed ball around the start, and if the start is not stationary
neither is any point of that ball. The iterates then stay bounded modulo the gauge and have a
non-stationary cluster point, so neither the "bounded, every limit point stationary" arm nor the
"unbounded" arm of the dichotomy for this iteration holds. On the priced skeleton of an
admissible grammar, one damping rule carries all four consequences at once: the floor,
boundedness modulo the gauge, a non-stationary limit point, and the failure of the
bounded/unbounded dichotomy.

## Main results

* `Skeleton.norm_le_norm_toLp_uncurry` — the sup length of logits is at most the Euclidean
  length of their flat reading.
* `Skeleton.exists_damp_nonstationary_clusterPt` — for any `C¹` moment map, any positive
  floor `μ₀`, any Armijo constant, any backtracking ratio in `[0,1]` and any non-stationary start
  there is a damping rule `≥ μ₀` under which the iteration is bounded modulo the gauge and has a
  non-stationary cluster point.
* `Skeleton.cutIf_exists_damp_stall_not_xor` — on the priced skeleton of an
  admissible grammar, from any start where the objective gradient does not vanish, one damping
  rule above a prescribed positive floor keeps the run bounded modulo the gauge, gives it a
  non-stationary limit point, and makes the bounded/unbounded dichotomy fail.

## Modeling decisions

* **Pricing coordinates.** The iteration moves share logits and reads solved charges through the
  moment map; the damping, the target vector and the objective are objects in pricing coordinates.
  No probability row is formed, reweighted or edited.
* **The damping rule is residual-gradient proportional.** The witness damping is
  `μ₀ + 2^{t+1}·‖J_resᵀ·e_η‖/r`, a function of the round and the current logits as the iteration
  allows; `r` is the radius of a closed ball of non-stationary points around the start.
* **The target vector is arbitrary.** No positivity is asked of the vector the residual is measured
  against: the stalling construction never uses it, so the statement is made in that generality.
* **One existential, four conjuncts.** A single damping rule carries every conjunct of the
  corollary; the case analysis on the dichotomy is done in its proof.
* **No concrete grammar.** The general theorem is stated for any skeleton whose moment map is `C¹`
  at the charge and any non-stationary start, the corollary for the priced skeleton of any
  admissible grammar; no concrete grammar instance is declared here.

## Scope

This is a counterexample to the dichotomy under a damping bounded only below. It says nothing about
damping bounded above (`μ₀ ≤ damp ≤ μ₁`). That case is not treated here; on the priced skeleton of
an admissible grammar, with such a window, an Armijo constant and a backtracking ratio in `(0, 1)`,
the dichotomy holds (`Skeleton.cutIf_lmArmijoIter_descent_xor_safe`).

## Tags

witness, Levenberg–Marquardt, Armijo, damping, stationary point, counterexample
-/

@[expose] public section
section DampingStall

open scoped Matrix Topology

open Matrix Filter Metric

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-- The sup length of logits is at most the Euclidean length of their flat reading. -/
theorem norm_le_norm_toLp_uncurry (Δ : H.ProdFun) :
    ‖Δ‖ ≤ ‖WithLp.toLp 2 (Sigma.uncurry Δ)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun R => ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => ?_
  exact PiLp.norm_apply_le (WithLp.toLp 2 (Sigma.uncurry Δ)) ⟨R, p⟩

/-! ### A damping that stalls the iteration -/

variable [DecidableEq V] [DecidableEq (Σ R : V, H.Production R)]

/-- **A damping bounded only below can stall the iteration at a non-stationary point.** For a `C¹`
moment map, a positive floor `μ₀`, any Armijo constant `c`, a backtracking ratio `β ∈ [0,1]` and a
start `η₀` where the objective gradient does not vanish, some damping rule `≥ μ₀` keeps the
Armijo-searched iteration bounded modulo the gauge with a cluster point where the objective gradient
does not vanish. -/
theorem exists_damp_nonstationary_clusterPt {γ : H.ProdFun} (hW : ContDiff ℝ 1 (H.momentMap γ))
    (Estar : V → ℝ) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {η₀ : H.ProdFun} (hη₀ : H.objectiveGradient γ Estar η₀ ≠ 0) :
    ∃ damp : ℕ → H.ProdFun → ℝ, (∀ t η, μ₀ ≤ damp t η) ∧
      H.IsBoundedModGauge (H.lmArmijoIter γ Estar damp c β η₀) ∧
      ∃ ηl : H.ProdFun, MapClusterPt ηl atTop (H.lmArmijoIter γ Estar damp c β η₀) ∧
        H.objectiveGradient γ Estar ηl ≠ 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_ne_fun (continuous_objectiveGradient hW Estar) continuous_const) η₀ hη₀
  set r := ε / 2 with hr
  have hr0 : 0 < r := half_pos hε
  have hstat : ∀ η ∈ closedBall η₀ r, H.objectiveGradient γ Estar η ≠ 0 := fun η hη =>
    hball (closedBall_subset_ball (half_lt_self hε) hη)
  set N : H.ProdFun → ℝ := fun η =>
    ‖WithLp.toLp 2 ((H.residualJacobian γ η)ᵀ *ᵥ H.solvedChargeResidual γ Estar η)‖ with hN
  set damp : ℕ → H.ProdFun → ℝ := fun t η => μ₀ + 2 ^ (t + 1) * N η / r with hdamp
  have hdamp0 : ∀ t η, μ₀ ≤ damp t η := fun t η => by
    have : 0 ≤ 2 ^ (t + 1) * N η / r := by positivity
    simp only [hdamp]
    linarith
  set u := H.lmArmijoIter γ Estar damp c β η₀ with hu
  have hstep : ∀ t, dist (u (t + 1)) (u t) ≤ r / 2 ^ (t + 1) := by
    intro t
    have hμ : 0 < damp t (u t) := hμ₀.trans_le (hdamp0 t (u t))
    have h1 := mul_norm_lmDirection_le γ Estar hμ (u t)
    have h2 : 2 ^ (t + 1) * N (u t) / r ≤ damp t (u t) := by
      simp only [hdamp]
      linarith
    have h3 : N (u t) ≤ damp t (u t) * (r / 2 ^ (t + 1)) := by
      rw [div_le_iff₀ hr0] at h2
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    have hΔ : ‖WithLp.toLp 2 (Sigma.uncurry (H.lmDirection γ Estar (damp t (u t)) (u t)))‖ ≤
        r / 2 ^ (t + 1) :=
      le_of_mul_le_mul_left (h1.trans h3) hμ
    rw [dist_eq_norm, hu, lmArmijoIter_succ, ← hu, add_sub_cancel_left, norm_smul]
    have hk : ‖β ^ H.armijoExponent γ Estar c β (u t)
        (H.lmDirection γ Estar (damp t (u t)) (u t))‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg β) (abs_le.2 ⟨by linarith, hβ1⟩)
    calc _ ≤ 1 * ‖H.lmDirection γ Estar (damp t (u t)) (u t)‖ :=
          mul_le_mul_of_nonneg_right hk (norm_nonneg _)
      _ ≤ ‖WithLp.toLp 2 (Sigma.uncurry (H.lmDirection γ Estar (damp t (u t)) (u t)))‖ := by
          rw [one_mul]
          exact norm_le_norm_toLp_uncurry _
      _ ≤ r / 2 ^ (t + 1) := hΔ
  have hdist : ∀ t, dist (u t) η₀ ≤ r - r / 2 ^ t := by
    intro t
    induction t with
    | zero => simp [hu]
    | succ t ih =>
      calc dist (u (t + 1)) η₀ ≤ dist (u (t + 1)) (u t) + dist (u t) η₀ := dist_triangle _ _ _
        _ ≤ r / 2 ^ (t + 1) + (r - r / 2 ^ t) := add_le_add (hstep t) ih
        _ = r - r / 2 ^ (t + 1) := by
          rw [pow_succ]
          field_simp
          ring
  have hmem : ∀ t, u t ∈ closedBall η₀ r := fun t => by
    rw [mem_closedBall]
    have : 0 ≤ r / 2 ^ t := by positivity
    linarith [hdist t]
  obtain ⟨ηl, hηl, hcl⟩ := (isCompact_closedBall η₀ r).exists_mapClusterPt (f := atTop) (u := u)
    (by
      rw [le_principal_iff]
      exact mem_map.2 (univ_mem' hmem))
  refine ⟨damp, hdamp0, ⟨‖η₀‖ + r, fun t => ⟨0, fun R p => ?_⟩⟩, ηl, hcl, hstat ηl hηl⟩
  rw [gaugeShift_apply, Pi.zero_apply, add_zero]
  calc |u t R p| = ‖u t R p‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖u t R‖ := norm_le_pi_norm (u t R) p
    _ ≤ ‖u t‖ := norm_le_pi_norm (u t) R
    _ ≤ ‖η₀‖ + r := norm_le_of_mem_closedBall (hmem t)

end Skeleton

end PricedGrammars

end DampingStall

section StallCorollary

open scoped Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **One damping rule that stalls the run and refutes both arms.** On the priced skeleton of an
admissible grammar, either arm, for any real vector the residual is measured against, any positive
floor `μ₀`, any Armijo constant `c` and any backtracking ratio `β ∈ [0,1]`, from any start where
the objective gradient does not vanish, there is a damping rule `≥ μ₀` for which the
Armijo-searched Levenberg–Marquardt run is bounded modulo the gauge, has a limit point where the
objective gradient does not vanish, and satisfies neither the bounded arm ("bounded modulo the
gauge, every limit point stationary, and zero residual where the residual Jacobian has full row
rank") nor the unbounded arm ("unbounded modulo the gauge, and along a subsequence the shares
converge to a closed share vector with productive support, the moment image converging and the
gradient dying along the vanishing shares"). -/
theorem cutIf_exists_damp_stall_not_xor {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (Estar : V → ℝ) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {η₀ : G.ProdFun}
    (hη₀ : (G.cutIf cut).objectiveGradient γ Estar η₀ ≠ 0) :
    ∃ damp : ℕ → G.ProdFun → ℝ, (∀ t η, μ₀ ≤ damp t η) ∧
      (G.cutIf cut).IsBoundedModGauge
          ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) ∧
      (∃ ηl : G.ProdFun, MapClusterPt ηl atTop
            ((G.cutIf cut).lmArmijoIter γ Estar damp c β η₀) ∧
          (G.cutIf cut).objectiveGradient γ Estar ηl ≠ 0) ∧
    ¬ Xor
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
              (𝓝 0)) := by
  obtain ⟨damp, hdamp, hb, ηl, hcl, hne⟩ := exists_damp_nonstationary_clusterPt
    (H := G.cutIf cut) (contDiff_momentMap_cutIf hadm cut) Estar hμ₀ c hβ0 hβ1 hη₀
  refine ⟨damp, hdamp, hb, ⟨ηl, hcl, hne⟩, fun hx => ?_⟩
  rcases hx with ⟨⟨-, hI⟩, -⟩ | ⟨⟨hnb, -⟩, -⟩
  · exact hne (hI ηl hcl).1
  · exact hnb hb

end Skeleton

end PricedGrammars

end StallCorollary
