/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.MinimumNormSolve
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.LinearAlgebra.DotProductNorm
import PricedGrammars.Estimation.GaugeFixedIteration
import PricedGrammars.Estimation.GaussNewtonLocalConvergence
import PricedGrammars.Estimation.MomentMapDerivative

/-!
# The parts of the second-order tuning analysis without full rank: the kind hypothesis of the rules,
  one step, and the limit of the steps

At a positive charge on a productive skeleton the residual Jacobian factors as
`J_res[S, ⟨R, p⟩] = M[S, R]·L(p|R)` with `M = (I − J)⁻¹` invertible and `L` the logit source, which
vanishes on a whole rule exactly when the solved charges through the productions of the rule are
equal. Where the rank is constant near the target logits and falls short of full column rank on the
gauge quotient, the solution set `{η : Γ̄(η) = Γ̄^tgt}` is near them a fiber of positive dimension,
and the convergence analysis is the classical one for a zero-residual problem of constant rank. This
module holds the pieces of that analysis that are stated for a given set of local constants: the
linear algebra of a factored matrix, one minimum-norm Gauss–Newton step and one Levenberg–Marquardt
step, and the limit of a sequence of steps whose residual squares. The constants themselves, and the
convergence theorems that use these pieces, are in `PricedGrammars.Estimation.ConstantRankTuning`.

## Main results

* `Skeleton.forall_prodChargeFun_eq_of_kind` — a rule whose production charges are all equal at one
  state has them all equal at every state, under the kind hypothesis of the rules: every rule with
  at least two productions either carries one charge and one multiset of references on all its
  productions, or has two productions of different production charges at that one state.
* `Skeleton.minNormGaussNewtonStep_bounds`, `Skeleton.lmStep_bounds` — the length of one step is at
  most a multiple of the residual, and the residual after it at most a multiple of the square of the
  residual before it, to which the first step, at a gain `α ∈ [0, 1]`, adds `1 − α` times the
  residual: under a Taylor bound, a uniform bound for the minimum-norm solution and a local error
  bound for the fiber on a ball about the target logits, from logits far enough inside that ball.
  The second step also asks that the damping be at most a multiple of the residual and positive
  where the residual is nonzero.
* `Skeleton.exists_fiber_limit`, `Skeleton.exists_quadratic_limit` — for continuous solved charges
  and gauge-fixed steps at most a multiple of the residual, from a small enough start: where the
  residual contracts up to a square term, the steps converge to a point of the fiber; where it
  squares and the solved charges are Lipschitz near the target logits, the distance to the gauge
  orbit of a point of the fiber tends to zero quadratically.

## Modeling decisions

* **Norms.** Logits and solved charges carry sup norms (the distance to the gauge orbit is
  `Metric.infDist` in the sup norm); the linear algebra of the steps uses the flat dot products.
* **Flat dot products.** Lengths of flat vectors (one entry per production) and of rule vectors
  are the flat dot products, the ones for which the pseudo-inverse of the steps is the
  minimum-norm solution.
* **The local constants** are hypotheses of the step and limit statements.

## Scope

* Every step and limit statement is local, inside a ball on which the constants hold, at an exact
  target. No inexact target is treated.
* No convergence theorem for an iteration started near a given logit vector is proved here.
-/

@[expose] public section
section RankStructure

open Filter Topology Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-! ### The kind of a rule -/

/-- **Equal production charges persist at rules of the first kind.** Let a predicate `Rch` hold at
every rule, and let every rule satisfying it with at least two productions either carry one charge
and one multiset of references on all its productions or have two productions of different
production charges at a state `E`. Then a rule whose production charges at `E` are all equal has
equal production charges at every state. -/
theorem forall_prodChargeFun_eq_of_kind {γ : H.ProdFun} {E : V → ℝ} (Rch : V → Prop)
    (hRch : ∀ R, Rch R)
    (hkind : ∀ R : V, Rch R → 2 ≤ H.n R →
      (∀ p q : H.Production R, γ R p = γ R q ∧ ∀ S : V, H.mult R p S = H.mult R q S) ∨
      ∃ p q : H.Production R, H.prodChargeFun γ E R p ≠ H.prodChargeFun γ E R q) (R : V)
    (heq : ∀ p q : H.Production R,
        H.prodChargeFun γ E R p = H.prodChargeFun γ E R q) (Γ : V → ℝ)
    (p q : H.Production R) : H.prodChargeFun γ Γ R p = H.prodChargeFun γ Γ R q := by
  by_cases hn : 2 ≤ H.n R
  · rcases hkind R (hRch R) hn with h | ⟨p', q', h⟩
    · rw [prodChargeFun_apply, prodChargeFun_apply, (h p q).1]
      congr 1
      exact Finset.sum_congr rfl fun S _ => by rw [(h p q).2 S]
    · exact absurd (heq p' q') h
  · push Not at hn
    rw [Fintype.card_le_one_iff.mp (Nat.lt_succ_iff.mp hn) p q]

/-! ### Kernel and range of a factored Jacobian -/

section Factor

variable [DecidableEq V] {J : Matrix V (Σ R : V, H.Production R) ℝ} {M : Matrix V V ℝ} {L :
    H.ProdFun}

omit [DecidableEq V] in
/-- A factored matrix `J[S, ⟨R, p⟩] = M[S, R]·L(p|R)` applied to a flat vector is `M` applied to
the rule contractions `Σ_p L(p|R)·u_p`. -/
theorem mulVec_eq_of_factor (hJ : ∀ S R p, J S ⟨R, p⟩ = M S R * L R p)
    (u : (Σ R : V, H.Production R) → ℝ) :
    J *ᵥ u = M *ᵥ fun R => ∑ p : H.Production R, L R p * u ⟨R, p⟩ := by
  funext S
  simp only [mulVec, dotProduct, Fintype.sum_sigma, hJ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by ring

/-- **The kernel of a factored matrix, row by row.** Let a matrix `J` factor as
`J[S, ⟨R, p⟩] = M[S, R]·L(p|R)`. With `M` invertible, `L` vanishing on the rules outside a set `P`
and, for every rule in `P`, a row `Srow R` with `M[Srow R, R] ≠ 0`: a flat vector is killed exactly
when its contraction with the row `Srow R` of the block of `R` vanishes at every rule in `P`. -/
theorem mulVec_eq_zero_iff_of_factor (hM : IsUnit M.det)
    (hJ : ∀ S R p, J S ⟨R, p⟩ = M S R * L R p) {P : V → Prop}
    (hP : ∀ R, ¬ P R → ∀ p, L R p = 0) {Srow : V → V} (hrow : ∀ R, P R → M (Srow R) R ≠ 0)
    (u : (Σ R : V, H.Production R) → ℝ) :
    J *ᵥ u = 0 ↔ ∀ R, P R → ∑ p : H.Production R, J (Srow R) ⟨R, p⟩ * u ⟨R, p⟩ = 0 := by
  have hrowsum : ∀ R, ∑ p : H.Production R, J (Srow R) ⟨R, p⟩ * u ⟨R, p⟩ =
      M (Srow R) R * ∑ p : H.Production R, L R p * u ⟨R, p⟩ := fun R => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [hJ]; ring
  rw [mulVec_eq_of_factor hJ]
  constructor
  · intro h R hR
    have h0 := eq_zero_of_mulVec_eq_zero hM.ne_zero h
    rw [hrowsum, show ∑ p : H.Production R, L R p * u ⟨R, p⟩ = 0 from congrFun h0 R, mul_zero]
  · intro h
    have h0 : (fun R => ∑ p : H.Production R, L R p * u ⟨R, p⟩) = 0 := by
      funext R
      by_cases hR : P R
      · have := h R hR
        rw [hrowsum] at this
        exact (mul_eq_zero.mp this).resolve_left (hrow R hR)
      · exact Finset.sum_eq_zero fun p _ => by rw [hP R hR p, zero_mul]
    rw [h0, mulVec_zero]

omit [DecidableEq V] in
/-- **The range of a factored matrix, column by column.** Let a matrix `J` factor as
`J[S, ⟨R, p⟩] = M[S, R]·L(p|R)`. With `L` vanishing on the rules outside a set `P` and, for every
rule in `P`, a production `pc R` with `L(pc R|R) ≠ 0`: every value of the matrix is a combination of
its columns `⟨R, pc R⟩`, `R` in `P`. -/
theorem mulVec_eq_col_of_factor (hJ : ∀ S R p, J S ⟨R, p⟩ = M S R * L R p) {P : V → Prop}
    [DecidablePred P] (hP : ∀ R, ¬ P R → ∀ p, L R p = 0) {pc : ∀ R, H.Production R}
    (hcol : ∀ R, P R → L R (pc R) ≠ 0) (u : (Σ R : V, H.Production R) → ℝ) :
    J *ᵥ u = (Matrix.of fun S (R : {R // P R}) => J S ⟨R.1, pc R.1⟩) *ᵥ
      fun R => (∑ p : H.Production R.1, L R.1 p * u ⟨R.1, p⟩) / L R.1 (pc R.1) := by
  rw [mulVec_eq_of_factor hJ]
  funext S
  simp only [mulVec, dotProduct, Matrix.of_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  have h0 : ∑ R : {R // ¬ P R}, M S R.1 * ∑ p : H.Production R.1, L R.1 p * u ⟨R.1, p⟩ = 0 :=
    Finset.sum_eq_zero fun R _ => by
      rw [Finset.sum_eq_zero fun p _ => by rw [hP R.1 R.2 p, zero_mul], mul_zero]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [hJ]
  field_simp [hcol R.1 R.2]

end Factor

end Skeleton

end PricedGrammars

end RankStructure

section FullStepConvergence

open Filter Topology Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-! ### One step -/

section Steps

variable [DecidableEq (Σ R : V, H.Production R)] {γ ηtrue : H.ProdFun} {ρ L₂ c KE : ℝ}

/-- **The linearised system is consistent to second order.** On the ball of radius `ρ` about logits
`ηtrue`, let the solved charges `Γ̄` satisfy a second-order Taylor bound with constant `L₂ ≥ 0` and
a local error bound with constant `K_E` for the fiber over `Γ̄^tgt = Γ̄(ηtrue)`. Then at logits `η`
of the ball with `dist(η, ηtrue) + K_E·‖e_η‖ < ρ`, `e_η = Γ̄(η) − Γ̄^tgt` the residual, the
least-squares residual of the linearised system `J_res x = e_η` is at most `√|V|·L₂·K_E²·‖e_η‖²`
(Euclidean length), with `|V|` the number of rules. -/
theorem norm_toLp_linearDefect_le (hL₂ : 0 ≤ L₂)
    (hT : ∀ η η', dist η ηtrue < ρ → dist η' ηtrue < ρ →
      ‖H.momentMap γ η' - H.momentMap γ η - fderiv ℝ (H.momentMap γ) η (η' - η)‖ ≤
        L₂ * ‖η' - η‖ ^ 2)
    (hE : ∀ η, dist η ηtrue < ρ → ∃ ηb, H.momentMap γ ηb = H.momentMap γ ηtrue ∧
      ‖η - ηb‖ ≤ KE * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖)
    {η : H.ProdFun} (hη : dist η ηtrue < ρ)
    (hηb : dist η ηtrue + KE * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ < ρ) :
    ‖WithLp.toLp 2 (H.residualJacobian γ η *ᵥ (MoorePenrose.matrixPseudoInverse
        (H.residualJacobian γ η) *ᵥ H.solvedChargeResidual γ (H.momentMap γ ηtrue) η) -
        H.solvedChargeResidual γ (H.momentMap γ ηtrue) η)‖ ≤
      Real.sqrt (Fintype.card V) * L₂ * KE ^ 2 *
        ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ ^ 2 := by
  set E := H.momentMap γ ηtrue with hEdef
  have hres : ∀ y : H.ProdFun, H.solvedChargeResidual γ E y = H.momentMap γ y - E :=
    fun _ => rfl
  set e := H.solvedChargeResidual γ E η with hedef
  set J := H.residualJacobian γ η with hJdef
  obtain ⟨ηb, hWb, hdb⟩ := hE η hη
  have hηb' : dist ηb ηtrue < ρ := by
    calc dist ηb ηtrue ≤ dist ηb η + dist η ηtrue := dist_triangle _ _ _
      _ = ‖η - ηb‖ + dist η ηtrue := by rw [dist_comm, dist_eq_norm]
      _ ≤ KE * ‖e‖ + dist η ηtrue := by gcongr
      _ < ρ := by linarith
  set x := Sigma.uncurry (η - ηb) with hxdef
  have hJx : J *ᵥ x = fderiv ℝ (H.momentMap γ) η (η - ηb) := by
    rw [hJdef, residualJacobian_mulVec, hxdef, Sigma.curry_uncurry]
  have hdefect : J *ᵥ x - e = H.momentMap γ ηb - H.momentMap γ η -
      fderiv ℝ (H.momentMap γ) η (ηb - η) := by
    rw [hJx, hedef, hres, ← hWb, show ηb - η = -(η - ηb) by abel, map_neg]
    abel
  have hsup : ‖J *ᵥ x - e‖ ≤ L₂ * KE ^ 2 * ‖e‖ ^ 2 := by
    rw [hdefect]
    refine (hT η ηb hη hηb').trans ?_
    rw [norm_sub_rev ηb η]
    calc L₂ * ‖η - ηb‖ ^ 2 ≤ L₂ * (KE * ‖e‖) ^ 2 := by gcongr
      _ = L₂ * KE ^ 2 * ‖e‖ ^ 2 := by ring
  have hls := MoorePenrose.mulVec_matrixPseudoInverse_mulVec_sub_dotProduct_self_le J e x
  have hls' : ‖WithLp.toLp 2 (J *ᵥ (MoorePenrose.matrixPseudoInverse J *ᵥ e) - e)‖ ≤
      ‖WithLp.toLp 2 (J *ᵥ x - e)‖ := by
    have := norm_toLp_le_of_dotProduct_le
      (x := J *ᵥ (MoorePenrose.matrixPseudoInverse J *ᵥ e) - e)
      (y := J *ᵥ x - e) (c := 1) (by simpa using hls)
    rwa [Real.sqrt_one, one_mul] at this
  refine hls'.trans ((norm_toLp_le_sqrt_card_mul _).trans ?_)
  calc Real.sqrt (Fintype.card V) * ‖J *ᵥ x - e‖ ≤
      Real.sqrt (Fintype.card V) * (L₂ * KE ^ 2 * ‖e‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _)
    _ = Real.sqrt (Fintype.card V) * L₂ * KE ^ 2 * ‖e‖ ^ 2 := by ring

/-- **One minimum-norm Gauss–Newton step with gain `α ∈ [0, 1]`.** Under a Taylor bound, a uniform
bound `c` for the minimum-norm solution and a local error bound for the fiber (all on the ball of
radius `ρ` about `ηtrue`), from logits `η` with `dist(η, ηtrue) + (A + K_E)·‖e_η‖ < ρ`,
`A = √c·√|V|`: the step has length at most `A·‖e_η‖`, and the new residual is at most
`(1 − α)·‖e_η‖ + (L₂·A² + √|V|·L₂·K_E²)·‖e_η‖²`. -/
theorem minNormGaussNewtonStep_bounds (hc : 0 ≤ c) (hL₂ : 0 ≤ L₂) (hKE : 0 ≤ KE)
    (hT : ∀ η η', dist η ηtrue < ρ → dist η' ηtrue < ρ →
      ‖H.momentMap γ η' - H.momentMap γ η - fderiv ℝ (H.momentMap γ) η (η' - η)‖ ≤
        L₂ * ‖η' - η‖ ^ 2)
    (hσ : ∀ η, dist η ηtrue < ρ → ∀ x, ∃ x', H.residualJacobian γ η *ᵥ x' =
      H.residualJacobian γ η *ᵥ x ∧
      x' ⬝ᵥ x' ≤ c * ((H.residualJacobian γ η *ᵥ x) ⬝ᵥ (H.residualJacobian γ η *ᵥ x)))
    (hE : ∀ η, dist η ηtrue < ρ → ∃ ηb, H.momentMap γ ηb = H.momentMap γ ηtrue ∧
      ‖η - ηb‖ ≤ KE * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {η : H.ProdFun}
    (hη : dist η ηtrue + (Real.sqrt c * Real.sqrt (Fintype.card V) + KE) *
      ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ < ρ) :
    ‖H.minNormGaussNewtonStep γ (H.momentMap γ ηtrue) α η - η‖ ≤
        Real.sqrt c * Real.sqrt (Fintype.card V) *
          ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ ∧
      ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue)
          (H.minNormGaussNewtonStep γ (H.momentMap γ ηtrue) α η)‖ ≤
        (1 - α) * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ +
          (L₂ * (Real.sqrt c * Real.sqrt (Fintype.card V)) ^ 2 +
            Real.sqrt (Fintype.card V) * L₂ * KE ^ 2) *
            ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ ^ 2 := by
  set E := H.momentMap γ ηtrue with hEdef
  have hres : ∀ y : H.ProdFun, H.solvedChargeResidual γ E y = H.momentMap γ y - E :=
    fun _ => rfl
  set e := H.solvedChargeResidual γ E η with hedef
  set J := H.residualJacobian γ η with hJdef
  set A := Real.sqrt c * Real.sqrt (Fintype.card V) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have he0 : 0 ≤ ‖e‖ := norm_nonneg _
  have hη0 : dist η ηtrue < ρ := by nlinarith [norm_nonneg e]
  have hηb : dist η ηtrue + KE * ‖e‖ < ρ := by nlinarith
  set s := MoorePenrose.matrixPseudoInverse J *ᵥ e with hsdef
  have hs : ‖WithLp.toLp 2 s‖ ≤ A * ‖e‖ := by
    have h1 := norm_toLp_le_of_dotProduct_le
      (MoorePenrose.matrixPseudoInverse_dotProduct_le hc (hσ η hη0) e)
    refine h1.trans ?_
    rw [hAdef, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_toLp_le_sqrt_card_mul e) (Real.sqrt_nonneg _)
  have hstep : H.minNormGaussNewtonStep γ E α η - η = Sigma.curry (-(α • s)) := by
    rw [minNormGaussNewtonStep_eq, minNormGaussNewtonDirection_eq, add_sub_cancel_left]
    funext R p
    simp [Sigma.curry, hsdef, hJdef, hedef]
  have hlen : ‖H.minNormGaussNewtonStep γ E α η - η‖ ≤ A * ‖e‖ := by
    rw [hstep]
    refine (norm_sigmaCurry_le _).trans ?_
    rw [WithLp.toLp_neg, norm_neg, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hα0]
    calc α * ‖WithLp.toLp 2 s‖ ≤ 1 * (A * ‖e‖) := mul_le_mul hα1 hs (norm_nonneg _) zero_le_one
      _ = A * ‖e‖ := one_mul _
  refine ⟨hlen, ?_⟩
  set η' := H.minNormGaussNewtonStep γ E α η with hη'def
  have hη' : dist η' ηtrue < ρ := by
    calc dist η' ηtrue ≤ dist η' η + dist η ηtrue := dist_triangle _ _ _
      _ = ‖η' - η‖ + dist η ηtrue := by rw [dist_eq_norm]
      _ ≤ A * ‖e‖ + dist η ηtrue := by gcongr
      _ < ρ := by nlinarith
  have hlin : fderiv ℝ (H.momentMap γ) η (η' - η) = -(α • (J *ᵥ s)) := by
    rw [hstep, ← residualJacobian_mulVec, ← hJdef, mulVec_neg, mulVec_smul]
  have hsplit : H.solvedChargeResidual γ E η' =
      (H.momentMap γ η' - H.momentMap γ η - fderiv ℝ (H.momentMap γ) η (η' - η)) +
        ((1 - α) • e - α • (J *ᵥ s - e)) := by
    rw [hres, hlin, hedef, hres]
    funext R
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdef := norm_toLp_linearDefect_le hL₂ hT hE hη0 hηb
  have hdef' : ‖J *ᵥ s - e‖ ≤ Real.sqrt (Fintype.card V) * L₂ * KE ^ 2 * ‖e‖ ^ 2 :=
    (norm_le_norm_toLp _).trans hdef
  rw [hsplit]
  calc ‖H.momentMap γ η' - H.momentMap γ η - fderiv ℝ (H.momentMap γ) η (η' - η) +
        ((1 - α) • e - α • (J *ᵥ s - e))‖
      ≤ L₂ * ‖η' - η‖ ^ 2 + ((1 - α) * ‖e‖ + α * ‖J *ᵥ s - e‖) := by
        refine (norm_add_le _ _).trans (add_le_add (hT η η' hη0 hη') ?_)
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα0,
          abs_of_nonneg (by linarith)]
    _ ≤ L₂ * (A * ‖e‖) ^ 2 + ((1 - α) * ‖e‖ +
        1 * (Real.sqrt (Fintype.card V) * L₂ * KE ^ 2 * ‖e‖ ^ 2)) := by
        gcongr
    _ = (1 - α) * ‖e‖ + (L₂ * A ^ 2 + Real.sqrt (Fintype.card V) * L₂ * KE ^ 2) * ‖e‖ ^ 2 := by
        ring

/-- **One Levenberg–Marquardt step with gain one** under a damping `0 ≤ μ ≤ K·‖e_η‖`, positive where
the residual `e_η = Γ̄(η) − Γ̄(ηtrue)` of the solved charges `Γ̄` is nonzero. Under a second-order
Taylor bound with constant `L₂`, a uniform bound `c` for the minimum-norm solution and a local error
bound with constant `K_E` for the fiber over `Γ̄(ηtrue)` (all on the ball of radius `ρ` about the
logits `ηtrue`, with `L₂`, `c`, `K_E` and `K` nonnegative), from logits `η` with `dist(η, ηtrue) +
(A + K_E)·‖e_η‖ < ρ`, `A = √c·√|V|` with `|V|` the number of rules: the step has length at most
`A·‖e_η‖`, and the new residual is at most `(L₂·A² + √|V|·L₂·K_E² + K·c·√|V|)·‖e_η‖²`. -/
theorem lmStep_bounds [DecidableEq V]
    (hc : 0 ≤ c) (hL₂ : 0 ≤ L₂) (hKE : 0 ≤ KE) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ η η', dist η ηtrue < ρ → dist η' ηtrue < ρ →
      ‖H.momentMap γ η' - H.momentMap γ η - fderiv ℝ (H.momentMap γ) η (η' - η)‖ ≤
        L₂ * ‖η' - η‖ ^ 2)
    (hσ : ∀ η, dist η ηtrue < ρ → ∀ x, ∃ x', H.residualJacobian γ η *ᵥ x' =
      H.residualJacobian γ η *ᵥ x ∧
      x' ⬝ᵥ x' ≤ c * ((H.residualJacobian γ η *ᵥ x) ⬝ᵥ (H.residualJacobian γ η *ᵥ x)))
    (hE : ∀ η, dist η ηtrue < ρ → ∃ ηb, H.momentMap γ ηb = H.momentMap γ ηtrue ∧
      ‖η - ηb‖ ≤ KE * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖)
    {η : H.ProdFun} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμK : μ ≤ K * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖)
    (hμpos : H.solvedChargeResidual γ (H.momentMap γ ηtrue) η ≠ 0 → 0 < μ)
    (hη : dist η ηtrue + (Real.sqrt c * Real.sqrt (Fintype.card V) + KE) *
      ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ < ρ) :
    ‖H.lmStep γ (H.momentMap γ ηtrue) μ 1 η - η‖ ≤
        Real.sqrt c * Real.sqrt (Fintype.card V) *
          ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ ∧
      ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (H.lmStep γ (H.momentMap γ ηtrue) μ 1 η)‖ ≤
        (L₂ * (Real.sqrt c * Real.sqrt (Fintype.card V)) ^ 2 +
            Real.sqrt (Fintype.card V) * L₂ * KE ^ 2 + K * c * Real.sqrt (Fintype.card V)) *
          ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) η‖ ^ 2 := by
  set E := H.momentMap γ ηtrue with hEdef
  have hres : ∀ y : H.ProdFun, H.solvedChargeResidual γ E y = H.momentMap γ y - E :=
    fun _ => rfl
  set e := H.solvedChargeResidual γ E η with hedef
  set J := H.residualJacobian γ η with hJdef
  set A := Real.sqrt c * Real.sqrt (Fintype.card V) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have he0 : 0 ≤ ‖e‖ := norm_nonneg _
  by_cases he : e = 0
  · have he' : H.solvedChargeResidual γ E η = 0 := he
    rw [lmStep_of_solvedChargeResidual_eq_zero γ E μ 1 he', sub_self, norm_zero, he', norm_zero]
    exact ⟨by positivity, by positivity⟩
  have hμ : 0 < μ := hμpos he
  have hη0 : dist η ηtrue < ρ := by
    have := mul_nonneg (add_nonneg hA0 hKE) he0
    linarith
  have hηb : dist η ηtrue + KE * ‖e‖ < ρ := by
    have := mul_nonneg hA0 he0
    linarith
  -- the damped solve
  set Mx := Jᵀ * J + μ • (1 : Matrix (Σ R : V, H.Production R) (Σ R : V, H.Production R) ℝ) +
    H.gaugeProjector with hMx
  set z := Mx⁻¹ *ᵥ (Jᵀ *ᵥ e) with hzdef
  obtain ⟨-, hz⟩ := normalSolve_spec J (sum_residualJacobian γ η) hμ0
    (isUnit_det_normalMatrix_of_pos J hμ)
    (gaugeProjector_mulVec_transpose_mulVec J (sum_residualJacobian γ η) e)
  rw [← hMx, ← hzdef] at hz
  -- the minimum-norm solution
  set v := MoorePenrose.matrixPseudoInverse J *ᵥ e with hvdef
  have hv2 : v ⬝ᵥ v ≤ c * (e ⬝ᵥ e) := MoorePenrose.matrixPseudoInverse_dotProduct_le hc (hσ η hη0) e
  obtain ⟨hzv, hJw⟩ :=
    MoorePenrose.dampedSolve_le_matrixPseudoInverse J hμ (e := e) (z := z) (by rw [← hz])
  replace hJw := hJw c (hσ η hη0)
  rw [← hvdef] at hzv hJw
  -- lengths
  have hvlen : ‖WithLp.toLp 2 v‖ ≤ A * ‖e‖ := by
    refine (norm_toLp_le_of_dotProduct_le hv2).trans ?_
    rw [hAdef, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_toLp_le_sqrt_card_mul e) (Real.sqrt_nonneg _)
  have hzlen : ‖WithLp.toLp 2 z‖ ≤ A * ‖e‖ := by
    have h1 := norm_toLp_le_of_dotProduct_le (x := z) (y := v) (c := 1) (by simpa using hzv)
    rw [Real.sqrt_one, one_mul] at h1
    exact h1.trans hvlen
  have hstep : H.lmStep γ E μ 1 η - η = Sigma.curry (-z) := by
    rw [lmStep_eq, lmDirection_eq, gaugeFixedSolve_eq, one_smul, add_sub_cancel_left]
    funext R p
    simp [Sigma.curry, hzdef, hMx, hJdef, hedef]
  have hlen : ‖H.lmStep γ E μ 1 η - η‖ ≤ A * ‖e‖ := by
    rw [hstep]
    refine (norm_sigmaCurry_le _).trans ?_
    rw [WithLp.toLp_neg, norm_neg]
    exact hzlen
  refine ⟨hlen, ?_⟩
  set η' := H.lmStep γ E μ 1 η with hη'def
  have hη' : dist η' ηtrue < ρ := by
    calc dist η' ηtrue ≤ dist η' η + dist η ηtrue := dist_triangle _ _ _
      _ = ‖η' - η‖ + dist η ηtrue := by rw [dist_eq_norm]
      _ ≤ A * ‖e‖ + dist η ηtrue := by gcongr
      _ < ρ := by
        have := mul_nonneg hKE he0
        linarith
  have hlin : fderiv ℝ (H.momentMap γ) η (η' - η) = -(J *ᵥ z) := by
    rw [hstep, ← residualJacobian_mulVec, ← hJdef, mulVec_neg]
  have hsplit : H.solvedChargeResidual γ E η' =
      (H.momentMap γ η' - H.momentMap γ η - fderiv ℝ (H.momentMap γ) η (η' - η)) +
        ((J *ᵥ (v - z)) - (J *ᵥ v - e)) := by
    rw [hres, hlin, hedef, hres, mulVec_sub]
    funext R
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  have hdef := norm_toLp_linearDefect_le hL₂ hT hE hη0 hηb
  have hdef' : ‖J *ᵥ v - e‖ ≤ Real.sqrt (Fintype.card V) * L₂ * KE ^ 2 * ‖e‖ ^ 2 :=
    (norm_le_norm_toLp _).trans hdef
  have hJwlen : ‖J *ᵥ (v - z)‖ ≤ K * c * Real.sqrt (Fintype.card V) * ‖e‖ ^ 2 := by
    have h1 : (J *ᵥ (v - z)) ⬝ᵥ (J *ᵥ (v - z)) ≤ (μ ^ 2 * c) * (z ⬝ᵥ z) := hJw
    have h2 := norm_toLp_le_of_dotProduct_le h1
    rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ0] at h2
    have : ‖WithLp.toLp 2 z‖ ≤ Real.sqrt c * (Real.sqrt (Fintype.card V) * ‖e‖) := by
      rw [← mul_assoc]
      exact hzlen
    refine (norm_le_norm_toLp _).trans (h2.trans ?_)
    calc μ * Real.sqrt c * ‖WithLp.toLp 2 z‖ ≤
        (K * ‖e‖) * Real.sqrt c * (Real.sqrt c * (Real.sqrt (Fintype.card V) * ‖e‖)) := by
          gcongr
      _ = K * (Real.sqrt c * Real.sqrt c) * Real.sqrt (Fintype.card V) * ‖e‖ ^ 2 := by ring
      _ = K * c * Real.sqrt (Fintype.card V) * ‖e‖ ^ 2 := by rw [Real.mul_self_sqrt hc]
  rw [hsplit]
  calc ‖H.momentMap γ η' - H.momentMap γ η - fderiv ℝ (H.momentMap γ) η (η' - η) +
        ((J *ᵥ (v - z)) - (J *ᵥ v - e))‖
      ≤ L₂ * ‖η' - η‖ ^ 2 + (‖J *ᵥ (v - z)‖ + ‖J *ᵥ v - e‖) :=
        (norm_add_le _ _).trans (add_le_add (hT η η' hη0 hη') (norm_sub_le _ _))
    _ ≤ L₂ * (A * ‖e‖) ^ 2 + (K * c * Real.sqrt (Fintype.card V) * ‖e‖ ^ 2 +
        Real.sqrt (Fintype.card V) * L₂ * KE ^ 2 * ‖e‖ ^ 2) := by gcongr
    _ = (L₂ * A ^ 2 + Real.sqrt (Fintype.card V) * L₂ * KE ^ 2 +
        K * c * Real.sqrt (Fintype.card V)) * ‖e‖ ^ 2 := by ring

end Steps

/-! ### Convergence to a point of the fiber -/

section Converge

variable {γ ηtrue : H.ProdFun}

/-- **A contracting residual gives convergence to a point of the fiber.** Let the solved charges
`Γ̄` be continuous in the logits, and let a sequence `x_t` of logits with gauge-fixed steps satisfy,
within `r` of logits `ηtrue`, `‖x_{t+1} − x_t‖ ≤ A·‖e(x_t)‖` and
`‖e(x_{t+1})‖ ≤ q·‖e(x_t)‖ + B·‖e(x_t)‖²` (`0 ≤ q < 1`, `A, B ≥ 0`), `e` the solved-charge residual
for `Γ̄^tgt = Γ̄(ηtrue)`, from a start with `B·‖e(x₀)‖ ≤ (1 − q)/2` and
`dist(x₀, ηtrue) + A·‖e(x₀)‖·2/(1 − q) < r`. Then the sequence stays within `r`, the residual
contracts by `(1 + q)/2`, and the sequence converges to logits `xl` within `r` of `ηtrue` with
`Γ̄(xl) = Γ̄^tgt`; the displacements `x_t − xl` are gauge-fixed and bounded by
`A·‖e(x_t)‖·2/(1 − q)`; and the distance `d_t` to the gauge orbit of `xl` tends to `0`, with
`d_t ≤ ‖x_t − xl‖ ≤ 2·d_t`. -/
theorem exists_fiber_limit (hWc : Continuous (H.momentMap γ)) {x : ℕ → H.ProdFun}
    {r A B q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ t, dist (x t) ηtrue < r →
      ‖x (t + 1) - x t‖ ≤ A * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x t)‖ ∧
      ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x (t + 1))‖ ≤
        q * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x t)‖ +
          B * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x t)‖ ^ 2)
    (hgf : ∀ t, H.IsGaugeFixed (x (t + 1) - x t))
    (hsmall : B * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x 0)‖ ≤ (1 - q) / 2)
    (hstart : dist (x 0) ηtrue +
      A * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x 0)‖ * (2 / (1 - q)) < r) :
    ∃ xl : H.ProdFun, H.momentMap γ xl = H.momentMap γ ηtrue ∧ dist xl ηtrue ≤ r ∧
      Tendsto x atTop (𝓝 xl) ∧ (∀ t, dist (x t) ηtrue < r) ∧
      (∀ t, ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x (t + 1))‖ ≤
        (1 + q) / 2 * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x t)‖) ∧
      (∀ t, ‖x t - xl‖ ≤ A * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x t)‖ * (2
          / (1 - q))) ∧
      (∀ t, H.IsGaugeFixed (x t - xl)) ∧
      Tendsto (fun t => Metric.infDist (x t) {η | H.IsGaugeShift xl η}) atTop (𝓝 0) ∧
      ∀ t, Metric.infDist (x t) {η | H.IsGaugeShift xl η} ≤ ‖x t - xl‖ ∧
        ‖x t - xl‖ ≤ 2 * Metric.infDist (x t) {η | H.IsGaugeShift xl η} := by
  set E := H.momentMap γ ηtrue with hEdef
  have hres : ∀ y : H.ProdFun, H.solvedChargeResidual γ E y = H.momentMap γ y - E :=
    fun _ => rfl
  set Φ : H.ProdFun → ℝ := fun η => ‖H.solvedChargeResidual γ E η‖ with hΦdef
  have hΦc : Continuous Φ := by
    have : Φ = fun η => ‖H.momentMap γ η - E‖ := by
      funext η
      simp only [hΦdef, hres]
    rw [this]
    exact (hWc.sub continuous_const).norm
  obtain ⟨hin, hcontr, xl, hxl, htail⟩ := exists_limit_of_step_bounds (Φ := Φ)
    (fun _ => norm_nonneg _) hA hB hq0 hq1 hstep hsmall hstart
  -- the residual tends to zero, and the limit is on the fiber
  have hΦlim : Tendsto (fun t => Φ (x t)) atTop (𝓝 0) :=
    tendsto_zero_of_contract (q := (1 + q) / 2) (by positivity) (by linarith)
      (fun t => norm_nonneg _) hcontr
  have hΦxl : Φ xl = 0 := tendsto_nhds_unique ((hΦc.tendsto xl).comp hxl) hΦlim
  have hWxl : H.momentMap γ xl = E := by
    have h := norm_eq_zero.mp hΦxl
    rw [hres, sub_eq_zero] at h
    exact h
  -- the limit is in the ball, and the displacements are gauge-fixed
  have hxlr : dist xl ηtrue ≤ r :=
    le_of_tendsto ((continuous_id.dist continuous_const).tendsto xl |>.comp hxl)
      (Eventually.of_forall fun t => (hin t).le)
  have hgf0 : ∀ t, H.IsGaugeFixed (x t - x 0) := by
    intro t
    induction t with
    | zero =>
      intro R
      simp
    | succ t ih =>
      have := (hgf t).add ih
      simpa [sub_add_sub_cancel] using this
  have hgfl : H.IsGaugeFixed (xl - x 0) :=
    isClosed_isGaugeFixed.mem_of_tendsto ((hxl.sub tendsto_const_nhds))
      (Eventually.of_forall hgf0)
  have hgft : ∀ t, H.IsGaugeFixed (x t - xl) := fun t => by
    have := (hgf0 t).sub hgfl
    simpa [sub_sub_sub_cancel_right] using this
  have hmem : xl ∈ {η | H.IsGaugeShift xl η} := mem_gaugeOrbit_self H xl
  have hd_le : ∀ t, Metric.infDist (x t) {η | H.IsGaugeShift xl η} ≤ ‖x t - xl‖ := fun t => by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hmem
  have hle_d : ∀ t, ‖x t - xl‖ ≤ 2 * Metric.infDist (x t) {η | H.IsGaugeShift xl η} :=
    fun t => by
      have h := norm_le_two_mul_infDist_gaugeOrbit (hgft t) xl
      rwa [add_sub_cancel] at h
  have hn : Tendsto (fun t => ‖x t - xl‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hxl
  exact ⟨xl, hWxl, hxlr, hxl, hin, hcontr, htail, hgft,
    squeeze_zero (fun t => Metric.infDist_nonneg) hd_le hn, fun t => ⟨hd_le t, hle_d t⟩⟩

/-- **A quadratically contracting residual gives quadratic convergence to the gauge orbit of a fiber
point.** Let the solved charges `Γ̄` be continuous in the logits, and Lipschitz with constant
`L₁ ≥ 0` on the ball of radius `ρ` about logits `ηtrue`, and let a sequence `x_t` of logits with
gauge-fixed steps satisfy, within `r < ρ` of `ηtrue`, `‖x_{t+1} − x_t‖ ≤ A·‖e(x_t)‖` and
`‖e(x_{t+1})‖ ≤ B·‖e(x_t)‖²` (`A, B ≥ 0`), `e` the solved-charge residual for `Γ̄^tgt = Γ̄(ηtrue)`,
from a start with `B·‖e(x₀)‖ ≤ 1/2` and `dist(x₀, ηtrue) + 2A·‖e(x₀)‖ < r`. Then there are logits
`xl` with `Γ̄(xl) = Γ̄^tgt` such that the distance `d_t` of `x_t` to the gauge orbit of `xl` tends
to `0`, and `d_{t+1} ≤ 8·A·B·L₁²·d_t²`. -/
theorem exists_quadratic_limit (hWc : Continuous (H.momentMap γ)) {x : ℕ → H.ProdFun}
    {r ρ A B L₁ : ℝ} (hrρ : r < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL₁ : 0 ≤ L₁)
    (hlip : ∀ η η', dist η ηtrue < ρ → dist η' ηtrue < ρ →
      ‖H.momentMap γ η - H.momentMap γ η'‖ ≤ L₁ * ‖η - η'‖)
    (hstep : ∀ t, dist (x t) ηtrue < r →
      ‖x (t + 1) - x t‖ ≤ A * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x t)‖ ∧
      ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x (t + 1))‖ ≤
        B * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x t)‖ ^ 2)
    (hgf : ∀ t, H.IsGaugeFixed (x (t + 1) - x t))
    (hsmall : B * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x 0)‖ ≤ 1 / 2)
    (hstart : dist (x 0) ηtrue + A
        * ‖H.solvedChargeResidual γ (H.momentMap γ ηtrue) (x 0)‖ * 2 < r) :
    ∃ xl : H.ProdFun, H.momentMap γ xl = H.momentMap γ ηtrue ∧
      Tendsto (fun t => Metric.infDist (x t) {η | H.IsGaugeShift xl η}) atTop (𝓝 0) ∧
      ∀ t, Metric.infDist (x (t + 1)) {η | H.IsGaugeShift xl η} ≤
        8 * A * B * L₁ ^ 2 * Metric.infDist (x t) {η | H.IsGaugeShift xl η} ^ 2 := by
  set E := H.momentMap γ ηtrue with hEdef
  have hres : ∀ y : H.ProdFun, H.solvedChargeResidual γ E y = H.momentMap γ y - E :=
    fun _ => rfl
  obtain ⟨xl, hWxl, hxlr, -, hin, -, htail, -, htend, hd⟩ := exists_fiber_limit (q := 0)
    hWc hA hB le_rfl zero_lt_one
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hstep t ht
      exact ⟨h1, by rw [zero_mul, zero_add]; exact h2⟩) hgf
    (by rw [sub_zero]; exact hsmall) (by rw [sub_zero, div_one]; exact hstart)
  simp only [sub_zero, div_one] at htail
  refine ⟨xl, hWxl, htend, fun t => ?_⟩
  set O := {η | H.IsGaugeShift xl η} with hOdef
  have hxtρ : dist (x t) ηtrue < ρ := (hin t).trans hrρ
  have hxlρ : dist xl ηtrue < ρ := lt_of_le_of_lt hxlr hrρ
  have hΦt : ‖H.solvedChargeResidual γ E (x t)‖ ≤ L₁ * ‖x t - xl‖ := by
    rw [hres, hEdef, ← hWxl]
    exact hlip (x t) xl hxtρ hxlρ
  have hΦ0 : 0 ≤ ‖H.solvedChargeResidual γ E (x t)‖ := norm_nonneg _
  have hΦt2 : ‖H.solvedChargeResidual γ E (x t)‖ ^ 2 ≤ (L₁ * (2 * Metric.infDist (x t) O)) ^ 2 :=
    pow_le_pow_left₀ hΦ0 (hΦt.trans (mul_le_mul_of_nonneg_left (hd t).2 hL₁)) 2
  have hs2 := (hstep t (hin t)).2
  calc Metric.infDist (x (t + 1)) O ≤ ‖x (t + 1) - xl‖ := (hd _).1
    _ ≤ A * ‖H.solvedChargeResidual γ E (x (t + 1))‖ * 2 := htail _
    _ ≤ A * (B * (L₁ * (2 * Metric.infDist (x t) O)) ^ 2) * 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA) (by norm_num)
        exact hs2.trans (mul_le_mul_of_nonneg_left hΦt2 hB)
    _ = 8 * A * B * L₁ ^ 2 * Metric.infDist (x t) O ^ 2 := by ring

end Converge

end Skeleton

end PricedGrammars

end FullStepConvergence
