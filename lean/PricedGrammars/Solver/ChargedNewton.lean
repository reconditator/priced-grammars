/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Solver.TangentCalculus
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# The Newton–policy step at general shares and its iteration

The Newton–policy step at a state `x` solves the tangent equation `z = T_x(z)`, which is the
vector `x⁺ = (1 − D_x)⁻¹·k_x`. This file is its theory at a general charge and general
unnormalised shares. Three identities do all the work: the tangent map is exact on its base point,
`D_x·x = Φ_{γ,m}(x) − k_x`; the tangent map evaluated at a fixed point overshoots it by the error
source, `T_x(Γ̄) − Γ̄ = G_x ≥ 0`; and the tangent map dominates the operator everywhere,
`Φ_{γ,m}(z) ≤ T_x(z)`. Together, wherever `1 − D_x` is invertible with nonnegative inverse, they
give the exact error `x⁺ − Γ̄ = (1 − D_x)⁻¹·G_x ≥ 0`, the Newton form
`x⁺ = x − (1 − D_x)⁻¹·e_x`, and that `x⁺` is again a supersolution. At a supersolution the
step in addition decreases, `x⁺ ≤ Φ_{γ,m}(x) ≤ x`, so the iteration is antitone and squeezed
between `Γ̄` and its start; its limit is a fixed point, hence `Γ̄`.

## Main results

* `Skeleton.newtonStep_eq_sub_inv_one_sub_mulVec_residual` — `x⁺ = x − (1 − D_x)⁻¹·e_x`,
  the Newton step of the residual map.
* `Skeleton.newtonStep_sub_eq_inv_one_sub_mulVec_errorSource` — the exact error
  `x⁺ − Γ̄ = (1 − D_x)⁻¹·G_x`.
* `Skeleton.inv_one_sub_tangentMap_mulVec_errorSource_nonneg`,
  `Skeleton.le_newtonStep`, `Skeleton.isSupersolution_newtonStep` — the correction is
  nonnegative, `Γ̄ ≤ x⁺`, and `x⁺` is a supersolution, at every trial state with a subcritical
  tangent map.
* `Skeleton.newtonStep_le_self`, `Skeleton.newtonStep_le_chargedPhiAtShares` — at a
  supersolution, `x⁺ ≤ Φ_{γ,m}(x) ≤ x`.
* `Skeleton.isSupersolution_newtonIter`, `Skeleton.antitone_newtonIter`, `Skeleton.le_newtonIter`,
  `Skeleton.tendsto_newtonIter` — from a supersolution the iteration stays a supersolution,
  decreases, stays at or above `Γ̄`, and converges to `Γ̄`.

## Modeling decisions

* **Two hypothesis strengths for the step.** The identities and the supersolution property of
  `x⁺` are proved at a *trial* state carrying `ρ(D_x) < 1` (or just invertibility of `1 − D_x`
  where nonnegativity of the inverse is not used); the decrease `x⁺ ≤ Φ_{γ,m}(x) ≤ x` and the
  whole iteration theory ask that the state be a supersolution, where subcriticality is automatic.
* **The inverse is Mathlib's `Matrix.inv`**, with a junk value at a singular matrix; every
  statement here supplies the invertibility that rules the junk value out.
* **The reference `Γ̄` is a hypothesised nonnegative fixed point**, never the junk-valued from-zero
  solve; uniqueness of the nonnegative fixed point is the comparison, which is also what
  identifies the limit of the iteration.
* **Convergence is in the product topology** of `V → ℝ`, obtained coordinatewise as the infimum
  of an antitone sequence bounded below by `Γ̄`.
* **Unnormalised shares are never normalised**: the hypotheses are a positive charge and positive
  unnormalised shares, and no share row or probability row is formed or edited.

## Scope

No rate of convergence is proved here: the statements are monotonicity, the exact error and the
limit, not the quadratic contraction or any step count. Nothing here treats an inexact inner
solve, a damped step, or a start state that is not a supersolution and has `ρ(D_x) ≥ 1` (where the
step can leave the nonnegative orthant).

## Tags

Newton step, policy iteration, supersolution, monotone convergence, resolvent
-/

@[expose] public section

open Filter

open scoped BigOperators Matrix Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {γ m : G.ProdFun}

/-! ### The Newton step at a trial state -/

/-- **The tangent step is the Newton step of the residual map**: where `1 − D_x` is invertible, `x⁺
= x − (1 − D_x)⁻¹·e_x`. -/
theorem newtonStep_eq_sub_inv_one_sub_mulVec_residual {x : V → ℝ}
    (hdet : IsUnit (1 - G.tangentMap γ m x).det) :
    G.newtonStep γ m x = x - (1 - G.tangentMap γ m x)⁻¹ *ᵥ G.residual γ m x := by
  have hkey : (1 - G.tangentMap γ m x) *ᵥ
      (x - (1 - G.tangentMap γ m x)⁻¹ *ᵥ G.residual γ m x) = G.tangentConst γ m x := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      tangentMap_mulVec_eq_sub γ m x]
    funext R
    simp only [Pi.sub_apply, residual_apply]
    ring
  rw [newtonStep_eq, ← hkey, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- **The Newton correction**: where `1 − D_x` is invertible, `x − x⁺ = (1 − D_x)⁻¹·e_x`. -/
theorem sub_newtonStep_eq_inv_one_sub_mulVec_residual {x : V → ℝ}
    (hdet : IsUnit (1 - G.tangentMap γ m x).det) :
    x - G.newtonStep γ m x = (1 - G.tangentMap γ m x)⁻¹ *ᵥ G.residual γ m x := by
  rw [newtonStep_eq_sub_inv_one_sub_mulVec_residual hdet, sub_sub_cancel]

/-- **The exact error of the Newton step**: where `1 − D_x` is invertible, `x⁺ − Γ = (1 −
D_x)⁻¹·G_x`. Here `Γ` is a nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a
positive charge, `m` is a vector of unnormalised shares and `x` is nonnegative. -/
theorem newtonStep_sub_eq_inv_one_sub_mulVec_errorSource (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hx : ∀ S, 0 ≤ x S) (hdet : IsUnit (1 - G.tangentMap γ m x).det) :
    G.newtonStep γ m x - Γ = (1 - G.tangentMap γ m x)⁻¹ *ᵥ G.errorSource γ m Γ x := by
  have hkey : (1 - G.tangentMap γ m x) *ᵥ (G.newtonStep γ m x - Γ)
      = G.errorSource γ m Γ x := by
    rw [Matrix.mulVec_sub, newtonStep_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← tangentAffine_sub_eq_errorSource hγ hm hΓ hx, tangentAffine_eq]
    funext R
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [← hkey, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **The resolvent applied to the error source is nonnegative**, at every trial state with a
subcritical tangent map: the Newton step never undershoots the fixed point. Here `γ` is a positive
charge, `m` unnormalised shares and the fixed point nonnegative. -/
theorem inv_one_sub_tangentMap_mulVec_errorSource_nonneg (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hρ : Matrix.realRadius (G.tangentMap γ m x) < 1) (R : V) :
    0 ≤ ((1 - G.tangentMap γ m x)⁻¹ *ᵥ G.errorSource γ m Γ x) R :=
  Matrix.mulVec_nonneg (fun i j => inv_one_sub_tangentMap_nonneg hm hρ i j)
    (fun S => errorSource_nonneg (fun T q => (hγ T q).le) (fun T q => (hm T q).le) hΓ.1 x S) R

/-- **The Newton step never undershoots the fixed point**: `Γ ≤ x⁺` at every trial state with a
subcritical tangent map. Here `γ` is a positive charge, `m` is a vector of unnormalised shares, `Γ`
is a nonnegative fixed point of the charged operator at `γ` and `m`, and the trial state `x` is
nonnegative. -/
theorem le_newtonStep (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : ∀ S, 0 ≤ x S)
    (hρ : Matrix.realRadius (G.tangentMap γ m x) < 1) (R : V) : Γ R ≤ G.newtonStep γ m x R := by
  have hd := congrFun (newtonStep_sub_eq_inv_one_sub_mulVec_errorSource hγ hm hΓ hx
    (isUnit_det_one_sub_tangentMap hρ)) R
  have hnn := inv_one_sub_tangentMap_mulVec_errorSource_nonneg hγ hm hΓ hρ R
  simp only [Pi.sub_apply] at hd
  linarith

/-- **The Newton step of a trial state with subcritical tangent map is a supersolution.** Here `γ`
is a positive charge, `m` is a vector of unnormalised shares, the charged operator at `γ` and `m`
has a nonnegative fixed point and the trial state is nonnegative. -/
theorem isSupersolution_newtonStep (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : ∀ S, 0 ≤ x S)
    (hρ : Matrix.realRadius (G.tangentMap γ m x) < 1) :
    G.IsSupersolution γ m (G.newtonStep γ m x) := by
  have hnn : ∀ R, 0 ≤ G.newtonStep γ m x R := fun R =>
    (hΓ.1 R).trans (le_newtonStep hγ hm hΓ hx hρ R)
  refine ⟨hnn, fun R => ?_⟩
  have hfix := congrFun (G.newtonStep_eq_tangentAffine (isUnit_det_one_sub_tangentMap hρ)) R
  exact (chargedPhiAtShares_le_tangentAffine hγ hm hx hnn R).trans hfix.symm.le

/-! ### The Newton step at a supersolution -/

/-- **The Newton step decreases a supersolution**: `x⁺ ≤ x`. Here `m` is a vector of unnormalised
shares and the tangent map at `x` has spectral radius below one. -/
theorem newtonStep_le_self (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) (hρ : Matrix.realRadius (G.tangentMap γ m x) < 1) (R : V) :
    G.newtonStep γ m x R ≤ x R := by
  have hd := congrFun (sub_newtonStep_eq_inv_one_sub_mulVec_residual
    (isUnit_det_one_sub_tangentMap hρ)) R
  have hnn : 0 ≤ ((1 - G.tangentMap γ m x)⁻¹ *ᵥ G.residual γ m x) R :=
    Matrix.mulVec_nonneg (fun i j => inv_one_sub_tangentMap_nonneg hm hρ i j)
      (fun S => by rw [residual_apply]; linarith [hx.2 S]) R
  simp only [Pi.sub_apply] at hd
  linarith

/-- **The Newton step at a supersolution lands below one operator step**: `x⁺ ≤ Φ_{γ,m}(x)`. Here
`m` is a vector of unnormalised shares and the tangent map at `x` has spectral radius below one. -/
theorem newtonStep_le_chargedPhiAtShares (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) (hρ : Matrix.realRadius (G.tangentMap γ m x) < 1)
    (R : V) : G.newtonStep γ m x R ≤ G.chargedPhiAtShares γ m x R := by
  have hDnn : ∀ i j, 0 ≤ G.tangentMap γ m x i j := fun i j =>
    ChargedSolveAnalytic.tangentMap_nonneg (fun T q => (hm T q).le) x i j
  have hle : ∀ S, 0 ≤ (x - G.newtonStep γ m x) S := fun S => by
    simp only [Pi.sub_apply]
    linarith [newtonStep_le_self hm hx hρ S]
  have hDpos : 0 ≤ (G.tangentMap γ m x).mulVec (x - G.newtonStep γ m x) R :=
    Matrix.mulVec_nonneg hDnn hle R
  have h1 : G.tangentConst γ m x R + (G.tangentMap γ m x).mulVec x R
      = G.chargedPhiAtShares γ m x R :=
    congrFun (tangentAffine_self γ m x) R
  have h2 : G.newtonStep γ m x R
      = G.tangentConst γ m x R + (G.tangentMap γ m x).mulVec (G.newtonStep γ m x) R :=
    congrFun (G.newtonStep_eq_tangentAffine (isUnit_det_one_sub_tangentMap hρ)) R
  rw [Matrix.mulVec_sub] at hDpos
  simp only [Pi.sub_apply] at hDpos
  linarith

/-! ### The Newton iteration from a supersolution -/

/-- **Every Newton iterate from a supersolution is a supersolution.** Here `Γ` is a nonnegative
fixed point of the charged operator at `γ` and `m`, `γ` is a positive charge and `m` is a vector of
unnormalised shares. -/
theorem isSupersolution_newtonIter (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hx : G.IsSupersolution γ m x) (j : ℕ) :
    G.IsSupersolution γ m (G.newtonIter γ m x j) := by
  induction j with
  | zero => exact hx
  | succ j ih =>
      rw [newtonIter_succ]
      exact isSupersolution_newtonStep hγ hm hΓ ih.1
        (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm ih)

/-- **The Newton iteration from a supersolution decreases.** Here `Γ` is a nonnegative fixed point
of the charged operator at `γ` and `m`, `γ` is a positive charge and `m` is a vector of unnormalised
shares. -/
theorem antitone_newtonIter (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hx : G.IsSupersolution γ m x) : Antitone (G.newtonIter γ m x) := by
  refine antitone_nat_of_succ_le fun j R => ?_
  have ih := isSupersolution_newtonIter hγ hm hΓ hx j
  rw [newtonIter_succ]
  exact newtonStep_le_self hm ih
    (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm ih) R

/-- **The Newton iteration from a supersolution stays at or above the fixed point.** Here `γ` is a
positive charge, `m` is a vector of unnormalised shares and the fixed point `Γ` is nonnegative. -/
theorem le_newtonIter (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSupersolution γ m x) (j : ℕ) :
    Γ ≤ G.newtonIter γ m x j :=
  ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hΓ.isSubsolution
    (isSupersolution_newtonIter hγ hm hΓ hx j)

/-- **The Newton iteration from a supersolution converges to the fixed point.** Here `γ` is a
positive charge, `m` is a vector of unnormalised shares and the fixed point `Γ` is nonnegative. -/
theorem tendsto_newtonIter (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hx : G.IsSupersolution γ m x) :
    Tendsto (G.newtonIter γ m x) atTop (𝓝 Γ) := by
  have hanti := antitone_newtonIter hγ hm hΓ hx
  have hiter := isSupersolution_newtonIter hγ hm hΓ hx
  have hlow := le_newtonIter hγ hm hΓ hx
  have hantiR : ∀ R, Antitone fun j => G.newtonIter γ m x j R := fun R _ _ hab => hanti hab R
  have hbdd : ∀ R, BddBelow (Set.range fun j => G.newtonIter γ m x j R) := fun R =>
    ⟨Γ R, by rintro _ ⟨j, rfl⟩; exact hlow j R⟩
  have htend : Tendsto (G.newtonIter γ m x) atTop
      (𝓝 fun R => ⨅ k, G.newtonIter γ m x k R) :=
    tendsto_pi_nhds.2 fun R => tendsto_atTop_ciInf (hantiR R) (hbdd R)
  have hLle : ∀ (j : ℕ) (R : V), (⨅ k, G.newtonIter γ m x k R) ≤ G.newtonIter γ m x j R :=
    fun j R => ciInf_le (hbdd R) j
  have hL0 : ∀ R, 0 ≤ ⨅ k, G.newtonIter γ m x k R := fun R =>
    (hΓ.1 R).trans (le_ciInf fun j => hlow j R)
  have hsub : ∀ R, (⨅ k, G.newtonIter γ m x k R)
      ≤ G.chargedPhiAtShares γ m (fun S => ⨅ k, G.newtonIter γ m x k S) R := by
    intro R
    have hcont := ChargedSolveBracket.continuousAt_chargedPhiAtShares hγ hm hL0 R
    have hcomp : Tendsto (fun j => G.chargedPhiAtShares γ m (G.newtonIter γ m x j) R) atTop
        (𝓝 (G.chargedPhiAtShares γ m (fun S => ⨅ k, G.newtonIter γ m x k S) R)) :=
      hcont.tendsto.comp htend
    refine ge_of_tendsto' hcomp fun j => ?_
    refine (hLle (j + 1) R).trans ?_
    rw [newtonIter_succ]
    exact newtonStep_le_chargedPhiAtShares hm (hiter j)
      (realRadius_tangentMap_lt_one_of_isSupersolution hγ hm (hiter j)) R
  have hsuper : ∀ R, G.chargedPhiAtShares γ m (fun S => ⨅ k, G.newtonIter γ m x k S) R
      ≤ ⨅ k, G.newtonIter γ m x k R := by
    intro R
    refine le_ciInf fun j => ?_
    exact (chargedPhiAtShares_mono_of_nonneg hγ hm hL0 (fun S => hLle j S) R).trans ((hiter j).2 R)
  have hfix : G.IsNonnegFixedPoint γ m (fun S => ⨅ k, G.newtonIter γ m x k S) :=
    ⟨hL0, fun R => le_antisymm (hsuper R) (hsub R)⟩
  have hLW : (fun S => ⨅ k, G.newtonIter γ m x k S) = Γ :=
    le_antisymm
      (ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hfix.isSubsolution
        hΓ.isSupersolution)
      (ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hΓ.isSubsolution
        hfix.isSupersolution)
  rw [hLW] at htend
  exact htend

end Skeleton

end PricedGrammars
