/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.NeumannAgreement
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.NewtonPolicy
public import PricedGrammars.Countable.RuleCut
public import PricedGrammars.Countable.SolveRate
public import PricedGrammars.Countable.SolverObjects
public import PricedGrammars.Countable.TangentCalculus
public import PricedGrammars.Solver.ResolveChange
public import PricedGrammars.Solver.SolverCalculus
public import PricedGrammars.StructureChange.KeptRestriction
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Solver.ChargedNewton
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# A finite skeleton as a countable skeleton: the solver objects

For a finite skeleton `G`, read as the countable skeleton `G↑`
(`Skeleton.toCountableSkeleton`), the objects of the solver calculus that carry the same name on
both sides are the same objects: the tangent map of the charged operator at a vector, its constant
and its affine form, the solver Jacobian, the Newton step and the Newton iteration, the error
source, the subsolutions and the layer operator. Charges enter by `Skeleton.toCountableCharge`,
shares by `Skeleton.toCountableShares` (`m ↦ m / n_R`), vectors and real values by `ENNReal.ofReal`,
and a real matrix by `NonnegKernel.ofMatrix`.

## Main results

* `Skeleton.tangentMap_toCountableSkeleton`, `Skeleton.tangentConst_toCountableSkeleton`,
  `Skeleton.tangentAffine_toCountableSkeleton` — at a positive charge, unnormalised shares and a
  vector `x ≥ 0` (and `z ≥ 0` for the affine form), the countable tangent map is the kernel of the
  finite tangent matrix, and the constant and the affine form are the finite ones read in
  `[0, ∞]`.
* `Skeleton.solverJacobian_toCountableSkeleton` — on a productive skeleton, at a
  positive charge and unnormalised shares, the countable solver Jacobian is the kernel of the
  finite one.
* `Skeleton.newtonStep_toCountableSkeleton` — where the tangent map at `x ≥ 0` has real radius
  below one, the countable Newton step (the potential of the tangent constant) is the finite
  Newton step (the matrix inverse) read in `[0, ∞]`.
* `Skeleton.newtonIter_toCountableSkeleton` — from `x₀ ≥ 0`, where the tangent map has real radius
  below one at every iterate, the countable Newton iteration is the finite one read in `[0, ∞]`;
  `Skeleton.newtonIter_toCountableSkeleton_of_isSupersolution` — the same from a finite
  supersolution when the finite map has a fixed point.
* `Skeleton.errorSource_toCountableSkeleton` — at a positive charge, unnormalised shares and
  vectors `Γ, x ≥ 0`, the countable error source is the finite one read in `[0, ∞]`.
* `Skeleton.isSubsolution_toCountableSkeleton_iff` — a nonnegative vector is a subsolution of the
  countable charged operator iff it is one of the finite map.
* `Skeleton.layerPhiAtShares_toCountableSkeleton` — at a rule off the solved set, the countable
  layer operator at priced-in values `u ≥ 0` and a vector `x ≥ 0` is the finite layer operator at
  `x` restricted to the layer, read in `[0, ∞]`.
* `Skeleton.chargedFloorModulus_toCountableSkeleton` — at a positive charge, unnormalised shares and
  a vector `x > 0`, the floor modulus is the finite one read in `[0, ∞]`.
* `Skeleton.toCountableShares_rescaledKeptShares` — at nonnegative shares, the shares of the
  restriction along a kept family are the countable kept shares divided by their share scale.

## Modeling decisions

* **Standing hypotheses.** The pricing-map statements carry a positive charge and unnormalised
  shares, the hypotheses of `Skeleton.chargedPhiAtShares_toCountableSkeleton`; vectors are
  nonnegative.
* **The share normalisation.** The finite tangent map carries the factor `1/n_R`; the countable
  one reads it from the countable shares `m / n_R`. The countable error source carries no `1/n_R`
  for the same reason, and writes the square of a real difference as `(a − b)² + (b − a)²` with
  truncated subtraction, which is the real square for nonnegative `a, b`.
* **The Newton step below radius one.** The finite Newton step is `(1 − D_x)⁻¹ Φ^lin_x(0)` with
  Mathlib's inverse, the countable one is the Neumann series `Σ_k D_x^k Φ^lin_x(0)` in `[0, ∞]`;
  they are compared where the real radius of `D_x` is below one (the finite inverse is a junk
  value where `det (1 − D_x)` is not a unit). The bridge carries the radius hypothesis, which
  every finite supersolution meets (`Skeleton.realRadius_tangentMap_lt_one_of_isSupersolution`).
* **The layer operator.** The finite layer operator acts on vectors over the rules off the solved
  set `Vsol` (a layer skeleton); the countable one acts on vectors over all rules and holds the
  priced-in values on `Vsol`. They are compared at a rule off `Vsol`, the finite one at the
  restriction of the vector to the layer.

## Scope

* The Newton step and iteration are joined only where the real radius of the tangent map is below
  one; at larger radius the two objects are not compared.
* The finite theorems on these objects (the tangent calculus, Newton's monotone convergence, the
  error identities, the layer solve) are not re-derived here; both the finite and the countable
  theories stand on their own proofs, and this module joins their objects.
* The structural bound and its witness production are not joined: each side chooses its own
  witness.
* Two `example`s read the conclusions of `Skeleton.tangentAffine_self` and
  `Skeleton.newtonStep_le_self` from `CountableSkeleton.tangentAffine_self` and
  `CountableSkeleton.newtonStep_le_self`. A third reads `Skeleton.antitone_newtonIter` from
  `CountableSkeleton.antitone_newtonIter` at the finite theorem's own hypotheses.

## Tags

countable skeleton, finite skeleton, tangent map, Newton step, error source, layer operator
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The tangent map, its constant and its affine form -/

/-- The row `p ↦ Φ(R)²·(m_p/n_R)/γ_x(p)²` of the countable tangent objects, read from the finite row
`p ↦ Φ(R)²/n_R·(m_p/γ_x(p)²)`. Here `γ` is a positive charge, `m` is a vector of unnormalised shares
and `x` is nonnegative. -/
theorem tangentRow_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) :
    (fun R p => (G.toCountableSkeleton).chargedPhiAtShares (G.toCountableCharge γ)
        (G.toCountableShares m) (fun S => ENNReal.ofReal (x S)) R ^ 2 *
        (G.toCountableShares m R p / (G.toCountableSkeleton).prodCharge
          (G.toCountableCharge γ) (fun S => ENNReal.ofReal (x S)) p ^ 2)) =
      fun R p => ENNReal.ofReal (G.chargedPhiAtShares γ m x R ^ 2 / G.n R *
        (m R p / G.prodCharge γ x p ^ 2)) := by
  funext R p
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (G.n_pos R)
  have hw := prodCharge_pos_of_pos_charge hγ hx p
  have hΦ := chargedPhiAtShares_nonneg (fun R p => (hm R p).le) (fun R p => (hγ R p).le) hx R
  rw [chargedPhiAtShares_toCountableSkeleton hγ hm hx,
    prodCharge_toCountableSkeleton (fun R p => (hγ R p).le) hx, toCountableShares_apply,
    ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hn.le), ENNReal.ofReal_div_of_pos hn,
    ENNReal.ofReal_div_of_pos (pow_pos hw 2), ENNReal.ofReal_pow hΦ, ENNReal.ofReal_pow hw.le,
    ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- **The tangent map agrees**: at a positive charge, unnormalised shares and a vector `x ≥ 0`,
the countable tangent map at the countable shares `m / n_R` is the kernel of the finite tangent
matrix `D_x`. -/
theorem tangentMap_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) :
    (G.toCountableSkeleton).tangentMap (G.toCountableCharge γ) (G.toCountableShares m)
        (fun S => ENNReal.ofReal (x S)) = NonnegKernel.ofMatrix (G.tangentMap γ m x) := by
  have hrow : ∀ R p, 0 ≤ G.chargedPhiAtShares γ m x R ^ 2 / G.n R *
      (m R p / G.prodCharge γ x p ^ 2) := fun R p =>
    mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (hm R p).le (sq_nonneg _))
  rw [CountableSkeleton.tangentMap, tangentRow_toCountableSkeleton hγ hm hx,
    meanMatrix_toCountableSkeleton hrow]
  congr 1
  ext R S
  rw [meanMatrix_apply, tangentMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **The tangent constant agrees**: at a positive charge, unnormalised shares and a vector
`x ≥ 0`, the countable tangent constant is the finite one read in `[0, ∞]`. -/
theorem tangentConst_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) :
    (G.toCountableSkeleton).tangentConst (G.toCountableCharge γ) (G.toCountableShares m)
        (fun S => ENNReal.ofReal (x S)) = fun R => ENNReal.ofReal (G.tangentConst γ m x R) := by
  have hrow : ∀ R p, 0 ≤ G.chargedPhiAtShares γ m x R ^ 2 / G.n R *
      (m R p / G.prodCharge γ x p ^ 2) := fun R p =>
    mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (hm R p).le (sq_nonneg _))
  rw [CountableSkeleton.tangentConst, tangentRow_toCountableSkeleton hγ hm hx,
    chargePerNode_toCountableSkeleton (fun R p => (hγ R p).le) hrow]
  funext R
  rw [chargePerNode_apply, tangentConst_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **The affine tangent map agrees**: at a positive charge, unnormalised shares and vectors
`y, z ≥ 0`, the countable affine tangent map at `y` applied to `z` is the finite one read in
`[0, ∞]`. -/
theorem tangentAffine_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {y z : V → ℝ}
    (hy : ∀ S, 0 ≤ y S) (hz : ∀ S, 0 ≤ z S) :
    (G.toCountableSkeleton).tangentAffine (G.toCountableCharge γ) (G.toCountableShares m)
        (fun S => ENNReal.ofReal (y S)) (fun S => ENNReal.ofReal (z S)) =
      fun R => ENNReal.ofReal (G.tangentAffine γ m y z R) := by
  have hD := ChargedSolveAnalytic.tangentMap_nonneg (γ := γ) (fun R p => (hm R p).le) y
  rw [CountableSkeleton.tangentAffine, NonnegKernel.affineOrderHom_apply,
    tangentMap_toCountableSkeleton hγ hm hy, tangentConst_toCountableSkeleton hγ hm hy,
    NonnegKernel.ofMatrix_smul hD hz]
  funext R
  rw [Pi.add_apply, tangentAffine_eq, Pi.add_apply,
    ENNReal.ofReal_add (tangentConst_nonneg (fun R p => (hγ R p).le) (fun R p => (hm R p).le) y R)
      (Matrix.mulVec_nonneg hD hz R)]

/-- **The solver Jacobian agrees**: on a productive skeleton, at a positive charge
and unnormalised shares, the countable solver Jacobian is the kernel of the finite one. -/
theorem solverJacobian_toCountableSkeleton (hprod : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    (G.toCountableSkeleton).solverJacobian (G.toCountableCharge γ)
        (G.toCountableShares m) = NonnegKernel.ofMatrix (G.solverJacobian γ m) := by
  rw [CountableSkeleton.solverJacobian, chargedLfp_toCountableSkeleton hprod hγ hm,
    tangentMap_toCountableSkeleton hγ hm
      (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm
        hprod).1]
  rfl

/-- `Skeleton.tangentAffine_self` read from `CountableSkeleton.tangentAffine_self`. -/
example {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {y : V → ℝ} (hy : ∀ S, 0 ≤ y S) :
    G.tangentAffine γ m y y = G.chargedPhiAtShares γ m y := by
  have hΦ := chargedPhiAtShares_toCountableSkeleton hγ hm hy
  have h := CountableSkeleton.tangentAffine_self (γ := G.toCountableCharge γ)
    (isUnnormalizedShares_toCountableShares hm) (y := fun S => ENNReal.ofReal (y S))
    (fun R => by rw [hΦ]; exact ENNReal.ofReal_ne_top)
  rw [tangentAffine_toCountableSkeleton hγ hm hy hy, hΦ] at h
  funext R
  refine (ENNReal.ofReal_eq_ofReal_iff ?_ (chargedPhiAtShares_nonneg (fun R p => (hm R p).le)
    (fun R p => (hγ R p).le) hy R)).1 (congrFun h R)
  rw [tangentAffine_eq, Pi.add_apply]
  exact add_nonneg (tangentConst_nonneg (fun R p => (hγ R p).le) (fun R p => (hm R p).le) y R)
    (Matrix.mulVec_nonneg (ChargedSolveAnalytic.tangentMap_nonneg (fun R p => (hm R p).le) y) hy R)

/-! ### The Newton step and the Newton iteration -/

section Newton

variable [DecidableEq V]

/-- **The Newton step agrees below radius one**: at a positive charge, unnormalised shares and a
vector `x ≥ 0` at which the finite tangent map has real radius below one, the countable Newton
step (the potential of the tangent constant) is the finite Newton step `(1 − D_x)⁻¹ Φ^lin_x(0)`
read in `[0, ∞]`. -/
theorem newtonStep_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S)
    (hρ : (G.tangentMap γ m x).realRadius < 1) :
    (G.toCountableSkeleton).newtonStep (G.toCountableCharge γ) (G.toCountableShares m)
        (fun S => ENNReal.ofReal (x S)) = fun R => ENNReal.ofReal (G.newtonStep γ m x R) := by
  rw [CountableSkeleton.newtonStep, tangentMap_toCountableSkeleton hγ hm hx,
    tangentConst_toCountableSkeleton hγ hm hx,
    NonnegKernel.potential_ofMatrix_of_spectralRadius_lt_one
      (ChargedSolveAnalytic.tangentMap_nonneg (fun R p => (hm R p).le) x)
      (tangentConst_nonneg (fun R p => (hγ R p).le) (fun R p => (hm R p).le) x)
      ((Matrix.realRadius_lt_one_iff _).mp hρ),
    newtonStep_eq, inv_one_sub_tangentMap_mulVec_eq_neumannSolve hρ]

/-- **The Newton iteration agrees below radius one**: at a positive charge and unnormalised
shares, from `x₀ ≥ 0`, where the finite tangent map has real radius below one at every iterate,
the countable Newton iteration is the finite one read in `[0, ∞]`. -/
theorem newtonIter_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) (hρ : ∀ j, (G.tangentMap γ m (G.newtonIter γ m x₀ j)).realRadius < 1)
    (j : ℕ) :
    (G.toCountableSkeleton).newtonIter (G.toCountableCharge γ) (G.toCountableShares m)
        (fun S => ENNReal.ofReal (x₀ S)) j = fun R => ENNReal.ofReal (G.newtonIter γ m x₀ j R) := by
  have hnn : ∀ j, ∀ S, 0 ≤ G.newtonIter γ m x₀ j S := by
    intro j
    cases j with
    | zero => exact hx₀
    | succ j =>
      rw [newtonIter_succ]
      exact newtonStep_nonneg (fun R p => (hγ R p).le) (fun R p => (hm R p).le) (hρ j)
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [CountableSkeleton.newtonIter, Function.iterate_succ_apply', ← CountableSkeleton.newtonIter,
      ih, newtonStep_toCountableSkeleton hγ hm (hnn j) (hρ j), newtonIter_succ]

/-- **The Newton iteration agrees from a supersolution**: on a skeleton, at a
positive charge and unnormalised shares, when the finite charged operator has a fixed point, the
countable Newton iteration from a finite supersolution is the finite one read in `[0, ∞]`. -/
theorem newtonIter_toCountableSkeleton_of_isSupersolution {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x₀ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx₀ : G.IsSupersolution γ m x₀) (j : ℕ) :
    (G.toCountableSkeleton).newtonIter (G.toCountableCharge γ) (G.toCountableShares m)
        (fun S => ENNReal.ofReal (x₀ S)) j = fun R => ENNReal.ofReal (G.newtonIter γ m x₀ j R) :=
  newtonIter_toCountableSkeleton hγ hm hx₀.1 (fun k =>
    realRadius_tangentMap_lt_one_of_isSupersolution hγ hm
      (isSupersolution_newtonIter hγ hm hΓ hx₀ k)) j

/-- `Skeleton.newtonStep_le_self` read from `CountableSkeleton.newtonStep_le_self`. -/
example {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : G.IsSupersolution γ m x)
    (hρ : (G.tangentMap γ m x).realRadius < 1) (R : V) : G.newtonStep γ m x R ≤ x R := by
  have h := CountableSkeleton.newtonStep_le_self (isUnnormalizedShares_toCountableShares hm)
    ((isSupersolution_toCountableSkeleton_iff hγ hm hx.1).2 hx)
    (fun _ => ENNReal.ofReal_ne_top) R
  rw [newtonStep_toCountableSkeleton hγ hm hx.1 hρ] at h
  exact (ENNReal.ofReal_le_ofReal_iff (hx.1 R)).1 h

/-- `Skeleton.antitone_newtonIter` read from `CountableSkeleton.antitone_newtonIter`, at the finite
theorem's own hypotheses. -/
example {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hx : G.IsSupersolution γ m x) : Antitone (G.newtonIter γ m x) := by
  have hc := CountableSkeleton.antitone_newtonIter (isUnnormalizedShares_toCountableShares hm)
    ((isSupersolution_toCountableSkeleton_iff hγ hm hx.1).2 hx) fun _ => ENNReal.ofReal_ne_top
  intro j k hjk R
  have h := hc hjk R
  rw [newtonIter_toCountableSkeleton_of_isSupersolution hγ hm hΓ hx,
    newtonIter_toCountableSkeleton_of_isSupersolution hγ hm hΓ hx] at h
  exact (ENNReal.ofReal_le_ofReal_iff ((isSupersolution_newtonIter hγ hm hΓ hx j).1 R)).1 h

end Newton

/-! ### The error source, subsolutions, the layer operator -/

/-- **The error source agrees**: at a positive charge, unnormalised shares and vectors
`Γ, x ≥ 0`, the countable error source is the finite one read in `[0, ∞]`. -/
theorem errorSource_toCountableSkeleton {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ}
    (hΓ : ∀ S, 0 ≤ Γ S) (hx : ∀ S, 0 ≤ x S) (R : V) :
    (G.toCountableSkeleton).errorSource (G.toCountableCharge γ) (G.toCountableShares m)
        (fun S => ENNReal.ofReal (Γ S)) (fun S => ENNReal.ofReal (x S)) R =
      ENNReal.ofReal (G.errorSource γ m Γ x R) := by
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (G.n_pos R)
  have hγ0 : ∀ R p, 0 ≤ γ R p := fun R p => (hγ R p).le
  have hsq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (ENNReal.ofReal a - ENNReal.ofReal b) ^ 2 +
      (ENNReal.ofReal b - ENNReal.ofReal a) ^ 2 = ENNReal.ofReal ((a - b) ^ 2) := by
    intro a b ha hb
    rw [← ENNReal.ofReal_sub _ hb, ← ENNReal.ofReal_sub _ ha]
    rcases le_total a b with h | h
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), ← ENNReal.ofReal_pow (sub_nonneg.mpr h),
        zero_pow two_ne_zero, zero_add]
      congr 1
      ring
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), ← ENNReal.ofReal_pow (sub_nonneg.mpr h),
        zero_pow two_ne_zero, add_zero]
  have hterm : ∀ p : G.Production R,
      G.toCountableShares m R p * (G.toCountableSkeleton).prodCharge
          (G.toCountableCharge γ) (fun S => ENNReal.ofReal (Γ S)) p *
        (((G.toCountableSkeleton).chargedPhiAtShares (G.toCountableCharge γ)
            (G.toCountableShares m) (fun S => ENNReal.ofReal (x S)) R /
            (G.toCountableSkeleton).prodCharge (G.toCountableCharge γ)
              (fun S => ENNReal.ofReal (x S)) p -
          ENNReal.ofReal (Γ R) / (G.toCountableSkeleton).prodCharge
            (G.toCountableCharge γ) (fun S => ENNReal.ofReal (Γ S)) p) ^ 2 +
        (ENNReal.ofReal (Γ R) / (G.toCountableSkeleton).prodCharge
            (G.toCountableCharge γ) (fun S => ENNReal.ofReal (Γ S)) p -
          (G.toCountableSkeleton).chargedPhiAtShares (G.toCountableCharge γ)
            (G.toCountableShares m) (fun S => ENNReal.ofReal (x S)) R /
            (G.toCountableSkeleton).prodCharge (G.toCountableCharge γ)
              (fun S => ENNReal.ofReal (x S)) p) ^ 2) =
        ENNReal.ofReal (1 / G.n R * (m R p * G.prodCharge γ Γ p *
          (G.chargedPhiAtShares γ m x R / G.prodCharge γ x p -
            Γ R / G.prodCharge γ Γ p) ^ 2)) := by
    intro p
    have hwx := prodCharge_pos_of_pos_charge hγ hx p
    have hwΓ := prodCharge_pos_of_pos_charge hγ hΓ p
    have hΦ := chargedPhiAtShares_nonneg (fun R p => (hm R p).le) hγ0 hx R
    rw [congrFun (chargedPhiAtShares_toCountableSkeleton hγ hm hx) R,
      prodCharge_toCountableSkeleton hγ0 hx, prodCharge_toCountableSkeleton hγ0 hΓ,
      ← ENNReal.ofReal_div_of_pos hwx, ← ENNReal.ofReal_div_of_pos hwΓ,
      hsq _ _ (div_nonneg hΦ hwx.le) (div_nonneg (hΓ R) hwΓ.le), toCountableShares_apply,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hn,
      ← ENNReal.ofReal_mul (div_nonneg (hm R p).le hn.le),
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (hm R p).le hn.le) hwΓ.le)]
    congr 1
    ring
  rw [CountableSkeleton.errorSource, tsum_fintype, Finset.sum_congr rfl fun p _ => hterm p,
    ← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (one_div_nonneg.mpr hn.le)
      (mul_nonneg (mul_nonneg (hm R p).le (prodCharge_pos_of_pos_charge hγ hΓ p).le)
        (sq_nonneg _)),
    errorSource_apply, Finset.mul_sum]

/-- **Subsolutions agree**: at a positive charge and unnormalised shares, a nonnegative vector is
a subsolution of the countable charged operator iff it is a subsolution of the finite map. -/
theorem isSubsolution_toCountableSkeleton_iff {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) :
    (G.toCountableSkeleton).IsSubsolution (G.toCountableCharge γ)
        (G.toCountableShares m) (fun S => ENNReal.ofReal (x S)) ↔
      G.IsSubsolution γ m x := by
  rw [CountableSkeleton.IsSubsolution, chargedPhiAtShares_toCountableSkeleton hγ hm hx]
  refine ⟨fun h => ⟨hx, fun R => ?_⟩, fun h R => ENNReal.ofReal_le_ofReal (h.2 R)⟩
  exact (ENNReal.ofReal_le_ofReal_iff (chargedPhiAtShares_nonneg (fun R p => (hm R p).le)
    (fun R p => (hγ R p).le) hx R)).mp (h R)

/-- **The layer operator agrees off the solved set**: at a positive charge, unnormalised shares,
priced-in values `u ≥ 0` and a vector `x ≥ 0`, at a rule `R ∉ Vsol` the countable layer operator
is the finite layer operator at the restriction of `x` to the layer, read in `[0, ∞]`. -/
theorem layerPhiAtShares_toCountableSkeleton [DecidableEq V] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (Vsol : Finset V) {u x : V → ℝ}
    (hu : ∀ S, 0 ≤ u S) (hx : ∀ S, 0 ≤ x S) {R : V} (hR : R ∉ Vsol) :
    (G.toCountableSkeleton).layerPhiAtShares (G.toCountableCharge γ)
        (G.toCountableShares m) ↑Vsol (fun S => ENNReal.ofReal (u S))
        (fun S => ENNReal.ofReal (x S)) R =
      ENNReal.ofReal (G.layerPhiAtShares Vsol γ m u (layerRestrict Vsol x) ⟨R, hR⟩) := by
  have hnn : ∀ S, 0 ≤ layerExtend Vsol u (layerRestrict Vsol x) S := fun S => by
    by_cases hS : S ∈ Vsol
    · rw [layerExtend_of_mem _ _ hS]; exact hu S
    · rw [layerExtend_of_not_mem _ _ hS]; exact hx S
  have h := congrFun (chargedPhiAtShares_toCountableSkeleton hγ hm hnn) R
  rw [CountableSkeleton.layerPhiAtShares_apply, layerPhiAtShares_apply, ← h]
  simp only [Set.piecewise, Finset.mem_coe, hR, if_false]
  refine congrFun (congrArg _ (funext fun S => ?_)) R
  by_cases hS : S ∈ Vsol
  · simp only [Set.piecewise, Finset.mem_coe, hS, if_true, layerExtend_of_mem]
  · simp only [Set.piecewise, Finset.mem_coe, hS, if_false]
    rw [layerExtend_of_not_mem _ _ hS, layerRestrict_apply]

/-! ### The floor modulus and the shares of a restriction -/

/-- **The floor modulus agrees**: at a positive charge, unnormalised shares and a vector `x > 0`,
the countable floor modulus is the finite one read in `[0, ∞]`. -/
theorem chargedFloorModulus_toCountableSkeleton [Nonempty V] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : ∀ R, 0 < x R) :
    (G.toCountableSkeleton).chargedFloorModulus (G.toCountableCharge γ) (G.toCountableShares m)
        (fun R => ENNReal.ofReal (x R)) = ENNReal.ofReal (G.chargedFloorModulus γ m x) := by
  have h0 := chargedPhiAtShares_toCountableSkeleton hγ hm (x := 0) fun _ => le_rfl
  have hz : (fun S : V => ENNReal.ofReal ((0 : V → ℝ) S)) = 0 := by
    funext S
    simp
  rw [hz] at h0
  rw [CountableSkeleton.chargedFloorModulus, chargedFloorModulus, h0, ENNReal.ofReal_iInf]
  exact iInf_congr fun R => (ENNReal.ofReal_div_of_pos (hx R)).symm

/-- **The rescaled kept shares are the kept shares divided by their share scale**: at nonnegative
shares, the shares of the restriction along `K` at a start that derives within it, read as a share
profile, are the countable kept shares (each kept share as it stands, every other one zero) divided
by their sum at the rule; at a rule whose kept shares are all `0` both sides are `0`. -/
theorem toCountableShares_rescaledKeptShares (K : ∀ R, Finset (G.Production R)) {s : V}
    (hs : G.IsMaskProductive K s) {m : G.ProdFun} (hm : ∀ R p, 0 ≤ m R p)
    (R : {R : V // R ∈ G.keptReachSet K s hs}) (p : (G.restrictToKept K s hs).Production R) :
    (G.restrictToKept K s hs).toCountableShares (G.rescaledKeptShares K s hs m) R p =
      (G.toCountableSkeleton).keptShares (G.toCountableShares m)
          (fun T => ↑(G.keptProductiveMask K T)) R.1 p.1 /
        (G.toCountableSkeleton).shareScale ((G.toCountableSkeleton).keptShares
          (G.toCountableShares m) (fun T => ↑(G.keptProductiveMask K T))) R.1 := by
  classical
  set S : ℝ := ∑ q : (G.restrictToKept K s hs).Production R, m R.1 q.1 with hS
  have hn : (((G.restrictToKept K s hs).n R : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 ((G.restrictToKept K s hs).n_ne_zero R)
  have hN : (G.n R.1 : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R.1)
  have hkeep : G.rescaledKeptShares K s hs m R p =
      (G.restrictToKept K s hs).n R * (m R.1 p.1 / S) := by
    rw [rescaledKeptShares, rescaleRows_apply, mul_div_assoc]
    rfl
  have h0 : 0 ≤ S := Finset.sum_nonneg fun q _ => hm _ _
  rcases h0.eq_or_lt with hz | hpos
  · have hp : m R.1 p.1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hm R.1 q.1)).1 hz.symm p (Finset.mem_univ p)
    rw [CountableSkeleton.keptShares, Set.indicator_of_mem (Finset.mem_coe.2 p.2),
      toCountableShares, toCountableShares, hkeep, hp]
    simp
  have hscale : (G.toCountableSkeleton).shareScale ((G.toCountableSkeleton).keptShares
      (G.toCountableShares m) (fun T => ↑(G.keptProductiveMask K T))) R.1 =
        ENNReal.ofReal S / G.n R.1 := by
    rw [CountableSkeleton.shareScale, tsum_fintype]
    simp only [CountableSkeleton.keptShares, Set.indicator_apply, Finset.mem_coe]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_coe_sort, hS, ENNReal.ofReal_sum_of_nonneg fun q _ => hm _ _,
      div_eq_mul_inv, Finset.sum_mul]
    rfl
  rw [hscale, CountableSkeleton.keptShares, Set.indicator_of_mem (Finset.mem_coe.2 p.2),
    toCountableShares, toCountableShares, hkeep, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, mul_comm, ENNReal.mul_div_cancel_right hn (ENNReal.natCast_ne_top _),
    ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv _ (G.n R.1 : ℝ≥0∞),
    div_eq_mul_inv _ (G.n R.1 : ℝ≥0∞), ENNReal.mul_div_mul_right _ _
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) (ENNReal.inv_ne_top.2 hN)]

end Skeleton

end PricedGrammars
