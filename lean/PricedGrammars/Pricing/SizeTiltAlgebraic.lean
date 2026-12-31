/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusJacobianRay
public import PricedGrammars.DerivationLaw.Census.SizeTilt
import Mathlib.FieldTheory.AlgebraicClosure
import PricedGrammars.Classical.FieldTheory.JacobianAlgebraic
import PricedGrammars.DerivationLaw.Census.DressedCensusRadius
import PricedGrammars.Pricing.FinishingProbabilityAlgebraic

/-!
# At rational data the size tilt below a size of finite transforms at every rule is algebraic

Fix a productive skeleton, a table `a` of coefficients strictly positive on every
production, and a size variable `z > 0` strictly below a point `z'` where the size transform of
`a` is finite at every rule. The tilt values `tiltStar a z` (the real reading of the size
transform at `z`) solve the tilt system `Z_R = Σ_p a(p|R)·z·Π_S Z_S^{c_p(S)}`; when `a` and `z`
are rational this is a polynomial system over `ℚ` whose Jacobian at the solution is one minus the
tilt Jacobian, invertible because the tilt Jacobian there has spectral radius below one. So every
tilt value is a real algebraic number, and so is every row of the size tilt.

## Main results

* `PricedGrammars.Skeleton.isAlgebraic_tiltStar_of_rat` — every tilt value `tiltStar a z R` is
  algebraic over `ℚ` (productive, `a > 0` rational, `z > 0` rational, size transform
  finite at some `z' > z`).
* `PricedGrammars.Skeleton.isAlgebraic_sizeTiltRows_of_rat` — under the same hypotheses every
  row of the size tilt `sizeTiltRows a z R p` is algebraic over `ℚ`.

## Modeling decisions

* The tilt system is written with the finishing polynomial
  `PricedGrammars.Skeleton.finishingPoly` at the rational coefficients `a(p|R)·z`: the same
  polynomial `X_R − Σ_p C(r_p)·Π_S X_S^{c_p(S)}`, read here at the tilt values.
* "Strictly below the size wall" is the hypothesis of
  `PricedGrammars.Skeleton.spectralRadius_tiltJacobian_tiltStar_lt_one`: `z < z'` with the size
  transform finite at every rule at `z'`. Rationality is `∃ r : ℚ, a R p = r` and `∃ r : ℚ, z = r`.
* The coefficients `a` are any strictly positive table, a proper law included; the size tilt
  `sizeTiltRows a z` is read through the size transform as in
  `PricedGrammars.Skeleton.sizeTiltRows_apply`.

## Scope

The size wall itself is not treated here, nor are coefficient tables with zero entries or grammars
with a rule that is not productive. Only rational data is treated here; algebraic coefficients or an
algebraic size variable are not.

## Tags

size tilt, algebraic number, Jacobian criterion, tilt system, rational law
-/

@[expose] public section

open Matrix MvPolynomial

namespace PricedGrammars

namespace Skeleton

open BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The tilt values strictly below the size wall are algebraic at rational data.** On a
productive skeleton, at strictly positive rational coefficients `a` and a rational
size variable `z > 0` below a point `z'` where the size transform is finite at every rule, every
tilt value `tiltStar a z R` is algebraic over `ℚ`; by the Jacobian criterion on the tilt system,
whose Jacobian is invertible below the wall. -/
theorem isAlgebraic_tiltStar_of_rat (hG : G.Productive)
    {a : G.ProdFun} (ha : ∀ R p, 0 < a R p) (haq : ∀ R p, ∃ r : ℚ, a R p = r) {z z' : ℝ}
    (hz : 0 < z) (hzq : ∃ r : ℚ, z = r) (hzz : z < z')
    (hfin : ∀ R, sizeTransform G a z' R ≠ ⊤) (R : V) : IsAlgebraic ℚ (G.tiltStar a z R) := by
  classical
  have : Nonempty V := ⟨R⟩
  choose aq haq using haq
  obtain ⟨zq, rfl⟩ := hzq
  have ha0 : ∀ R (p : G.Production R), 0 ≤ a R p := fun R p => (ha R p).le
  have hfinz : ∀ R, sizeTransform G a zq R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top (hfin R) (sizeTransform_mono G a hzz.le R)
  set Y : V → ℝ := G.tiltStar a zq with hYdef
  have hY : ∀ S, Y S = (sizeTransform G a zq S).toReal :=
    tiltStar_eq_toReal_sizeTransform ha0 hz.le hfinz
  have hYpos : ∀ S, 0 < Y S := fun S => by
    rw [hY]
    exact ENNReal.toReal_pos (sizeTransform_pos hG ha hz S).ne' (hfinz S)
  have hfix : ∀ R, G.tiltOp a zq Y R = Y R := by
    have hfun : Y = fun S => (sizeTransform G a zq S).toReal := funext hY
    rw [hfun]
    exact tiltOp_toReal_sizeTransform ha0 hz.le hfinz
  have hrad : (G.tiltJacobian a zq Y).realRadius < 1 :=
    (realRadius_lt_one_iff _).2
      (spectralRadius_tiltJacobian_tiltStar_lt_one hG ha hz hzz hfin)
  refine MvPolynomial.isAlgebraic_of_det_jacobian_ne_zero Y
    (fun R => finishingPoly G (fun R p => aq R p * zq) R) (fun R' => ?_) ?_ R
  · have h := hfix R'
    simp only [tiltOp] at h
    simp only [finishingPoly, map_sub, aeval_X, map_sum, map_mul, aeval_C, map_prod, map_pow,
      eq_ratCast, ← haq]
    rw [← h, sub_self]
  · have : (Matrix.of fun i j => aeval Y (pderiv j
        (finishingPoly G (fun R p => aq R p * zq) i))) = 1 - G.tiltJacobian a zq Y := by
      ext i j
      simp only [Matrix.of_apply, finishingPoly, map_sub, pderiv_X, map_sum, Matrix.sub_apply,
        Matrix.one_apply, Pi.single_apply]
      congr 1
      · by_cases h : i = j <;> simp [h]
      · simp only [tiltJacobian, Matrix.of_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [pderiv_C_mul, map_mul, aeval_C, aeval_pderiv_prod_X_pow, eq_ratCast, Rat.cast_mul,
          ← haq, ← Finset.mul_prod_erase Finset.univ (fun T => Y T ^ G.mult i p T)
          (Finset.mem_univ j)]
        rcases Nat.eq_zero_or_pos (G.mult i p j) with h0 | h0
        · simp [h0]
        · rw [eq_div_iff (hYpos j).ne']
          obtain ⟨k, hk⟩ : ∃ k, G.mult i p j = k + 1 := ⟨_, (Nat.sub_add_cancel h0).symm⟩
          rw [hk, Nat.add_sub_cancel]
          push_cast
          ring
    rw [this]
    exact (isUnit_det_one_sub_of_realRadius_lt_one hrad).ne_zero

/-- **The size tilt strictly below the size wall is algebraic at rational data.** On a productive
skeleton, at strictly positive rational coefficients `a` and a rational size variable `z > 0` below
a point `z'` where the size transform is finite at every rule, every row of the size tilt,
`a(p|R)·z·Π_S Z_S^{c_p(S)} / Z_R` with `Z` the real reading of the size transform at `z`, is
algebraic over `ℚ`. -/
theorem isAlgebraic_sizeTiltRows_of_rat (hG : G.Productive)
    {a : G.ProdFun} (ha : ∀ R p, 0 < a R p) (haq : ∀ R p, ∃ r : ℚ, a R p = r) {z z' : ℝ}
    (hz : 0 < z) (hzq : ∃ r : ℚ, z = r) (hzz : z < z')
    (hfin : ∀ R, sizeTransform G a z' R ≠ ⊤) (R : V) (p : G.Production R) :
    IsAlgebraic ℚ (G.sizeTiltRows a z R p) := by
  have hfinz : ∀ R, sizeTransform G a z R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top (hfin R) (sizeTransform_mono G a hzz.le R)
  have hmem : ∀ S, (sizeTransform G a z S).toReal ∈ algebraicClosure ℚ ℝ := fun S => by
    rw [mem_algebraicClosure_iff, ← tiltStar_eq_toReal_sizeTransform (fun R p => (ha R p).le)
      hz.le hfinz]
    exact isAlgebraic_tiltStar_of_rat hG ha haq hz hzq hzz hfin S
  have hrat : ∀ r : ℚ, (r : ℝ) ∈ algebraicClosure ℚ ℝ := fun r => by
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap r
  obtain ⟨ar, har⟩ := haq R p
  obtain ⟨zr, rfl⟩ := hzq
  rw [← mem_algebraicClosure_iff, sizeTiltRows_apply, har]
  exact div_mem (mul_mem (mul_mem (hrat ar) (hrat zr))
    (prod_mem fun S _ => pow_mem (hmem S) _)) (hmem R)

end Skeleton

end PricedGrammars
