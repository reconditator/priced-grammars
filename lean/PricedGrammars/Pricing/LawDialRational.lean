/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
import PricedGrammars.Classical.NonnegMatrix.RealRadiusAlgebraic

/-!
# Above the wall the read-off along the law dial is rational in the share scale

On a finite skeleton, fix a law `Q` with nonnegative rows and a charge `γ`, both with values in
a commutative ring `F` mapped into `ℝ` (the rationals, or any subfield of `ℝ`). At a share scale
`𝔰` above the spectral radius `ρ(M_Q)` of the mean matrix, the discounted expected charge
`Γ̄^{γ,𝔰}_Q` solves `(𝔰·1 − M_Q)·y = d^γ_Q`; Cramer's rule writes it as a polynomial in `𝔰` with
coefficients in `F` divided by the characteristic polynomial of `M_Q`, which does not vanish
there. The read-off at share scale `𝔰` is then a quotient of two polynomials in `𝔰` with
coefficients in `F`. The wall of the dial, the share scale `ρ(M_Q)`, is a root of the
characteristic polynomial, so it is algebraic over `F`.

## Main results

* `Skeleton.discountedExpectedCharge_rational_in_shareScale` — there are a monic `D` (the
  characteristic polynomial of `M_Q` over `F`) and polynomials `N_R` over `F` with
  `D(𝔰) ≠ 0` and `D(𝔰)·Γ̄^{γ,𝔰}_Q(R) = N_R(𝔰)` at every share scale `𝔰 > ρ(M_Q)` and every
  rule `R`.
* `Skeleton.discountedExpectedCharge_rational_in_shareScale_of_rat` — the same with rational
  data and polynomials over `ℚ`.
* `Skeleton.shareScaleReadOff_rational_in_shareScale` — there are polynomials over `F` whose
  quotient is the read-off at share scale `𝔰` at every `𝔰 > ρ(M_Q)` and every production.
* `Skeleton.isAlgebraic_realRadius_meanMatrix`,
  `Skeleton.isAlgebraic_realRadius_meanMatrix_of_rat` — the spectral radius of the mean matrix
  of nonnegative rows with values in `F` (rational values) is algebraic over `F` (over `ℚ`).

## Modeling decisions

* **The law dial** fixes the law `Q` and moves the share scale `𝔰`; its objects are the library's
  `G.discountedExpectedCharge γ Q 𝔰` and `G.shareScaleReadOff γ 𝔰 Q`, defined for `𝔰` above
  `ρ(M_Q)` (`Matrix.realRadius` of `G.meanMatrix Q`).
* **Values in `F`** means `∃ a : F, x = algebraMap F ℝ a`. Rational values are written
  `∃ q : ℚ, x = q`; a subfield `K` of `ℝ` is the case `F = K`.
* **A rational function** is stated as polynomials over `F` evaluated at `𝔰` by `Polynomial.aeval`:
  one identity holds at every `𝔰 > ρ(M_Q)` with the same polynomials. The read-off is written as a
  real quotient; where its denominator vanishes both sides are `0` (division by zero in `ℝ`).
* **Properness is not asked**: only nonnegative rows enter, as in the definitions.

## Scope

* The statements hold on the open half-line `𝔰 > ρ(M_Q)`; at the wall and below it nothing is
  claimed here, and the order of the pole at `ρ(M_Q)` is not computed here.
* The share dial (shares fixed, the pricing of `𝔰·m`) is not treated here.
* Algebraicity of the wall is stated for the spectral radius alone; the end shares at the wall are
  not treated here.

## Tags

share scale, law dial, rational function, characteristic polynomial, Cramer's rule, wall
-/

@[expose] public section

open Matrix Polynomial

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Along the law dial the discounted expected charge is rational in the share scale.** For rows
`Q ≥ 0` and a charge, both with values in a commutative ring `F` mapped into `ℝ`, there are a monic
polynomial `D` and polynomials `N_R` over `F` such that at every share scale `𝔰` above the spectral
radius of the mean matrix, `D(𝔰) ≠ 0` and `D(𝔰)·Γ̄^{γ,𝔰}_Q(R) = N_R(𝔰)` at every rule. The
polynomial `D` is the characteristic polynomial of the mean matrix. -/
theorem discountedExpectedCharge_rational_in_shareScale {F : Type*} [CommRing F] [Algebra F ℝ]
    {γ Q : G.ProdFun} (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hγF : ∀ R (p : G.Production R), ∃ a : F, γ R p = algebraMap F ℝ a)
    (hQF : ∀ R (p : G.Production R), ∃ a : F, Q R p = algebraMap F ℝ a) :
    ∃ (D : F[X]) (N : V → F[X]), D.Monic ∧ ∀ s : ℝ, (G.meanMatrix Q).realRadius < s →
      aeval s D ≠ 0 ∧ ∀ R, aeval s D * G.discountedExpectedCharge γ Q s R = aeval s (N R) := by
  choose γF hγF using hγF
  choose QF hQF using hQF
  set A : Matrix V V F := Matrix.of fun R S ↦ ∑ p : G.Production R, QF R p * (G.mult R p S : F)
  set dF : V → F := fun R ↦ ∑ p : G.Production R, QF R p * γF R p
  have hAmap : A.map (algebraMap F ℝ) = G.meanMatrix Q := by
    ext a b; simp [A, meanMatrix, hQF]
  have hdmap : (algebraMap F ℝ) ∘ dF = G.chargePerNode γ Q := by
    funext R; simp [dF, chargePerNode_apply, hQF, hγF]
  refine ⟨A.charpoly, fun R ↦ (A.charmatrix.adjugate *ᵥ fun S ↦ C (dF S)) R,
    A.charpoly_monic, fun s hs ↦ ?_⟩
  set f : F[X] →+* ℝ := (aeval s : F[X] →ₐ[F] ℝ).toRingHom
  have hchar : A.charmatrix.map f = s • (1 : Matrix V V ℝ) - G.meanMatrix Q := by
    ext i j
    rw [← hAmap]
    by_cases h : i = j
    · subst h; simp [f]
    · simp [f, h, Matrix.one_apply_ne h]
  have hdet : aeval s A.charpoly = (s • (1 : Matrix V V ℝ) - G.meanMatrix Q).det := by
    rw [← hchar]; exact RingHom.map_det f A.charmatrix
  have hu := isUnit_smul_one_sub_meanMatrix hQ0 hs
  have hu' := (Matrix.isUnit_iff_isUnit_det _).1 hu
  refine ⟨by rw [hdet]; exact hu'.ne_zero, fun R ↦ ?_⟩
  rw [discountedExpectedCharge_eq_inv_mulVec γ hQ0 hs, hdet]
  have hadj : (A.charmatrix.adjugate).map f =
      (s • (1 : Matrix V V ℝ) - G.meanMatrix Q).adjugate := by
    rw [← hchar]; exact RingHom.map_adjugate f A.charmatrix
  have hN : aeval s ((A.charmatrix.adjugate *ᵥ fun S ↦ C (dF S)) R) =
      ((s • (1 : Matrix V V ℝ) - G.meanMatrix Q).adjugate *ᵥ G.chargePerNode γ Q) R := by
    change f _ = _
    have hv : (⇑f ∘ fun S ↦ C (dF S)) = ⇑(algebraMap F ℝ) ∘ dF := by funext S; simp [f]
    rw [RingHom.map_mulVec, hadj, ← hdmap, hv]
  rw [hN, Matrix.inv_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    Ring.mul_inverse_cancel _ hu', one_mul]

/-- **At rational data the discounted expected charge is a rational function of the share scale with
rational coefficients**, with the characteristic polynomial of the mean matrix as its denominator:
at every share scale `𝔰` above the spectral radius, `D(𝔰) ≠ 0` and `D(𝔰)·Γ̄^{γ,𝔰}_Q(R) = N_R(𝔰)`.
Here the rows of `Q` are nonnegative. -/
theorem discountedExpectedCharge_rational_in_shareScale_of_rat {γ Q : G.ProdFun}
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hγq : ∀ R (p : G.Production R), ∃ q : ℚ, γ R p = q)
    (hQq : ∀ R (p : G.Production R), ∃ q : ℚ, Q R p = q) :
    ∃ (D : ℚ[X]) (N : V → ℚ[X]), D.Monic ∧ ∀ s : ℝ, (G.meanMatrix Q).realRadius < s →
      aeval s D ≠ 0 ∧ ∀ R, aeval s D * G.discountedExpectedCharge γ Q s R = aeval s (N R) :=
  discountedExpectedCharge_rational_in_shareScale hQ0
    (fun R p ↦ (hγq R p).imp fun q hq ↦ by rw [hq, eq_ratCast])
    (fun R p ↦ (hQq R p).imp fun q hq ↦ by rw [hq, eq_ratCast])

/-- **Along the law dial the read-off at a share scale is rational in the share scale.** For rows
`Q ≥ 0` and a charge with values in a commutative ring `F` mapped into `ℝ`, there are polynomials
`P_{R,p}` and `E_R` over `F` such that at every share scale `𝔰` above the spectral radius of the
mean matrix the read-off at share scale `𝔰` is `P_{R,p}(𝔰) / E_R(𝔰)`. -/
theorem shareScaleReadOff_rational_in_shareScale {F : Type*} [CommRing F] [Algebra F ℝ]
    {γ Q : G.ProdFun} (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hγF : ∀ R (p : G.Production R), ∃ a : F, γ R p = algebraMap F ℝ a)
    (hQF : ∀ R (p : G.Production R), ∃ a : F, Q R p = algebraMap F ℝ a) :
    ∃ (P : ∀ R, G.Production R → F[X]) (E : V → F[X]),
      ∀ s : ℝ, (G.meanMatrix Q).realRadius < s → ∀ R (p : G.Production R),
        G.shareScaleReadOff γ s Q R p = aeval s (P R p) / aeval s (E R) := by
  obtain ⟨D, N, -, hDN⟩ := discountedExpectedCharge_rational_in_shareScale hQ0 hγF hQF
  choose γF hγF using hγF
  choose QF hQF using hQF
  refine ⟨fun R p ↦ C ((G.n R : F) * QF R p) *
      (C (γF R p) * D + ∑ S, C (G.mult R p S : F) * N S), fun R ↦ X * N R,
    fun s hs R p ↦ ?_⟩
  obtain ⟨hD, hE⟩ := hDN s hs
  have hES : ∀ S, G.discountedExpectedCharge γ Q s S = aeval s (N S) / aeval s D := fun S ↦ by
    rw [← hE S]; field_simp
  rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply]
  simp only [map_mul, map_add, map_sum, aeval_C, aeval_X, map_natCast, ← hγF, ← hQF, hES]
  by_cases h0 : s * aeval s (N R) = 0
  · rcases mul_eq_zero.1 h0 with h | h <;> simp [h]
  · obtain ⟨hs0, hN0⟩ := mul_ne_zero_iff.1 h0
    field_simp
    rw [← Finset.sum_div]
    field_simp

/-- **The wall of the law dial is algebraic over the field of the law.** For rows `Q ≥ 0` with
values in a nontrivial commutative ring `F` mapped into `ℝ`, the spectral radius of the mean
matrix is algebraic over `F`. -/
theorem isAlgebraic_realRadius_meanMatrix {F : Type*} [CommRing F] [Nontrivial F] [Algebra F ℝ]
    {Q : G.ProdFun} (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hQF : ∀ R (p : G.Production R), ∃ a : F, Q R p = algebraMap F ℝ a) :
    IsAlgebraic F (G.meanMatrix Q).realRadius := by
  refine Matrix.isAlgebraic_realRadius (G.meanMatrix_nonneg hQ0) fun R S ↦ ?_
  choose QF hQF using hQF
  exact ⟨∑ p : G.Production R, QF R p * (G.mult R p S : F), by simp [meanMatrix, hQF]⟩

/-- **The wall of the law dial at a rational law is an algebraic number.** For rows `Q ≥ 0` with
rational values, the spectral radius of the mean matrix is algebraic over `ℚ`. -/
theorem isAlgebraic_realRadius_meanMatrix_of_rat {Q : G.ProdFun}
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (hQq : ∀ R (p : G.Production R), ∃ q : ℚ, Q R p = q) :
    IsAlgebraic ℚ (G.meanMatrix Q).realRadius :=
  isAlgebraic_realRadius_meanMatrix hQ0 fun R p ↦ (hQq R p).imp fun q hq ↦ by rw [hq, eq_ratCast]

end Skeleton

end PricedGrammars
