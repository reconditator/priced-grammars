/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.FieldTheory.AlgebraicClosure
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.FieldTheory.JacobianAlgebraic
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.ChargedSolveFaceAnalytic
import PricedGrammars.Pricing.ClosedFaceExpectedCharge
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.PricedOutputCharacterization

/-!
# Algebraicity of the solved charge over its data on a finite productive skeleton

On a finite productive skeleton, at a positive charge and shares whose values lie in the image of a
commutative ring `K` (an algebra `K → ℝ`; the rational numbers are the case `K = ℚ`), the solved
charge at every rule is algebraic over `K`, and so are the production charges, the pricing output's
probabilities and, at a share vector, the expected charge of the output. In particular a charge and
shares with real algebraic values give a solved charge and a pricing output with real algebraic
values, and the same holds over every field of data. The pricing equation is written as a square
polynomial system with coefficients in `K`, in one unknown per rule (the solved charge) and one per
production (the reciprocal of its production charge): `x_R · ∑_p m_p u_p = n_R` and
`u_p · (γ_p + ∑_S c_p(S) x_S) = 1`. The solved charge with the reciprocal production charges solves
it, and its Jacobian is invertible there because `1 − D` is invertible at the solved charge, `D` the
tangent map of the charged operator; the Jacobian criterion for algebraicity then applies. The
statement holds at shares positive at every production (the open share region) and at a closed share
vector with zeros whose support skeleton is productive (a closed face).

## Main definitions

* `PricedGrammars.polyDirDeriv` — the derivative of a polynomial at a point in a direction.
* `PricedGrammars.Skeleton.PricingVar` — the unknowns: one per rule, one per production.
* `PricedGrammars.Skeleton.prodChargePoly` — the production charge as a polynomial over `K`.
* `PricedGrammars.Skeleton.pricingPoly` — the pricing equation as a square system over `K`.
* `PricedGrammars.Skeleton.pricingPoint` — a vector with its reciprocal production charges.

## Main results

Over a commutative ring of data `K`, at a positive charge (values of the charge and the shares in
the range of `algebraMap K ℝ`):

* `Skeleton.det_jacobian_pricingPoly_ne_zero_of_eq_algebraMap` — at a nonnegative fixed point of
  the charged operator, at a positive charge and nonnegative shares positive at some production of
  every rule, both equal to families of `K` mapped to `ℝ`, with `1 − D` invertible for the tangent
  map `D`, the Jacobian determinant of the polynomial pricing equation does not vanish.
* `Skeleton.isAlgebraic_pricingPoint_of_isUnit_of_mem_range` — under the same hypotheses every
  coordinate of the point (the fixed point at every rule, every reciprocal production charge) is
  algebraic over `K`; `Skeleton.isAlgebraic_pricingOutput_of_isUnit_of_mem_range` — and every
  probability of the pricing output at the fixed point.
* `Skeleton.isAlgebraic_chargedLfp_of_mem_range` (on a productive skeleton, shares
  positive at every production) and
  `Skeleton.isAlgebraic_chargedLfp_of_isClosedShare_of_mem_range` (on a skeleton,
  a closed share vector, zeros allowed, whose support skeleton is productive) — the solved
  charge (`chargedLfp`) is algebraic over `K` at every rule.
* `Skeleton.isAlgebraic_chart_of_mem_range`,
  `Skeleton.isAlgebraic_chart_of_isClosedShare_of_mem_range` — under the same two sets of
  hypotheses every probability of the pricing output (`chart`) is algebraic over `K`.
* `Skeleton.isAlgebraic_expectedCharge_chart_of_mem_range` (at a share vector of a productive
  skeleton) and
  `Skeleton.isAlgebraic_expectedCharge_chart_of_isClosedShare_of_mem_range`
  (on a closed face) — the expected charge of the pricing output is algebraic over `K`.

Algebraic data in, algebraic out, over any field `F` with `F → ℝ` (charge and shares algebraic over
`F`; the charge positive, the other hypotheses as above):

* `Skeleton.isAlgebraic_chargedLfp_of_isAlgebraic`,
  `Skeleton.isAlgebraic_chargedLfp_of_isClosedShare_of_isAlgebraic` — the solved charge;
* `Skeleton.isAlgebraic_chart_of_isAlgebraic`,
  `Skeleton.isAlgebraic_chart_of_isClosedShare_of_isAlgebraic` — the pricing output;
* `Skeleton.isAlgebraic_expectedCharge_chart_of_isAlgebraic`,
  `Skeleton.isAlgebraic_expectedCharge_chart_of_isClosedShare_of_isAlgebraic` — the expected
  charge.

Rational data (values `∃ q : ℚ, x = q`), at a positive charge, algebraic over `ℚ`:

* `Skeleton.det_jacobian_pricingPoly_ne_zero`, `Skeleton.isAlgebraic_pricingPoint_of_isUnit`,
  `Skeleton.isAlgebraic_pricingOutput_of_isUnit` — the nonsingular fixed point;
* `Skeleton.isAlgebraic_chargedLfp_of_rat` — the solved charge, on a productive skeleton at shares
  positive at every production;
* `Skeleton.isAlgebraic_chart_of_rat` — the pricing output, under the same hypotheses;
* `Skeleton.isAlgebraic_expectedCharge_chart_of_rat` (at a share vector) and
  `Skeleton.isAlgebraic_expectedCharge_chart_of_isClosedShare_of_rat` (on a closed face) — the
  expected charge.

## Modeling decisions

* **Data in a ring.** A real number lies in the ring of data `K` when it is in the range of
  `algebraMap K ℝ`; a charge or a share vector has data in `K` when each of its values does. No
  predicate is defined for it; the polynomial system is built from a chosen family of `K` mapped
  onto the data. `K` is any commutative ring with an algebra map to `ℝ`; when that map is not
  injective every real number is algebraic over `K`, so the statements hold there trivially.
* **Rational values.** A real number `x` is rational when `∃ q : ℚ, x = q`; the rational
  statements are the case `K = ℚ` (`mem_range_algebraMap_of_eq_ratCast`).
* **Algebraic data.** A family algebraic over a field `F` has its values in the relative algebraic
  closure `algebraicClosure F ℝ`, a field of data; algebraicity over it gives algebraicity over `F`
  because that closure is algebraic over `F`.
* **The unknowns.** The reciprocal production charges are unknowns of their own, so that the
  system is polynomial (no denominators) and square: as many equations as unknowns. The point
  attached to a vector `x` carries `x` at the rules and `1 / γ_x(p)` at the productions.
* **The Jacobian.** It is invertible by a kernel argument: a kernel vector's production
  coordinates are fixed by its rule coordinates, which then lie in the kernel of `1 − D`, `D` the
  library's `tangentMap` at the fixed point.
* **Open region and closed face.** At shares positive at every production the invertibility of
  `1 − D` is the last clause of `ChargedSolveAnalytic.solve_regularity`; at a closed share vector
  it comes from the spectral radius bound of `ChargedSolveFaceAnalytic.solve_face_regularity`,
  under that theorem's hypotheses (a closed share vector, a productive support
  skeleton `G.maskSub hm.support`, the support a kept set). The solved charge on the face is
  the same `chargedLfp`, a nonnegative fixed point by
  `Skeleton.isNonnegFixedPoint_chargedLfp_of_isClosedShare`.
* **Expected charge.** At a share vector the expected charge of the pricing output is the solved
  charge (`PricedOutputCharacterization.expectedCharge_output`); on a closed face it is the solved
  charge by `Skeleton.expectedCharge_chart_of_isClosedShare`; so it inherits algebraicity.

## Scope

* Algebraicity only: the degree of the solved charge over the data, its minimal polynomial and
  whether it is expressible by radicals are not treated here.
* The "algebraic data" statements are over a field `F`; algebraic data over a commutative ring
  that is not a field are not treated here (data in the range of a ring are).
* On a closed face the shares are normalised (`IsClosedShare`) and the support skeleton is asked
  to be productive, the hypotheses of `ChargedSolveFaceAnalytic.solve_face_regularity`; closed
  shares at another scale, and closed shares whose support skeleton is not productive, are not
  treated here.
* Countable skeletons are not treated here.

## Tags

algebraic number, pricing equation, solved charge, Jacobian criterion, rational data, field of data
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace PricedGrammars

section PolyDirDeriv

variable {σ K L : Type*} [Fintype σ] [CommRing K] [CommRing L] [Algebra K L] (η v : σ → L)

/-- The derivative of a polynomial `P` at the point `η` in the direction `v`:
`∑ⱼ (∂P/∂yⱼ)(η) · vⱼ`. -/
def polyDirDeriv (P : MvPolynomial σ K) : L := ∑ j, aeval η (pderiv j P) * v j

/-- `polyDirDeriv` is additive in the polynomial. -/
theorem polyDirDeriv_add (P Q : MvPolynomial σ K) :
    polyDirDeriv η v (P + Q) = polyDirDeriv η v P + polyDirDeriv η v Q := by
  simp [polyDirDeriv, add_mul, Finset.sum_add_distrib]

/-- `polyDirDeriv` commutes with subtraction of polynomials. -/
theorem polyDirDeriv_sub (P Q : MvPolynomial σ K) :
    polyDirDeriv η v (P - Q) = polyDirDeriv η v P - polyDirDeriv η v Q := by
  simp [polyDirDeriv, sub_mul, Finset.sum_sub_distrib]

/-- The product rule for `polyDirDeriv`. -/
theorem polyDirDeriv_mul (P Q : MvPolynomial σ K) :
    polyDirDeriv η v (P * Q) = aeval η P * polyDirDeriv η v Q + aeval η Q * polyDirDeriv η v P := by
  simp only [polyDirDeriv, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    add_mul, Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The derivative of a constant polynomial vanishes. -/
theorem polyDirDeriv_C (c : K) : polyDirDeriv η v (C c : MvPolynomial σ K) = 0 := by
  simp [polyDirDeriv]

/-- The derivative of a natural-number constant vanishes. -/
theorem polyDirDeriv_natCast (k : ℕ) : polyDirDeriv η v (k : MvPolynomial σ K) = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K)]
  exact polyDirDeriv_C η v _

/-- The derivative of the constant polynomial `1` vanishes. -/
theorem polyDirDeriv_one : polyDirDeriv η v (1 : MvPolynomial σ K) = 0 := by
  simp [polyDirDeriv]

/-- The derivative of the variable `yᵢ` in the direction `v` is `vᵢ`. -/
theorem polyDirDeriv_X (i : σ) :
    polyDirDeriv η v (X i : MvPolynomial σ K) = v i := by
  classical
  simp [polyDirDeriv, pderiv_X, Pi.single_apply]

/-- `polyDirDeriv` commutes with finite sums of polynomials. -/
theorem polyDirDeriv_sum {α : Type*} (s : Finset α) (f : α → MvPolynomial σ K) :
    polyDirDeriv η v (∑ a ∈ s, f a) = ∑ a ∈ s, polyDirDeriv η v (f a) := by
  simp only [polyDirDeriv, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- The Jacobian matrix of a family of polynomials at `η`, applied to `v`, is the family of the
derivatives at `η` in the direction `v`. -/
theorem jacobian_mulVec_eq_polyDirDeriv {ι : Type*} (P : ι → MvPolynomial σ K) :
    Matrix.mulVec (Matrix.of fun i j ↦ aeval η (pderiv j (P i))) v =
      fun i ↦ polyDirDeriv η v (P i) := by
  funext i
  simp [Matrix.mulVec, dotProduct, polyDirDeriv]

end PolyDirDeriv

/-- A real number equal to a rational number lies in the range of the algebra map `ℚ → ℝ`. -/
theorem mem_range_algebraMap_of_eq_ratCast {x : ℝ} (h : ∃ q : ℚ, x = q) :
    x ∈ Set.range (algebraMap ℚ ℝ) :=
  h.elim fun q hq ↦ ⟨q, (eq_ratCast _ q).trans hq.symm⟩

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- The unknowns of the pricing equation in polynomial form: one per rule (the solved charge at
the rule) and one per production (the reciprocal of its production charge). -/
abbrev PricingVar : Type _ := V ⊕ (Σ R, G.Production R)

/-- The production charge `γ_p + ∑_S c_p(S)·x_S` of a production `p`, at a charge `γq` with
values in a commutative ring `K`, as a polynomial over `K` in the rule unknowns. -/
def prodChargePoly {K : Type*} [CommRing K] (γq : ∀ R, G.Production R → K) {R : V}
    (p : G.Production R) : MvPolynomial G.PricingVar K :=
  C (γq R p) + ∑ S, C (G.mult R p S : K) * X (Sum.inl S)

/-- The pricing equation in polynomial form at a charge `γq` and shares `mq` with values in a
commutative ring `K`: at a rule `R` the polynomial `x_R · ∑_p m_p u_p − n_R`, at a production `p`
the polynomial `u_p · (γ_p + ∑_S c_p(S) x_S) − 1`. -/
def pricingPoly {K : Type*} [CommRing K] (γq mq : ∀ R, G.Production R → K) :
    G.PricingVar → MvPolynomial G.PricingVar K
  | Sum.inl R => X (Sum.inl R) * ∑ p, C (mq R p) * X (Sum.inr ⟨R, p⟩) - C (G.n R : K)
  | Sum.inr ⟨_, p⟩ => X (Sum.inr ⟨_, p⟩) * G.prodChargePoly γq p - 1

/-- The point of the unknowns attached to a charge `γ` and a vector `x`: `x_R` at a rule `R`,
the reciprocal production charge `1 / γ_x(p)` at a production `p`. JUNK VALUE: `0` at a production
with `γ_x(p) = 0`. -/
def pricingPoint (γ : G.ProdFun) (x : V → ℝ) : G.PricingVar → ℝ
  | Sum.inl R => x R
  | Sum.inr ⟨_, p⟩ => (G.prodCharge γ x p)⁻¹

variable {G}

section DataRing

variable {K : Type*} [CommRing K] [Algebra K ℝ]

/-- The production-charge polynomial evaluated at the point of `x` is the production charge. -/
theorem aeval_pricingPoint_prodChargePoly {γ : G.ProdFun} {γq : ∀ R, G.Production R → K}
    (hγq : ∀ R p, γ R p = algebraMap K ℝ (γq R p)) (x : V → ℝ) {R : V} (p : G.Production R) :
    aeval (G.pricingPoint γ x) (G.prodChargePoly γq p) = G.prodCharge γ x p := by
  simp [prodChargePoly, prodCharge, pricingPoint, hγq]

/-- At a nonnegative fixed point of the charged operator, at a positive charge and nonnegative
shares positive at some production of every rule, the share-weighted sum of reciprocal production
charges is positive at every rule. -/
theorem sum_shares_mul_inv_prodCharge_pos {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm0 : ∀ R p, 0 ≤ m R p) (hm : ∀ R, ∃ p, 0 < m R p) {Γ : V → ℝ}
    (hfix : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    0 < ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ := by
  obtain ⟨p₀, hp₀⟩ := hm R
  have hL : ∀ p : G.Production R, 0 < (G.prodCharge γ Γ p)⁻¹ := fun p ↦
    inv_pos.2 (prodCharge_pos_of_pos_charge hγ hfix.1 p)
  exact lt_of_lt_of_le (mul_pos hp₀ (hL p₀)) (Finset.single_le_sum
    (f := fun p ↦ m R p * (G.prodCharge γ Γ p)⁻¹)
    (fun p _ ↦ mul_nonneg (hm0 R p) (hL p).le) (Finset.mem_univ p₀))

/-- At a nonnegative fixed point of the charged operator, on a skeleton, the value at a rule is
`n_R` over the share-weighted sum of reciprocal production charges. -/
theorem eq_div_sum_of_isNonnegFixedPoint {γ m : G.ProdFun}
    {Γ : V → ℝ} (hfix : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    Γ R = (G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ := by
  conv_lhs => rw [← hfix.2 R]
  rw [chargedPhiAtShares]

/-- At a nonnegative fixed point of the charged operator, on a skeleton, at a
positive charge and nonnegative shares positive at some production of every rule, both equal to
families of `K` mapped to `ℝ`, the point of the fixed point solves the polynomial pricing
equation. -/
theorem aeval_pricingPoly_pricingPoint {γ m : G.ProdFun}
    {γq mq : ∀ R, G.Production R → K} (hγq : ∀ R p, γ R p = algebraMap K ℝ (γq R p))
    (hmq : ∀ R p, m R p = algebraMap K ℝ (mq R p)) (hγ : G.IsPositiveCharge γ)
    (hm0 : ∀ R p, 0 ≤ m R p) (hm : ∀ R, ∃ p, 0 < m R p) {Γ : V → ℝ}
    (hfix : G.IsNonnegFixedPoint γ m Γ) (i : G.PricingVar) :
    aeval (G.pricingPoint γ Γ) (G.pricingPoly γq mq i) = 0 := by
  rcases i with R | ⟨R, p⟩
  · have hs := (sum_shares_mul_inv_prodCharge_pos hγ hm0 hm hfix R).ne'
    have hR := eq_div_sum_of_isNonnegFixedPoint hfix R
    simp only [pricingPoly, map_sub, map_mul, aeval_X, map_sum, aeval_C, map_natCast,
      pricingPoint, ← hmq]
    rw [hR, div_mul_cancel₀ _ hs, sub_self]
  · simp only [pricingPoly, map_sub, map_mul, aeval_X, map_one,
      aeval_pricingPoint_prodChargePoly hγq, pricingPoint]
    rw [inv_mul_cancel₀ (prodCharge_pos_of_pos_charge hγ hfix.1 p).ne', sub_self]

/-- **The Jacobian of the polynomial pricing equation is invertible** at a nonnegative fixed
point where `1 − D` is invertible, `D` the tangent map of the charged operator, at a positive
charge and nonnegative shares positive at some production of every rule, both equal to
families of a commutative ring `K` mapped to `ℝ`; by a kernel argument. -/
theorem det_jacobian_pricingPoly_ne_zero_of_eq_algebraMap [DecidableEq V]
    [DecidableEq G.PricingVar] {γ m : G.ProdFun}
    {γq mq : ∀ R, G.Production R → K} (hγq : ∀ R p, γ R p = algebraMap K ℝ (γq R p))
    (hmq : ∀ R p, m R p = algebraMap K ℝ (mq R p)) (hγ : G.IsPositiveCharge γ)
    (hm0 : ∀ R p, 0 ≤ m R p) (hm : ∀ R, ∃ p, 0 < m R p) {Γ : V → ℝ}
    (hfix : G.IsNonnegFixedPoint γ m Γ) (hJ : IsUnit (1 - G.tangentMap γ m Γ)) :
    (Matrix.of fun i j ↦
      aeval (G.pricingPoint γ Γ) (pderiv j (G.pricingPoly γq mq i))).det ≠ 0 := by
  set η := G.pricingPoint γ Γ
  have hL : ∀ R (p : G.Production R), 0 < G.prodCharge γ Γ p := fun _ p ↦
    prodCharge_pos_of_pos_charge hγ hfix.1 p
  intro h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [jacobian_mulVec_eq_polyDirDeriv] at hw
  have hrow : ∀ i, polyDirDeriv η w (G.pricingPoly γq mq i) = 0 := fun i ↦ congrFun hw i
  have hdirL : ∀ R (p : G.Production R), polyDirDeriv η w (G.prodChargePoly γq p) =
      ∑ S, (G.mult R p S : ℝ) * w (Sum.inl S) := fun R p ↦ by
    simp [prodChargePoly, polyDirDeriv_add, polyDirDeriv_sum, polyDirDeriv_mul,
      polyDirDeriv_C, polyDirDeriv_X, polyDirDeriv_natCast]
  -- the production rows fix the production coordinates by the rule coordinates
  have hwp : ∀ R (p : G.Production R), w (Sum.inr ⟨R, p⟩) =
      -((G.prodCharge γ Γ p)⁻¹) ^ 2 * ∑ S, (G.mult R p S : ℝ) * w (Sum.inl S) := fun R p ↦ by
    have := hrow (Sum.inr ⟨R, p⟩)
    simp only [pricingPoly, polyDirDeriv_sub, polyDirDeriv_mul, polyDirDeriv_X, hdirL,
      aeval_X, aeval_pricingPoint_prodChargePoly hγq, polyDirDeriv_one, η, pricingPoint] at this
    have hLp := (hL R p).ne'
    field_simp at this ⊢
    linear_combination this
  -- the rule rows put the rule coordinates in the kernel of `1 − D`
  set a : V → ℝ := fun S ↦ w (Sum.inl S)
  have hΦ : ∀ R, G.chargedPhiAtShares γ m Γ R = Γ R := hfix.2
  have hker : Matrix.mulVec (1 - G.tangentMap γ m Γ) a = 0 := by
    funext R
    have := hrow (Sum.inl R)
    simp only [pricingPoly, polyDirDeriv_sub, polyDirDeriv_mul, polyDirDeriv_X,
      polyDirDeriv_sum, polyDirDeriv_C, aeval_X, map_sum, map_mul, aeval_C, η, pricingPoint,
      mul_zero, add_zero, sub_zero, hwp, ← hmq] at this
    have hs := sum_shares_mul_inv_prodCharge_pos hγ hm0 hm hfix R
    have hR := eq_div_sum_of_isNonnegFixedPoint hfix R
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply]
    simp only [Matrix.mulVec, dotProduct, tangentMap_apply, hΦ]
    set s := ∑ x, m R x * (G.prodCharge γ Γ x)⁻¹
    set Q := ∑ x, m R x * (-(G.prodCharge γ Γ x)⁻¹ ^ 2 *
      ∑ S, (G.mult R x S : ℝ) * w (Sum.inl S))
    have key : ∑ x, (Γ R ^ 2 / (G.n R : ℝ) * ∑ p, m R p * (G.mult R p x : ℝ) /
          G.prodCharge γ Γ p ^ 2) * a x = Γ R ^ 2 / (G.n R : ℝ) * Q * (-1) := by
      simp only [Q, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [a]; ring
    have hGs : Γ R * s = (G.n R : ℝ) := by rw [hR, div_mul_cancel₀ _ hs.ne']
    have hΓR : Γ R ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hGs
      exact (G.n_ne_zero R) (by exact_mod_cast hGs.symm)
    have hs' := hs.ne'
    rw [key, ← hGs]
    have e : a R - Γ R ^ 2 / (Γ R * s) * Q * (-1) = (Γ R * Q + s * a R) / s := by
      field_simp; ring
    have h2 : Γ R * Q + s * a R = 0 := by linear_combination this
    rw [e, h2, zero_div]
  have ha : a = 0 := by
    by_contra hne
    exact (Matrix.isUnit_iff_isUnit_det _).1 hJ |>.ne_zero
      (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, hne, hker⟩)
  apply hw0
  funext i
  rcases i with S | ⟨R, p⟩
  · exact congrFun ha S
  · rw [hwp]; simp [show ∀ S, w (Sum.inl S) = 0 from congrFun ha]

/-- **Every coordinate of a nonsingular solution of the pricing equation is algebraic over the
ring of data.** At a nonnegative fixed point of the charged operator where `1 − D` is invertible
(`D` the tangent map), on a skeleton, at a positive charge and nonnegative shares
positive at some production of every rule, both with values in the range of `algebraMap K ℝ`, the
fixed point at every rule and every reciprocal production charge are algebraic over `K`. -/
theorem isAlgebraic_pricingPoint_of_isUnit_of_mem_range [DecidableEq V]
    {γ m : G.ProdFun} (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm0 : ∀ R p, 0 ≤ m R p) (hm : ∀ R, ∃ p, 0 < m R p) {Γ : V → ℝ}
    (hfix : G.IsNonnegFixedPoint γ m Γ) (hJ : IsUnit (1 - G.tangentMap γ m Γ))
    (i : G.PricingVar) : IsAlgebraic K (G.pricingPoint γ Γ i) := by
  classical
  choose γq hγq using hγq
  choose mq hmq using hmq
  have hγq' : ∀ R p, γ R p = algebraMap K ℝ (γq R p) := fun R p ↦ (hγq R p).symm
  have hmq' : ∀ R p, m R p = algebraMap K ℝ (mq R p) := fun R p ↦ (hmq R p).symm
  exact MvPolynomial.isAlgebraic_of_det_jacobian_ne_zero (G.pricingPoint γ Γ)
    (G.pricingPoly γq mq) (aeval_pricingPoly_pricingPoint hγq' hmq' hγ hm0 hm hfix)
    (det_jacobian_pricingPoly_ne_zero_of_eq_algebraMap hγq' hmq' hγ hm0 hm hfix hJ) i

/-- At such a nonsingular fixed point every probability of the pricing output `m_p·Γ_R /
(n_R·γ_Γ(p))` is algebraic over the ring of data `K`. Here `Γ` is a nonnegative fixed point of the
charged operator at `γ` and `m` at which one minus the tangent map is invertible, `γ` is a positive
charge, the shares `m` are nonnegative with a positive one at every rule, and `γ` and `m` take their
values in the image of `K`. -/
theorem isAlgebraic_pricingOutput_of_isUnit_of_mem_range [DecidableEq V]
    {γ m : G.ProdFun} (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm0 : ∀ R p, 0 ≤ m R p) (hm : ∀ R, ∃ p, 0 < m R p) {Γ : V → ℝ}
    (hfix : G.IsNonnegFixedPoint γ m Γ) (hJ : IsUnit (1 - G.tangentMap γ m Γ))
    (R : V) (p : G.Production R) : IsAlgebraic K (G.pricingOutput γ m Γ R p) := by
  by_cases hinj : Function.Injective (algebraMap K ℝ)
  swap
  · exact (Algebra.isAlgebraic_of_not_injective hinj).isAlgebraic _
  have : NoZeroDivisors K := hinj.noZeroDivisors _ (map_zero _) (map_mul _)
  have : Nontrivial K := (algebraMap K ℝ).domain_nontrivial
  have hx := isAlgebraic_pricingPoint_of_isUnit_of_mem_range hγq hmq hγ hm0 hm hfix hJ
    (Sum.inl R)
  have hu := isAlgebraic_pricingPoint_of_isUnit_of_mem_range hγq hmq hγ hm0 hm hfix hJ
    (Sum.inr ⟨R, p⟩)
  obtain ⟨q, hq⟩ := hmq R p
  have hn : IsAlgebraic K ((G.n R : ℝ))⁻¹ := by
    have h := isAlgebraic_algebraMap (A := ℝ) (G.n R : K)
    rw [map_natCast] at h
    exact h.inv
  have hmR : IsAlgebraic K (m R p) := hq ▸ isAlgebraic_algebraMap q
  have : G.pricingOutput γ m Γ R p =
      m R p * G.pricingPoint γ Γ (Sum.inl R) * ((G.n R : ℝ))⁻¹ *
        G.pricingPoint γ Γ (Sum.inr ⟨R, p⟩) := by
    simp only [pricingOutput, chargedPAtShares, pricingPoint]
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [this]
  exact ((hmR.mul hx).mul hn).mul hu

/-- **The solved charge is algebraic over the ring of its data** (the open share region). On a
productive skeleton, at a positive charge and shares positive at every production,
both with values in the range of `algebraMap K ℝ`, the solved charge at every rule is algebraic
over `K`. -/
theorem isAlgebraic_chargedLfp_of_mem_range (hG : G.Productive)
    {γ m : G.ProdFun} (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (R : V) : IsAlgebraic K (G.chargedLfp γ m R) := by
  classical
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hJ := ((ChargedSolveAnalytic.solve_regularity G hG).2.2.2.2.2 γ m hγ hm _
    hfix).2.2.2
  have hpos : ∀ R, ∃ p, 0 < m R p := fun R ↦ by
    obtain ⟨p⟩ : Nonempty (G.Production R) := by
      rw [← Fintype.card_pos_iff]; exact Nat.pos_of_ne_zero (G.n_ne_zero R)
    exact ⟨p, hm R p⟩
  exact isAlgebraic_pricingPoint_of_isUnit_of_mem_range hγq hmq hγ (fun R p ↦ (hm R p).le)
    hpos hfix hJ (Sum.inl R)

/-- On a skeleton, a closed share vector is positive at some production of every
rule. -/
theorem IsClosedShare.exists_pos {m : G.ProdFun} (hm : G.IsClosedShare m)
    (R : V) : ∃ p, 0 < m R p := by
  by_contra h
  push Not at h
  have hsum := hm.2 R
  have hle : ∑ p : G.Production R, m R p ≤ 0 := Finset.sum_nonpos fun p _ ↦ h p
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  linarith

/-- **The solved charge is algebraic over the ring of its data on a closed face.** At a positive
charge and a closed share vector (zeros allowed) whose support
skeleton `G.maskSub hm.support` is productive, both with values in the range of
`algebraMap K ℝ`, the solved charge at every rule is algebraic over `K`. -/
theorem isAlgebraic_chargedLfp_of_isClosedShare_of_mem_range
    {γ m : G.ProdFun} (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShare m) (hface : (G.maskSub hm.support).Productive) (R : V) :
    IsAlgebraic K (G.chargedLfp γ m R) := by
  classical
  have hfix := G.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ m hm hface
  have hJ := Matrix.isUnit_one_sub_of_realRadius_lt_one
    (ChargedSolveFaceAnalytic.solve_face_regularity G γ m hγ hm hface).1
  exact isAlgebraic_pricingPoint_of_isUnit_of_mem_range hγq hmq hγ hm.1 (hm.exists_pos)
    hfix hJ (Sum.inl R)

/-- **The pricing output is algebraic over the ring of its data** (the open share region). On a
productive skeleton, at a positive charge and shares positive at every production, both with values
in the range of `algebraMap K ℝ`, every probability of the pricing output is algebraic over `K`. -/
theorem isAlgebraic_chart_of_mem_range (hG : G.Productive) {γ m : G.ProdFun}
    (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (R : V) (p : G.Production R) :
    IsAlgebraic K (G.chart γ m R p) := by
  classical
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hJ := ((ChargedSolveAnalytic.solve_regularity G hG).2.2.2.2.2 γ m hγ hm _
    hfix).2.2.2
  have hpos : ∀ R, ∃ p, 0 < m R p := fun R ↦ by
    obtain ⟨p⟩ : Nonempty (G.Production R) := by
      rw [← Fintype.card_pos_iff]; exact Nat.pos_of_ne_zero (G.n_ne_zero R)
    exact ⟨p, hm R p⟩
  exact isAlgebraic_pricingOutput_of_isUnit_of_mem_range hγq hmq hγ (fun R p ↦ (hm R p).le)
    hpos hfix hJ R p

/-- **The pricing output is algebraic over the ring of its data on a closed face.** At a positive
charge and a closed share vector (zeros allowed) whose support skeleton is productive, both with
values in the range of `algebraMap K ℝ`, every probability of the pricing output is algebraic over
`K`. -/
theorem isAlgebraic_chart_of_isClosedShare_of_mem_range {γ m : G.ProdFun}
    (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShare m) (hface : (G.maskSub hm.support).Productive) (R : V)
    (p : G.Production R) : IsAlgebraic K (G.chart γ m R p) := by
  classical
  have hfix := G.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ m hm hface
  have hJ := Matrix.isUnit_one_sub_of_realRadius_lt_one
    (ChargedSolveFaceAnalytic.solve_face_regularity G γ m hγ hm hface).1
  exact isAlgebraic_pricingOutput_of_isUnit_of_mem_range hγq hmq hγ hm.1 (hm.exists_pos)
    hfix hJ R p

/-- **The expected charge of the pricing output is algebraic over the ring of its data.** On a
productive skeleton, at a positive charge and a share vector, both with values in
the range of `algebraMap K ℝ`, the expected charge of the pricing output is algebraic over `K` at
every rule. -/
theorem isAlgebraic_expectedCharge_chart_of_mem_range [DecidableEq V]
    (hG : G.Productive) {γ m : G.ProdFun} (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) (R : V) : IsAlgebraic K (G.expectedCharge γ (G.chart γ m) R) := by
  have h := PricedOutputCharacterization.expectedCharge_output
    ⟨γ, m, G.chargedLfp γ m, hγ, hm, ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG⟩ R
  have hc : G.chart γ m = G.pricingOutput γ m (G.chargedLfp γ m) := rfl
  rw [hc]
  rw [show G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) R = G.chargedLfp γ m R
    from h]
  exact isAlgebraic_chargedLfp_of_mem_range hG hγq hmq hγ hm.1 R

/-- **The expected charge of the pricing output is algebraic over the ring of its data on a
closed face.** On a skeleton, at a positive charge and a closed share vector (zeros
allowed) whose support skeleton is productive, both with values in the range of
`algebraMap K ℝ`, the expected charge of the pricing output is algebraic over `K` at every
rule. -/
theorem isAlgebraic_expectedCharge_chart_of_isClosedShare_of_mem_range [DecidableEq V]
    {γ m : G.ProdFun} (hγq : ∀ R p, γ R p ∈ Set.range (algebraMap K ℝ))
    (hmq : ∀ R p, m R p ∈ Set.range (algebraMap K ℝ)) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShare m) (hface : (G.maskSub hm.support).Productive) (R : V) :
    IsAlgebraic K (G.expectedCharge γ (G.chart γ m) R) := by
  rw [expectedCharge_chart_of_isClosedShare hγ hm hface]
  exact isAlgebraic_chargedLfp_of_isClosedShare_of_mem_range hγq hmq hγ hm hface R

end DataRing

section AlgebraicData

variable {F : Type*} [Field F] [Algebra F ℝ]

/-- **Algebraic data in, algebraic solved charge out** (the open share region). On a productive
skeleton, at a positive charge and shares positive at every production, both
algebraic over a field `F`, the solved charge at every rule is algebraic over `F`. -/
theorem isAlgebraic_chargedLfp_of_isAlgebraic (hG : G.Productive)
    {γ m : G.ProdFun} (hγa : ∀ R p, IsAlgebraic F (γ R p)) (hma : ∀ R p, IsAlgebraic F (m R p))
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (R : V) :
    IsAlgebraic F (G.chargedLfp γ m R) := by
  have : Algebra.IsAlgebraic F (algebraicClosure F ℝ) := algebraicClosure.isAlgebraic F ℝ
  exact (isAlgebraic_chargedLfp_of_mem_range (K := algebraicClosure F ℝ) hG
    (fun R p ↦ ⟨⟨γ R p, mem_algebraicClosure_iff.2 (hγa R p)⟩, rfl⟩)
    (fun R p ↦ ⟨⟨m R p, mem_algebraicClosure_iff.2 (hma R p)⟩, rfl⟩) hγ hm R).restrictScalars F

/-- **Algebraic data in, algebraic solved charge out, on a closed face.** At a positive
charge and a closed share vector (zeros allowed) whose support skeleton is
productive, both algebraic over a field `F`, the solved charge at every rule is algebraic over
`F`. -/
theorem isAlgebraic_chargedLfp_of_isClosedShare_of_isAlgebraic
    {γ m : G.ProdFun} (hγa : ∀ R p, IsAlgebraic F (γ R p)) (hma : ∀ R p, IsAlgebraic F (m R p))
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m)
    (hface : (G.maskSub hm.support).Productive) (R : V) :
    IsAlgebraic F (G.chargedLfp γ m R) := by
  have : Algebra.IsAlgebraic F (algebraicClosure F ℝ) := algebraicClosure.isAlgebraic F ℝ
  exact (isAlgebraic_chargedLfp_of_isClosedShare_of_mem_range (K := algebraicClosure F ℝ)
    (fun R p ↦ ⟨⟨γ R p, mem_algebraicClosure_iff.2 (hγa R p)⟩, rfl⟩)
    (fun R p ↦ ⟨⟨m R p, mem_algebraicClosure_iff.2 (hma R p)⟩, rfl⟩) hγ hm hface
    R).restrictScalars F

/-- **Algebraic data in, algebraic pricing output out** (the open share region). On a productive
skeleton, at a positive charge and shares positive at every production, both algebraic over a field
`F`, every probability of the pricing output is algebraic over `F`. -/
theorem isAlgebraic_chart_of_isAlgebraic (hG : G.Productive)
    {γ m : G.ProdFun} (hγa : ∀ R p, IsAlgebraic F (γ R p)) (hma : ∀ R p, IsAlgebraic F (m R p))
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (R : V) (p : G.Production R) :
    IsAlgebraic F (G.chart γ m R p) := by
  have : Algebra.IsAlgebraic F (algebraicClosure F ℝ) := algebraicClosure.isAlgebraic F ℝ
  exact (isAlgebraic_chart_of_mem_range (K := algebraicClosure F ℝ) hG
    (fun R p ↦ ⟨⟨γ R p, mem_algebraicClosure_iff.2 (hγa R p)⟩, rfl⟩)
    (fun R p ↦ ⟨⟨m R p, mem_algebraicClosure_iff.2 (hma R p)⟩, rfl⟩) hγ hm R
    p).restrictScalars F

/-- **Algebraic data in, algebraic pricing output out, on a closed face.** At a positive charge and
a closed share vector (zeros allowed) whose support skeleton is productive, both algebraic over a
field `F`, every probability of the pricing output is algebraic over `F`. -/
theorem isAlgebraic_chart_of_isClosedShare_of_isAlgebraic {γ m : G.ProdFun}
    (hγa : ∀ R p, IsAlgebraic F (γ R p)) (hma : ∀ R p, IsAlgebraic F (m R p))
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m)
    (hface : (G.maskSub hm.support).Productive) (R : V) (p : G.Production R) :
    IsAlgebraic F (G.chart γ m R p) := by
  have : Algebra.IsAlgebraic F (algebraicClosure F ℝ) := algebraicClosure.isAlgebraic F ℝ
  exact (isAlgebraic_chart_of_isClosedShare_of_mem_range (K := algebraicClosure F ℝ)
    (fun R p ↦ ⟨⟨γ R p, mem_algebraicClosure_iff.2 (hγa R p)⟩, rfl⟩)
    (fun R p ↦ ⟨⟨m R p, mem_algebraicClosure_iff.2 (hma R p)⟩, rfl⟩) hγ hm hface R
    p).restrictScalars F

/-- **Algebraic data in, algebraic expected charge out** (at a share vector). On a productive
skeleton, at a positive charge and a share vector, both algebraic over a field
`F`, the expected charge of the pricing output is algebraic over `F` at every rule. -/
theorem isAlgebraic_expectedCharge_chart_of_isAlgebraic [DecidableEq V]
    (hG : G.Productive) {γ m : G.ProdFun} (hγa : ∀ R p, IsAlgebraic F (γ R p))
    (hma : ∀ R p, IsAlgebraic F (m R p)) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (R : V) : IsAlgebraic F (G.expectedCharge γ (G.chart γ m) R) := by
  have : Algebra.IsAlgebraic F (algebraicClosure F ℝ) := algebraicClosure.isAlgebraic F ℝ
  exact (isAlgebraic_expectedCharge_chart_of_mem_range (K := algebraicClosure F ℝ) hG
    (fun R p ↦ ⟨⟨γ R p, mem_algebraicClosure_iff.2 (hγa R p)⟩, rfl⟩)
    (fun R p ↦ ⟨⟨m R p, mem_algebraicClosure_iff.2 (hma R p)⟩, rfl⟩) hγ hm R).restrictScalars F

/-- **Algebraic data in, algebraic expected charge out, on a closed face.** At a positive charge and
a closed share vector (zeros allowed) whose support skeleton is productive, both algebraic over a
field `F`, the expected charge of the pricing output is algebraic over `F` at every rule. -/
theorem isAlgebraic_expectedCharge_chart_of_isClosedShare_of_isAlgebraic [DecidableEq V]
    {γ m : G.ProdFun} (hγa : ∀ R p, IsAlgebraic F (γ R p))
    (hma : ∀ R p, IsAlgebraic F (m R p)) (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m)
    (hface : (G.maskSub hm.support).Productive) (R : V) :
    IsAlgebraic F (G.expectedCharge γ (G.chart γ m) R) := by
  have : Algebra.IsAlgebraic F (algebraicClosure F ℝ) := algebraicClosure.isAlgebraic F ℝ
  exact (isAlgebraic_expectedCharge_chart_of_isClosedShare_of_mem_range
    (K := algebraicClosure F ℝ)
    (fun R p ↦ ⟨⟨γ R p, mem_algebraicClosure_iff.2 (hγa R p)⟩, rfl⟩)
    (fun R p ↦ ⟨⟨m R p, mem_algebraicClosure_iff.2 (hma R p)⟩, rfl⟩) hγ hm hface
    R).restrictScalars F

end AlgebraicData

section RationalData

/-- **The Jacobian of the polynomial pricing equation is invertible** at a nonnegative fixed
point where `1 − D` is invertible, `D` the tangent map of the charged operator, at a positive
charge and nonnegative shares positive at some production of every rule, both equal to
rational families. -/
theorem det_jacobian_pricingPoly_ne_zero [DecidableEq V] [DecidableEq G.PricingVar]
    {γ m : G.ProdFun}
    {γq mq : ∀ R, G.Production R → ℚ} (hγq : ∀ R p, γ R p = γq R p)
    (hmq : ∀ R p, m R p = mq R p) (hγ : G.IsPositiveCharge γ) (hm0 : ∀ R p, 0 ≤ m R p)
    (hm : ∀ R, ∃ p, 0 < m R p) {Γ : V → ℝ} (hfix : G.IsNonnegFixedPoint γ m Γ)
    (hJ : IsUnit (1 - G.tangentMap γ m Γ)) :
    (Matrix.of fun i j ↦
      aeval (G.pricingPoint γ Γ) (pderiv j (G.pricingPoly γq mq i))).det ≠ 0 :=
  det_jacobian_pricingPoly_ne_zero_of_eq_algebraMap
    (fun R p ↦ (hγq R p).trans (eq_ratCast _ _).symm)
    (fun R p ↦ (hmq R p).trans (eq_ratCast _ _).symm) hγ hm0 hm hfix hJ

/-- **Every coordinate of a nonsingular solution of the pricing equation is algebraic.** At a
nonnegative fixed point of the charged operator where `1 − D` is invertible (`D` the tangent
map), on a skeleton, at a positive charge and nonnegative shares positive at some
production of every rule, both with rational values, the fixed point at every rule and every
reciprocal production charge are algebraic over `ℚ`. -/
theorem isAlgebraic_pricingPoint_of_isUnit [DecidableEq V] {γ m : G.ProdFun}
    (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm0 : ∀ R p, 0 ≤ m R p) (hm : ∀ R, ∃ p, 0 < m R p)
    {Γ : V → ℝ} (hfix : G.IsNonnegFixedPoint γ m Γ) (hJ : IsUnit (1 - G.tangentMap γ m Γ))
    (i : G.PricingVar) : IsAlgebraic ℚ (G.pricingPoint γ Γ i) :=
  isAlgebraic_pricingPoint_of_isUnit_of_mem_range
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hγq R p))
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hmq R p)) hγ hm0 hm hfix hJ i

/-- At such a nonsingular fixed point every probability of the pricing output `m_p·Γ_R /
(n_R·γ_Γ(p))` is algebraic over `ℚ`. Here `Γ` is a nonnegative fixed point of the charged operator
at `γ` and `m` at which one minus the tangent map is invertible, `γ` is a positive charge, `γ` and
`m` take rational values, and the shares `m` are nonnegative with a positive one at every rule. -/
theorem isAlgebraic_pricingOutput_of_isUnit [DecidableEq V] {γ m : G.ProdFun}
    (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm0 : ∀ R p, 0 ≤ m R p) (hm : ∀ R, ∃ p, 0 < m R p)
    {Γ : V → ℝ} (hfix : G.IsNonnegFixedPoint γ m Γ) (hJ : IsUnit (1 - G.tangentMap γ m Γ))
    (R : V) (p : G.Production R) : IsAlgebraic ℚ (G.pricingOutput γ m Γ R p) :=
  isAlgebraic_pricingOutput_of_isUnit_of_mem_range
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hγq R p))
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hmq R p)) hγ hm0 hm hfix hJ R p

/-- **The solved charge at rational data is algebraic** (the open share region). On a productive
skeleton, at a positive charge and shares positive at every production, both with
rational values, the solved charge at every rule is an algebraic number. -/
theorem isAlgebraic_chargedLfp_of_rat (hG : G.Productive) {γ m : G.ProdFun}
    (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (R : V) :
    IsAlgebraic ℚ (G.chargedLfp γ m R) :=
  isAlgebraic_chargedLfp_of_mem_range hG
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hγq R p))
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hmq R p)) hγ hm R

/-- **The pricing output at rational data is algebraic** (the open share region). On a productive
skeleton, at a positive charge and shares positive at every production, both with rational values,
every probability of the pricing output is an algebraic number. -/
theorem isAlgebraic_chart_of_rat (hG : G.Productive) {γ m : G.ProdFun}
    (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (R : V) (p : G.Production R) :
    IsAlgebraic ℚ (G.chart γ m R p) :=
  isAlgebraic_chart_of_mem_range hG
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hγq R p))
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hmq R p)) hγ hm R p

/-- **The expected charge of the pricing output at rational data is algebraic.** On a productive
skeleton, at a positive charge and a share vector, both with rational values, the
expected charge of the pricing output is an algebraic number at every rule. -/
theorem isAlgebraic_expectedCharge_chart_of_rat [DecidableEq V] (hG : G.Productive)
    {γ m : G.ProdFun} (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (R : V) :
    IsAlgebraic ℚ (G.expectedCharge γ (G.chart γ m) R) :=
  isAlgebraic_expectedCharge_chart_of_mem_range hG
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hγq R p))
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hmq R p)) hγ hm R

/-- **The expected charge of the pricing output at rational data is algebraic on a closed
face.** On a skeleton, at a positive charge and a closed share vector (zeros
allowed) whose support skeleton is productive, both with rational values, the expected charge of
the pricing output is an algebraic number at every rule. -/
theorem isAlgebraic_expectedCharge_chart_of_isClosedShare_of_rat [DecidableEq V]
    {γ m : G.ProdFun} (hγq : ∀ R p, ∃ q : ℚ, γ R p = q)
    (hmq : ∀ R p, ∃ q : ℚ, m R p = q) (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m)
    (hface : (G.maskSub hm.support).Productive) (R : V) :
    IsAlgebraic ℚ (G.expectedCharge γ (G.chart γ m) R) :=
  isAlgebraic_expectedCharge_chart_of_isClosedShare_of_mem_range
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hγq R p))
    (fun R p ↦ mem_range_algebraMap_of_eq_ratCast (hmq R p)) hγ hm hface R

end RationalData

end Skeleton

end PricedGrammars
