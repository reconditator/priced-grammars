/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.OneRuleSolvedCharge

/-!
# One productive rule: the nonnegative root of the pricing polynomial and its conjugates over ℚ

On a productive grammar with one rule `R`, at a positive charge and positive unnormalised shares,
the solved charge is a root of the cleared pricing polynomial `rulePricingPoly` (written `N` below).
This module shows that it is the only nonnegative root of `N`, and reads off what that says about
its conjugates over `ℚ` when the charges and the shares at `R` are rational.

## Main results

* `eq_chargedLfp_of_isRoot_rulePricingPoly_of_nonneg` — on a one-rule grammar,
  productive, at a positive charge and positive unnormalised shares, every nonnegative real root
  of `N` is the solved charge.
* `exists_map_eq_rulePricingPoly_of_rat` — at rational charges and shares at `R` the polynomial
  `N` has rational coefficients.
* `isIntegral_chargedLfp_of_subsingleton` — on a one-rule grammar as above at rational charges and
  shares the solved charge is algebraic over `ℚ`.
* `conj_neg_of_aeval_minpoly_chargedLfp_of_subsingleton` — **on a one-rule grammar as above at
  rational charges and shares, every complex root of the minimal polynomial over `ℚ` of the
  solved charge is real, and every one other than the solved charge itself is negative.**

## Modeling decisions

* "One rule" is `[Subsingleton V]`, as in `PricedGrammars.Pricing.OneRuleSolvedCharge`.
* Rationality of the data at `R` is written `∀ p, ∃ q : ℚ, γ R p = q` (and the same for `m`).
* The conjugates of the solved charge are the complex roots of its minimal polynomial over `ℚ`
  (`minpoly ℚ`); a complex number `z` is a negative real when `z.im = 0` and `z.re < 0`.

## Scope

* Everything here is about one rule; several rules are not treated here.
* Only the necessary condition on the conjugates is proved here; that it is also sufficient is
  not treated here.

## Tags

solved charge, one rule, pricing polynomial, conjugates, algebraic number
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open Polynomial

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : ∀ R, G.Production R → ℝ}

/-- **On one rule, a nonnegative root of the cleared pricing polynomial is the solved charge.**
On a one-rule grammar, productive, at a positive charge and positive unnormalised
shares. -/
theorem eq_chargedLfp_of_isRoot_rulePricingPoly_of_nonneg [Subsingleton V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive) (R : V)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : (G.rulePricingPoly γ m R).IsRoot z) :
    z = G.chargedLfp γ m R := by
  have hLpos : ∀ p, 0 < γ R p + (G.mult R p R : ℝ) * z := fun p ↦ by
    have := hγ R p
    positivity
  have hL : ∀ p, algebraMap ℝ ℝ (γ R p) + (G.mult R p R : ℝ) * z ≠ 0 := fun p ↦ by
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    exact (hLpos p).ne'
  have h := hz
  rw [IsRoot, ← coe_aeval_eq_eval, aeval_rulePricingPoly R hL] at h
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  have hprod : (∏ p, (γ R p + (G.mult R p R : ℝ) * z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p _ ↦ (hLpos p).ne'
  have hn : (G.n R : ℝ) = z * ∑ p, m R p * (γ R p + (G.mult R p R : ℝ) * z)⁻¹ := by
    have := (mul_eq_zero.1 h).resolve_left hprod
    linarith
  obtain ⟨hΦ, hD⟩ := chargedPhiAtShares_const_of_subsingleton hγ hm R hz0
  symm
  rw [chargedLfp_eq_iff_chargedPhiAtShares_eq_of_subsingleton hγ hm hG R hz0, hΦ, hn,
    mul_div_assoc, div_self hD.ne', mul_one]

/-- At rational charges and shares at `R`, the cleared pricing polynomial at `R` has rational
coefficients. -/
lemma exists_map_eq_rulePricingPoly_of_rat (R : V) (hγq : ∀ p, ∃ q : ℚ, γ R p = q)
    (hmq : ∀ p, ∃ q : ℚ, m R p = q) :
    ∃ Nq : ℚ[X], Nq.map (algebraMap ℚ ℝ) = G.rulePricingPoly γ m R := by
  classical
  choose cγ hcγ using hγq
  choose cm hcm using hmq
  refine ⟨C (G.n R : ℚ) * ∏ p, (C (cγ p) + C (G.mult R p R : ℚ) * X) -
    X * ∑ p, C (cm p) * ∏ q ∈ Finset.univ.erase p, (C (cγ q) + C (G.mult R q R : ℚ) * X), ?_⟩
  simp [rulePricingPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_sum, hcγ, hcm]

/-- **On one rule the solved charge is algebraic** at rational charges and shares: on a one-rule
grammar, productive, at a positive charge and positive unnormalised shares, both rational at `R`. -/
theorem isIntegral_chargedLfp_of_subsingleton [Subsingleton V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive) (R : V)
    (hγq : ∀ p, ∃ q : ℚ, γ R p = q) (hmq : ∀ p, ∃ q : ℚ, m R p = q) :
    IsIntegral ℚ (G.chargedLfp γ m R) := by
  obtain ⟨Nq, hmap⟩ := exists_map_eq_rulePricingPoly_of_rat R hγq hmq
  have hne : Nq ≠ 0 := fun h ↦ rulePricingPoly_ne_zero (m := m) hγ (by
    rw [← hmap, h, Polynomial.map_zero])
  refine (IsAlgebraic.isIntegral ⟨Nq, hne, ?_⟩)
  rw [← aeval_map_algebraMap ℝ, hmap, coe_aeval_eq_eval]
  exact isRoot_rulePricingPoly_chargedLfp_of_subsingleton hγ hm hG R

/-- **On one rule every conjugate of the solved charge other than itself is a negative real.** On a
one-rule grammar, productive, at a positive charge and positive unnormalised shares, both rational
at `R`, every complex root `z` of the minimal polynomial over `ℚ` of the solved charge is real, and
either negative or the solved charge itself. -/
theorem conj_neg_of_aeval_minpoly_chargedLfp_of_subsingleton [Subsingleton V]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (hG : G.Productive) (R : V) (hγq : ∀ p, ∃ q : ℚ, γ R p = q) (hmq : ∀ p, ∃ q : ℚ, m R p = q)
    {z : ℂ} (hz : aeval z (minpoly ℚ (G.chargedLfp γ m R)) = 0) :
    z.im = 0 ∧ (z.re < 0 ∨ z = (G.chargedLfp γ m R : ℂ)) := by
  have him := im_eq_zero_of_aeval_minpoly_chargedLfp_of_subsingleton hγ hm hG R hγq hmq hz
  refine ⟨him, ?_⟩
  have hzre : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rcases lt_or_ge z.re 0 with h | h
  · exact Or.inl h
  right
  have hre : aeval z.re (minpoly ℚ (G.chargedLfp γ m R)) = 0 := by
    have : aeval (z.re : ℂ) (minpoly ℚ (G.chargedLfp γ m R)) = 0 := hzre ▸ hz
    rw [show (z.re : ℂ) = algebraMap ℝ ℂ z.re from rfl, aeval_algebraMap_apply,
      map_eq_zero_iff _ (algebraMap ℝ ℂ).injective] at this
    exact this
  obtain ⟨Nq, hmap⟩ := exists_map_eq_rulePricingPoly_of_rat R hγq hmq
  have hroot : aeval (G.chargedLfp γ m R) Nq = 0 := by
    rw [← aeval_map_algebraMap ℝ, hmap, coe_aeval_eq_eval]
    exact isRoot_rulePricingPoly_chargedLfp_of_subsingleton hγ hm hG R
  obtain ⟨k, hk⟩ := minpoly.dvd ℚ _ hroot
  have hzq : aeval z.re Nq = 0 := by rw [hk, map_mul, hre, zero_mul]
  have hroot' : (G.rulePricingPoly γ m R).IsRoot z.re := by
    rw [← hmap, IsRoot, ← coe_aeval_eq_eval, aeval_map_algebraMap]
    exact hzq
  rw [hzre, eq_chargedLfp_of_isRoot_rulePricingPoly_of_nonneg hγ hm hG R h hroot']

end Skeleton

end PricedGrammars
