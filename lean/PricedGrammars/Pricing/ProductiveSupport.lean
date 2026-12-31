/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.ClosedShareProductiveSupport
import PricedGrammars.Pricing.SolvedChargeAlgebraic

/-!
# Shares with a productive support

Nonnegative shares, normalized or not, may vanish at some productions. At a positive charge, when a
positive share is left at every rule and the productions with a positive share form a productive
grammar, the pricing equation is solved by the solved charge and by nothing else, and the solved
charge and the pricing output are together the one solution of a system of polynomial equations. At
rational charge and shares both are algebraic numbers.

## Main results

* `Skeleton.IsClosedShare.exists_isNonnegFixedPoint_iff` — at a closed share vector the pricing
  equation has a finite nonnegative solution exactly when the support is productive.
* `Skeleton.HasProductiveSupport.eq_chargedLfp_and_eq_chart_iff` — the solved charge and the
  pricing output are the one solution of `w(R,p) · (n_R · γ_x(p)) = m_p · x_R`,
  `Σ_p w(R,p) = 1` with `x` nonnegative.
* `Skeleton.HasProductiveSupport.isAlgebraic_chargedLfp_of_rat`,
  `Skeleton.HasProductiveSupport.isAlgebraic_chart_of_rat` — both are algebraic at rational data.
* `Skeleton.hasProductiveSupport_iff_productive` — at shares positive at every production the
  support is productive exactly when the skeleton is.
* `Skeleton.isGatedClosedShare_iff` — a gated closed share vector is a closed share vector with a
  productive support.
* `Skeleton.hasProductiveSupport_iff_of_equiv` — a productive support is read through a relabelling
  of rules and productions.

## Modeling decisions

* The shares are real numbers, and no normalization is asked of them.
* "Productive support" is `Skeleton.HasProductiveSupport`, defined beside the theorems that the
  solved charge is then the one nonnegative fixed point: the support is the kept set
  `Skeleton.supportOf` of the productions with a positive share, its skeleton `Skeleton.maskSub`.

## Scope

* The predicate asks nothing of the signs of the shares outside the support: the statements about
  the solved charge ask for nonnegative shares separately.
* Finite skeletons only.

## Tags

pricing equation, solved charge, pricing output, support, zero shares, algebraic number
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- At shares positive at every production the support is productive exactly when the skeleton
is. -/
theorem hasProductiveSupport_iff_productive {m : G.ProdFun} (hm : ∀ R p, 0 < m R p) :
    G.HasProductiveSupport m ↔ G.Productive := by
  constructor
  · rintro ⟨hA, h⟩ R
    exact (h R).of_map (G := G.maskSub (G.supportOf m hA)) (H := G) id fun R p ↦
      ⟨p.1, fun T hT ↦ ⟨T, rfl, hT⟩⟩
  · intro h
    have hA : G.IsKeptSet (G.supportMask m) := fun R ↦
      let ⟨p⟩ := G.nonempty R
      ⟨p, (G.mem_supportMask m p).2 (hm R p)⟩
    exact ⟨hA, fun R ↦ (h R).of_map (H := G.maskSub (G.supportOf m hA)) id fun R p ↦
      ⟨⟨p, (G.mem_supportMask m p).2 (hm R p)⟩, fun T hT ↦ ⟨T, rfl, hT⟩⟩⟩

/-- **A gated closed share vector is a closed share vector with a productive support.** -/
theorem isGatedClosedShare_iff {m : G.ProdFun} :
    G.IsGatedClosedShare m ↔ G.IsClosedShare m ∧ G.HasProductiveSupport m :=
  ⟨fun h ↦ ⟨⟨h.nonneg, h.share⟩, h.share.isKeptSet_supportMask, h.productive⟩,
    fun ⟨h, _, hp⟩ ↦ ⟨h.1, h.2, hp⟩⟩

/-- **A productive support is read through a relabelling**: along a bijection of the rules and,
rule by rule, of the productions keeping multiplicities and shares, one support is productive
exactly when the other is. -/
theorem hasProductiveSupport_iff_of_equiv {W : Type*} [Fintype W] {H : Skeleton W} (e : V ≃ W)
    (ι : ∀ R, G.Production R ≃ H.Production (e R))
    (hmult : ∀ R (p : G.Production R) S, H.mult (e R) (ι R p) (e S) = G.mult R p S)
    {m : G.ProdFun} {m' : H.ProdFun} (hm : ∀ R (p : G.Production R), m' (e R) (ι R p) = m R p) :
    H.HasProductiveSupport m' ↔ G.HasProductiveSupport m := by
  constructor
  · rintro ⟨hA, h⟩
    have hA' : G.IsKeptSet (G.supportMask m) := fun R ↦ by
      obtain ⟨q, hq⟩ := hA (e R)
      obtain ⟨p, rfl⟩ := (ι R).surjective q
      exact ⟨p, (G.mem_supportMask m p).2 (hm R p ▸ (H.mem_supportMask m' _).1 hq)⟩
    refine ⟨hA', fun R ↦ ?_⟩
    have key := (h (e R)).of_map (H := G.maskSub (G.supportOf m hA')) e.symm fun T q ↦ by
      obtain ⟨R, rfl⟩ := e.surjective T
      obtain ⟨q, hq⟩ := q
      obtain ⟨p, rfl⟩ := (ι R).surjective q
      have hp : p ∈ G.supportMask m R :=
        (G.mem_supportMask m p).2 (hm R p ▸ (H.mem_supportMask m' _).1 hq)
      rw [e.symm_apply_apply]
      exact ⟨⟨p, hp⟩, fun S hS ↦ ⟨e S, e.symm_apply_apply S, by
        change H.mult (e R) (ι R p) (e S) ≠ 0
        rw [hmult]
        exact hS⟩⟩
    rwa [e.symm_apply_apply] at key
  · rintro ⟨hA, h⟩
    have hA' : H.IsKeptSet (H.supportMask m') := fun T ↦ by
      obtain ⟨R, rfl⟩ := e.surjective T
      obtain ⟨p, hp⟩ := hA R
      exact ⟨ι R p, (H.mem_supportMask m' _).2 ((hm R p).symm ▸ (G.mem_supportMask m p).1 hp)⟩
    refine ⟨hA', fun T ↦ ?_⟩
    obtain ⟨R, rfl⟩ := e.surjective T
    refine (h R).of_map (G := G.maskSub (G.supportOf m hA))
      (H := H.maskSub (H.supportOf m' hA')) e fun R p ↦ ⟨⟨ι R p.1, (H.mem_supportMask m' _).2
      ((hm R p.1).symm ▸ (G.mem_supportMask m p.1).1 p.2)⟩, fun T hT ↦ ?_⟩
    obtain ⟨S, rfl⟩ := e.surjective T
    exact ⟨S, rfl, (hmult R p.1 S) ▸ hT⟩

namespace HasProductiveSupport

variable {γ m : G.ProdFun}

/-- At shares with a productive support, some production of every rule has a positive share. -/
theorem exists_pos (h : G.HasProductiveSupport m) (R : V) : ∃ p : G.Production R, 0 < m R p :=
  let ⟨p, hp⟩ := h.1 R
  ⟨p, (G.mem_supportMask m p).1 hp⟩

end HasProductiveSupport

/-- **At a closed share vector the pricing equation has a finite solution exactly at a productive
support**: at a positive charge and nonnegative shares summing to the production count, some
nonnegative vector solves the pricing equation if and only if the support is productive. -/
theorem IsClosedShare.exists_isNonnegFixedPoint_iff {m : G.ProdFun} (hm : G.IsClosedShare m)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    (∃ y : V → ℝ, G.IsNonnegFixedPoint γ m y) ↔ G.HasProductiveSupport m :=
  ⟨fun ⟨_, hy⟩ ↦ ⟨_, G.productive_maskSub_of_isNonnegFixedPoint γ hγ m hm hy⟩,
    fun h ↦ ⟨_, h.isNonnegFixedPoint_chargedLfp hγ hm.1⟩⟩

namespace HasProductiveSupport

variable {γ m : G.ProdFun}

/-- **The solved charge and the pricing output as the one solution of polynomial equations.** At a
positive charge and nonnegative shares with a productive support, a nonnegative vector `x` over the
rules and a number `w R p` at every production are the solved charge and the pricing output exactly
when `w R p · (n_R · γ_x(p)) = m_p · x_R` at every production and `Σ_p w R p = 1` at every rule.
Here `n_R` is the number of productions of `R` and `γ_x(p)` the production charge at `x`. -/
theorem eq_chargedLfp_and_eq_chart_iff (h : G.HasProductiveSupport m) (hγ : G.IsPositiveCharge γ)
    (hm : ∀ R p, 0 ≤ m R p) {x : V → ℝ} (hx : ∀ R, 0 ≤ x R) {w : G.ProdFun} :
    ((∀ R p, w R p * ((G.n R : ℝ) * G.prodCharge γ x p) = m R p * x R) ∧ ∀ R, ∑ p, w R p = 1) ↔
      x = G.chargedLfp γ m ∧ w = G.chart γ m := by
  have hn : ∀ R, (0 : ℝ) < G.n R := fun R ↦ Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  have hsum : ∀ {y : V → ℝ}, (∀ R, 0 ≤ y R) → ∀ R, ∑ p, G.pricingOutput γ m y R p =
      y R * (∑ p, m R p * (G.prodCharge γ y p)⁻¹) / G.n R := fun {y} hy R ↦ by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have := (ChargedSolveDynamics.prodCharge_pos hγ hy p).ne'
    have := (hn R).ne'
    rw [pricingOutput_apply]
    field_simp
  have hS : ∀ {y : V → ℝ}, (∀ R, 0 ≤ y R) → ∀ R,
      0 < ∑ p, m R p * (G.prodCharge γ y p)⁻¹ := fun {y} hy R ↦ by
    obtain ⟨p, hp⟩ := h.exists_pos R
    exact Finset.sum_pos' (fun q _ ↦ mul_nonneg (hm R q)
      (inv_nonneg.2 (ChargedSolveDynamics.prodCharge_pos hγ hy q).le))
      ⟨p, Finset.mem_univ p, mul_pos hp
        (inv_pos.2 (ChargedSolveDynamics.prodCharge_pos hγ hy p))⟩
  constructor
  · rintro ⟨hw, h1⟩
    have hwx : w = G.pricingOutput γ m x := by
      funext R p
      rw [pricingOutput_apply, eq_div_iff
        (mul_pos (hn R) (ChargedSolveDynamics.prodCharge_pos hγ hx p)).ne']
      exact hw R p
    have hfix : G.IsNonnegFixedPoint γ m x := by
      refine ⟨hx, fun R ↦ ?_⟩
      have h2 := h1 R
      rw [hwx, hsum hx R, div_eq_one_iff_eq (hn R).ne'] at h2
      rw [chargedPhiAtShares_apply, div_eq_iff (hS hx R).ne', h2]
    have hxe := h.chargedLfp_eq_of_isNonnegFixedPoint hγ hm hfix
    exact ⟨hxe.symm, by rw [hwx, chart_eq, hxe]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun R p ↦ ?_, fun R ↦ ?_⟩
    · rw [chart_eq, pricingOutput_apply, div_mul_cancel₀]
      exact (mul_pos (hn R) (ChargedSolveDynamics.prodCharge_pos hγ hx p)).ne'
    · have h2 := (h.isNonnegFixedPoint_chargedLfp hγ hm).2 R
      rw [chargedPhiAtShares_apply, div_eq_iff (hS hx R).ne'] at h2
      rw [chart_eq, hsum hx R, ← h2, div_self (hn R).ne']

/-- **The solved charge at rational data is algebraic**, at a positive charge and nonnegative
shares with a productive support, both with rational values. -/
theorem isAlgebraic_chargedLfp_of_rat (h : G.HasProductiveSupport m) (hγ : G.IsPositiveCharge γ)
    (hm : ∀ R p, 0 ≤ m R p) (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (R : V) : IsAlgebraic ℚ (G.chargedLfp γ m R) := by
  obtain ⟨hA, hprod⟩ := h
  rw [G.chargedLfp_eq_maskSub_chargedLfp_faceMult γ m hA hm]
  refine (G.maskSub (G.supportOf m hA)).isAlgebraic_chargedLfp_of_rat hprod
    (fun R p ↦ hγq R p.1) (fun R p ↦ ?_) (G.isPositiveCharge_maskCharge γ hγ _)
    (G.faceMult_pos m hA) R
  obtain ⟨q, hq⟩ := hmq R p.1
  exact ⟨(G.maskDeg (G.supportMask m) R : ℚ) / G.n R * q, by simp [faceMult, hq]⟩

/-- **The pricing output at rational data is algebraic**, at a positive charge and nonnegative
shares with a productive support, both with rational values. -/
theorem isAlgebraic_chart_of_rat (h : G.HasProductiveSupport m) (hγ : G.IsPositiveCharge γ)
    (hm : ∀ R p, 0 ≤ m R p) (hγq : ∀ R p, ∃ q : ℚ, γ R p = q) (hmq : ∀ R p, ∃ q : ℚ, m R p = q)
    (R : V) (p : G.Production R) : IsAlgebraic ℚ (G.chart γ m R p) := by
  have hx := h.isAlgebraic_chargedLfp_of_rat hγ hm hγq hmq
  have hq : ∀ {a : ℝ}, (∃ q : ℚ, a = q) → IsAlgebraic ℚ a := by
    rintro _ ⟨q, rfl⟩
    exact isAlgebraic_algebraMap q
  have hN : ∀ k : ℕ, IsAlgebraic ℚ (k : ℝ) := fun k ↦ isAlgebraic_natCast k
  rw [chart_eq, pricingOutput_apply, div_eq_mul_inv]
  refine ((hq (hmq R p)).mul (hx R)).mul (IsAlgebraic.inv ((hN _).mul ((hq (hγq R p)).add ?_)))
  exact (IsIntegral.sum _ fun S _ ↦ ((hN _).mul (hx S)).isIntegral).isAlgebraic

end HasProductiveSupport

end Skeleton

end PricedGrammars
