/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Countable.Chart
import PricedGrammars.Countable.FamilyOfALaw

/-!
# The solved charge whose priced law finishes is the greatest one

At shares with several solved charges, the finishing probabilities of the law priced at one of them
bound every other from above: if `x` is a solved charge, `q` the extinction vector of its pricing
output, and `y` any finite vector with `y ≤ Φ_m(y)`, then `q(R)·y(R) ≤ x(R)` at every rule. So a
solved charge whose output finishes is the greatest solved charge, and at most one solved charge
has an output that finishes. A law that finishes, of finite expected charge, is therefore
determined by its exact read-off at every positive charge, with no charge floor.

The proof: write `Q` for the output at `x` and `t(S) = min(1, x(S)/y(S))`. For a production `p` of
`R` the product `Π_S t(S)^{c_p(S)}` is at most `1` and at most each `t(S)` with `c_p(S) ≥ 1`, so it
is at most `γ_x(p)/γ_y(p)`; summing over `p` with `Q(p|R) = m_p·x(R)/γ_x(p)` gives at most
`x(R)·Σ_p m_p/γ_y(p) ≤ x(R)/y(R)`. So `t` is lowered by the tree system of `Q`, whose least fixed
point is `q`.

## Main results

* `CountableSkeleton.IsSolvedCharge.extinctionVector_mul_le` — `q(R)·y(R) ≤ x(R)` for a solved
  charge `x`, `q` the extinction vector of its output, and `y` finite with `y ≤ Φ_m(y)`.
* `CountableSkeleton.IsSolvedCharge.le_of_isFinishing` — if the output at `x` finishes, `y ≤ x`.
* `CountableSkeleton.IsSolvedCharge.eq_gfp_of_isFinishing` — where the greatest fixed point is
  finite, a solved charge whose output finishes equals it.
* `CountableSkeleton.IsSolvedCharge.eq_of_isFinishing` — two solved charges of the same shares whose
  outputs finish are equal.
* `CountableSkeleton.ProperLaw.eq_of_chartInv_eq_of_isFinishing` — two laws that finish, of finite
  expected charge at a positive charge, with equal exact read-offs are equal.

## Modeling decisions

* The shares `m` are any row function: no share scale and no positivity is assumed, beyond the
  existence of the solved charge.
* The comparison vector `y` is only a finite vector with `y ≤ Φ_m(y)`; every solved charge is one.
* The charge is positive on every production, so that no production charge vanishes.

## Scope

* The greatest fixed point is not shown finite here; on a productive skeleton at unnormalised
  shares it is (`CountableSkeleton.isSolvedCharge_gfp` under a positive rule floor).
* Which solved charge has an output that finishes, or whether any has, is not decided here.

## Tags

countable skeleton, solved charge, greatest fixed point, finishing, read-off, chart
-/

@[expose] public section

noncomputable section

open scoped NNReal ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x y : V → ℝ≥0∞}

/-- **The product of capped ratios is at most the ratio of the production charges.** If
`t ≤ 1` and `t(S)·y(S) ≤ x(S)` at every rule, then `(Π_S t(S)^{c_p(S)})·γ_y(p) ≤ γ_x(p)`. -/
theorem prod_pow_mul_prodCharge_le {t : V → ℝ≥0∞} (ht : t ≤ 1) (hty : ∀ S, t S * y S ≤ x S)
    {R : V} (p : G.Production R) :
    ((G.mult R p).prod fun S k => t S ^ k) * G.prodCharge γ y p ≤ G.prodCharge γ x p := by
  have h1 : ((G.mult R p).prod fun S k => t S ^ k) ≤ 1 :=
    Finset.prod_le_one' fun S _ => pow_le_one₀ zero_le (ht S)
  have hS : ∀ S ∈ (G.mult R p).support, ((G.mult R p).prod fun S k => t S ^ k) ≤ t S :=
    fun S hS => by
      classical
      rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hS]
      calc _ ≤ t S * 1 := mul_le_mul'
            (pow_le_of_le_one zero_le (ht S) (Finsupp.mem_support_iff.1 hS))
            (Finset.prod_le_one' fun T _ => pow_le_one₀ zero_le (ht T))
        _ = t S := mul_one _
  rw [prodCharge, prodCharge, mul_add, Finset.mul_sum]
  refine add_le_add (mul_le_of_le_one_left' h1) (Finset.sum_le_sum fun S h => ?_)
  rw [mul_left_comm]
  exact mul_le_mul_right ((mul_le_mul_left (hS S h) _).trans (hty S)) _

/-- **The finishing probabilities bound every other solved charge.** At a positive charge, let `x`
be a solved charge of the shares `m` and `q` the extinction vector of the pricing output at `x`.
Every finite `y` with `y ≤ Φ_m(y)` has `q(R)·y(R) ≤ x(R)` at every rule. -/
theorem IsSolvedCharge.extinctionVector_mul_le (hx : G.IsSolvedCharge γ m x)
    (hγ : G.IsPositiveCharge γ) (hyt : ∀ R, y R ≠ ⊤) (hy : y ≤ G.chargedPhiAtShares γ m y) (R : V) :
    G.extinctionVector (G.pricingOutput γ m x) R * y R ≤ x R := by
  set t : V → ℝ≥0∞ := fun S => min 1 (x S / y S) with ht
  have ht1 : t ≤ 1 := fun S => min_le_left _ _
  have hty : ∀ S, t S * y S ≤ x S := fun S => by
    rcases eq_or_ne (y S) 0 with h0 | h0
    · rw [h0, mul_zero]
      exact zero_le
    · calc t S * y S ≤ x S / y S * y S := mul_le_mul_left (min_le_right _ _) _
        _ = x S := ENNReal.div_mul_cancel h0 (hyt S)
  have hle : G.generatingMap (G.pricingOutput γ m x) t ≤ t := fun S => by
    rw [generatingMap_apply]
    refine le_min ?_ ?_
    · calc _ ≤ ∑' p, G.pricingOutput γ m x S p := ENNReal.tsum_le_tsum fun p =>
            mul_le_of_le_one_right' (Finset.prod_le_one' fun T _ => pow_le_one₀ zero_le (ht1 T))
        _ = 1 := tsum_pricingOutput (hx.pos S) (hx.ne_top S) (congrFun hx.fixed S)
    · calc _ ≤ ∑' p, x S * (m S p / G.prodCharge γ y p) := ENNReal.tsum_le_tsum fun p => by
            have hy0 : G.prodCharge γ y p ≠ 0 := (prodCharge_pos y (hγ S p)).ne'
            have hyT : G.prodCharge γ y p ≠ ⊤ := prodCharge_ne_top γ hyt p
            have hx0 : G.prodCharge γ x p ≠ 0 := (prodCharge_pos x (hγ S p)).ne'
            have hxT : G.prodCharge γ x p ≠ ⊤ := prodCharge_ne_top γ hx.ne_top p
            have h := (ENNReal.le_div_iff_mul_le (Or.inl hy0) (Or.inl hyT)).2
              (prod_pow_mul_prodCharge_le (γ := γ) ht1 hty p)
            calc _ ≤ m S p * x S / G.prodCharge γ x p *
                  (G.prodCharge γ x p / G.prodCharge γ y p) := mul_le_mul_right h _
              _ = x S * (m S p / G.prodCharge γ y p) := by
                rw [← mul_div_assoc, ENNReal.div_mul_cancel hx0 hxT, mul_comm (m S p),
                  mul_div_assoc]
        _ = x S * (G.chargedPhiAtShares γ m y S)⁻¹ := by
            rw [ENNReal.tsum_mul_left, chargedPhiAtShares_apply, inv_inv]
        _ ≤ x S / y S := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_right (ENNReal.inv_le_inv.2 (hy S)) _
  exact (mul_le_mul_left (extinctionVector_le_of_generatingMap_le hle R) _).trans (hty R)

/-- **A solved charge whose output finishes is the greatest**: at a positive charge, every finite
`y` with `y ≤ Φ_m(y)` lies below it. -/
theorem IsSolvedCharge.le_of_isFinishing (hx : G.IsSolvedCharge γ m x)
    (hγ : G.IsPositiveCharge γ) (hfin : G.IsFinishing (G.pricingOutput γ m x))
    (hyt : ∀ R, y R ≠ ⊤) (hy : y ≤ G.chargedPhiAtShares γ m y) : y ≤ x := fun R => by
  have h := hx.extinctionVector_mul_le hγ hyt hy R
  rwa [show G.extinctionVector (G.pricingOutput γ m x) = 1 from hfin, Pi.one_apply, one_mul] at h

/-- **A solved charge whose output finishes is the greatest fixed point**, where that one is finite
at every rule. Here `γ` is a positive charge. -/
theorem IsSolvedCharge.eq_gfp_of_isFinishing (hx : G.IsSolvedCharge γ m x)
    (hγ : G.IsPositiveCharge γ) (hfin : G.IsFinishing (G.pricingOutput γ m x))
    (htop : ∀ R, (G.chargedPhiAtShares γ m).gfp R ≠ ⊤) : x = (G.chargedPhiAtShares γ m).gfp :=
  le_antisymm (OrderHom.le_gfp _ hx.fixed.ge)
    (hx.le_of_isFinishing hγ hfin htop (OrderHom.map_gfp _).ge)

/-- **At most one solved charge has an output that finishes.** Here `γ` is a positive charge. -/
theorem IsSolvedCharge.eq_of_isFinishing (hx : G.IsSolvedCharge γ m x)
    (hy : G.IsSolvedCharge γ m y) (hγ : G.IsPositiveCharge γ)
    (hfx : G.IsFinishing (G.pricingOutput γ m x)) (hfy : G.IsFinishing (G.pricingOutput γ m y)) :
    x = y :=
  le_antisymm (hy.le_of_isFinishing hγ hfy hx.ne_top hx.fixed.ge)
    (hx.le_of_isFinishing hγ hfx hy.ne_top hy.fixed.ge)

namespace ProperLaw

/-- **The exact read-off determines a law that finishes**, at every positive charge: two laws that
finish, of finite expected charge, with the same exact read-off are equal. -/
theorem eq_of_chartInv_eq_of_isFinishing (hγ : G.IsPositiveCharge γ) {Q Q' : G.ProperLaw}
    (hQ : G.IsFinishing Q.rows) (hQ' : G.IsFinishing Q'.rows)
    (hfin : G.HasFiniteExpectedCharge γ Q.rows) (hfin' : G.HasFiniteExpectedCharge γ Q'.rows)
    (h : G.chartInv γ Q = G.chartInv γ Q') : Q = Q' := by
  have h1 : G.pricingOutput γ (G.chartInv γ Q) (G.expectedCharge γ Q.rows) = Q.rows :=
    pricingOutput_lawFamily hγ Q (expectedCharge_pos hγ Q) hfin
  have h2 : G.pricingOutput γ (G.chartInv γ Q) (G.expectedCharge γ Q'.rows) = Q'.rows := by
    rw [h]
    exact pricingOutput_lawFamily hγ Q' (expectedCharge_pos hγ Q') hfin'
  have he : G.expectedCharge γ Q.rows = G.expectedCharge γ Q'.rows :=
    (isSolvedCharge_chartInv hγ hfin).eq_of_isFinishing (h ▸ isSolvedCharge_chartInv hγ hfin') hγ
      (by rw [h1]; exact hQ) (by rw [h2]; exact hQ')
  exact rows_injective (by rw [← h1, he, h2])

end ProperLaw

end CountableSkeleton

end PricedGrammars
