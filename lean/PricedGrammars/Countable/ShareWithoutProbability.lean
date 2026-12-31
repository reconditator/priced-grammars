/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
public import PricedGrammars.Countable.Shares

/-!
# Share without probability needs diverging production charges

At a rule `R` where a vector `x` is fixed by the charged operator at a charge `γ` and shares `m`,
`1/x(R) = Σ_p m_p/γ_x(p)`. A floor `c ≤ γ(p)` on the productions of `R` bounds every production
charge `γ_x(p)` below by `c`, so `x(R) ≥ c/ms_R(m)`, and the pricing output
`P_x(p|R) = m_p·x(R)/γ_x(p)` is at least `m_p·(c/ms_R(m))/γ_x(p)`. Along a sequence of pricings
with a common floor at `R`, share scales at most one at `R`, and productions `p_t` of `R` whose
shares stay above a positive constant, the output probability of `p_t` tends to zero only if the
production charge `γ_x(p_t)` tends to infinity.

## Main results

* `CountableSkeleton.div_shareScale_le_of_chargedPhiAtShares_eq` — floor `c` on the productions of
  `R`, `x` fixed by the charged operator at `R`: `c/ms_R(m) ≤ x(R)`.
* `CountableSkeleton.mul_div_shareScale_div_prodCharge_le_pricingOutput` — same hypotheses:
  `m_p·(c/ms_R(m))/γ_x(p) ≤ P_x(p|R)` for every production `p` of `R`.
* `CountableSkeleton.tendsto_prodCharge_atTop_of_tendsto_pricingOutput_zero` — charges `γ_t` with
  a common floor `c > 0` at `R`, shares `m_t` of share scale at most one at `R`, vectors `x_t` fixed
  at `R`, productions `p_t` of `R` with `m_t(p_t) ≥ a > 0`: if `P_{x_t}(p_t|R) → 0` along a filter,
  then `γ_{t,x_t}(p_t) → ∞`.

## Modeling decisions

* The production charge of a production at a state is `CountableSkeleton.prodCharge`;
  the output probability is `CountableSkeleton.pricingOutput`. Every hypothesis is read at the one
  rule `R`: the floor on its productions, the fixed-point equation there, its share scale.
* The vectors need not be finite, positive or solved charges at other rules; a closed profile
  (share scale one) is the case `ms_R(m) = 1`, and the limit statement allows share scales below
  one, the row mass lost at the limit included.
* The charge may change along the sequence; only the floor is common.

## Scope

* Every statement assumes a floor on the charges of the productions of `R`; nothing is claimed
  without one.
* Only the direction "probability to zero forces the production charge to infinity" is stated; the
  converse is not.

## Tags

pricing output, share without probability, charge floor, lost row mass

-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A floor bounds the fixed point below**: at a rule `R` where `x` is fixed by the charged
operator and `c` is at most the charge of every production of `R`, `c / ms_R(m) ≤ x(R)`. -/
theorem div_shareScale_le_of_chargedPhiAtShares_eq {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} {R : V} {c : ℝ≥0}
    (hc : ∀ p : G.Production R, c ≤ γ R p) (hfix : G.chargedPhiAtShares γ m x R = x R) :
    (c : ℝ≥0∞) / G.shareScale m R ≤ x R := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hsum : ∑' p, m R p / G.prodCharge γ x p ≤ G.shareScale m R * (c : ℝ≥0∞)⁻¹ := by
    rw [shareScale, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun p => by
      rw [← div_eq_mul_inv]
      exact ENNReal.div_le_div_left ((ENNReal.coe_le_coe.2 (hc p)).trans (le_prodCharge γ x p)) _
  rw [← hfix, chargedPhiAtShares_apply]
  calc (c : ℝ≥0∞) / G.shareScale m R = (G.shareScale m R * (c : ℝ≥0∞)⁻¹)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hc0)))
          (Or.inr (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)), inv_inv, div_eq_mul_inv, mul_comm]
    _ ≤ _ := ENNReal.inv_le_inv.2 hsum

/-- **A floor bounds the pricing output below**: at a rule `R` where `x` is fixed by the charged
operator and `c` is at most the charge of every production of `R`,
`m_p·(c/ms_R(m))/γ_x(p) ≤ P_x(p|R)` for every production `p` of `R`. -/
theorem mul_div_shareScale_div_prodCharge_le_pricingOutput {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} {R : V} {c : ℝ≥0}
    (hc : ∀ p : G.Production R, c ≤ γ R p) (hfix : G.chargedPhiAtShares γ m x R = x R)
    (p : G.Production R) :
    m R p * (c / G.shareScale m R) / G.prodCharge γ x p ≤ G.pricingOutput γ m x R p := by
  rw [pricingOutput_apply]
  gcongr
  exact div_shareScale_le_of_chargedPhiAtShares_eq hc hfix

/-- **Share without probability needs diverging production charges**: along a filter, at charges
`γ_t` with a common floor `c > 0` on the productions of `R`, shares `m_t` of share scale at most one
at `R`, vectors `x_t` fixed by the charged operator at `R`, and productions `p_t` of `R` with shares
at least `a > 0`, if the output probabilities `P_{x_t}(p_t|R)` tend to zero then the production
charges `γ_{t,x_t}(p_t)` tend to infinity. -/
theorem tendsto_prodCharge_atTop_of_tendsto_pricingOutput_zero {ι : Type*} {l : Filter ι}
    {γ : ι → ∀ R, G.Production R → ℝ≥0} {m : ι → ∀ R, G.Production R → ℝ≥0∞}
    {x : ι → V → ℝ≥0∞} {R : V} {p : ι → G.Production R} {c a : ℝ≥0} (hc0 : 0 < c)
    (ha0 : 0 < a) (hc : ∀ t (q : G.Production R), c ≤ γ t R q)
    (hfix : ∀ t, G.chargedPhiAtShares (γ t) (m t) (x t) R = x t R)
    (hms : ∀ t, G.shareScale (m t) R ≤ 1) (ha : ∀ t, (a : ℝ≥0∞) ≤ m t R (p t))
    (hP : Tendsto (fun t => G.pricingOutput (γ t) (m t) (x t) R (p t)) l (𝓝 0)) :
    Tendsto (fun t => G.prodCharge (γ t) (x t) (p t)) l (𝓝 ⊤) := by
  set K : ℝ≥0∞ := (a : ℝ≥0∞) * c
  have hK0 : K ≠ 0 := mul_ne_zero (by exact_mod_cast ha0.ne') (by exact_mod_cast hc0.ne')
  have hKtop : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
  have hle : ∀ t, (G.prodCharge (γ t) (x t) (p t))⁻¹ ≤
      G.pricingOutput (γ t) (m t) (x t) R (p t) * K⁻¹ := fun t => by
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl hKtop), mul_comm,
      ← div_eq_mul_inv]
    refine le_trans ?_ (mul_div_shareScale_div_prodCharge_le_pricingOutput (hc t) (hfix t) (p t))
    refine ENNReal.div_le_div_right (mul_le_mul' (ha t) ?_) _
    calc (c : ℝ≥0∞) = c / 1 := (div_one _).symm
      _ ≤ c / G.shareScale (m t) R := ENNReal.div_le_div_left (hms t) _
  have h0 : Tendsto (fun t => G.pricingOutput (γ t) (m t) (x t) R (p t) * K⁻¹) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hP (Or.inr (ENNReal.inv_ne_top.2 hK0))
  rw [← tendsto_inv_iff, ENNReal.inv_top]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hle

end CountableSkeleton

end PricedGrammars
