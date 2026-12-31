/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SecantMap
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LeastGreatestSecant

/-!
# Vanishing generations from one rule decide the solved charge there, at any charge

Let `x` and `x'` be solved charges at the same shares, and let the generations of the pricing output
at `x` vanish from the rule `R`: `(M_x^n 𝟙)(R) → 0`. Then `x'(R) ≤ x(R)`; at `x = Γ̄` the two are
equal at `R`. The charge may vanish at some productions: at a solved charge a production whose
charge and references are all zero has share zero, since a positive share there would make the
value of its rule zero.

## Main results

* `CountableSkeleton.IsSolvedCharge.share_eq_zero_of_prodCharge_eq_zero` — such a production has
  share zero.
* `CountableSkeleton.IsSolvedCharge.secantConst_add_smul_eq` — the secant identity of two solved
  charges, at any charge.
* `CountableSkeleton.IsSolvedCharge.apply_le_of_tendsto_pow_smul` — the comparison at one rule.
* `CountableSkeleton.IsSolvedCharge.apply_eq_chargedLfp_of_tendsto_pow_smul` — the value at one
  rule where the least fixed point is a solved charge.

## Modeling decisions

* The charge is any function to `[0, ∞)` and the shares any function to `[0, ∞]`; a solved charge is
  `CountableSkeleton.IsSolvedCharge`, positive, finite and fixed at every rule.

## Scope

* The generations are asked to vanish from the one rule at which the values are compared.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- At a solved charge a production of production charge zero has share zero. -/
theorem IsSolvedCharge.share_eq_zero_of_prodCharge_eq_zero {x : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) {R : V} {p : G.Production R} (hp : G.prodCharge γ x p = 0) :
    m R p = 0 := by
  by_contra h0
  refine (hx.pos R).ne' ?_
  rw [← congrFun hx.fixed R, chargedPhiAtShares_apply, ENNReal.inv_eq_zero]
  refine ENNReal.tsum_eq_top_of_eq_top ⟨p, ?_⟩
  rw [hp, ENNReal.div_zero h0]

/-- **The secant identity of two solved charges at the same shares**, at any charge. -/
theorem IsSolvedCharge.secantConst_add_smul_eq {x x' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') :
    G.secantConst γ m x x' + G.secantMap γ m x x' • x' = x' := by
  funext R
  have hrow : ∀ p : G.Production R,
      G.secantRow γ m x x' R p * G.prodCharge γ x' p = G.pricingOutput γ m x R p * x' R := by
    intro p
    simp only [secantRow, pricingOutput_apply, div_eq_mul_inv]
    by_cases hg0 : G.prodCharge γ x' p = 0
    · simp [hx'.share_eq_zero_of_prodCharge_eq_zero hg0]
    calc m R p * (x R * (G.prodCharge γ x p)⁻¹) * (x' R * (G.prodCharge γ x' p)⁻¹) *
          G.prodCharge γ x' p
        = m R p * x R * (G.prodCharge γ x p)⁻¹ * x' R *
          ((G.prodCharge γ x' p)⁻¹ * G.prodCharge γ x' p) := by ring
      _ = m R p * x R * (G.prodCharge γ x p)⁻¹ * x' R := by
          rw [ENNReal.inv_mul_cancel hg0 (prodCharge_ne_top γ hx'.ne_top p), mul_one]
  calc (G.secantConst γ m x x' + G.secantMap γ m x x' • x') R
      = ∑' p, G.secantRow γ m x x' R p * γ R p +
          ∑' p, G.secantRow γ m x x' R p *
            ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x' S := by
        rw [Pi.add_apply, secantMap, meanMatrix_smul_apply]
        rfl
    _ = ∑' p, G.pricingOutput γ m x R p * x' R := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun p => ?_
        rw [← hrow p, ← mul_add]
        rfl
    _ = x' R := by
        rw [ENNReal.tsum_mul_right, tsum_pricingOutput (hx.pos R) (hx.ne_top R)
          (congrFun hx.fixed R), one_mul]

/-- **Vanishing generations from one rule, read at that rule**, at any charge: `x'(R) ≤ x(R)`, for
two solved charges `x`, `x'` at the same shares where the generations of the pricing output at `x`
vanish from `R`. -/
theorem IsSolvedCharge.apply_le_of_tendsto_pow_smul {x x' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') {R : V}
    (h : Tendsto (fun n : ℕ ↦ (G.meanMatrix (G.pricingOutput γ m x) ^ n • (1 : V → ℝ≥0∞)) R)
      atTop (𝓝 0)) : x' R ≤ x R := by
  have h2 : x = G.secantConst γ m x x' + G.secantMap γ m x x' • x := by
    have h := hx'.secantConst_add_smul_eq hx
    rw [secantConst_comm, secantMap_comm] at h
    exact h.symm
  have e1 := congrFun (NonnegKernel.potential_add_harmonicPart h2) R
  have e2 := congrFun
    (NonnegKernel.potential_add_harmonicPart (hx.secantConst_add_smul_eq hx').symm) R
  rw [Pi.add_apply] at e1 e2
  rw [harmonicPart_secantMap_eq_zero_of_tendsto x hx' h, add_zero] at e2
  rw [← e1, ← e2]
  exact le_self_add

/-- **The value at a rule from which the generations vanish**, at any charge: where the least fixed
point is a solved charge and the generations of its output vanish from `R`, every solved charge at
the same shares has its value at `R`. -/
theorem IsSolvedCharge.apply_eq_chargedLfp_of_tendsto_pow_smul
    (hΓ : G.IsSolvedCharge γ m (G.chargedLfp γ m)) {x' : V → ℝ≥0∞}
    (hx' : G.IsSolvedCharge γ m x') {R : V}
    (h : Tendsto (fun n : ℕ ↦
      (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ n • (1 : V → ℝ≥0∞)) R)
      atTop (𝓝 0)) : x' R = G.chargedLfp γ m R :=
  le_antisymm (hΓ.apply_le_of_tendsto_pow_smul hx' h) (OrderHom.lfp_le_fixed _ hx'.fixed R)

end CountableSkeleton

end PricedGrammars
