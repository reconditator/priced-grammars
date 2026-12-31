/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Moments
public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# The greatest fixed point beside the least

The greatest fixed point `x^⊤_m = OrderHom.gfp Φ_m` of the charged operator is the limit of the
iterates from `⊤` (`CountableSkeleton.gfp_eq_iInf_iterate_top`). This module brackets every fixed
point between the least and the greatest one, shows the greatest one finite on a productive skeleton
at unnormalised shares, and shows the two agree wherever the solved charge is unique: under a charge
floor and under path divergence (PD), both at share scale at most one, and under the positive rule
floor (RF) where the generations of the least pricing vanish.

## Main results

* `CountableSkeleton.chargedLfp_le_and_le_gfp` — every fixed point `x` has
  `Γ̄_m ≤ x ≤ x^⊤_m`; no hypothesis.
* `CountableSkeleton.gfp_lt_top` — on a productive skeleton at unnormalised shares the greatest
  fixed point is finite at every rule.
* `CountableSkeleton.gfp_eq_chargedLfp_of_hasChargeFloor` — on a productive skeleton,
  under a charge floor, at unnormalised shares of share scale at most one, `x^⊤_m = Γ̄_m`.
* `CountableSkeleton.gfp_eq_chargedLfp_of_isPathDivergent` — on a productive skeleton,
  under (PD), at unnormalised shares of share scale at most one, `x^⊤_m = Γ̄_m`.
* `CountableSkeleton.gfp_eq_chargedLfp_of_tendsto` — on a productive skeleton, under
  (RF), at unnormalised shares, if the mean matrix of the pricing output at `Γ̄_m` has
  `(M^N 𝟙)(R) → 0` at every rule, then `x^⊤_m = Γ̄_m`.

## Modeling decisions

* **The greatest fixed point is Mathlib's `OrderHom.gfp`** of the charged operator on `[0, ∞]^V`;
  its description as the limit of the iterates from `⊤` is
  `CountableSkeleton.gfp_eq_iInf_iterate_top`.
* **Agreement through uniqueness.** On a productive skeleton under (RF) the greatest fixed point is
  a solved charge (`CountableSkeleton.isSolvedCharge_gfp`), so each uniqueness theorem for solved
  charges identifies it with the least fixed point.

## Scope

Without a charge floor the two can differ
(`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_ne_gfp`); positivity of the greatest
fixed point without (RF) fails on the one-rule witness of
`PricedGrammars/Witness/CountableGreatestFixedPointWitness.lean`. Nothing is claimed about the law
priced at the greatest fixed point.

## Tags

countable skeleton, greatest fixed point, least fixed point, solved charge, uniqueness, charge
floor, path divergence
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Every fixed point lies between the least and the greatest one**: `Γ̄_m ≤ x ≤ x^⊤_m`. -/
theorem chargedLfp_le_and_le_gfp {x : V → ℝ≥0∞} (hx : G.chargedPhiAtShares γ m x = x) :
    G.chargedLfp γ m ≤ x ∧ x ≤ (G.chargedPhiAtShares γ m).gfp :=
  ⟨OrderHom.lfp_le_fixed _ hx, OrderHom.le_gfp _ hx.ge⟩

/-- **The greatest fixed point is finite on a productive skeleton**, at unnormalised shares: it
lies below the structural bound, finite at every productive rule. -/
theorem gfp_lt_top (hG : G.Productive) (hm : G.IsUnnormalizedShares m) (R : V) :
    (G.chargedPhiAtShares γ m).gfp R < ⊤ :=
  (gfp_le_structuralBound γ hm R).trans_lt (structuralBound_lt_top γ hm (hG R))

/-- **Under a charge floor the greatest fixed point is the least**: on a productive skeleton, at
unnormalised shares of share scale at most one at every rule, `x^⊤_m = Γ̄_m`. -/
theorem gfp_eq_chargedLfp_of_hasChargeFloor (hG : G.Productive)
    (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    (G.chargedPhiAtShares γ m).gfp = G.chargedLfp γ m :=
  eq_chargedLfp_of_hasChargeFloor hfl hms
    (isSolvedCharge_gfp hG hm (hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor fun R =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (hms R)))

/-- **Under path divergence the greatest fixed point is the least**: on a productive skeleton, at
unnormalised shares of share scale at most one at every rule, `x^⊤_m = Γ̄_m`. -/
theorem gfp_eq_chargedLfp_of_isPathDivergent (hG : G.Productive)
    (hm : G.IsUnnormalizedShares m) (hpd : G.IsPathDivergent γ m)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    (G.chargedPhiAtShares γ m).gfp = G.chargedLfp γ m :=
  eq_chargedLfp_of_isPathDivergent hpd hms (isSolvedCharge_gfp hG hm hpd.1)

/-- **Where the generations vanish the greatest fixed point is the least**: on a productive
skeleton, under the positive rule floor (RF), at unnormalised shares, if the mean matrix of the
pricing output at `Γ̄_m` has `(M^N 𝟙)(R) → 0` at every rule, then `x^⊤_m = Γ̄_m`. -/
theorem gfp_eq_chargedLfp_of_tendsto (hG : G.Productive)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m)
    (hgen : ∀ R, Tendsto (fun N => (G.meanMatrix (G.pricingOutput γ m
      (G.chargedLfp γ m)) ^ N • (1 : V → ℝ≥0∞)) R) atTop (𝓝 0)) :
    (G.chargedPhiAtShares γ m).gfp = G.chargedLfp γ m := by
  have hΓ := isSolvedCharge_chargedLfp (γ := γ) hG hm hRF
  exact (isSolvedCharge_iff_eq_chargedLfp_of_tendsto hΓ.pos hΓ.ne_top hgen).mp
    (isSolvedCharge_gfp hG hm hRF)

end CountableSkeleton

end PricedGrammars

end
