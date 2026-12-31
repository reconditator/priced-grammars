/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.DerivationSecondMoment
import PricedGrammars.Countable.ExactnessReadings
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# The second moment of the accumulated charge at an exact profile

At an exact profile the law that the pricing installs has the solved charge as its expected charge.
So the second moment of the accumulated charge is a potential of the mean matrix, written with the
solved charge alone.

## Main results

* `CountableSkeleton.tsum_derivMass_mul_accumulatedCharge_sq_eq_of_isExactProfile` — the second
  moment, from the charge, the shares and the solved charge.

## Modeling decisions

* The skeleton is productive, the charge has a positive lower bound and the shares are a strictly
  positive probability vector at every rule, so the priced law finishes. Both sides lie in `[0, ∞]`.

## Scope

* The second moment may be infinite. Higher moments are not treated.

## Tags

exact profile, second moment, accumulated charge, solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {sp : ∀ R, G.Production R → ℝ≥0∞}

/-- **The second moment of the accumulated charge at an exact profile** is the potential of the mean
matrix of the priced law applied to the mean, over the production `p` of a rule, of
`(γ(p) + Σ_i x(S_i))² − Σ_i x(S_i)²`, `x` the solved charge and `S_i` the references of `p`. Here
`G` is productive, `γ` has a charge floor and `sp` is a share profile. -/
theorem tsum_derivMass_mul_accumulatedCharge_sq_eq_of_isExactProfile (hG : G.Productive)
    (hfl : G.HasChargeFloor γ) (hsp : G.IsShareProfile sp) (hex : G.IsExactProfile γ sp) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass (G.chart γ sp) τ * τ.accumulatedCharge γ ^ 2 =
      (G.meanMatrix (G.chart γ sp)).potential
        (G.chargeSqPerNode γ (G.chart γ sp) (G.chargedLfp γ sp)) R := by
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hsp hfl
  have hfin := (safe_pricing_finishing_of_hasChargeFloor hG hsp hfl).2.2.2.2
  have hy := (exactnessReadings hG hfl hsp).2.1.mp hex
  have := tsum_derivMass_mul_accumulatedCharge_sq_eq γ hx.pricedLaw (R := R) (congrFun hfin R)
  rw [← hy]
  exact this

end CountableSkeleton

end PricedGrammars
