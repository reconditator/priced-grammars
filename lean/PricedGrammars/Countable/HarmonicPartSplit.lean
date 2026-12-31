/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Countable.ProductiveRestriction

/-!
# The harmonic part as a difference, on a productive skeleton under a charge floor

On a productive countable skeleton, under a charge floor and at a share profile, the solved
charge is finite at every rule and is the sum of the expected charge of the pricing output and
the harmonic part; read as a truncated difference in `[0, ∞]`, the harmonic part is the solved
charge minus that expected charge.

## Main results

* `CountableSkeleton.chargedLfp_sub_expectedCharge_eq_harmonicPart`: for a
  productive skeleton, a charge with a charge floor and a share profile, at every rule the solved
  charge minus the expected charge of the pricing output at the solved charge is the harmonic
  part at the solved charge.

## Modeling decisions

* **A difference in `[0, ∞]`.** The subtraction is the truncated one of `[0, ∞]`; the statement
  is `CountableSkeleton.expectedCharge_add_harmonicPart` read as a difference, which is
  faithful because the solved charge is finite at every rule under the hypotheses
  (`CountableSkeleton.chargedLfp_eq_top_iff_not_isProductive`).
* **The pricing layer only.** The pricing output is the law the solved charge prices from the
  charge and the shares; no computable presentation enters.

## Scope

* Productive skeletons only. At a rule that is not productive the solved charge is `∞` while the
  other two values are `0`
  (`CountableSkeleton.chargedLfp_expectedCharge_harmonicPart_of_not_isProductive`),
  so the identity fails there.
* A share profile (share scale one at every rule) and a charge floor are assumed; nothing is
  stated for shares of another share scale or for a charge with no floor.

## Tags

countable skeleton, harmonic part, solved charge, expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {sp : ∀ R, G.Production R → ℝ≥0∞}

/-- **On a productive skeleton the harmonic part is the solved charge minus the expected charge
of the pricing output**, under a charge floor and at a share profile, at every rule; the
difference is the truncated one of `[0, ∞]`, and the solved charge is finite. -/
theorem chargedLfp_sub_expectedCharge_eq_harmonicPart (hG : G.Productive)
    (hfl : G.HasChargeFloor γ) (hsp : G.IsShareProfile sp) (R : V) :
    G.chargedLfp γ sp R -
        G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) R =
      G.harmonicPart γ sp (G.chargedLfp γ sp) R := by
  have hfin : ∀ S, G.chargedLfp γ sp S ≠ ⊤ := fun S h ↦
    (chargedLfp_eq_top_iff_not_isProductive hsp.1 hfl fun T ↦ (hsp.2 T).le).1 h (hG S)
  have hsplit := congrFun (expectedCharge_add_harmonicPart
    hfl.hasPerRuleChargeFloor.isPositiveCharge hsp.isClosedShareProfile hfin) R
  rw [Pi.add_apply, add_comm] at hsplit
  exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top (hfin R) (hsplit ▸ le_add_self))
    hsplit).symm

end CountableSkeleton

end PricedGrammars
