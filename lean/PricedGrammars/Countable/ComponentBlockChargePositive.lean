/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.CoreRuleSet
import PricedGrammars.Countable.ComponentPricedIn
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.RowMoments

/-!
# The charge a block carries, priced on finitely many rules at a positive charge

On a skeleton with finitely many rules, at a positive charge and at shares that sum to one, the
pricing output at the least fixed point, where it is a law, finishes and is exact. So the charge
accumulated by the blocks of a component through one production of a rule is the row entry times the
charge of the production, with the solved charge at every reference that leaves the component; no
hypothesis on the row mass and no floor is needed.

## Main results

* `CountableSkeleton.tsum_blockLaw_node_mul_accumulatedCharge_of_isPositiveCharge` — the mean charge
  of the blocks through a production, at the priced law.

## Modeling decisions

* The law `P` is a proper law whose rows are the pricing output at the least fixed point; blocks,
  their law and the killed region are those of
  `CountableSkeleton.tsum_blockLaw_node_mul_accumulatedCharge_component`.

## Scope

* Finitely many rules and the priced law. For another law the row mass of the component must be one:
  `CountableSkeleton.TwoStaysWitness.blocks_ne_pricedIn_of_rowMass_zero`.

## Tags

component, block law, accumulated charge, solved charge, finitely many rules
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The charge of the blocks through a production, at the priced law on finitely many rules**: at
a positive charge and shares that sum to one, the blocks of the component of `R₀` with root
production `p` carry in the mean the row entry of `p` times its charge with the solved charge at
every reference outside the component. -/
theorem tsum_blockLaw_node_mul_accumulatedCharge_of_isPositiveCharge [Finite V]
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsClosedShareProfile m)
    (P : G.ProperLaw) (hP : P.rows = G.pricingOutput γ m (G.chargedLfp γ m))
    {R₀ R : V} (hR : R ∈ G.component R₀) (p : G.Production R) :
    ∑' ch : (∀ S, Fin ((G.killedRegion (G.component R₀)).mult R p S) →
        G.Block (G.component R₀) S),
        G.blockLaw P.rows (G.component R₀) R (.node p ch) *
          Derivation.accumulatedCharge (G := G.killedRegion (G.component R₀)) γ (.node p ch) =
      P.rows R p * (γ R p + ∑ S ∈ ((G.killedRegion (G.component R₀)).mult R p).support,
        ((G.killedRegion (G.component R₀)).mult R p S : ℝ≥0∞) *
          G.chargedLfp γ m S) := by
  have hsol : G.IsSolvedCharge γ m (G.chargedLfp γ m) :=
    isSolvedCharge_of_tsum_pricingOutput_eq_one (chargedPhiAtShares_chargedLfp γ m)
      fun S => hP ▸ P.tsum_rows S
  have hms : ∀ S, G.shareScale m S ≤ 1 := fun S => (hm S).le
  have hfin : G.IsFinishing P.rows := hP ▸ hsol.isFinishing_pricingOutput_of_finite hγ hms
  have hrm : G.rowMass P.rows (G.component R₀) R = 1 :=
    (rowMass_eq_one_iff_unfinishedMass_eq_zero P _ R).2
      (unfinishedMass_eq_zero_of_extinctionVector_eq_one P _ (congrFun hfin R))
  have hexp : G.expectedCharge γ P.rows = G.chargedLfp γ m := by
    have h := hsol.expectedCharge_add_harmonicPart hm
    rwa [hsol.isExactAt_of_finite hγ hms, add_zero, ← hP] at h
  rw [tsum_blockLaw_node_mul_accumulatedCharge_component γ P hR hrm p, hexp]

end CountableSkeleton

end PricedGrammars
