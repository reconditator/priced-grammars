/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Countable.GreatestFixedPointAgreement
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Countable.SolvedChargesBetween
import PricedGrammars.Countable.SolvedChargesBetweenConnected

/-!
# All solved charges under a positive rule floor: connectedness, and the values at each rule

On a countable skeleton with a production of positive charge at every rule, unnormalised shares
and a positive rule floor, suppose some solved charge exists. Then the set of ALL solved charges
is connected in the product topology on `[0, ∞]^V`, and at every rule the values of the solved
charges form an order-connected set (an interval) whose least element is the value of the least
fixed point `chargedLfp`. No productivity and no hypothesis on the greatest fixed point is used.

## Main results

* `CountableSkeleton.isConnected_setOf_isSolvedCharge` — with a production of positive charge at
  every rule, unnormalised shares and a positive rule floor, if a solved charge exists, the set of
  all solved charges is connected.
* `CountableSkeleton.isLeast_image_apply_setOf_isSolvedCharge` — under the positive rule floor, if
  a solved charge exists, the least value at a rule `R₀` of the solved charges is
  `chargedLfp(R₀)`.
* `CountableSkeleton.ordConnected_image_apply_setOf_isSolvedCharge` — with a production of
  positive charge at every rule and unnormalised shares, under the positive rule floor, the values
  at `R₀` of the solved charges form an order-connected set.

## Modeling decisions

* "The least" is `CountableSkeleton.chargedLfp`; under the positive rule floor it is a solved
  charge as soon as one solved charge exists (`isSolvedCharge_chargedLfp_of_isSolvedCharge`), and
  it lies below every solved charge (`chargedLfp_le_and_le_gfp`). The set of all solved charges is
  then the union, over the solved charges `x`, of the solved charges between `chargedLfp` and `x`,
  each connected (`isConnected_setOf_isSolvedCharge_mem_Icc`) and each containing `chargedLfp`.
* The interval at a rule is stated as order-connectedness with a least element, since its upper
  end need not be attained: on the pass-only chain at the halving charge the values at `R_0`
  are `[2, ∞)` (`SolvedChargesNotCompactWitness.image_apply_zero_setOf_isSolvedCharge`).
* The charge enters only through one production of positive charge at every rule, used by the
  connectedness and intermediate-value theorems between two solved charges.

## Scope

* The positive rule floor is used only to make the least fixed point a solved charge; without it
  nothing is claimed here.
* The upper end of the interval at a rule is not identified here, and whether it is attained is
  not treated here; compactness of the set of all solved charges is not proved here.
* The joint values at several rules are not described here.

## Tags

countable skeleton, solved charge, least fixed point, connected, interval, rule floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Set

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The set of all solved charges is connected.** With a production of positive charge at every
rule, unnormalised shares and a positive rule floor, if some solved charge exists, the solved
charges form a connected set in the product topology on `[0, ∞]^V`: every one is joined to the
least fixed point inside the connected set of solved charges between the two. -/
theorem isConnected_setOf_isSolvedCharge (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q)
    (hm : G.IsUnnormalizedShares m) (hf : G.HasPositiveRuleFloor γ m) {x : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) : IsConnected {y | G.IsSolvedCharge γ m y} := by
  have hl := isSolvedCharge_chargedLfp_of_isSolvedCharge hf hx
  refine ⟨⟨_, hl⟩, isPreconnected_of_forall (G.chargedLfp γ m) fun y hy ↦ ?_⟩
  have hly : G.chargedLfp γ m ≤ y := (chargedLfp_le_and_le_gfp hy.fixed).1
  exact ⟨{z | G.IsSolvedCharge γ m z ∧ G.chargedLfp γ m ≤ z ∧ z ≤ y}, fun z hz ↦ hz.1,
    ⟨hl, le_rfl, hly⟩, ⟨hy, hly, le_rfl⟩,
    (isConnected_setOf_isSolvedCharge_mem_Icc hγ hm hl hy hly).isPreconnected⟩

/-- **The least value at a rule is the least fixed point's.** Under the positive rule floor, if
some solved charge exists, the value `chargedLfp(R₀)` is taken by a solved charge and no solved
charge takes a smaller value at `R₀`. -/
theorem isLeast_image_apply_setOf_isSolvedCharge (hf : G.HasPositiveRuleFloor γ m)
    {x : V → ℝ≥0∞} (hx : G.IsSolvedCharge γ m x) (R₀ : V) :
    IsLeast ((fun y ↦ y R₀) '' {y | G.IsSolvedCharge γ m y}) (G.chargedLfp γ m R₀) := by
  refine ⟨⟨_, isSolvedCharge_chargedLfp_of_isSolvedCharge hf hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (chargedLfp_le_and_le_gfp hy.fixed).1 R₀

/-- **The values at a rule form an interval.** With a production of positive charge at every
rule, unnormalised shares and a positive rule floor, the values at `R₀` of the solved charges form
an order-connected set: every value between two values of solved charges is the value of a solved
charge. -/
theorem ordConnected_image_apply_setOf_isSolvedCharge
    (hγ : ∀ R, ∃ q : G.Production R, 0 < γ R q) (hm : G.IsUnnormalizedShares m)
    (hf : G.HasPositiveRuleFloor γ m) (R₀ : V) :
    ((fun y ↦ y R₀) '' {y | G.IsSolvedCharge γ m y}).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ t ht
  have hl := isSolvedCharge_chargedLfp_of_isSolvedCharge hf hy₁
  have hl₂ : G.chargedLfp γ m ≤ y₂ := (chargedLfp_le_and_le_gfp hy₂.fixed).1
  obtain ⟨z, hz, -, -, hzt⟩ := exists_isSolvedCharge_apply_eq hγ hm hl hy₂ hl₂ R₀
    ⟨((chargedLfp_le_and_le_gfp hy₁.fixed).1 R₀).trans ht.1, ht.2⟩
  exact ⟨z, hz, hzt⟩

end CountableSkeleton

end PricedGrammars
