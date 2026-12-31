/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.InliningDerivations
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Countable.Chart
import PricedGrammars.Countable.ExactnessTest
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FiniteRuleFamily
import PricedGrammars.Countable.InliningMeans
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# Two share policies at the limit of inlining, and the step charge of the inlined grammar

Read on the grammar inlined onto a core rule set `V₀` (the limit of inlining every reference outside
`V₀`), two share vectors offer themselves. Multiplying shares gives each block the product of the
shares at its nodes: the block law of the root-choice law of a profile, whose row mass at a core
rule is one minus the root-choice law's unfinished mass. Reading off the law gives the read-off of
the inlined law `P^{V₀}` of a pricing output, which, at a solved charge of a closed share profile,
under a charge floor and where the priced law has row mass one on `V₀`, is exact on the inlined
grammar. On a finite `V₀`, at a positive charge, a closed share profile and that row mass, the
reduced profile at the solved charge is that read-off exactly when the core rules' share scales are
one. Under the unit charge of the inlined grammar (one step per block) a derivation is charged its
number of blocks, which is its number of core-rule nodes.

## Main results

* `CountableSkeleton.blockLaw_eq_prod_nodeLabels` — the block law of a row function gives a block
  the product of the rows at its nodes; for the root-choice law of a profile, the product of the
  shares; no hypothesis.
* `CountableSkeleton.rowMass_eq_one_sub_unfinishedMass` — closed share profile: the row mass of
  the shares' block law at every rule is one minus their unfinished mass.
* `CountableSkeleton.isExactProfile_chartInv_inlinedLaw` — charge floor, closed share profile,
  solved charge, a block at each core rule, row mass one on `V₀`: the read-off of the inlined
  law on the inlined grammar is an exact profile.
* `CountableSkeleton.reducedProfile_eq_chartInv_iff` — finite `V₀`, positive charge, closed share
  profile, solved charge, a block at each core rule, row mass one on `V₀`: the reduced profile is
  the read-off of the inlined law iff the core rule's share scale is one at every core rule.
* `CountableSkeleton.accumulatedCharge_unitCharge_inlineOntoDerivationEquiv` — a block at each
  core rule: under the unit charge of the inlined grammar, the image of a derivation from a core
  rule is charged the number of core-rule nodes of the derivation.

## Modeling decisions

* **The limit objects only.** The multiplied shares are read as the block law of the shares
  (`CountableSkeleton.blockLaw` at `m`), the read-off vector as
  `CountableSkeleton.chartInv` of the inlined law on `CountableSkeleton.inlineOnto`; the depth-`h`
  steps of inlining are not defined here.
* **The step charge of the inlined grammar** is its unit charge: each block is one production of
  the inlined grammar and costs one step.
* **Row mass one as a hypothesis**, as in `CountableSkeleton.coreShareScale_mul_eq`.

## Scope

The depth-`h` inlining steps, their share rule and their limit are not treated. That the accumulated
charge, the expected charge and the read-off are not carried by the unit charge of the inlined
grammar is shown on a witness grammar by
`CountableSkeleton.BlockStepChargeWitness.unitCharge_inlineOnto_passBlock`,
`CountableSkeleton.BlockStepChargeWitness.expectedCharge_inlineOnto_unitCharge` and
`CountableSkeleton.BlockStepChargeWitness.chartInv_inlinedLaw`, against the grammar's own values.

## Tags

countable skeleton, core rule set, inlining, block law, read-off, exact profile, step charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} (V₀ : Set V)

/-! ### Multiplying shares -/

/-- **The block law multiplies the rows at the nodes of a block**: for every row function `Q`,
`Q^{V₀}(blk|R) = Π_{u ∈ blk} Q(p_u|R_u)`; at the shares of a profile (the rows of its root-choice
law), the product of the shares at the block's nodes. -/
theorem blockLaw_eq_prod_nodeLabels (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    (blk : G.Block V₀ R) :
    G.blockLaw Q V₀ R blk =
      ((Derivation.nodeLabels (G := G.killedRegion V₀) blk).map fun u => Q u.1 u.2).prod :=
  Derivation.derivMass_eq_prod_nodeLabels (G := G.killedRegion V₀) Q blk

/-- **The blocks carry one minus the unfinished mass**: at a closed share profile `m`, the total
`Σ_blk Π_{u ∈ blk} m(p_u)` of the blocks at a rule is one minus the unfinished mass of `m` there. -/
theorem rowMass_eq_one_sub_unfinishedMass {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsClosedShareProfile m) (R : V) :
    G.rowMass m V₀ R = 1 - G.unfinishedMass m V₀ R := by
  have h : G.rowMass m V₀ R ≤ 1 := by
    rw [rowMass_eq_extinctionVector]
    exact IsClosedShareProfile.extinctionVector_le_one (G := G.killedRegion V₀) hm R
  rw [unfinishedMass, ENNReal.sub_sub_cancel ENNReal.one_ne_top h]

/-! ### Reading off the law -/

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- The inlined law of a solved charge's priced law has finite expected charge on the inlined
grammar, at a closed share profile and row mass one on `V₀`. -/
theorem hasFiniteExpectedCharge_inlinedLaw (hm : G.IsClosedShareProfile m)
    (hx : G.IsSolvedCharge γ m x) (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) :
    (G.inlineOnto V₀ hne).HasFiniteExpectedCharge (G.inlineOntoCharge γ V₀)
      (G.inlinedLaw hx.pricedLaw V₀ hne hrm).rows := by
  intro R
  have hrows : (G.inlinedLaw hx.pricedLaw V₀ hne hrm).rows =
      fun (R : V₀) blk => G.blockLaw hx.pricedLaw.rows V₀ R blk :=
    funext fun R => funext fun blk => inlinedLaw_rows hx.pricedLaw V₀ hne hrm R blk
  rw [hrows, expectedCharge_inlineOnto V₀ hne γ hx.pricedLaw hrm R, hx.pricedLaw_rows]
  exact ne_top_of_le_ne_top (hx.ne_top R)
    (hx.expectedCharge_pricingOutput_le (fun S => (hm S).le) R)

/-- **The read-off of the inlined law is exact**: under a charge floor, at a closed share profile
and a solved charge whose priced law has row mass one on `V₀`, the read-off of the inlined law
`P^{V₀}` on the grammar inlined onto `V₀` is an exact profile. -/
theorem isExactProfile_chartInv_inlinedLaw (hfl : G.HasChargeFloor γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) :
    (G.inlineOnto V₀ hne).IsExactProfile (G.inlineOntoCharge γ V₀)
      ((G.inlineOnto V₀ hne).chartInv (G.inlineOntoCharge γ V₀)
        (G.inlinedLaw hx.pricedLaw V₀ hne hrm)) := by
  obtain ⟨c, hc, hcγ⟩ := hfl
  have hfl' : (G.inlineOnto V₀ hne).HasChargeFloor (G.inlineOntoCharge γ V₀) := by
    refine ⟨c, hc, fun R blk => ?_⟩
    cases blk with
    | node p ch => exact (hcγ R p).trans (le_inlineOntoCharge γ V₀ R p ch)
  exact isExactProfile_chartInv hfl' (hasFiniteExpectedCharge_inlinedLaw V₀ hm hx hne hrm)

/-- **The reduced profile is the read-off of the inlined law exactly at share scale one**: on a
finite `V₀`, at a positive charge, a closed share profile and a solved charge whose priced law has
row mass one on `V₀`, the reduced profile is the read-off of the inlined law on the inlined
grammar iff the core rule's share scale is one at every core rule. -/
theorem reducedProfile_eq_chartInv_iff [Finite V₀] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R))
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) :
    G.reducedProfile γ m x V₀ = (G.inlineOnto V₀ hne).chartInv (G.inlineOntoCharge γ V₀)
        (G.inlinedLaw hx.pricedLaw V₀ hne hrm) ↔
      ∀ R : V₀, G.coreShareScale γ m x V₀ R = 1 := by
  have hγ' := IsPositiveCharge.inlineOntoCharge hγ V₀ hne
  have hfin := hasFiniteExpectedCharge_inlinedLaw V₀ hm hx hne hrm
  constructor
  · intro h R
    rw [coreShareScale_eq_shareScale γ m x V₀ hne, h]
    exact isClosedShareProfile_chartInv hγ' hfin R
  · intro h1
    rw [reducedProfile_eq_lawFamily hx V₀ hne hrm]
    have hs : ∀ R : V₀, (G.inlineOnto V₀ hne).shareScale ((G.inlineOnto V₀ hne).lawFamily
        (G.inlineOntoCharge γ V₀) (G.inlinedLaw hx.pricedLaw V₀ hne hrm) fun S => x S) R = 1 :=
      fun R => by
        rw [← reducedProfile_eq_lawFamily hx V₀ hne hrm, ← coreShareScale_eq_shareScale]
        exact h1 R
    have hy := ((shareScale_lawFamily_eq_one_iff_of_finite hγ'
      (G.inlinedLaw hx.pricedLaw V₀ hne hrm) (fun S => hx.pos S) fun S => hx.ne_top S).mp hs).2
    rw [hy]
    funext R blk
    rw [lawFamily_apply, chartInv_apply]
    rfl

/-! ### The step charge of the inlined grammar -/

open Classical in
/-- **The step charge of the inlined grammar counts blocks**: under the unit charge of the grammar
inlined onto `V₀` (one step per block), the image of a derivation from a core rule is charged its
number of blocks, which is the number of core-rule nodes of the derivation. Here every rule of `V₀`
has a block. -/
theorem accumulatedCharge_unitCharge_inlineOntoDerivationEquiv
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) {R : V₀} (τ : G.Derivation R) :
    (G.inlineOntoDerivationEquiv V₀ hne R τ).accumulatedCharge (G.inlineOnto V₀ hne).unitCharge =
      (τ.nodeLabels.countP (fun u => u.1 ∈ V₀) : ℝ≥0∞) := by
  classical
  rw [Derivation.accumulatedCharge_unitCharge,
    countP_nodeLabels_eq_nodeCount_inlineOntoDerivationEquiv]

end CountableSkeleton

end PricedGrammars

end
