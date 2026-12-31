/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.TabooSeries
public import PricedGrammars.Countable.CoreRuleSetProfile
import PricedGrammars.Countable.InliningDeficitSplit
import PricedGrammars.Countable.SpineRootChoice

/-!
# Inlining onto a set of rules is a priced-in system

Cut a countable skeleton at a set `V₀` of rules. The blocks rooted at a production `p` of a rule
`R ∈ V₀` are `p` with its children outside `V₀` completed into finite pieces of the killed region.
Under a law whose pieces from `R` finish, their charge-pointed mass is `Q(p|R)` times the *priced-in
charge* `γ(p) + Σ_{S ∉ V₀} c_p(S)·Γ̄_K(S)`: the charge of `p` plus the expected charges `Γ̄_K(S)` of
the pieces below its children outside `V₀` (the priced-in charge of a component system, with the
references into `V₀` cut). At a positive charge and a solved charge of a closed share profile whose
priced law has row mass one on `V₀`, the shares follow the same split production by production: the
blocks rooted at `p` carry the share `m_p` less `P(p|R)·Σ_{S ∉ V₀} c_p(S)h′(S)/x(R)` (`h′ = x − z`,
`z` the potential of the region outside `V₀` at boundary `x|_{V₀}`), and these deficits add up to
the core rule's deficit at `R`.

## Main results

* `CountableSkeleton.tsum_blockLaw_node_mul_accumulatedCharge` — any set `V₀`, any law, row mass
  one at `R`: the blocks rooted at `p` carry charge-pointed mass `Q(p|R)·(γ(p) + Σ_{S ∉ V₀}
  c_p(S)·Γ̄_K(S))`, `Γ̄_K` the expected charge of the killed region.
* `CountableSkeleton.inlining_deficit_split` — closed share profile, positive charge, solved
  charge, row mass one on `V₀`: the share split production by production and its sum, the
  core rule's deficit.

## Modeling decisions

* **The pieces' expected charge is the killed region's.** `Γ̄_K` is
  `(G.killedRegion V₀).expectedCharge γ Q`, the expected charge of the finite pieces cut at
  `V₀`; the statement holds at every set `V₀`, finite or not.
* **Additive forms**, as in `PricedGrammars.Countable.InliningDeficitSplit`: the deficit split is
  stated with sums, not truncated differences.

## Scope

The identification of the pieces' expected charge `Γ̄_K` with the solved charge, at `V₀` a
component, is not stated here. The decimals of the share split on the witness grammars are not
stated here.

## Tags

countable skeleton, core rule set, block, inlining, priced-in charge, deficit
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The expected block charge given the root production is the priced-in charge**: for any set
`V₀` of rules and any law `Q` whose pieces from `R` finish (row mass one at `R`), the blocks rooted
at a production `p` of `R` carry charge-pointed mass `Q(p|R)·(γ(p) + Σ_{S ∉ V₀} c_p(S)·Γ̄_K(S))`,
with `Γ̄_K` the expected charge of the killed region. -/
theorem tsum_blockLaw_node_mul_accumulatedCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) (V₀ : Set V) {R : V} (hR : G.rowMass Q.rows V₀ R = 1)
    (p : G.Production R) :
    ∑' ch : (∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S),
        G.blockLaw Q.rows V₀ R (.node p ch) *
          Derivation.accumulatedCharge (G := G.killedRegion V₀) γ (.node p ch) =
      Q.rows R p * (γ R p + ∑ S ∈ ((G.killedRegion V₀).mult R p).support,
        ((G.killedRegion V₀).mult R p S : ℝ≥0∞) *
          (G.killedRegion V₀).expectedCharge γ Q.rows S) := by
  have hq : (G.killedRegion V₀).extinctionVector (Q.toKilledRegion V₀).rows R = 1 := by
    rw [ProperLaw.toKilledRegion_rows, ← rowMass_eq_extinctionVector]
    exact hR
  exact tsum_derivMass_node_mul_accumulatedCharge_eq (G := G.killedRegion V₀) γ
    (Q.toKilledRegion V₀) hq p

/-- **The core rule's deficit is attributed production by production**. At a solved charge `x` of a
closed share profile `m` at a positive charge, with row mass one of the priced law on `V₀`: the
blocks rooted at each production `p` of a core rule `R` carry `m_p` less
`P(p|R)·Σ_{S ∉ V₀} c_p(S)h′(S)/x(R)` (`h′ = x − z`), and summed over `p` the core share scale is
`1 − (M_P h′|_{¬V₀})(R)/x(R)`. -/
theorem inlining_deficit_split (V₀ : Set V) {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x)
    (hrm : ∀ R : V₀, G.rowMass (G.pricingOutput γ m x) V₀ R = 1) :
    (∀ (R : V₀) (p : G.Production R),
      ∑' ch : (∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S),
          G.reducedProfile γ m x V₀ R (.node p ch) +
        G.pricingOutput γ m x R p * (∑' S, ((G.killedRegion V₀).mult R p S : ℝ≥0∞) *
          (x - ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).potential
            (G.chargePerNode γ (G.pricingOutput γ m x) +
              G.meanMatrix (G.pricingOutput γ m x) • V₀.indicator x)) S) / x R = m R p) ∧
    ∀ R : V₀, G.coreShareScale γ m x V₀ R +
      (G.meanMatrix (G.pricingOutput γ m x) • V₀ᶜ.indicator
        (x - ((G.meanMatrix (G.pricingOutput γ m x)).taboo V₀).potential
          (G.chargePerNode γ (G.pricingOutput γ m x) +
            G.meanMatrix (G.pricingOutput γ m x) • V₀.indicator x))) R / x R = 1 :=
  ⟨fun R p => tsum_reducedProfile_node_add V₀ hγ hm hx R (hrm R) p,
    coreShareScale_add_smul_indicator_div V₀ hγ hm hx hrm⟩

end CountableSkeleton

end PricedGrammars

end
