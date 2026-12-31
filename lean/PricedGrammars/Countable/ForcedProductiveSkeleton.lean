/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LeastFixedPoint
public import PricedGrammars.Countable.Merge
import PricedGrammars.Countable.ComponentPricedIn
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SolvedChargeTargets

/-!
# Hypotheses that force a productive skeleton

Under a charge floor, at shares of share scale at most one at every rule, a rule that is not
productive has least fixed point `∞`, and so has every supersolution of the charged operator. A
supersolution finite at every rule therefore exists only on a productive skeleton; so does a chart
whose rows sum to one at every rule, since the least fixed point is then a solved charge. On
finitely many rules at a positive charge, at unnormalised shares of share scale at most one, no
floor is needed: a solved charge lives only on a productive skeleton
(`CountableSkeleton.IsSolvedCharge.productive_of_finite`). Four statements that assume a productive
skeleton beside such a hypothesis therefore hold without it; three are stated here, each with every
other hypothesis of the statement it strengthens (the fourth, the least fixed point of the read-off
at a count target, is `CountableSkeleton.chargedLfp_lawFamily_expectedCharge_add`).

## Main results

* `CountableSkeleton.productive_of_isSupersolution_ne_top` — under a charge floor, at shares of
  share scale at most one at every rule, a supersolution finite at every rule forces a productive
  skeleton.
* `CountableSkeleton.productive_of_tsum_chart_eq_one` — under a charge floor, at shares of share
  scale at most one at every rule, a chart whose rows sum to one forces a productive skeleton.
* `CountableSkeleton.IsBisimulationMerge.productive_of_chart_eq` — along a merge onto a finite
  skeleton at a positive charge and shares of share scale at most one at every rule, a chart equal
  to a law of the merged skeleton read through the production maps forces a productive skeleton.
* `CountableSkeleton.IsBisimulationMerge.eq_chartInv_of_chart_eq_of_finite` — along a merge onto
  a finite skeleton at a positive charge, a share-consistent profile whose chart is `Q' ∘ f` is
  the pullback of the exact read-off of `Q'`; no productive skeleton is assumed.
* `CountableSkeleton.tsum_blockLaw_node_mul_accumulatedCharge_pricedIn` — on finitely many rules at
  a positive charge and a share profile with the positive rule floor (RF), at the pricing output of
  the least fixed point, inlining onto a component, at a rule of the component where that output has
  row mass one: the blocks rooted at `p` carry `P(p|R)` times the priced-in charge; no productive
  skeleton is assumed.
* `CountableSkeleton.targetSlice_of_hasChargeFloor` — under a charge floor, a positive target
  finite at every rule and fixed by the charged operator at a share profile is its least fixed
  point, bounds the law's expected charge, and equals it exactly when the profile is exact; no
  productive skeleton is assumed.

## Modeling decisions

* **The vacuity route.** Each of the last three statements is the corresponding statement on a
  productive skeleton (`CountableSkeleton.IsBisimulationMerge.eq_chartInv_of_chart_eq`,
  `CountableSkeleton.tsum_blockLaw_node_mul_accumulatedCharge_component_of_finite`,
  `CountableSkeleton.targetSlice`) with the productive skeleton derived from its other hypotheses:
  a chart that is a law under a floor, a pricing output that is a law on finitely many rules, or a
  finite fixed point under a floor.
* **A chart that is a law.** The chart is the pricing output at the least fixed point; rows that
  sum to one make that fixed point a solved charge
  (`CountableSkeleton.isSolvedCharge_of_tsum_pricingOutput_eq_one`), and a solved charge under a
  floor, or on finitely many rules at a positive charge, lives only on a productive skeleton.

## Scope

* The charge floor cannot be dropped from the first result: on the chain of
  `PricedGrammars.Witness.CountableNonProductiveFixedPointWitness` (no floor, a share profile) a
  solved charge, a supersolution finite at every rule, exists and no rule is productive.
* Each strengthened statement keeps every other hypothesis of the statement it strengthens; whether
  those hypotheses are all needed is not decided here.

## Tags

countable skeleton, productive, charge floor, supersolution, chart, merge, target
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V W : Type*} {G : CountableSkeleton V}

/-- **A finite supersolution forces a productive skeleton** under a charge floor, at shares of share
scale at most one at every rule: every supersolution is `∞` at a rule that is not productive. -/
theorem productive_of_isSupersolution_ne_top {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hms : ∀ R, G.shareScale m R ≤ 1) {y : V → ℝ≥0∞} (hy : G.IsSupersolution γ m y)
    (hfin : ∀ R, y R ≠ ⊤) : G.Productive := fun R => by
  by_contra hR
  exact hfin R (eq_top_of_isSupersolution_of_not_isProductive hfl hms hy hR)

/-- **A chart that is a law forces a productive skeleton** under a charge floor, at shares of share
scale at most one at every rule: its rows summing to one make the least fixed point a solved
charge. -/
theorem productive_of_tsum_chart_eq_one {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞}
    (hms : ∀ R, G.shareScale m R ≤ 1) (h1 : ∀ R, ∑' p, G.chart γ m R p = 1) : G.Productive :=
  (isSolvedCharge_of_tsum_pricingOutput_eq_one (chargedPhiAtShares_chargedLfp γ m)
    h1).productive_of_hasChargeFloor hfl hms

namespace IsBisimulationMerge

variable {G' : CountableSkeleton W} {s : V} {π : V → W}
  {f : ∀ R, G.Production R → G'.Production (π R)}

/-- **Along a merge onto a finite skeleton, a chart that is a pulled-back law forces a productive
skeleton**: at a charge pulled back from a positive charge of the finite skeleton and shares of
share scale at most one at every rule, a chart equal to a law `Q'` read through the production maps
makes `G` productive, since it sums to one at every rule and the pulled-back charge has a floor. -/
theorem productive_of_chart_eq [Finite W] (h : G.IsBisimulationMerge G' s π f)
    (hG' : G'.HasFiniteProductions) {γ : ∀ R, G.Production R → ℝ≥0}
    {γ' : ∀ a, G'.Production a → ℝ≥0} {sp : ∀ R, G.Production R → ℝ≥0∞}
    (hγ' : G'.IsPositiveCharge γ') (hγ : ∀ R p, γ R p = γ' (π R) (f R p))
    (hms : ∀ R, G.shareScale sp R ≤ 1) (Q' : G'.ProperLaw)
    (hQ : ∀ R p, G.chart γ sp R p = Q'.rows (π R) (f R p)) : G.Productive := by
  have hfl : G.HasChargeFloor γ := by
    obtain ⟨c, hc, hle⟩ := hγ'.hasChargeFloor_of_finite hG'
    exact ⟨c, hc, fun R p => (hγ R p).symm ▸ hle _ _⟩
  refine productive_of_tsum_chart_eq_one hfl hms fun R => ?_
  rw [tsum_congr (hQ R)]
  exact ((Equiv.ofBijective (f R) (h.bijective R)).tsum_eq (fun q => Q'.rows (π R) q)).trans
    (Q'.tsum_rows (π R))

/-- **One share-consistent profile per pulled-back law, with no productive skeleton**: along a
merge onto a finite skeleton `G'`, with a charge `γ'` positive on every production of `G'` pulled
back to `γ`, a share profile `sp` share-consistent with `sp'` whose chart is the pullback `Q' ∘ f`
of a law `Q'` on `G'` is the pullback of the exact read-off of `Q'`. The skeleton is productive by
`CountableSkeleton.IsBisimulationMerge.productive_of_chart_eq`. -/
theorem eq_chartInv_of_chart_eq_of_finite [Finite W] (h : G.IsBisimulationMerge G' s π f)
    (hG' : G'.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ' : ∀ a, G'.Production a → ℝ≥0}
    {sp : ∀ R, G.Production R → ℝ≥0∞} {sp' : ∀ a, G'.Production a → ℝ≥0∞}
    (hγ' : G'.IsPositiveCharge γ') (hγ : ∀ R p, γ R p = γ' (π R) (f R p))
    (hsp : G.IsShareProfile sp) (hsp' : ∀ R p, sp R p = sp' (π R) (f R p)) (Q' : G'.ProperLaw)
    (hQ : ∀ R p, G.chart γ sp R p = Q'.rows (π R) (f R p)) (R : V) (p : G.Production R) :
    sp R p = G'.chartInv γ' Q' (π R) (f R p) :=
  h.eq_chartInv_of_chart_eq hG'
    (h.productive_of_chart_eq hG' hγ' hγ (fun R => (hsp.2 R).le) Q' hQ) hγ' hγ hsp hsp' Q' hQ R p

end IsBisimulationMerge

/-- **Inlining onto a component at a pricing output, on finitely many rules, with no productive
skeleton**: at a positive charge `γ`, a share profile `m` with the positive rule floor (RF) and the
pricing output `P` at the least fixed point, at a rule `R` of the component of `R₀` where `P` has
row mass one, the blocks rooted at `p`, weighted by the block law, carry `P(p|R)` times the
priced-in charge `γ(p) + Σ_S c_p(S)·Γ̄(S)`, the sum over the references of `p` outside the
component. A pricing output that is a law makes the least fixed point a solved charge, which on
finitely many rules lives only on a productive skeleton. -/
theorem tsum_blockLaw_node_mul_accumulatedCharge_pricedIn [Finite V]
    {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m) (hrf : G.HasPositiveRuleFloor γ m)
    (P : G.ProperLaw) (hP : P.rows = G.pricingOutput γ m (G.chargedLfp γ m))
    {R₀ R : V} (hR : R ∈ G.component R₀) (hrm : G.rowMass P.rows (G.component R₀) R = 1)
    (p : G.Production R) :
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
  exact tsum_blockLaw_node_mul_accumulatedCharge_component_of_finite
    (hsol.productive_of_finite hγ hm.1 fun S => (hm.2 S).le) hγ hm hrf P hP hR hrm p

/-- **A target in its slice is the solved charge, with no productive skeleton**: under a charge
floor, a target `T` positive and finite at every rule that the charged operator at a share profile
`sp` fixes is the least fixed point `Γ̄_sp`, the law's expected charge is at most `T`, with
equality exactly when the profile is exact. A finite fixed point under a floor lives only on a
productive skeleton. -/
theorem targetSlice_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0} {T : V → ℝ≥0∞}
    (hT0 : ∀ R, 0 < T R) (hTt : ∀ R, T R ≠ ⊤) (hfl : G.HasChargeFloor γ)
    (sp : ∀ R, G.Production R → ℝ≥0∞) (hsp : G.IsShareProfile sp)
    (hfix : G.chargedPhiAtShares γ sp T = T) :
    G.chargedLfp γ sp = T ∧ G.expectedCharge γ (G.chart γ sp) ≤ T ∧
      (G.expectedCharge γ (G.chart γ sp) = T ↔ G.IsExactProfile γ sp) :=
  (targetSlice hT0 hTt).2.2
    (productive_of_isSupersolution_ne_top hfl (fun R => (hsp.2 R).le) hfix.le hTt) hfl sp hsp hfix

end CountableSkeleton

end PricedGrammars

end
