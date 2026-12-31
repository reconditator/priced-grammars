/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.ComputablePricingAtOneRule
import PricedGrammars.Countable.FiniteRuleFamily
import PricedGrammars.Countable.RuleTruncationCertificates
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# Finitely many rules, a computable presentation, a rule floor: a computable least fixed point

On a computable presentation of a family of skeletons over a FINITE set of rules, with computable
charges and shares and a positive rule floor, the least fixed point of the charged operator is
computable, uniformly in the parameter and the rule. There is at most one solved charge there, so a
solved charge has a computable value at every rule.

## Main results

* `CountableSkeleton.ComputablePresentation.isComputable_chargedLfp_of_finite` — finitely many
  rules, computable rows, a positive rule floor at every parameter: the least fixed point is
  computable, jointly in (parameter, rule).
* `CountableSkeleton.ComputablePresentation.isComputable_chargedLfp_apply_of_finite` — the same
  at one parameter and one rule, under the rule floor at that parameter alone.
* `CountableSkeleton.ComputablePresentation.isComputable_apply_of_isSolvedCharge_of_finite` —
  finitely many rules, computable rows, the rule floor at one parameter: the value of a solved
  charge at a rule is computable.

## Modeling decisions

* "Finitely many rules" is `[Finite V]` on the one type of rules shared by the family; the number
  of productions per rule is finite by the definition of a computable presentation.
* The least fixed point is lower semicomputable under the rule floor
  (`ComputablePresentation.isLowerSemicomputable_chargedLfp`); on finitely many rules it equals the
  rule-truncation limit (`iInf_lfp_layerPhiAtShares_top_eq_chargedLfp`), which is upper
  semicomputable (`ComputablePresentation.isUpperSemicomputable_iInf_lfp_layerPhiAtShares_top`),
  read here with the indexing that sends every rule to `0`. Computable means both.
* No productivity and no bound on the share scale is assumed; the least fixed point may be `∞`
  at a rule, and computability is read in `[0, ∞]`.

## Scope

* Only finitely many rules are treated here; on infinitely many rules nothing is claimed here.
* The positive rule floor is a hypothesis of every statement here; whether it can be dropped is not
  treated here.
* A fixed point of the charged operator that is `0` or `∞` at a rule is not a solved charge; of
  these only the least fixed point is treated here.

## Tags

countable skeleton, computable presentation, least fixed point, computable, finitely many rules
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-- **On finitely many rules the least fixed point is computable.** On a computable presentation
over a finite set of rules, with computable charges and shares and a positive rule floor at every
parameter, the least fixed point of the charged operator is computable in `[0, ∞]`, uniformly in
the parameter and the rule. -/
theorem isComputable_chargedLfp_of_finite [Finite V] (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hRF : ∀ a, (G a).HasPositiveRuleFloor (γ a) (m a)) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2 := by
  refine ⟨P.isLowerSemicomputable_chargedLfp hγ hm hRF, ?_⟩
  have h := P.isUpperSemicomputable_iInf_lfp_layerPhiAtShares_top hγ hm hRF (e := fun _ ↦ 0)
    fun _ ↦ Set.toFinite _
  simpa only [iInf_lfp_layerPhiAtShares_top_eq_chargedLfp] using h

/-- **The least fixed point at one rule is a computable number** on finitely many rules, with
computable rows and the positive rule floor at the one parameter `a`. -/
theorem isComputable_chargedLfp_apply_of_finite [Finite V] (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a)) (R : V) :
    ENNReal.IsComputable fun _ : Unit ↦ (G a).chargedLfp (γ a) (m a) R := by
  refine ⟨P.isLowerSemicomputable_chargedLfp_apply hγ hm a hRF R, ?_⟩
  have h := P.isUpperSemicomputable_iInf_lfp_layerPhiAtShares_top_apply hγ hm a hRF
    (e := fun _ ↦ 0) (fun _ ↦ Set.toFinite _) R
  simpa only [iInf_lfp_layerPhiAtShares_top_eq_chargedLfp] using h

/-- **On finitely many rules a solved charge has computable values.** On a computable presentation
over a finite set of rules, with computable rows and the positive rule floor at the parameter `a`,
the value of a solved charge of `G a` at a rule is a computable number. -/
theorem isComputable_apply_of_isSolvedCharge_of_finite [Finite V] (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a)) {x : V → ℝ≥0∞}
    (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V) :
    ENNReal.IsComputable fun _ : Unit ↦ x R := by
  rw [hx.eq_of_finite_of_hasPositiveRuleFloor hRF (isSolvedCharge_chargedLfp_of_isSolvedCharge hRF
    hx)]
  exact P.isComputable_chargedLfp_apply_of_finite hγ hm a hRF R

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
