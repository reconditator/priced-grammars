/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountableChartWitness

/-!
# One law, two presentations: one profile on the one rule, a ray on the chain

The law `Q(t_k) = 2^{−(k+1)}` read in two presentations. On the one rule `R → t_k` at the charge
`γ(t_k) = k + 1` exactly one share profile prices it (its exact read-off). On the choice chain
`R_n → a | ⟨R_{n+1}⟩` at the unit charge, where the law is `halfLaw` (each pass and each stop of
mass `1/2`, so the `k`-th stop has mass `2^{−(k+1)}`), the profiles with solved charges
`x(R_n) = 2 + t·2^n`, `t < ∞`, all price it, and distinct `t` give distinct profiles. The harmonic
fibre belongs to the presentation, not to the law.

## Main results

* `PricedGrammars.CountableSkeleton.InexactChainWitness.one_law_rule_and_chain_profiles` — the two
  halves in one: `∃!` share profile with chart the law on the one rule; on the chain, for every
  finite `t`, the profile of solved charge `2 + t·2^n` is a share profile, solved, priced to the
  law, and the profiles are injective in `t`.

## Modeling decisions

* A conjunction of facts proved in `PricedGrammars.Witness.CountableChartWitness` (the one rule,
  `CountableSkeleton.ChartWitness.existsUnique_chart_eq_halvingLaw`) and
  `PricedGrammars.Witness.CountableChainWitness` (the chain,
  `CountableSkeleton.InexactChainWitness.fibre`,
  `CountableSkeleton.InexactChainWitness.lawFamily_fibrePoint_injective`); nothing is added. On
  finitely many rules, at a positive charge and share scale at most one at every rule, the solved
  charge itself is unique and exact (`CountableSkeleton.IsSolvedCharge.eq_of_finite`,
  `CountableSkeleton.IsSolvedCharge.isExactAt_of_finite`); the one-rule half here is the uniqueness
  of the profile.
* "A profile prices the law" is read through the chart: the pricing output at the share profile's
  solved charge is the law's rows.

## Scope

* The two presentations are compared through their laws only; the isomorphism of the chain inlined
  onto its head with the one rule is not restated here.

## Tags

witness, countable skeleton, choice chain, harmonic fibre, chart, share profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

open LeastFixedPointWitness FamilyOfALawWitness ChartWitness

/-- **One law, exactly one profile on the one rule, a ray on the chain.** On the one rule at the
charge `k + 1` exactly one share profile has chart the law `2^{−(k+1)}`; on the choice chain at the
unit charge every `t < ∞` gives a share profile of solved charge `2 + t·2^n` priced to the same law,
and distinct `t` give distinct profiles. -/
theorem one_law_rule_and_chain_profiles :
    (∃! m, terminalSkeleton.IsShareProfile m ∧ terminalSkeleton.chart succCharge m
        = halvingLaw.rows) ∧
      (∀ {t : ℝ≥0∞}, t ≠ ⊤ →
        passStop.IsShareProfile (passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t)) ∧
          passStop.IsSolvedCharge passStop.unitCharge
            (passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t)) (fibrePoint t) ∧
          passStop.pricingOutput passStop.unitCharge
            (passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t)) (fibrePoint t) =
            halfLaw.rows) ∧
      ∀ {t t' : ℝ≥0∞}, passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t) =
        passStop.lawFamily passStop.unitCharge halfLaw (fibrePoint t') → t = t' :=
  ⟨existsUnique_chart_eq_halvingLaw, fun ht => fibre ht, fun h => lawFamily_fibrePoint_injective h⟩

end InexactChainWitness

end CountableSkeleton

end PricedGrammars

end
