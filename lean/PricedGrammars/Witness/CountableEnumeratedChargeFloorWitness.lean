/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedOfComputablePresentation
public import PricedGrammars.Witness.CountableNonComputableSolvedChargeWitness

/-!
# Witness: on an enumerated presentation the charge floor cannot be dropped from above

On an enumerated presentation, under a charge floor, at unnormalised shares of share scale at most
one, with the charge and the shares computable rows, the solved charge is upper semicomputable
(`CountableSkeleton.EnumeratedPresentation.isUpperSemicomputable_chargedLfp`). The floor cannot be
dropped, already on a computable presentation read as an enumerated one: the pass/stop chain
`R_n → a | ⟨R_{n+1}⟩` with `a` charged `1`, the pass of `R_n` charged `2^{-(haltEnum n + 3)}` and
the share profile `(1/(n+2)², (n+1)(n+3)/(n+2)²)` meets every other hypothesis, its charge has no
floor, and its solved charge is not upper semicomputable as a family over the rules.

## Main results

All in the witness namespace `PricedGrammars.CountableSkeleton.ComputablePresentationWitness`.

* `enumerated_not_isUpperSemicomputable_chargedLfp_haltEnum` — on the enumerated presentation of
  the presented pass/stop chain: the charge and the shares are computable rows, the shares are
  unnormalised with share scale at most one, the charge has no floor, and the solved charge is not
  upper semicomputable as a family over the parameter and the rule.

## Modeling decisions

* **The presentation** is `CountableSkeleton.ComputablePresentation.toEnumeratedPresentation` of
  `passStopComputablePresentation` over `Unit`; the rows are those of
  `PricedGrammars.Witness.CountableNonComputableSolvedChargeWitness`, carried by
  `CountableSkeleton.ComputablePresentation.IsComputableRow.toEnumeratedPresentation`.
* **The family** is indexed by `Unit × ℕ`, the parameter and the rule, as in the conclusion of
  `CountableSkeleton.EnumeratedPresentation.isUpperSemicomputable_chargedLfp`; its value at
  `R_0` alone is already not upper semicomputable
  (`not_isUpperSemicomputable_chargedLfp_haltEnum`).

## Scope

This module is a witness: one hand-built chain grammar at one charge and one share profile;
nothing here is a result about every admissible grammar. It shows
(`enumerated_not_isUpperSemicomputable_chargedLfp_haltEnum`) that the charge floor cannot be
dropped from the upper semicomputability of the solved charge on an enumerated presentation; the
positivity of the charge is kept. It says nothing about the other hypotheses of that statement.

## Tags

witness, countable skeleton, enumerated presentation, computable presentation, charge floor,
upper semicomputable, halting problem
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentationWitness


/-- **Without a charge floor the solved charge is not upper semicomputable on an enumerated
presentation**: on the enumerated presentation of the presented pass/stop chain, the charge
`enumCharge haltEnum` and the shares `enumShares` are computable rows, the shares are unnormalised
with share scale at most one at every rule, the charge is positive with no floor, and the solved
charge is not upper semicomputable as a family over the parameter and the rule. -/
theorem enumerated_not_isUpperSemicomputable_chargedLfp_haltEnum :
    (passStopComputablePresentation Unit).toEnumeratedPresentation.IsComputableRow
        (fun _ n b ↦ (enumCharge haltEnum n b : ℝ≥0∞)) ∧
      (passStopComputablePresentation Unit).toEnumeratedPresentation.IsComputableRow
        (fun _ ↦ enumShares) ∧
      passStop.IsUnnormalizedShares enumShares ∧
      (∀ R, passStop.shareScale enumShares R ≤ 1) ∧
      passStop.IsPositiveCharge (enumCharge haltEnum) ∧
      ¬ passStop.HasChargeFloor (enumCharge haltEnum) ∧
      ¬ ENNReal.IsUpperSemicomputable fun q : Unit × ℕ ↦
        passStop.chargedLfp (enumCharge haltEnum) enumShares q.2 :=
  ⟨(isComputableRow_enumCharge primrec_haltEnum.to_comp).toEnumeratedPresentation,
    isComputableRow_enumShares.toEnumeratedPresentation, isShareProfile_enumShares.1,
    fun R ↦ (isShareProfile_enumShares.2 R).le, enumCharge_pos haltEnum,
    not_hasChargeFloor_enumCharge_haltEnum, fun h ↦ not_isUpperSemicomputable_chargedLfp_haltEnum
      (h.comp (f := fun _ : Unit ↦ ((), 0)) (Computable.const _))⟩

end ComputablePresentationWitness

end CountableSkeleton

end PricedGrammars
