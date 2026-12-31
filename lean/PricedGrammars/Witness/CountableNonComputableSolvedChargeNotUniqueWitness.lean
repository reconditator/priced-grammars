/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableNonComputableSolvedChargeWitness
import PricedGrammars.Countable.ComputablePricingAtOneRule
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint

/-!
# Witness: a solved charge that is not a computable real is not the only one

On the pass/stop chain `R_n → a ∣ ⟨R_{n+1}⟩` with the charge `1` on `a` and `2^{−(f(n)+3)}` on
the pass, `f` the enumeration built from halting (`ComputablePresentationWitness.haltEnum`), and
the shares `(1/(n+2)², (n+1)(n+3)/(n+2)²)`, the least fixed point is a solved charge whose value
at `R_0` is not a computable real
(`ComputablePresentationWitness.chargedLfp_haltEnum_not_isComputable`).
The skeleton is productive, the shares are a share profile, the charge is positive, and every
rule has finitely many productions, so the positive rule floor holds. By the uniqueness test at
one rule, the solved charge of this grammar is not unique.

## Main results

* `ComputablePresentationWitness.exists_isSolvedCharge_ne_chargedLfp_haltEnum`: another solved
  charge of the grammar differs from the least fixed point at `R_0`.
* `ComputablePresentationWitness.not_existsUnique_isSolvedCharge_haltEnum`: the grammar has more
  than one solved charge.

## Modeling decisions

* The grammar is the one of `ComputablePresentationWitness.chargedLfp_haltEnum_not_isComputable`,
  presented by `ComputablePresentationWitness.passStopComputablePresentation Unit` (one grammar:
  the parameter `Unit`); the charge and the shares are computable rows of it there.
* The second solved charge comes from
  `ComputablePresentation.exists_isSolvedCharge_ne_of_not_isComputable`; read against the least
  fixed point, it is the greatest fixed point.

## Scope

* One witness grammar. On a computable presentation at computable rows, under a charge floor and at
  unnormalised shares of share scale at most one, the solved charge is computable
  (`ComputablePresentation.isComputable_chargedLfp`). No value of the second solved charge is
  computed here.

## Tags

witness, countable skeleton, solved charge, computable real
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentationWitness


/-- **The least fixed point of the grammar of `chargedLfp_haltEnum_not_isComputable` is not its
only solved charge**: it is a solved charge, and another solved charge takes a different value at
`R_0`. -/
theorem exists_isSolvedCharge_ne_chargedLfp_haltEnum :
    passStop.IsSolvedCharge (enumCharge haltEnum) enumShares
        (passStop.chargedLfp (enumCharge haltEnum) enumShares) ∧
      ∃ y, passStop.IsSolvedCharge (enumCharge haltEnum) enumShares y ∧
        y 0 ≠ passStop.chargedLfp (enumCharge haltEnum) enumShares 0 := by
  obtain ⟨hG, hγ, hm, hpos, -, hprof, -, -, hnc⟩ := chargedLfp_haltEnum_not_isComputable
  have hRF : passStop.HasPositiveRuleFloor (enumCharge haltEnum) enumShares :=
    hasPositiveRuleFloor_of_hasFiniteProductions
      ((passStopComputablePresentation Unit).hasFiniteProductions ()) hpos
      fun R p ↦ (hprof.isUnnormalizedShares R p).2
  have hx := isSolvedCharge_chargedLfp hG hprof.isUnnormalizedShares hRF
  exact ⟨hx, (passStopComputablePresentation Unit).exists_isSolvedCharge_ne_of_not_isComputable
    (G := fun _ ↦ passStop) (γ := fun _ ↦ enumCharge haltEnum) (m := fun _ ↦ enumShares)
    hγ hm () hG hprof.isUnnormalizedShares hRF hx 0 hnc⟩

/-- **The grammar of `chargedLfp_haltEnum_not_isComputable` has more than one solved charge.** -/
theorem not_existsUnique_isSolvedCharge_haltEnum :
    ¬ ∃! y, passStop.IsSolvedCharge (enumCharge haltEnum) enumShares y := by
  obtain ⟨hx, y, hy, hyx⟩ := exists_isSolvedCharge_ne_chargedLfp_haltEnum
  exact fun ⟨z, _, hz⟩ ↦ hyx (congrFun ((hz y hy).trans (hz _ hx).symm) 0)

end ComputablePresentationWitness

end CountableSkeleton

end PricedGrammars
