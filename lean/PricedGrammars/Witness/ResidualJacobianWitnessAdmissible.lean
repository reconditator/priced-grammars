/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Witness.ResidualJacobianFactorWitnesses
public import PricedGrammars.Witness.ResidualJacobianRankOneWitness

/-!
# The residual-Jacobian witness skeletons are admissible grammars

The bounds `Skeleton.cutIf_residualRangeCondSq_bounds` and
`Skeleton.cutIf_residualJacobian_factors` assume `IsAdmissibleGrammar`. This module shows
that the five witness skeletons built against them lie inside that hypothesis: each is an
admissible grammar at its first rule `0` and the unit charge, the charge at which its packaged
witness is stated.

## Main results

* `RankOneWitness.rankOneGraph_isAdmissibleGrammar` — `A → ⟨B⟩ | a`, `B → ⟨A⟩` is admissible
  at `A` and the unit charge.
* `FactorWitness.spreadSolvedChargeGraph_isAdmissibleGrammar` —
  `S → ⟨A,B⟩ | ⟨⟩, A → ⟨A⟩ | ⟨⟩, B → ⟨B⟩ | ⟨⟩` is admissible at `S` and the unit charge.
* `FactorWitness.spreadPGraph_isAdmissibleGrammar` — `S → ⟨A⟩ | ⟨⟩, A → ⟨B⟩ | ⟨⟩, B → ⟨B⟩ | ⟨⟩`
  is admissible at `S` and the unit charge.
* `FactorWitness.resolventGraph_isAdmissibleGrammar` — `A → ⟨B⟩ | ⟨⟩, B → ⟨A⟩ | ⟨⟩` is admissible
  at `A` and the unit charge.
* `FactorWitness.cancelGraph_isAdmissibleGrammar` — `A → ⟨A,B⟩ | ⟨⟩, B → ⟨B⟩ | ⟨⟩` is admissible
  at `A` and the unit charge.

## Modeling decisions

* **Start and charge.** The start is rule `0` of each skeleton (`S` or `A` above), and the charge is
  the unit charge (`1` on every production), the charge every packaged witness uses. Every other
  rule is reached from rule `0` along productions with nonzero multiplicity.
* The productivity clause is the one the witness modules already prove; this
  module adds reachability from the start and assembles the clauses.

## Scope

* Five hand-built grammars at the unit charge; nothing here is a result about every admissible
  grammar. The packaged witnesses (`RankOneWitness.rankOne_witness` and the four in
  `FactorWitness`) are not restated with an admissibility clause; the two facts are combined by
  the reader.

## Tags

witness
-/

@[expose] public section

namespace PricedGrammars

namespace RankOneWitness

open Skeleton

/-- **The rank-one witness skeleton is an admissible grammar** at `A` and the unit charge. -/
theorem rankOneGraph_isAdmissibleGrammar :
    rankOneGraph.IsAdmissibleGrammar 0 rankOneGraph.unitCharge where
  preconditioned := by
    intro R
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact reach_of_reach_of_mult_ne_zero rankOneGraph CountFlow.UsedReaches.refl
        (⟨0, by decide⟩ : rankOneGraph.Production 0) (S := 1) (by decide)
  productive := productive
  activeCharge := fun _ _ _ => one_pos

end RankOneWitness

namespace FactorWitness

open Skeleton

/-- **The solved-charge-spread witness skeleton is an admissible grammar** at `S` and the unit
charge. -/
theorem spreadSolvedChargeGraph_isAdmissibleGrammar :
    spreadSolvedChargeGraph.IsAdmissibleGrammar 0 spreadSolvedChargeGraph.unitCharge where
  preconditioned := by
    intro R
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact reach_of_reach_of_mult_ne_zero spreadSolvedChargeGraph CountFlow.UsedReaches.refl
        (true : Bool) (S := 1) (by decide)
    · exact reach_of_reach_of_mult_ne_zero spreadSolvedChargeGraph CountFlow.UsedReaches.refl
        (true : Bool) (S := 2) (by decide)
  productive := SpreadSolvedCharge.productive
  activeCharge := fun _ _ _ => one_pos

/-- **The terminal-output-spread witness skeleton is an admissible grammar** at `S` and the unit
charge. -/
theorem spreadPGraph_isAdmissibleGrammar :
    spreadPGraph.IsAdmissibleGrammar 0 spreadPGraph.unitCharge where
  preconditioned := by
    have h1 : spreadPGraph.Reach 0 1 := reach_of_reach_of_mult_ne_zero spreadPGraph
      CountFlow.UsedReaches.refl (true : Bool) (by decide)
    intro R
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact h1
    · exact reach_of_reach_of_mult_ne_zero spreadPGraph h1 (true : Bool) (S := 2) (by decide)
  productive := SpreadP.productive
  activeCharge := fun _ _ _ => one_pos

/-- **The resolvent witness skeleton is an admissible grammar** at `A` and the unit charge. -/
theorem resolventGraph_isAdmissibleGrammar :
    resolventGraph.IsAdmissibleGrammar 0 resolventGraph.unitCharge where
  preconditioned := by
    intro R
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact reach_of_reach_of_mult_ne_zero resolventGraph CountFlow.UsedReaches.refl
        (true : Bool) (S := 1) (by decide)
  productive := Resolvent.productive
  activeCharge := fun _ _ _ => one_pos

/-- **The cancelling witness skeleton is an admissible grammar** at `A` and the unit charge. -/
theorem cancelGraph_isAdmissibleGrammar :
    cancelGraph.IsAdmissibleGrammar 0 cancelGraph.unitCharge where
  preconditioned := by
    intro R
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact reach_of_reach_of_mult_ne_zero cancelGraph CountFlow.UsedReaches.refl
        (true : Bool) (S := 1) (by decide)
  productive := Cancel.productive
  activeCharge := fun _ _ _ => one_pos

end FactorWitness

end PricedGrammars
