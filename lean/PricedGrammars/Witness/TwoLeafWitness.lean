/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# A two-leaf base grammar: one rule `s → a | b` priced at one half each

This module states one concrete grammar, `ReplicatingDivergenceWitness.divGraph`: one rule `s`
with two terminal productions `s → a | b`, admissible at the unit charge, where equal shares price
each production at `1/2`. It is a shared object: `StringAmbiguityWitness`,
`MixtureSiblingWitness` and `CountConditionsMultiplierSplitWitness` build their witnesses on it.

## Main results

* `ReplicatingDivergenceWitness.chart_divGraph` — the base grammar at the unit charge and equal
  shares prices each production at `1/2`.
* `ReplicatingDivergenceWitness.divGraph_isAdmissibleGrammar` — the base grammar is admissible at
  its rule and the unit charge.

## Modeling decisions

* **A concrete grammar instance.** The grammar is hand-built; the module proves its pricing and
  its admissibility and nothing else.

## Scope

One hand-built grammar (`s → a | b` at the unit charge and equal shares); nothing here is a result
about every admissible grammar, and by itself the module settles no hypothesis of any statement.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ReplicatingDivergenceWitness

open Skeleton

/-- The base grammar `s → a | b`: one rule with two terminal productions. -/
abbrev divGraph : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The base grammar at the unit charge and equal shares prices each production at `1/2`. -/
theorem chart_divGraph (p : divGraph.Production ()) :
    divGraph.chart divGraph.unitCharge divGraph.equalShares () p = 1 / 2 := by
  have hW : divGraph.chargedLfp divGraph.unitCharge divGraph.equalShares = fun _ => 1 := by
    refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
        _ => one_pos)
      (fun _ _ => one_pos) ⟨fun _ => zero_le_one, fun R => ?_⟩
    have hn : divGraph.n R = 2 := Fintype.card_fin 2
    simp [chargedPhiAtShares, prodCharge, hn]
  have hn : divGraph.n () = 2 := Fintype.card_fin 2
  rw [chart_eq, hW]
  simp [pricingOutput_apply, prodCharge, unitCharge, equalShares, hn]

/-- The base grammar of the witness is admissible at its rule and the unit charge. -/
theorem divGraph_isAdmissibleGrammar : divGraph.IsAdmissibleGrammar () divGraph.unitCharge where
  preconditioned := fun _ => CountFlow.UsedReaches.refl
  productive := fun _ => .step (0 : Fin 2) fun _ h => absurd rfl h
  activeCharge := fun _ _ _ => one_pos

end ReplicatingDivergenceWitness

end PricedGrammars
