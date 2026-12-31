/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Basic

/-!
# The pair witness grammar

Rule `0` carries two productions, each with a single child at rule `1`; rule `1` carries two
productions, each terminal. A complete derivation from `0` is therefore an independent pair of
choices.

It guards no hypothesis: it is a concrete instance whose terminal productions have no reference
(`OffspringProduct.pairOffspringOneEmpty`), a fact read by
`Laps.TwoExitRuleWitness.prob_annotateWith_stopDeriv`.

## Main definitions

* `OffspringProduct.pairGraph` — the two-rule witness grammar, with zero costs.

## Main results

* `OffspringProduct.pairGraph_mult_of_one` — the productions at rule `1` are terminal.

## Modeling decisions

* `pairGraph` is a hand-built `Skeleton (Fin 2)` with zero costs; it is a witness grammar,
  not a class of grammars.

## Scope

* Data and one structural fact only; the empty reference sets at rule `1`
  (`OffspringProduct.pairOffspringOneEmpty`) are read by the witnesses built on it. No law on its
  derivations is treated here.

## Tags

witness, witness grammar
-/

@[expose] public section

namespace PricedGrammars.OffspringProduct

open PricedGrammars.Skeleton in
/-- **The pair witness grammar**: rules `0` and `1`, each with two productions; a production of rule
`0` has one child, at rule `1`, a production of rule `1` is terminal, and all costs are zero. -/
def pairGraph : PricedGrammars.Skeleton (Fin (2 : ℕ)) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R _ S := if R = 0 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

open PricedGrammars.Skeleton in
/-- Productions at rule `1` of the pair witness grammar are terminal: they have no children at all.
-/
theorem pairGraph_mult_of_one
    {q : PricedGrammars.OffspringProduct.pairGraph.Production (1 : Fin (2 : ℕ))}
    (S : Fin (2 : ℕ)) : PricedGrammars.OffspringProduct.pairGraph.mult (1 : Fin (2 : ℕ))
    q S = (0 : ℕ) := by
  change (if (1 : Fin 2) = 0 ∧ S = 1 then 1 else 0) = 0
  exact if_neg fun h => absurd h.1 (by decide)

end PricedGrammars.OffspringProduct
