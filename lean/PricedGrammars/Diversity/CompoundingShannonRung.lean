/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Collision.DiversityRenyiOrder
import PricedGrammars.DerivationLaw.Collision.DiversityLadderRows
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann

/-!
# Compounding at the Shannon rung, in the law's own visits

At a proper subcritical row assignment the diversity of the derivation law from a start compounds
over the rules: it is the product of the order-one diversities of the rows, each raised to the
expected number of times a derivation visits that rule. This file states that identity with the
visits read as the expected visits of the derivation law. The priced grammar on which the same
compounding fails at every other real order at least zero and at the far end of the ladder is
`PricedGrammars.Witness.StrictLadderWitness`.

## Main results

* `Skeleton.derivationDiversity_eq_prod_rowRenyi_one` — at every proper subcritical row
  assignment, the diversity of the derivation law from `s` is the product over rules of the row's
  order-one diversity raised to the expected visits from `s`.

## Modeling decisions

* **Visits are the law's expected visits.** The exponent of each row is
  `Skeleton.expectedVisits`, the expected number of nodes carrying the rule in a derivation
  drawn from `s`; it is identified with the Neumann-series visit vector of the rows at a proper
  subcritical assignment.
* **Row diversity of order one** is `DerivationLaw.rowRenyi` at order `1`, the exponential of the
  row entropy.

## Scope

The identity is at order one only and needs a proper subcritical assignment; it is the Shannon rung
of the compounding family and nothing is claimed at other orders here. That compounding fails at
other orders on every grammar is not claimed; its failure on one priced grammar is proved in another
module (`StrictLadderWitness.compounding_maxDiversity_ne_renyiDiversity`).

## Tags

witness, compounding, Renyi diversity, Shannon entropy, expected visits
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Compounding at the Shannon rung.** At a proper subcritical row assignment the diversity of
the derivation law from `s` is the product over the rules of each row's order-one diversity raised
to the expected number of visits a derivation from `s` makes to that rule. -/
theorem derivationDiversity_eq_prod_rowRenyi_one {G : Skeleton V} {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) :
    G.derivationDiversity Q s =
      ∏ R : V, DerivationLaw.rowRenyi G Q 1 R ^ G.expectedVisits Q hQp s R := by
  rw [BatchCollision.derivationDiversity_eq_diversity hQp hsub s,
    DerivationLaw.diversity_eq_exp_sum_visits_mul G Q hQp.1 hQp.2 hsub s,
    Real.exp_sum]
  refine Finset.prod_congr rfl fun R _ => ?_
  rw [DerivationLaw.rowRenyi_one, ← Real.exp_mul, mul_comm,
    DivergenceRigidity.visits_eq_expectedVisits hQp hsub]

end Skeleton

end PricedGrammars
