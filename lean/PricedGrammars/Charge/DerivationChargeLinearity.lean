/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ProductionCharge
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.DerivationLaw.Entropy.ResidualLedger
public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.StructureChange.BlockLift
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.StructureChange.ConstrainedForget

/-!
# The accumulated charge of a derivation: linear in the charge, and read production by production

The accumulated charge `BlockLift.derivCharge γ τ` of a derivation `τ` sums `γ` over the production
nodes of `τ`. It is therefore additive in `γ`; under the step charge `1 + surcharge` it is the
number of production nodes plus the accumulated surcharge; and, grouping the nodes by the
production they apply, it is the sum, over every production of the skeleton, of the number of
times `τ` uses that production (`ResidualLedger.prodCount`) times its charge.

## Main results

* `BlockLift.derivCharge_add` — the accumulated charge of a pointwise sum of charges is the sum of
  the accumulated charges.
* `BlockLift.derivCharge_stepCharge` — the accumulated step charge is the node count plus the
  accumulated surcharge.
* `BlockLift.derivCharge_eq_sum_prodCount` — for every skeleton, every real charge on its
  productions and every complete derivation, the accumulated charge is
  `∑ e, prodCount e.2 w * f e.1 e.2`, the sum running over all productions of all rules.

## Modeling decisions

* **Charges are arbitrary real functions on productions** (`Skeleton.ProdFun`): no sign,
  positivity or family structure is read, so the identities apply to any charge, including
  differences of charges and indicators.
* **Pointwise sum.** The sum of two charges is stated as the function `fun R p => f R p + g R p`,
  so that it applies to charges given as lambdas as well as to named production functions.
* **The use count** is `ResidualLedger.prodCount`, the number of nodes of the derivation applying
  a named production, cast to `ℝ`.

## Scope

Three finite identities on a single derivation, proved by induction on the derivation or by
counting. Nothing about laws, expectations or the pricing; no hypothesis on the skeleton beyond a
finite set of rules.

## Tags

accumulated charge, step charge, node count, linearity, use count, production count
-/

@[expose] public section
section ChargeLinearity

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The accumulated charge is additive in the charge**: the accumulated charge of the pointwise
sum of two charges is the sum of their accumulated charges. -/
theorem derivCharge_add (f g : ∀ R : V, G.Production R → ℝ) :
    ∀ {R : V} (τ : G.Derivation R),
      derivCharge (fun R p => f R p + g R p) τ = derivCharge f τ + derivCharge g τ := by
  intro R τ
  induction τ with
  | node p ch ih =>
    simp only [derivCharge_node, ih, Finset.sum_add_distrib]
    ring

/-- **The accumulated step charge is the node count plus the accumulated surcharge**: at every
complete derivation `τ`,
`derivCharge (1 + cost) τ = DerivationLaw.nodeCount τ + derivCharge cost τ`. -/
theorem derivCharge_stepCharge : ∀ {R : V} (τ : G.Derivation R),
    derivCharge G.stepCharge τ = (DerivationLaw.nodeCount τ : ℝ) + derivCharge G.cost τ := by
  intro R τ
  induction τ with
  | node p ch ih =>
    simp only [derivCharge_node, DerivationLaw.nodeCount_node_sum, ih, Finset.sum_add_distrib,
        Nat.cast_add,
      Nat.cast_one, Nat.cast_sum, Skeleton.stepCharge]
    ring

end BlockLift

end PricedGrammars

end ChargeLinearity

section ProductionCounts

open scoped BigOperators

namespace PricedGrammars

namespace BlockLift

variable {V : Type*} [Fintype V]

/-- **The accumulated charge counts uses**: the accumulated charge of a derivation is the sum,
over all productions, of the number of times the derivation uses the production times its
charge. -/
theorem derivCharge_eq_sum_prodCount (H : Skeleton V) (f : H.ProdFun) {R : V}
    (w : H.Derivation R) :
    derivCharge f w =
      ∑ e : Σ R : V, H.Production R, (ResidualLedger.prodCount H e.2 w : ℝ) * f e.1 e.2 := by
  rw [Skeleton.derivCharge_eq_pathStat, Skeleton.pathStat_eq_sum_useCount]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨T, q⟩ := e
  rw [VisitationNeumann.useCount_eq]

end BlockLift

end PricedGrammars

end ProductionCounts
