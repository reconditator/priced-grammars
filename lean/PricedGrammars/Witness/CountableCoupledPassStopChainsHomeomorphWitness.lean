/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Topology.OrderIsoIccProd
public import PricedGrammars.Witness.CountableCoupledPassStopChainsSolvedCharges
import PricedGrammars.Countable.SolvedChargesBetween

/-!
# The order isomorphism of the coupled chains' solved charges is a homeomorphism

An order isomorphism from a product of two closed intervals with finite ends onto a closed set of
functions into `[0, ∞]` is continuous, and so a homeomorphism
(`ENNReal.homeomorphOfOrderIsoIccProd`). Applied to the two coupled pass/stop chains of
`CountableSkeleton.CoupledPassStopChainsWitness.coupledChains`, it says that their solved charges,
with convergence at every rule, are homeomorphic to the product of two closed intervals, each of
more than one point: a square, in shape as well as in order.

## Main results

* `CountableSkeleton.CoupledPassStopChainsWitness.solvedChargeHomeomorph`,
  `CountableSkeleton.CoupledPassStopChainsWitness.continuous_solvedChargeOrderIso` — the order
  isomorphism of the coupled chains' solved charges is a homeomorphism.

## Modeling decisions

* The solved charges have the topology of convergence at every rule, that of the product
  `V → [0, ∞]`.

## Scope

One skeleton, one charge and one share profile. The homeomorphism is not claimed to be smooth.

## Tags

countable grammar, solved charge, order isomorphism, homeomorphism, pass/stop chain, witness
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace CoupledPassStopChainsWitness

open ENNReal

/-- The solved charges of the coupled chains form a closed set, for convergence at every rule. -/
theorem isClosed_setOf_isSolvedCharge_coupled :
    IsClosed {x | coupledChains.IsSolvedCharge coupledCharge coupledShares x} := by
  have h := (isCompact_setOf_isSolvedCharge_mem_Icc isUnnormalizedShares_coupledShares
    isSolvedCharge_chargedLfp_coupled isSolvedCharge_gfp_coupled.ne_top).isClosed
  convert h using 1
  ext x
  refine ⟨fun hx => ⟨hx, ?_⟩, fun hx => hx.1⟩
  exact chargedLfp_le_and_le_gfp hx.fixed

/-- The upper end of side `b`'s interval is finite. -/
theorem gfp_side_ne_top (b : Bool) :
    ((chain (fun _ => Bool) (sideRefs b)).chargedPhiAtShares (sideCharge b) halfShares).gfp 0 ≠
      ⊤ :=
  (isSolvedCharge_gfp_passStop (side_hypotheses b).1 (side_hypotheses b).2.2.1
    (side_hypotheses b).2.2.2).ne_top 0

/-- **The coupled chains' solved charges are a square in shape as well as in order**: the order
isomorphism onto the product of the two chains' intervals is a homeomorphism, the solved charges
being taken with convergence at every rule. -/
def solvedChargeHomeomorph :
    {x // coupledChains.IsSolvedCharge coupledCharge coupledShares x} ≃ₜ
      sideInterval false × sideInterval true :=
  (homeomorphOfOrderIsoIccProd
    (X := {x | coupledChains.IsSolvedCharge coupledCharge coupledShares x})
    isClosed_setOf_isSolvedCharge_coupled (gfp_side_ne_top false) (gfp_side_ne_top true)
    solvedChargeOrderIso.symm).symm

/-- The homeomorphism of the coupled chains' solved charges is, as a function, their order
isomorphism. -/
theorem coe_solvedChargeHomeomorph : ⇑solvedChargeHomeomorph = ⇑solvedChargeOrderIso := rfl

/-- **The order isomorphism of the coupled chains' solved charges is continuous with a continuous
inverse.** -/
theorem continuous_solvedChargeOrderIso :
    Continuous solvedChargeOrderIso ∧ Continuous solvedChargeOrderIso.symm :=
  ⟨solvedChargeHomeomorph.continuous, solvedChargeHomeomorph.symm.continuous⟩

end CoupledPassStopChainsWitness

end CountableSkeleton

end PricedGrammars
