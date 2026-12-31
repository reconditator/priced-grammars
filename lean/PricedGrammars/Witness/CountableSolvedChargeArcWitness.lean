/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolvedChargeArcUniqueness
public import PricedGrammars.Witness.CountableCoupledPassStopChainsWitness
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Witness.CountableCoupledPassStopChainsSolvedCharges

/-!
# Witness: two arcs of solved charges between the same two solved charges

On the two coupled pass/stop chains there are a least and a greatest solved charge, and two solved
charges neither of which lies below the other. An arc through the one and an arc through the other
join the least solved charge to the greatest, and their images differ.

## Main results

* `CoupledPassStopChainsWitness.exists_arcs_range_ne` — two monotone arcs of solved charges between
  the same two solved charges with different images.

## Modeling decisions

* The grammar is `CoupledPassStopChainsWitness.coupledChains` at `coupledCharge` and
  `coupledShares`: positive charge, unnormalised shares of share scale above one, every rule
  productive.

## Scope

* One grammar with explicit data.

## Tags

countable skeleton, solved charge, monotone arc, witness
-/

@[expose] public section

noncomputable section

open Set

namespace PricedGrammars

namespace CountableSkeleton

namespace CoupledPassStopChainsWitness

/-- **Two arcs with different images**: the coupled pass/stop chains, at the charge `coupledCharge`
and the shares `coupledShares`, have a least solved charge `x` and a greatest solved charge `x'`,
and two monotone arcs of solved charges from `x` to `x'` with different images. -/
theorem exists_arcs_range_ne :
    ∃ x x', coupledChains.IsSolvedCharge coupledCharge coupledShares x ∧
      coupledChains.IsSolvedCharge coupledCharge coupledShares x' ∧
      (∀ y, coupledChains.IsSolvedCharge coupledCharge coupledShares y → x ≤ y ∧ y ≤ x') ∧
      ∃ p q, coupledChains.IsSolvedChargeArc coupledCharge coupledShares x x' p ∧
        coupledChains.IsSolvedChargeArc coupledCharge coupledShares x x' q ∧
        range p ≠ range q := by
  have hγ : ∀ R, ∃ q : coupledChains.Production R, 0 < coupledCharge R q := fun R =>
    ⟨0, isPositiveCharge_coupledCharge R 0⟩
  have hm := isUnnormalizedShares_coupledShares
  have hx := isSolvedCharge_chargedLfp productive_coupledChains hm hasPositiveRuleFloor_coupled
  have hx' := isSolvedCharge_gfp productive_coupledChains hm hasPositiveRuleFloor_coupled
  have hbd : ∀ y, coupledChains.IsSolvedCharge coupledCharge coupledShares y →
      coupledChains.chargedLfp coupledCharge coupledShares ≤ y ∧
        y ≤ (coupledChains.chargedPhiAtShares coupledCharge coupledShares).gfp := fun y hy =>
    ⟨OrderHom.lfp_le _ hy.fixed.le, OrderHom.le_gfp _ hy.fixed.ge⟩
  obtain ⟨y, y', hy, hy', h, h'⟩ := exists_not_le_isSolvedCharge
  obtain ⟨p, hp, hyp⟩ :=
    exists_monotone_arc_isSolvedCharge_mem hγ hm hx hx' hy (hbd y hy).1 (hbd y hy).2
  obtain ⟨q, hq, hyq⟩ :=
    exists_monotone_arc_isSolvedCharge_mem hγ hm hx hx' hy' (hbd y' hy').1 (hbd y' hy').2
  refine ⟨_, _, hx, hx', hbd, p, q, hp, hq, fun hpq => ?_⟩
  exact ((hp.isChain_range).total hyp (hpq ▸ hyq)).elim h h'

end CoupledPassStopChainsWitness

end CountableSkeleton

end PricedGrammars
