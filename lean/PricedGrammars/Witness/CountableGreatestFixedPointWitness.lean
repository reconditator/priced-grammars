/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableLeastFixedPointWitness

/-!
# Without (RF) the greatest fixed point can vanish

On the one-rule skeleton `R → a_1 | a_2 | …` with every production terminal, at the share profile
`sp(a_k) = 2^{−k}` and the charge `γ(a_k) = 4^{−k}`, (RF) fails and the charged operator is
identically `0` at the rule. Its greatest fixed point is therefore `0`, as its least one is:
positivity of the greatest fixed point needs (RF) as the least one does.

## Main results

* `CountableSkeleton.LeastFixedPointWitness.gfp_quarterCharge` — the greatest fixed point of the
  charged operator at `4^{−k}` is `0`.

## Modeling decisions

* The skeleton, the profile and the charge are those of
  `PricedGrammars.Witness.CountableLeastFixedPointWitness`.

## Scope

This module is a witness: one hand-built skeleton; nothing here is a result about every admissible
grammar.

## Tags

witness, countable skeleton, infinitely many productions, greatest fixed point, rule floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LeastFixedPointWitness

/-- **The greatest fixed point vanishes** at the charge `4^{−(k+1)}` and the share profile
`2^{−(k+1)}` on `R → a_1 | a_2 | …`: the charged operator is identically `0`, so its only fixed
point is `0`. -/
theorem gfp_quarterCharge :
    (terminalSkeleton.chargedPhiAtShares quarterCharge halfShares).gfp = 0 := by
  rw [← OrderHom.map_gfp]
  exact chargedPhiAtShares_quarterCharge _

end LeastFixedPointWitness

end CountableSkeleton

end PricedGrammars

end
