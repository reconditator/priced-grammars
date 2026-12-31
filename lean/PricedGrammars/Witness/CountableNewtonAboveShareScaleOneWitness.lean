/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.NewtonPolicy
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.GreatestSecant
import PricedGrammars.Witness.CountableUpperSystemIteratesWitness

/-!
# The Newton iteration above share scale one can stop at the greatest fixed point

Under a charge floor, at unnormalised shares of share scale at most one at every rule, the Newton
iteration from a supersolution finite at every rule converges to the least fixed point
(`CountableSkeleton.iInf_newtonIter_eq_chargedLfp`). Here the bound on the share scale is shown to
be needed. On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩`, at the charge `floorCharge c` and the
shares `floorShares c`, `c > 2`, the charge has a floor and is bounded, the shares are positive and
finite, and the share scale is `c/2 > 1` at every rule. The greatest fixed point `x^⊤` is a solved
charge, it is its own Newton step, and it lies above the least fixed point at `R_0`
(`CountableSkeleton.UpperSystemIteratesWitness.chargedLfp_lt_gfp_floor`). So the iteration started
at `x^⊤` stays at `x^⊤`, and its limit is not the least fixed point.

## Main results

* `CountableSkeleton.SolvedChargeContinuumWitness.newtonIter_gfp_floor` — at every `c > 2` the
  Newton iterates from the greatest fixed point are the greatest fixed point.
* `CountableSkeleton.SolvedChargeContinuumWitness.iInf_newtonIter_ne_chargedLfp_floor` — with the
  hypotheses of the convergence theorem other than the bound on the share scale: at every `c > 2`
  the limit of the iteration from the greatest fixed point is the greatest fixed point, not
  the least.

## Modeling decisions

* The objects are those of `PricedGrammars.Witness.CountableSolvedChargeContinuumWitness` (its form
  (ii)), in its namespace.
* The start of the iteration is `x^⊤`, a solved charge and so a supersolution finite and positive at
  every rule. It is the potential of its own tangent linearisation
  (`CountableSkeleton.gfp_eq_potential_tangentMap`), which is what the Newton step computes.

## Scope

This module is a witness: one family of hand-built chain grammars; nothing here is a result about
every admissible grammar. The iteration from other supersolutions is not treated here.

## Tags

witness, countable skeleton, chain grammar, Newton iteration, share scale, charge floor, greatest
fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0} (hc : 2 < c)

include hc

theorem isUnnormalizedShares_floorShares :
    (passChain 1).IsUnnormalizedShares (floorShares c) :=
  fun n b => floorShares_pos_ne_top hc n b

/-- The greatest fixed point of the floored chain is a solved charge at `c > 2`. Here the floored
chain is the pass/stop chain at the charge `floorCharge c` and the shares `floorShares c`. -/
theorem isSolvedCharge_gfp_floor :
    (passChain 1).IsSolvedCharge (floorCharge c) (floorShares c)
      ((passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c)).gfp :=
  isSolvedCharge_gfp productive_passChain (isUnnormalizedShares_floorShares hc)
    ((hasChargeFloor_floorCharge hc).hasPerRuleChargeFloor.hasPositiveRuleFloor fun n => by
      rw [shareScale_floorShares hc]; exact ENNReal.ofReal_ne_top)

/-- **The Newton iteration from the greatest fixed point does not move**: at every `c > 2`. Here the
chain is the pass/stop chain at the charge `floorCharge c` and the shares `floorShares c`. -/
theorem newtonIter_gfp_floor (j : ℕ) :
    (passChain 1).newtonIter (floorCharge c) (floorShares c)
        ((passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c)).gfp j =
      ((passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c)).gfp :=
  Function.iterate_fixed (gfp_eq_potential_tangentMap
    (hasChargeFloor_floorCharge hc).hasPerRuleChargeFloor.isPositiveCharge
    (isUnnormalizedShares_floorShares hc) (isSolvedCharge_gfp_floor hc)).symm j

/-- **The Newton iteration need not reach the least fixed point above share scale one.** At every
`c > 2` the pass/stop chain is productive, the charge `floorCharge c` has a floor, is positive and
bounded, the shares `floorShares c` are positive and finite, and the share scale is `c/2 > 1` at
every rule. The greatest fixed point `x^⊤` is a supersolution, positive and finite at every rule;
the infimum of the Newton iterates from `x^⊤` is `x^⊤`, and it is not the least fixed point. -/
theorem iInf_newtonIter_ne_chargedLfp_floor :
    let G := passChain 1
    let g := (G.chargedPhiAtShares (floorCharge c) (floorShares c)).gfp
    G.Productive ∧ G.HasChargeFloor (floorCharge c) ∧ G.IsPositiveCharge (floorCharge c) ∧
      G.IsBoundedCharge (floorCharge c) ∧ G.IsUnnormalizedShares (floorShares c) ∧
      (∀ n, G.shareScale (floorShares c) n = ENNReal.ofReal (c / 2) ∧
        1 < G.shareScale (floorShares c) n) ∧
      G.IsSupersolution (floorCharge c) (floorShares c) g ∧ (∀ n, 0 < g n ∧ g n ≠ ⊤) ∧
      ⨅ j, G.newtonIter (floorCharge c) (floorShares c) g j = g ∧
      ⨅ j, G.newtonIter (floorCharge c) (floorShares c) g j ≠
        G.chargedLfp (floorCharge c) (floorShares c) := by
  intro G g
  have hg : G.IsSolvedCharge (floorCharge c) (floorShares c) g := isSolvedCharge_gfp_floor hc
  have hlim : ⨅ j, G.newtonIter (floorCharge c) (floorShares c) g j = g := by
    simp only [G, g, newtonIter_gfp_floor hc, ciInf_const]
  refine ⟨productive_passChain, hasChargeFloor_floorCharge hc,
    (hasChargeFloor_floorCharge hc).hasPerRuleChargeFloor.isPositiveCharge,
    isBoundedCharge_floorCharge hc, isUnnormalizedShares_floorShares hc,
    fun n => ⟨shareScale_floorShares hc n, ?_⟩, hg.fixed.le, fun n => ⟨hg.pos n, hg.ne_top n⟩,
    hlim, fun h => ?_⟩
  · rw [shareScale_floorShares hc n, ENNReal.one_lt_ofReal, one_lt_div two_pos]
    exact_mod_cast hc
  · exact (UpperSystemIteratesWitness.chargedLfp_lt_gfp_floor hc).ne
      (congrFun (hlim.symm.trans h) 0).symm

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars
