/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
public import PricedGrammars.Witness.CountableFixedPointUniquenessWitness
import PricedGrammars.Countable.RuleTruncationCertificates

/-!
# Witness: the loop at share two has a finite rule-truncation limit

The loop `o → ⟨o⟩` at the unit charge and share `2` satisfies the positive rule floor, its one rule
is not productive, and the limit of its rule truncations is `1` at the rule, for every
indexing: the whole grammar is a finite piece that prices the rule finitely. So the loop meets the
positive rule floor and the finite limit asked by
`ComputablePresentation.exists_isSolvedCharge_ne_of_iInf_lfp_layerPhiAtShares_top_ne_top` although
it is not productive and its greatest fixed point is `∞`.

## Main results

* `CountableSkeleton.RuleTruncationLoopWitness.witness_loop_iInf_lfp_layerPhiAtShares_top_eq_one`
  — on the loop at the unit charge and share `2`: the positive rule floor, the rule not
  productive, `∞` a fixed point, and the rule-truncation limit `1` for every indexing.

## Modeling decisions

* The loop is `CountableSkeleton.LocalExtinctionCertificateWitness.loop`, the shares
  `CountableSkeleton.FixedPointUniquenessWitness.twoShares`; the facts on them are those of
  `CountableSkeleton.FixedPointUniquenessWitness.loop_shareScale_needed`.
* On one rule the rule-truncation limit is the least fixed point
  (`CountableSkeleton.iInf_lfp_layerPhiAtShares_top_eq_chargedLfp`).

## Scope

* The witness (`witness_loop_iInf_lfp_layerPhiAtShares_top_eq_one`) shows a hypothesis holding
  where the greatest fixed point is infinite; it does not give a solved charge with a value that is
  not computable.

## Tags

witness, countable skeleton, rule truncation, loop, share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleTruncationLoopWitness

open LocalExtinctionCertificateWitness FixedPointUniquenessWitness

/-- **The loop at share two has a finite rule-truncation limit**: on the loop at the unit charge
and share `2`, the positive rule floor holds, the rule is not productive, `∞` is a fixed point,
and for every indexing the limit of the rule truncations is `1` at the rule. -/
theorem witness_loop_iInf_lfp_layerPhiAtShares_top_eq_one (e : Unit → ℕ) :
    loop.HasPositiveRuleFloor loop.unitCharge twoShares ∧ ¬ loop.IsProductive () ∧
      loop.chargedPhiAtShares loop.unitCharge twoShares ⊤ = ⊤ ∧
      (⨅ N, OrderHom.lfp
        (loop.layerPhiAtShares loop.unitCharge twoShares {S | N < e S} fun _ ↦ ⊤)) () = 1 := by
  obtain ⟨-, -, -, -, hRF, hnp, -, -, htop, hlfp⟩ := loop_shareScale_needed
  refine ⟨hRF, hnp, htop, ?_⟩
  rw [iInf_lfp_layerPhiAtShares_top_eq_chargedLfp]
  exact hlfp

end RuleTruncationLoopWitness

end CountableSkeleton

end PricedGrammars
