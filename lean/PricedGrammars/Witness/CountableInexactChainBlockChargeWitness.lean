/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainCoreRuleSet
import PricedGrammars.Witness.CountableInexactChainCoreRuleSetWitness

/-!
# The inexact chain inlined onto its start rule: the accumulated charge of a block

The chain `R_n → a | ⟨R_{n+1}⟩` at the unit charge
(`PricedGrammars.CountableSkeleton.passStop`), read at the core rule set
`{R_0}`. No production references `R_0`, so the blocks at `R_0` are the paths `t_k` (`k` passes,
then `a`), numbered by `PricedGrammars.CountableSkeleton.passStopBlockEquiv`. The block `t_k` has
`k + 1` nodes, so its summed unit charge is `k + 1`: the grammar inlined onto `{R_0}` is the
one rule `R_0 → t_k` with `γ(t_k) = k + 1`.

## Main results

* `inlineOntoCharge_unitCharge_passStopBlockEquiv` — the summed unit charge of the block `t_k` at
  `R_0` is `k + 1`, for every `k`.
(The name is in the witness namespace
`PricedGrammars.CountableSkeleton.InexactChainCoreRuleSetWitness`.)

## Modeling decisions

* **The general block enumeration.** The blocks are read through
  `PricedGrammars.CountableSkeleton.passStopBlockEquiv`, and the accumulated charge through
  `PricedGrammars.CountableSkeleton.inlineOntoCharge_passStopBlockEquiv` (the charges along the
  path), here at the unit charge.
* The value is stated in `[0, ∞]`, through the coercion of the accumulated charge.

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules, at the unit
charge; nothing here is a result about every admissible grammar. The profiles of the one rule
and their correspondence with the chain's profiles are not stated here.

## Tags

witness, countable skeleton, chain grammar, core rule set, inlining, accumulated charge, block
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainCoreRuleSetWitness

open InexactChainWitness

/-- **The summed unit charge of the block `t_k`** at `R_0` is `k + 1`: the block has `k` passing
nodes and the terminal node. -/
theorem inlineOntoCharge_unitCharge_passStopBlockEquiv (k : ℕ) :
    (passStop.inlineOntoCharge passStop.unitCharge {0} ⟨0, Set.mem_singleton 0⟩
        (passStopBlockEquiv 0 k) : ℝ≥0∞) = k + 1 := by
  rw [inlineOntoCharge_passStopBlockEquiv]
  simp [unitCharge_passStop]

end InexactChainCoreRuleSetWitness

end CountableSkeleton

end PricedGrammars

end
