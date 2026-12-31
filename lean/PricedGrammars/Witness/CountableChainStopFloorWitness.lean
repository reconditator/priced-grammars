/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableChainFinishingWitness

/-!
# The chain finishing witness: a stop floor, survival from `R_1`, and the end law at `c = 2`

The law `CountableSkeleton.ChainFinishingWitness.startStopLaw` on the chain
`CountableSkeleton.ChainFinishingWitness.endChain` (rows `(1, 0, 0)` at `R_0` and `(1/4, 0, 3/4)`
beyond) stops with probability at least one quarter at every rule: it has a stop floor. With at
most two references per production, this is the setting of the chain finishing criterion, which the
law nevertheless escapes from the start, because its first chain mean vanishes.

## Main results

* `CountableSkeleton.ChainFinishingWitness.hasStopFloor_startStopLaw` — the law has a stop floor.
* `CountableSkeleton.ChainFinishingWitness.extinctionVector_startStopLaw_one_lt` — from `R_1`,
  where every chain mean is `3/2`, the law survives: `q(R_1) < 1`.
* `CountableSkeleton.ChainFinishingWitness.not_isFinishing_endLaw_two` — the end-mean-one law at
  `c = 2` does not finish.

## Modeling decisions

* A stop floor is `CountableSkeleton.HasStopFloor`: some `c > 0` below the terminal share at every
  rule; the proof takes `c = 1/4`, the least terminal share of the law.

## Scope

* A witness: one law on one chain. The value of the floor is not part of the statement.

## Tags

witness, countable skeleton, chain, stop floor
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

namespace ChainFinishingWitness

/-- **The law that stops at the start has a stop floor** (its terminal share is at least one
quarter at every rule). -/
theorem hasStopFloor_startStopLaw : endChain.HasStopFloor startStopLaw.rows :=
  hasStopFloor_rowLaw (c₀ := 1 / 4) (by norm_num) fun k => by
    unfold startRow; split_ifs <;> norm_num

/-- **The law that stops at the start survives from `R_1`**: there every chain mean is `3/2`, so
the series of inverse mean products converges and `q(R_1) < 1`. -/
theorem extinctionVector_startStopLaw_one_lt : endChain.extinctionVector startStopLaw.rows 1 < 1 :=
  chain_extinctionVector_lt_one_of_tsum_inv_ne_top startStopLaw refsBoundedBy_two 1 (by
    have e : ∀ j, (∏ i ∈ Finset.range j,
        chainMean (fun _ i => i.val) startStopLaw.rows (1 + i))⁻¹ =
          (ENNReal.ofReal (3 / 2))⁻¹ ^ j := fun j => by
      simp_rw [add_comm 1, chainMean_startStopLaw_succ]
      rw [Finset.prod_const, Finset.card_range, ENNReal.inv_pow]
    simp_rw [e]
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr ?_)).ne'
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))

/-- **The end-mean-one law at `c = 2` does not finish.** -/
theorem not_isFinishing_endLaw_two {h₀ : (0 : ℝ) ≤ 2} {h₁ : (2 : ℝ) ≤ 5 / 2} :
    ¬ endChain.IsFinishing (endLaw 2 h₀ h₁).rows := fun h =>
  absurd ((isFinishing_endLaw_iff h₀ h₁).1 h) (by norm_num)

end ChainFinishingWitness

end CountableSkeleton

end PricedGrammars
