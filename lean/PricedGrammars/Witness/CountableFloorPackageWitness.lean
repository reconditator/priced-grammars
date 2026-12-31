/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness

/-!
# Two witness facts on floors, stated as one declaration each

Two facts about witness skeletons of the countable theory, each the one-declaration form of a
sentence whose content the witness modules carry in parts.

* On the pass chain `CountableSkeleton.SolvedChargeContinuumWitness.passChain 1`, the pass charge
  `CountableSkeleton.SolvedChargeContinuumWitness.passCharge c` has a per-rule charge floor at
  every `c ≠ 0`: each rule has two productions, both of positive charge
  (`CountableSkeleton.SolvedChargeContinuumWitness.passCharge_pos`).
* On the infinitely many productions of the one rule of
  `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton`, the exponentials of the logits `−(k +
  1)·ln 2` of `CountableSkeleton.LeastFixedPointWitness.halfShares_eq_softmaxShare` sum to one.

## Main results

* `CountableSkeleton.SolvedChargeContinuumWitness.hasPerRuleChargeFloor_passCharge` — a per-rule
  charge floor for the pass charge at every `c ≠ 0`.
* `CountableSkeleton.LeastFixedPointWitness.tsum_exp_softmaxLogits_eq_one` —
  `Σ_{k ≥ 0} e^{−(k + 1) ln 2} = 1`.

## Modeling decisions

* The skeletons and charges are those of
  `PricedGrammars.Witness.CountableSolvedChargeContinuumWitness` and
  `PricedGrammars.Witness.CountableLeastFixedPointWitness`; nothing is defined here.

## Scope

This module is a witness: two facts about two hand-built skeletons; nothing here is a result about
every admissible grammar.

## Tags

witness, countable skeleton, per-rule charge floor, share softmax, logits, geometric series
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

/-- **The pass charge has a per-rule charge floor** at every `c ≠ 0`: at each rule the smaller of
the charges of its two productions is positive and lies below both. -/
theorem hasPerRuleChargeFloor_passCharge (c : ℝ≥0) (hc : c ≠ 0) :
    (passChain 1).HasPerRuleChargeFloor (passCharge c) := by
  intro R
  refine ⟨min (passCharge c R true) (passCharge c R false),
    lt_min (passCharge_pos hc R true) (passCharge_pos hc R false), fun b => ?_⟩
  cases b
  · exact min_le_right _ _
  · exact min_le_left _ _

end SolvedChargeContinuumWitness

namespace LeastFixedPointWitness

/-- **The exponentials of the logits `−(k + 1)·ln 2` sum to one**: `e^{−(k+1) ln 2} = 2^{−(k+1)}`
and the geometric series of ratio `1/2` from its first power sums to one. -/
theorem tsum_exp_softmaxLogits_eq_one :
    ∑' k : ℕ, Real.exp (-((k : ℝ) + 1) * Real.log 2) = 1 := by
  have h : ∀ k : ℕ, Real.exp (-((k : ℝ) + 1) * Real.log 2) = 1 / 2 * (1 / 2) ^ k := by
    intro k
    rw [← Real.log_rpow two_pos, Real.exp_log (Real.rpow_pos_of_pos two_pos _),
      Real.rpow_neg zero_le_two, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one]
    field_simp
    rw [← mul_pow]
    norm_num
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_two]
  norm_num

end LeastFixedPointWitness

end CountableSkeleton

end PricedGrammars
