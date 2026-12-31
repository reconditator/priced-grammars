/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Witness.CountableSameFirstMomentsWitness
import PricedGrammars.Countable.CoreRuleOneNodeBlocks

/-!
# One mean and one charge per node, two second factorial moments of a block

The one-rule skeleton with zero to three references has two laws with the same mean and the same
charge per node. Cut at its rule, a block is one production, and the number of its references has
second factorial moment `1` under one law and `3/2` under the other.

## Main results

* `CountableSkeleton.SameFirstMomentsWitness.chain_chargePerNode_and_blockLaw_secondFactorialMoment`
  — the charge per node on the chain, and the two moments.

## Modeling decisions

* The skeleton and its laws are those of `PricedGrammars.Witness.CountableSameFirstMomentsWitness`.
  The chain has the same row at every level.

## Scope

* One skeleton, two laws, the unit charge.

## Tags

witness, second factorial moment, block law, charge per node
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SameFirstMomentsWitness

/-- **One charge per node, two second factorial moments**: read as a chain with one row at every
level, every law of the skeleton has charge per node one at the unit charge; and the number of
references of a block at the rule has second factorial moment `1` under `twoChildLaw` and `3/2`
under `oneOrThreeChildLaw`. -/
theorem chain_chargePerNode_and_blockLaw_secondFactorialMoment :
    (∀ (Q : refCountSkeleton.ProperLaw) (n : ℕ),
      (chain (fun _ => Fin 4) fun _ p => (p : ℕ)).chargePerNode
        (CountableSkeleton.unitCharge _) (fun _ => Q.rows ()) n = 1) ∧
    (∑' blk : refCountSkeleton.Block {()} (),
      refCountSkeleton.blockLaw twoChildLaw.rows {()} () blk *
      ((refCountSkeleton.blockMult {()} blk () * (refCountSkeleton.blockMult {()} blk () - 1) : ℕ) :
        ℝ≥0∞) = 1) ∧
    ∑' blk : refCountSkeleton.Block {()} (),
      refCountSkeleton.blockLaw oneOrThreeChildLaw.rows {()} () blk *
      ((refCountSkeleton.blockMult {()} blk () * (refCountSkeleton.blockMult {()} blk () - 1) : ℕ) :
        ℝ≥0∞) = 3 / 2 := by
  have hS : ∀ (p : refCountSkeleton.Production ()) S, refCountSkeleton.mult () p S ≠ 0 →
      S ∈ ({()} : Set Unit) := fun _ _ _ => rfl
  have key : ∀ Q : refCountSkeleton.ProperLaw, ∑' blk : refCountSkeleton.Block {()} (),
      refCountSkeleton.blockLaw Q.rows {()} () blk *
        ((refCountSkeleton.blockMult {()} blk () *
          (refCountSkeleton.blockMult {()} blk () - 1) : ℕ) : ℝ≥0∞) =
        Q.rows () 2 * 2 + Q.rows () 3 * 6 := fun Q => by
    rw [← (blockEquivOfMult {()} hS).tsum_eq]
    calc _ = ∑' p : Fin 4, Q.rows () p * (((p : ℕ) * ((p : ℕ) - 1) : ℕ) : ℝ≥0∞) := by
          refine tsum_congr fun p => ?_
          rw [blockLaw_blockEquivOfMult, blockMult_blockEquivOfMult]
          simp
      _ = _ := by
          rw [tsum_fintype, Fin.sum_univ_four]
          norm_num
  refine ⟨fun Q n => ?_, ?_, ?_⟩
  · simp only [chargePerNode, CountableSkeleton.unitCharge, ENNReal.coe_one, mul_one]
    exact Q.tsum_rows ()
  · rw [key]
    change ENNReal.ofReal (twoChildRow 2) * 2 + ENNReal.ofReal (twoChildRow 3) * 6 = 1
    simp only [twoChildRow, ENNReal.ofReal_zero, zero_mul, add_zero]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rw [key]
    change ENNReal.ofReal (oneOrThreeChildRow 2) * 2 +
      ENNReal.ofReal (oneOrThreeChildRow 3) * 6 = 3 / 2
    simp only [oneOrThreeChildRow, ENNReal.ofReal_zero, zero_mul, zero_add]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

end SameFirstMomentsWitness

end CountableSkeleton

end PricedGrammars
