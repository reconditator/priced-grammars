/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableInlinedSizeTailWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.BlockSizeTail

/-!
# A block law of infinite mean size with a critical row

The grammar with a heavy chain block has, for a tail exponent below one, blocks of infinite mean
size, while the number of its references to the core rule has mean one and variance one (the law of
the references is `CountableSkeleton.InlinedSizeTailWitness.tsum_blockLaw_branchChain`).

## Main results

* `CountableSkeleton.InlinedSizeTailWitness.tsum_blockLaw_mul_nodeCount_branchChain` — the mean
  block size is infinite.

## Modeling decisions

* The grammar and its law are those of `PricedGrammars.Witness.CountableInlinedSizeTailWitness`; the
  size of a block is its number of nodes.

## Scope

* Exponents `0 < α < 1`. At a larger exponent nothing is stated.

## Tags

witness, block size, infinite mean, size tail
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology Real

namespace PricedGrammars

namespace CountableSkeleton

namespace InlinedSizeTailWitness

/-- **The mean block size is infinite** at every exponent `0 < α < 1`. Here the block is that of the
rule `0` in the grammar with a heavy chain block, under its law at `α`. -/
theorem tsum_blockLaw_mul_nodeCount_branchChain {α : ℝ} (hα : 0 < α) (h1 : α < 1) :
    ∑' blk : branchChain.Block {0} 0, branchChain.blockLaw (branchChainLaw α hα.le).rows {0} 0 blk *
      (Derivation.nodeCount blk : ℝ≥0∞) = ⊤ := by
  classical
  set w := branchChain.blockLaw (branchChainLaw α hα.le).rows {0} 0
  have key : ∀ f : (ℕ →₀ ℕ) → ℝ≥0∞, ∑' blk : branchChain.Block {0} 0,
      w blk * f (branchChain.blockMult {0} blk) = 2⁻¹ * f (Finsupp.single 0 2) + 2⁻¹ * f 0 := by
    intro f
    calc ∑' blk : branchChain.Block {0} 0, w blk * f (branchChain.blockMult {0} blk)
        = ∑' blk : branchChain.Block {0} 0, ∑' B, (if branchChain.blockMult {0} blk = B then w blk
            else 0) * f B := by
          refine tsum_congr fun blk => ?_
          rw [tsum_eq_single (branchChain.blockMult {0} blk) fun B hB => by
            rw [if_neg (Ne.symm hB), zero_mul], if_pos rfl]
      _ = ∑' B, ((if Finsupp.single 0 2 = B then 2⁻¹ else 0) +
            (if 0 = B then 2⁻¹ else 0)) * f B := by
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun B => by rw [ENNReal.tsum_mul_right, tsum_blockLaw_branchChain hα]
      _ = _ := by
          simp only [add_mul, ite_mul, zero_mul]
          rw [ENNReal.tsum_add, tsum_ite_eq', tsum_ite_eq']
  by_contra hne
  have h2 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have h := (tendsto_sqrt_mul_sizeTail_of_blockLaw (branchChainLaw α hα.le) 0
    (by simpa [rowMass, h2] using key fun _ => 1)
    (by simpa [ENNReal.inv_mul_cancel] using key fun B => (B 0 : ℝ≥0∞))
    (vr := 1) one_ne_zero
    (by simpa [ENNReal.inv_mul_cancel] using key fun B => ((B 0 * (B 0 - 1) : ℕ) : ℝ≥0∞))
    (ENNReal.coe_toNNReal hne).symm).2
  refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ?_
    ((tendsto_rpow_atTop (show 0 < (1 - α) / 2 by linarith)).comp
      tendsto_natCast_atTop_atTop)) _ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n : ℝ) ^ ((1 - α) / 2) = √n * (n : ℝ) ^ (-(α / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]; congr 1; ring
    _ ≤ _ := by gcongr; exact rpow_le_tail_branchChain hα hn

end InlinedSizeTailWitness

end CountableSkeleton

end PricedGrammars
