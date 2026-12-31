/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BlockDelays
public import PricedGrammars.Witness.CountableInlinedSizeTailWitness
import PricedGrammars.Countable.BlockDepthTail
import PricedGrammars.Witness.CountableDelayedBranchWitness

/-!
# A block height tail of order `n^{-2}` changes the depth constant

The grammar `o → ⟨o⟩⟨o⟩ | ⟨R_1⟩`, `R_n → a | ⟨R_{n+1}⟩` has two kinds of blocks at `{o}`: the
one-node block with two `o`-leaves at depth one, and chains without an `o`-leaf. Every delay is one,
and the mean delay and the second factorial moment are one. At the exponent `2` a block of height
above `n` has probability `n^{-2}/2`, and `n` times the probability of a node at depth `n` tends to
`1 + √2`, not to `2`, twice the mean delay over the second factorial moment.

## Main results

* `CountableSkeleton.InlinedSizeTailWitness.rowMass_branchChainLaw`,
  `CountableSkeleton.InlinedSizeTailWitness.tsum_ite_lt_height_branchChain`,
  `CountableSkeleton.InlinedSizeTailWitness.blockDelays_branchChain` — the blocks at `{o}`: row mass
  one, the height tail `n^{-α}/2`, the delays, at every exponent `α > 0`.
* `CountableSkeleton.InlinedSizeTailWitness.tendsto_mul_one_sub_heightMass_branchChain_two` — the
  limit `1 + √2` at `α = 2`.

## Modeling decisions

* The grammar and its law are those of `PricedGrammars.Witness.CountableInlinedSizeTailWitness`.

## Scope

* The limit is proved at the exponent `2` only. Whether the mean matrix is irreducible is not
  treated.

## Tags

witness, block, delay, depth tail, chain
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InlinedSizeTailWitness

theorem generatingMap_killedRegion_branchChain_zero {α : ℝ} (hα : 0 ≤ α) (f : ℕ → ℝ≥0∞) :
    (branchChain.killedRegion {0}).generatingMap (branchChainLaw α hα).rows f 0 =
      2⁻¹ * f 1 + 2⁻¹ := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_two, killedRegion_branchChain_mult_zero_zero,
    killedRegion_branchChain_mult_zero_one, rows_branchChainLaw, rows_branchChainLaw]
  simp [branchChainRow, Finsupp.prod_single_index, add_comm]

/-- The row mass of the blocks at `o` is one, at every exponent `α > 0` of the law. -/
theorem rowMass_branchChainLaw {α : ℝ} (hα : 0 < α) :
    branchChain.rowMass (branchChainLaw α hα.le).rows {0} 0 = 1 := by
  have h := tsum_derivMass_eq_generatingMap (G := branchChain.killedRegion {0})
    (branchChainLaw α hα.le).rows 0
  rw [generatingMap_killedRegion_branchChain_zero,
    tsum_derivMass_killedRegion_branchChain hα one_ne_zero, mul_one,
    ENNReal.inv_two_add_inv_two] at h
  exact h

/-- **The height tail of the blocks at `o`**, the block law's mass of the blocks of height above
`n`, is `n^{-α}/2` at every `n ≥ 1` and every exponent `α > 0` of the law. Here the law is that of
the grammar with a chain block. -/
theorem tsum_ite_lt_height_branchChain {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∑' blk : branchChain.Block {0} 0, (if n < Derivation.height blk then
      branchChain.blockLaw (branchChainLaw α hα.le).rows {0} 0 blk else 0) =
      ENNReal.ofReal ((n : ℝ) ^ (-α) / 2) :=
  DelayedBranchWitness.tsum_ite_lt_height_chain (H := branchChain.killedRegion {0}) hα.le
    (fun _ hj => generatingMap_killedRegion_branchChain_of_ne hα.le (by omega))
    (generatingMap_killedRegion_branchChain_zero hα.le) (rowMass_branchChainLaw hα) hn

/-- **The delays of a block at `o`**: two `o`-leaves at depth one for the one-node block that
branches, none for a block that starts the chain. -/
theorem blockDelays_branchChain (blk : branchChain.Block {0} 0) :
    branchChain.blockDelays {0} blk = if 1 < Derivation.height blk then 0 else {1, 1} := by
  classical
  cases blk with
  | node p ch =>
    have hcard := card_blockDelays_singleton (G := branchChain) 0
      (.node (G := branchChain.killedRegion {0}) p ch)
    rw [blockMult_node_branchChain] at hcard
    fin_cases p
    · have hh : Derivation.height (G := branchChain.killedRegion {0})
          (.node (0 : Fin 2) ch) = 1 := by
        have hsupp : ((branchChain.killedRegion {0}).mult 0 (0 : Fin 2)).support = ∅ := by
          rw [killedRegion_branchChain_mult_zero_zero, Finsupp.support_zero]
        rw [Derivation.height_node, hsupp]
        simp
      have hle : ∀ d ∈ branchChain.blockDelays {0}
          (.node (G := branchChain.killedRegion {0}) (0 : Fin 2) ch), d = 1 := fun d hd =>
        le_antisymm (hh ▸ le_height_of_mem_blockDelays _ _ hd) (one_le_of_mem_blockDelays _ _ hd)
      have := Multiset.eq_replicate.2 ⟨hcard.trans (by simp : _ = 2), hle⟩
      refine this.trans ?_
      refine Eq.trans ?_ (congrArg (fun k : ℕ => if 1 < k then (0 : Multiset ℕ) else {1, 1})
        hh.symm)
      rfl
    · have hh : 1 < Derivation.height (G := branchChain.killedRegion {0})
          (.node (1 : Fin 2) ch) := by
        have h1 : 0 < (branchChain.killedRegion {0}).mult 0 (1 : Fin 2) 1 := by
          rw [killedRegion_branchChain_mult_zero_one]; simp
        exact lt_of_le_of_lt (Derivation.one_le_height _)
          (Derivation.height_child_lt (G := branchChain.killedRegion {0}) (1 : Fin 2) ch 1 ⟨0, h1⟩)
      have := Multiset.card_eq_zero.1 (hcard.trans (by simp))
      refine this.trans ?_
      exact (if_pos hh).symm

theorem blockMult_branchChain_zero (blk : branchChain.Block {0} 0) :
    branchChain.blockMult {0} blk 0 = if 1 < Derivation.height blk then 0 else 2 := by
  rw [← card_blockDelays_singleton, blockDelays_branchChain]
  split_ifs <;> rfl

/-- The block law's mass of the blocks at `o` of height at most one, those with `o`-leaves, is one
half, at every exponent `α > 0` of the law. Here the law is that of the grammar with a chain block.
-/
theorem tsum_ite_height_le_one_branchChain {α : ℝ} (hα : 0 < α) :
    ∑' blk : branchChain.Block {0} 0, (if 1 < Derivation.height blk then 0 else
      branchChain.blockLaw (branchChainLaw α hα.le).rows {0} 0 blk) = 2⁻¹ := by
  have h1 := tsum_ite_lt_height_branchChain hα le_rfl
  have h2 := rowMass_branchChainLaw hα
  rw [Nat.cast_one, Real.one_rpow, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat, one_div] at h1
  have hadd : ∑' blk : branchChain.Block {0} 0, (if 1 < Derivation.height blk then 0 else
      branchChain.blockLaw (branchChainLaw α hα.le).rows {0} 0 blk) + 2⁻¹ = 1 := by
    rw [← h1, ← ENNReal.tsum_add, ← h2, rowMass]
    refine tsum_congr fun blk => ?_
    split_ifs <;> simp
  rw [ENNReal.eq_sub_of_add_eq (by simp) hadd]
  exact ENNReal.one_sub_inv_two

/-- A series over the blocks at `o` of a function that is `k` on the blocks with `o`-leaves and `0`
on the others: weighted by the block law, its sum is `k/2`, at every exponent `α > 0` of the law. -/
theorem tsum_blockLaw_mul_branchChain {α : ℝ} (hα : 0 < α) (f : branchChain.Block {0} 0 → ℕ)
    (k : ℕ) (hf : ∀ blk, f blk = if 1 < Derivation.height blk then 0 else k) :
    ∑' blk : branchChain.Block {0} 0,
      branchChain.blockLaw (branchChainLaw α hα.le).rows {0} 0 blk * (f blk : ℝ≥0∞) =
      2⁻¹ * k := by
  rw [← tsum_ite_height_le_one_branchChain hα, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun blk => ?_
  rw [hf]
  split_ifs <;> simp

/-- **The order `n^{-2}` of the block heights is not enough**: at `α = 2` the block law at `o` has
mean number of `o`-leaves one, second factorial moment one, mean delay one and every delay equal to
one, `n² · Q(height ≥ n) → 1/2` (`tsum_blockLaw_mul_branchChain`, `blockDelays_branchChain`,
`tsum_ite_lt_height_branchChain`), and `n · Q_o(a node at depth n) → 1 + √2`, not twice the mean
delay over the variance. -/
theorem tendsto_mul_one_sub_heightMass_branchChain_two :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (1 - (branchChain.heightMass (branchChainLaw 2 zero_le_two).rows n 0).toReal)) atTop
      (𝓝 (1 + √2)) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hinv : (2⁻¹ : ℝ≥0∞) * (2 : ℕ) = 1 := by
    rw [Nat.cast_ofNat]; exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hheight : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ 2 * ∑' blk : branchChain.Block {0} 0,
      if n ≤ Derivation.height blk then
        branchChain.blockLaw (branchChainLaw 2 h2.le).rows {0} 0 blk else 0) atTop
      (𝓝 ((1 / 2 : ℝ≥0) : ℝ≥0∞)) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have h3 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ 2 / 2) atTop (𝓝 ((1 + 0) ^ 2 / 2)) :=
      ((tendsto_one_div_atTop_nhds_zero_nat.const_add 1).pow 2).div_const 2
    have h4 := ENNReal.tendsto_ofReal h3
    have h5 : ENNReal.ofReal ((1 + 0) ^ 2 / 2) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; congr 1; norm_num
    rw [h5] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Nat.add_one_le_iff]
    rw [tsum_ite_lt_height_branchChain h2 hn, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_neg hn0.le, Real.rpow_two]
    push_cast
    field_simp
  have hdelay : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ 2 * ∑' blk : branchChain.Block {0} 0,
      branchChain.blockLaw (branchChainLaw 2 h2.le).rows {0} 0 blk *
        ((branchChain.blockDelays {0} blk).countP (n ≤ ·) : ℝ≥0∞)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    refine (mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun blk => ?_)).symm
    rw [blockDelays_branchChain]
    split_ifs
    · simp
    · rw [DelayedBranchWitness.countP_pair, if_neg (by omega), Nat.cast_zero, mul_zero]
  have := tendsto_mul_one_sub_heightMass_of_height_tail (branchChainLaw 2 h2.le) 0
    (rowMass_branchChainLaw h2)
    ((tsum_blockLaw_mul_branchChain h2 _ 2 blockMult_branchChain_zero).trans hinv)
    (vr := 1) one_ne_zero
    ((tsum_blockLaw_mul_branchChain h2 _ 2 fun blk => by
      rw [blockMult_branchChain_zero]; split_ifs <;> rfl).trans (hinv.trans ENNReal.coe_one.symm))
    (mdl := 1)
    ((tsum_blockLaw_mul_branchChain h2 _ 2 fun blk => by
      rw [blockDelays_branchChain]; split_ifs <;> rfl).trans (hinv.trans ENNReal.coe_one.symm))
    hheight hdelay
  convert this using 3
  norm_num

end InlinedSizeTailWitness

end CountableSkeleton

end PricedGrammars

end
