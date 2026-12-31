/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Witness.CountableLocalExtinctionCertificateWitness

/-!
# Witness: a critical block law of variance zero whose law does not finish

`CountableSkeleton.tendsto_sqrt_mul_sizeTail_of_blockLaw` reads the size tail at a rule `o` from a
proper block law at `{o}` of mean one, nonzero second factorial moment `vr` and finite mean
block size, and concludes in particular that the law finishes from `o`. The hypothesis `vr ≠ 0`
cannot be dropped: on the loop `o → ⟨o⟩`
(`CountableSkeleton.LocalExtinctionCertificateWitness.loop`) at its only law, the block law at
`{o}` is proper, every block has exactly one `o`-leaf (mean one, `vr = 0`) and one node, and no
derivation from `o` is finite: the law does not finish.

## Main results

* `LocalExtinctionCertificateWitness.loop_blockLaw_vr_eq_zero` — the row mass at `{o}` is one,
  the mean number of `o`-leaves of a block is one, their second factorial moment is zero, the
  mean block size is one, and the finite derivations from `o` carry total mass zero.

## Modeling decisions

* The objects are those of `CountableSkeleton.tendsto_sqrt_mul_sizeTail_of_blockLaw`: blocks are
  `CountableSkeleton.Block {o} o`, their law `CountableSkeleton.blockLaw`, their `o`-leaves
  `CountableSkeleton.blockMult`, the finishing mass `Σ_τ derivMass τ` over finite derivations.

## Scope

One law on one skeleton, a witness for one hypothesis.

## Tags

witness, countable skeleton, block law, core rule, size tail
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LocalExtinctionCertificateWitness

/-- The one block of the loop at `{o}`: the production `⟨o⟩`, its reference a core-rule leaf. -/
def loopBlock : loop.Block {()} () :=
  .node () fun S i => absurd i.isLt (by simp)

/-- The loop has exactly one block at `{o}`. -/
instance uniqueLoopBlock : Unique (loop.Block {()} ()) where
  default := loopBlock
  uniq := by
    rintro (⟨p, ch⟩ : loop.Block {()} ())
    simp only [loopBlock]
    congr
    funext S i
    exact absurd i.isLt (by simp)

/-- The loop has no finite derivation. -/
theorem isEmpty_loop_derivation (R : Unit) : IsEmpty (loop.Derivation R) := by
  refine ⟨fun τ => ?_⟩
  induction τ with
  | node p ch ih => exact ih () ⟨0, by simp⟩

/-- **The loop's block law at `{o}` has mean one and `vr = 0`, and the law does not finish**: the
row mass is one, the mean number and second factorial moment of `o`-leaves are one and zero, the
mean block size is one, and the finite derivations from `o` carry mass zero. -/
theorem loop_blockLaw_vr_eq_zero :
    loop.rowMass loopLaw.rows {()} () = 1 ∧
      ∑' blk : loop.Block {()} (), loop.blockLaw loopLaw.rows {()} () blk *
        (loop.blockMult {()} blk () : ℝ≥0∞) = 1 ∧
      ∑' blk : loop.Block {()} (), loop.blockLaw loopLaw.rows {()} () blk *
        ((loop.blockMult {()} blk () * (loop.blockMult {()} blk () - 1) : ℕ) : ℝ≥0∞) = 0 ∧
      ∑' blk : loop.Block {()} (), loop.blockLaw loopLaw.rows {()} () blk *
        (Derivation.nodeCount blk : ℝ≥0∞) = 1 ∧
      ∑' τ : loop.Derivation (), loop.derivMass loopLaw.rows τ = 0 := by
  have hlaw : loop.blockLaw loopLaw.rows {()} () loopBlock = 1 := by
    simp only [blockLaw, loopBlock, derivMass]
    simpa using loopLaw_rows () ()
  have hbody : loop.blockMult {()} loopBlock () = 1 := by
    simp [blockMult, loopBlock]
  have hcount : Derivation.nodeCount loopBlock = 1 := by
    simp [Derivation.nodeCount, loopBlock]
  have := isEmpty_loop_derivation ()
  have hone : ∀ f : loop.Block {()} () → ℝ≥0∞, ∑' blk, f blk = f loopBlock := fun f =>
    tsum_eq_single loopBlock fun b hb => (hb (Subsingleton.elim b loopBlock)).elim
  refine ⟨?_, ?_, ?_, ?_, tsum_empty⟩
  · rw [rowMass, hone]; exact hlaw
  · rw [hone, hlaw, hbody]; simp
  · rw [hone, hbody]; simp
  · rw [hone, hlaw, hcount]; simp

end LocalExtinctionCertificateWitness

end CountableSkeleton

end PricedGrammars
