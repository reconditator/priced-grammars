/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Witness.CriticalPairWitness
import PricedGrammars.Countable.CoreRuleOneNodeBlocks
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail

/-!
# One inlined row, two block depths

Two finite grammars with the same critical binary row once inlined onto the rule `o`:
`o → ⟨o⟩⟨o⟩ | a` at `(1/2, 1/2)` (the grammar `CriticalPair.branchOrHalt` at
`CriticalPair.branchOrHaltLaw`), and `o → ⟨A⟩ | a` at `(1/2, 1/2)` with `A → ⟨o⟩⟨o⟩`, where every
branching of `o` passes through the extra rule `A`. Kolmogorov's estimate gives
`n·P(height > n) → 2` for the first and `n·P(height > n) → 4` from `o` for the second: the height
of a derivation is not a reading of the inlined grammar.

## Main definitions

* `BlockDepthWitness.detour` — the second grammar, on `Fin 2` (`0` is `o`, `1` is `A`).
* `BlockDepthWitness.detourLaw` — its law; `BlockDepthWitness.detourC`,
  `BlockDepthWitness.detourLawC` — their countable forms.
* `BlockDepthWitness.stopBlock`, `BlockDepthWitness.branchBlock`,
  `BlockDepthWitness.detourBlock` — the blocks `o → a`, `o → A → ⟨o⟩⟨o⟩`, `A → ⟨o⟩⟨o⟩`.

## Main results

* `BlockDepthWitness.tendsto_height_branchOrHalt` — `n·P(height > n) → 2` for `o → ⟨o⟩⟨o⟩ | a`.
* `BlockDepthWitness.tendsto_height_detour` — `n·P(height > n) → 4` from `o` for the grammar with
  the detour through `A`.
* `BlockDepthWitness.blockLaw_branchOrHalt`, `BlockDepthWitness.blockLaw_detour` — one inlined
  row: at the core rule set `{o}` (on the countable form `Skeleton.toCountableSkeleton`) both
  grammars put block law `1/2` on the empty reference multiset and `1/2` on two references to `o`,
  and nothing elsewhere.
* `BlockDepthWitness.eq_stopBlock_or_eq_branchBlock` — the second grammar has exactly two blocks at
  `o`, `o → a` and `o → A → ⟨o⟩⟨o⟩`.

## Modeling decisions

* Both grammars are finite skeletons (`Skeleton`) and the probability of a height above `n` is
  the mass of the finite derivations of height above `n` under the law's rows
  (`Skeleton.tendsto_mul_tsum_lt_height_rowsLaw`), read in `ℝ`.
* The detour grammar has the left and right fixed vectors `u = (1/2, 1/4)`, `v = (1, 2)` of its
  mean matrix `[[0, 1/2], [2, 0]]`.

## Scope

A witness: two grammars, one law each. The inlined row is stated through the block law and the
block reference multisets at `{o}`, not as an equality of two inlined grammars (their block types
differ).

## Tags

witness, critical, Kolmogorov, height, inlining, block depth
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace PricedGrammars

namespace BlockDepthWitness

open Skeleton CriticalPair

/-- **The detour grammar**: rule `0` is `o` with the productions `⟨A⟩` and `a`; rule `1` is `A`
with the one production `⟨o⟩⟨o⟩`. -/
@[reducible] def detour : Skeleton (Fin 2) where
  Production i := Fin (2 - i.val)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult i p S := if i.val = 0 then (if p.val = 0 ∧ S.val = 1 then 1 else 0)
    else (if S.val = 0 then 2 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The law of the detour grammar**: `(1/2, 1/2)` at `o`, `1` at `A`. -/
@[reducible] def detourLaw : detour.ProdFun := fun i _ => if i.val = 0 then 1 / 2 else 1

/-- **The law of the detour grammar is proper**: the rows `(1/2, 1/2)` at `o` and `1` at `A`. -/
theorem isProperLaw_detourLaw : detour.IsProperLaw detourLaw := by
  refine ⟨fun R p => by fin_cases R <;> norm_num [detourLaw], fun R => ?_⟩
  fin_cases R
  · change ∑ _p : Fin 2, (1 / 2 : ℝ) = 1; norm_num
  · change ∑ _p : Fin 1, (1 : ℝ) = 1; norm_num

theorem meanMatrix_detourLaw :
    detour.meanMatrix detourLaw = !![0, 1 / 2; 2, 0] := by
  ext i j
  rw [meanMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [detourLaw]

theorem isIrreducible_meanMatrix_detourLaw : (detour.meanMatrix detourLaw).IsIrreducible := by
  rw [meanMatrix_detourLaw]
  refine (Matrix.isIrreducible_iff_exists_pow_pos fun i j => ?_).mpr fun i j => ?_
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> fin_cases j
    · exact ⟨2, two_pos, by simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨2, two_pos, by simp [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- **Kolmogorov's estimate with the detour**: from `o`, `n·P(height > n) → 4` for `o → ⟨A⟩ | a`,
`A → ⟨o⟩⟨o⟩` at `(1/2, 1/2)` and `1`. -/
theorem tendsto_height_detour :
    Tendsto (fun n : ℕ => (n : ℝ) * (∑' τ : detour.Derivation 0,
        if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (detour.rowsLaw detourLaw isProperLaw_detourLaw) τ
        else 0).toReal) atTop (𝓝 4) := by
  have h := tendsto_mul_tsum_lt_height_rowsLaw isProperLaw_detourLaw
    isIrreducible_meanMatrix_detourLaw (u := ![1 / 2, 1 / 4]) (v := ![1, 2])
    (fun R => by fin_cases R <;> norm_num) (fun R => by fin_cases R <;> norm_num)
    (by rw [meanMatrix_detourLaw]; ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct] <;>
      norm_num)
    (by rw [meanMatrix_detourLaw]; ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct])
    (by simp [dotProduct, Fin.sum_univ_two]; norm_num)
    ⟨1, (0 : Fin 1), by norm_num [detourLaw], by simp⟩ 0
  convert h using 2
  simp [Fin.sum_univ_two, detourLaw]
  norm_num

/-- **Kolmogorov's estimate without the detour**: for `o → ⟨o⟩⟨o⟩ | a` at `(1/2, 1/2)`,
`n·P(height > n) → 2`. -/
theorem tendsto_height_branchOrHalt :
    Tendsto (fun n : ℕ => (n : ℝ) * (∑' τ : branchOrHalt.Derivation (),
        if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (branchOrHalt.rowsLaw branchOrHaltLaw
            isProperLaw_branchOrHaltLaw) τ
        else 0).toReal) atTop (𝓝 2) := by
  have h := tendsto_mul_tsum_lt_height_rowsLaw isProperLaw_branchOrHaltLaw
    (by
      rw [meanMatrix_branchOrHaltLaw]
      refine (Matrix.isIrreducible_iff_exists_pow_pos fun i j => by simp).mpr
        fun i j => ⟨1, one_pos, by simp⟩)
    (u := fun _ => 1) (v := fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)
    (by rw [meanMatrix_branchOrHaltLaw]; ext j; simp [Matrix.vecMul, dotProduct])
    (by rw [meanMatrix_branchOrHaltLaw]; ext j; simp [Matrix.mulVec, dotProduct])
    (by simp [dotProduct]) ⟨(), (0 : Fin 2), by norm_num [branchOrHaltLaw], by simp⟩ ()
  convert h using 2
  simp [Fin.sum_univ_two, branchOrHaltLaw]
  norm_num

/-! ### One inlined row -/

open CountableSkeleton

/-- At `o → ⟨o⟩⟨o⟩ | a` with the law `(1/2, 1/2)` every block at `{o}` has block law `1/2` and its
reference multiset is empty or two references to `o`. -/
theorem blockLaw_branchOrHalt (blk : (branchOrHalt.toCountableSkeleton).Block
    {()} ()) :
    (branchOrHalt.toCountableSkeleton).blockLaw
        (branchOrHalt.toProperLaw branchOrHaltLaw
          isProperLaw_branchOrHaltLaw).rows {()} () blk = ENNReal.ofReal (1 / 2) ∧
      ((branchOrHalt.toCountableSkeleton).blockMult {()} blk = 0 ∨
        (branchOrHalt.toCountableSkeleton).blockMult {()} blk =
          Finsupp.single () 2) := by
  have hR : ∀ (p : (branchOrHalt.toCountableSkeleton).Production ()) S,
      (branchOrHalt.toCountableSkeleton).mult () p S ≠ 0 →
        S ∈ ({()} : Set Unit) :=
    fun _ _ _ => rfl
  obtain ⟨p, rfl⟩ := (blockEquivOfMult {()} hR).surjective blk
  rw [blockLaw_blockEquivOfMult, blockMult_blockEquivOfMult]
  refine ⟨by rw [rows_toProperLaw], ?_⟩
  fin_cases p
  · right; ext; simp
  · left; ext; simp

/-- The detour grammar as a countable skeleton. -/
abbrev detourC : CountableSkeleton (Fin 2) := detour.toCountableSkeleton

theorem killedMult_stop (S : Fin 2) :
    (detourC.killedRegion {0}).mult 0 (⟨1, by decide⟩ : Fin 2) S = 0 := by
  rw [killedRegion_mult_apply]
  split_ifs <;> simp

theorem killedMult_detour (S : Fin 2) :
    (detourC.killedRegion {0}).mult 1 (⟨0, by decide⟩ : Fin 1) S = 0 := by
  rw [killedRegion_mult_apply]
  split_ifs with h
  · rfl
  · fin_cases S
    · exact absurd rfl h
    · simp

theorem killedMult_branch :
    (detourC.killedRegion {0}).mult 0 (⟨0, by decide⟩ : Fin 2) = Finsupp.single 1 1 := by
  ext S
  rw [killedRegion_mult_apply]
  fin_cases S <;> simp

/-- The one-node block `A → ⟨o⟩⟨o⟩` at `A`. -/
def detourBlock : detourC.Block {0} 1 :=
  .node (G := detourC.killedRegion {0}) (⟨0, by decide⟩ : Fin 1) fun S i =>
    (Fin.cast (killedMult_detour S) i).elim0

/-- The block `o → a` at `o`. -/
def stopBlock : detourC.Block {0} 0 :=
  .node (G := detourC.killedRegion {0}) (⟨1, by decide⟩ : Fin 2) fun S i =>
    (Fin.cast (killedMult_stop S) i).elim0

/-- The block `o → A → ⟨o⟩⟨o⟩` at `o`. -/
def branchBlock : detourC.Block {0} 0 :=
  .node (G := detourC.killedRegion {0}) (⟨0, by decide⟩ : Fin 2) fun S i =>
    if h : S = 1 then h ▸ detourBlock else
      (Fin.cast (by rw [killedMult_branch, Finsupp.single_apply, if_neg (Ne.symm h)]) i).elim0

/-- The countable law of the detour grammar. -/
abbrev detourLawC : detourC.ProperLaw :=
  detour.toProperLaw detourLaw isProperLaw_detourLaw

theorem blockLaw_stopBlock :
    detourC.blockLaw detourLawC.rows {0} 0 stopBlock = ENNReal.ofReal (1 / 2) := by
  rw [blockLaw, stopBlock, derivMass_node, Finset.prod_eq_one fun S hS =>
    absurd (killedMult_stop S) (Finsupp.mem_support_iff.1 hS), mul_one,
    rows_toProperLaw]
  rfl

theorem derivMass_detourBlock :
    (detourC.killedRegion {0}).derivMass detourLawC.rows detourBlock = 1 := by
  rw [detourBlock, derivMass_node, Finset.prod_eq_one fun S hS =>
    absurd (killedMult_detour S) (Finsupp.mem_support_iff.1 hS), mul_one,
    rows_toProperLaw]
  simp [detourLaw]

theorem blockLaw_branchBlock :
    detourC.blockLaw detourLawC.rows {0} 0 branchBlock = ENNReal.ofReal (1 / 2) := by
  have hs : ((detourC.killedRegion {0}).mult 0 (⟨0, by decide⟩ : Fin 2)).support = {1} := by
    rw [killedMult_branch, Finsupp.support_single _ one_ne_zero]
  rw [blockLaw, branchBlock, derivMass_node, hs, Finset.prod_singleton]
  simp only [dite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [derivMass_detourBlock, one_pow, mul_one, rows_toProperLaw]
  rfl

theorem blockMult_stopBlock : detourC.blockMult {0} stopBlock = 0 := by
  rw [stopBlock, blockMult_node, Finset.sum_eq_zero fun S hS =>
    absurd (killedMult_stop S) (Finsupp.mem_support_iff.1 hS), add_zero]
  ext S
  fin_cases S <;> simp

theorem blockMult_detourBlock : detourC.blockMult {0} detourBlock = Finsupp.single 0 2 := by
  rw [detourBlock, blockMult_node, Finset.sum_eq_zero fun S hS =>
    absurd (killedMult_detour S) (Finsupp.mem_support_iff.1 hS), add_zero]
  ext S
  fin_cases S <;> simp

theorem blockMult_branchBlock : detourC.blockMult {0} branchBlock = Finsupp.single 0 2 := by
  have hs : ((detourC.killedRegion {0}).mult 0 (⟨0, by decide⟩ : Fin 2)).support = {1} := by
    rw [killedMult_branch, Finsupp.support_single _ one_ne_zero]
  rw [branchBlock, blockMult_node, hs, Finset.sum_singleton]
  simp only [dite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [blockMult_detourBlock]
  ext S
  fin_cases S <;> simp

/-- **`A` has one block at `{o}`**, the node `A → ⟨o⟩⟨o⟩`. -/
theorem eq_detourBlock (blk : detourC.Block {0} 1) : blk = detourBlock := by
  cases blk with
  | node p ch =>
    obtain rfl : p = (⟨0, by decide⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (Derivation.node (G := detourC.killedRegion {0}) _)
      (funext fun S => funext fun i => (Fin.cast (killedMult_detour S) i).elim0)

/-- **The detour grammar has two blocks at `o`**: at the core rule set `{o}`, every block at `o` is
`o → a` or `o → A → ⟨o⟩⟨o⟩`. -/
theorem eq_stopBlock_or_eq_branchBlock (blk : detourC.Block {0} 0) :
    blk = stopBlock ∨ blk = branchBlock := by
  cases blk with
  | node p ch =>
    have hp : ∀ p : Fin 2, p = ⟨0, by decide⟩ ∨ p = ⟨1, by decide⟩ := by decide
    rcases hp p with rfl | rfl
    · refine Or.inr (congrArg (Derivation.node (G := detourC.killedRegion {0}) _)
        (funext fun S => funext fun i => ?_))
      by_cases hS : S = 1
      · subst hS
        rw [dif_pos rfl]
        exact eq_detourBlock _
      · exact (Fin.cast (by rw [killedMult_branch, Finsupp.single_apply, if_neg (Ne.symm hS)])
          i).elim0
    · exact Or.inl (congrArg (Derivation.node (G := detourC.killedRegion {0}) _)
        (funext fun S => funext fun i => (Fin.cast (killedMult_stop S) i).elim0))

/-- **One inlined row with the detour**, `o → ⟨A⟩ | a` at `(1/2, 1/2)` and `A → ⟨o⟩⟨o⟩`: at `{o}`
the blocks `o → a` and `o → A → ⟨o⟩⟨o⟩` carry block law `1/2` each, with no references and two
references to `o` respectively, and these two are the only blocks at `o`. -/
theorem blockLaw_detour :
    detourC.blockLaw detourLawC.rows {0} 0 stopBlock = ENNReal.ofReal (1 / 2) ∧
      detourC.blockMult {0} stopBlock = 0 ∧
      detourC.blockLaw detourLawC.rows {0} 0 branchBlock = ENNReal.ofReal (1 / 2) ∧
      detourC.blockMult {0} branchBlock = Finsupp.single 0 2 ∧
      ∀ blk : detourC.Block {0} 0, blk = stopBlock ∨ blk = branchBlock :=
  ⟨blockLaw_stopBlock, blockMult_stopBlock, blockLaw_branchBlock, blockMult_branchBlock,
    eq_stopBlock_or_eq_branchBlock⟩

end BlockDepthWitness

end PricedGrammars
