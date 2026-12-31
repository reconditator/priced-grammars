/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BlockDelays
public import PricedGrammars.Witness.CountableInlinedSizeTailWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import PricedGrammars.Classical.Combinatorics.FinCardSum
import PricedGrammars.Countable.BlockDepthTail

/-!
# A block law with a mean delay and no depth tail of order `n^{-1}`

The grammar `o → ⟨C_1⟩ | a`, `C_k → ⟨C_{k+1}⟩ | ⟨o⟩⟨o⟩` delays the branching of `o` along a chain;
its law takes `1/2` at both productions of `o` and passes from `C_k` to `C_{k+1}` with probability
`(k/(k+1))^tx`. At every `tx > 0` the block law at `{o}` is proper and critical with second
factorial moment one, a block of height above `n` has probability `n^{-tx}/2`, and the mean delay is
`1 + Σ_{n ≥ 1} n^{-tx}`. At `tx > 2` the probability of a node at depth `n` is `2/n` times the mean
delay in the limit; at `1 < tx < 2` the mean delay is finite and `n` times this probability tends to
infinity. So a mean delay alone does not give the limit.

## Main definitions

* `CountableSkeleton.DelayedBranchWitness.delayedBranch`,
  `CountableSkeleton.DelayedBranchWitness.law` — the grammar and its law at an exponent `tx`.

## Main results

* `CountableSkeleton.DelayedBranchWitness.rowMass_law`,
  `CountableSkeleton.DelayedBranchWitness.tsum_blockLaw_mul_blockMult`,
  `CountableSkeleton.DelayedBranchWitness.tsum_blockLaw_mul_factorial` — the block law at `{o}` is
  proper, with mean number of `o`-leaves one and second factorial moment one, at every `tx > 0`.
* `CountableSkeleton.DelayedBranchWitness.tsum_blockLaw_mul_sum_blockDelays` — the mean delay.
* `CountableSkeleton.DelayedBranchWitness.tsum_ite_lt_height` — the height tail `n^{-tx}/2`.
* `CountableSkeleton.DelayedBranchWitness.tendsto_mul_one_sub_heightMass_atTop` —
  `n · Q_o(a node at depth n) → ∞` at `0 < tx < 2`.
* `CountableSkeleton.DelayedBranchWitness.tendsto_mul_one_sub_heightMass` — the limit
  `2 · (1 + Σ_{n ≥ 1} n^{-tx})` at `tx > 2`.
* `CountableSkeleton.DelayedBranchWitness.isIrreducible_meanMatrix_law`,
  `CountableSkeleton.DelayedBranchWitness.isPositiveLaw_law` — the law is strictly positive with an
  irreducible mean matrix at `tx > 0`.

## Modeling decisions

* The rules are `ℕ`, with `o = 0` and `C_k = k`; production `0` is the one that goes on along the
  chain. The pass probabilities are `CountableSkeleton.InlinedSizeTailWitness.stay`.
* The laws are given as proper laws and read as they stand.
* The recursion along the chain is proved for every skeleton on `ℕ` with the chain's tree system
  (`CountableSkeleton.DelayedBranchWitness.tsum_ite_lt_height_chain`).

## Scope

* A witness: one grammar, one law for each `tx`. The exponent `tx = 2` is not treated, and at
  `tx < 2` the order of the depth tail is not determined.

## Tags

witness, block, delay, depth tail, heavy tail, chain
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace DelayedBranchWitness

open InlinedSizeTailWitness (stay stay_nonneg stay_le_one)

/-- **The delayed branching grammar**: rule `0` is `o → ⟨C_1⟩ | a`, rule `k ≥ 1` is
`C_k → ⟨C_{k+1}⟩ | ⟨o⟩⟨o⟩` (production `0` first). -/
abbrev delayedBranch : CountableSkeleton ℕ where
  Production _ := Fin 2
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n p := if p = 0 then Finsupp.single (n + 1) 1 else if n = 0 then 0 else Finsupp.single 0 2

/-- The row of the law: `(1/2, 1/2)` at `o`, and `((k/(k+1))^tx, 1 - (k/(k+1))^tx)` at `C_k`, a
negative number being read as zero (`tx < 0`). -/
def row (tx : ℝ) (n : ℕ) (p : Fin 2) : ℝ≥0∞ :=
  if n = 0 then 2⁻¹ else if p = 0 then ENNReal.ofReal (stay tx n) else
    ENNReal.ofReal (1 - stay tx n)

/-- **The law of the delayed branching grammar** at an exponent `tx ≥ 0`: the chain from `C_1`
reaches `C_n` with probability `n^{-tx}`. -/
def law (tx : ℝ) (htx : 0 ≤ tx) : delayedBranch.ProperLaw where
  productionLaw n := PMF.ofFintype (row tx n) (by
    rw [Fin.sum_univ_two]
    unfold row
    rcases eq_or_ne n 0 with rfl | h
    · simp only [if_true]
      exact ENNReal.inv_two_add_inv_two
    · rw [if_neg h, if_neg h, if_pos rfl, if_neg (by decide),
        ← ENNReal.ofReal_add (stay_nonneg tx n) (by linarith [stay_le_one htx n])]
      simp)

theorem rows_law {tx : ℝ} (htx : 0 ≤ tx) (n : ℕ) (p : Fin 2) :
    (law tx htx).rows n p = row tx n p := rfl

/-- **The law of the delayed branching grammar is strictly positive** at `tx > 0`. -/
theorem isPositiveLaw_law {tx : ℝ} (htx : 0 < tx) : IsPositiveLaw (law tx htx.le) := by
  intro n p
  change 0 < row tx n p
  unfold row
  split_ifs with h hp
  · simp
  · refine ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (div_pos ?_ (by positivity)) tx)
    exact_mod_cast Nat.pos_of_ne_zero h
  · refine ENNReal.ofReal_pos.2 (sub_pos.2 (Real.rpow_lt_one (by positivity) ?_ htx))
    exact (div_lt_one (by positivity)).2 (by linarith)

/-- **The mean matrix of the delayed branching law is irreducible** at `tx > 0`: `o` reaches every
`C_k`, and `C_k` refers to `o`. -/
theorem isIrreducible_meanMatrix_law {tx : ℝ} (htx : 0 < tx) :
    (delayedBranch.meanMatrix (law tx htx.le).rows).IsIrreducible := by
  have hs : ∀ n, delayedBranch.Refs n (n + 1) := fun n => ⟨(0 : Fin 2), by simp⟩
  have h0 : ∀ n, n ≠ 0 → delayedBranch.Refs n 0 := fun n hn => ⟨(1 : Fin 2), by simp [hn]⟩
  have hreach : ∀ n, Relation.ReflTransGen delayedBranch.Refs 0 n := fun n => by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail (hs n)
  refine (isIrreducible_meanMatrix_iff (isPositiveLaw_law htx)).2 fun R S => ?_
  exact .trans_left (.head (hs R) (.single (h0 (R + 1) R.succ_ne_zero))) (hreach S)

/-! ### The blocks at `o` -/

theorem killedMult_zero (n S : ℕ) :
    (delayedBranch.killedRegion {0}).mult n (0 : Fin 2) S = if S = n + 1 then 1 else 0 := by
  rw [killedRegion_mult_apply]
  by_cases hS : S = 0
  · subst hS; simp
  · simp [hS, Finsupp.single_apply, eq_comm]

theorem killedMult_one (n S : ℕ) :
    (delayedBranch.killedRegion {0}).mult n (1 : Fin 2) S = 0 := by
  rw [killedRegion_mult_apply]
  by_cases hS : S = 0
  · subst hS; simp
  · by_cases hn : n = 0 <;> simp [hS, hn]

theorem killedMult_zero_eq (n : ℕ) :
    (delayedBranch.killedRegion {0}).mult n (0 : Fin 2) = Finsupp.single (n + 1) 1 := by
  ext S
  rw [killedMult_zero, Finsupp.single_apply]
  simp [eq_comm]

theorem killedMult_one_eq (n : ℕ) :
    (delayedBranch.killedRegion {0}).mult n (1 : Fin 2) = 0 := by
  ext S
  exact killedMult_one n S

theorem generatingMap_killedRegion_zero {tx : ℝ} (htx : 0 ≤ tx) (f : ℕ → ℝ≥0∞) :
    (delayedBranch.killedRegion {0}).generatingMap (law tx htx).rows f 0 =
      2⁻¹ * f 1 + 2⁻¹ := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_two, killedMult_zero_eq, killedMult_one_eq,
    rows_law, rows_law]
  simp [row, Finsupp.prod_single_index]

theorem generatingMap_killedRegion_of_ne {tx : ℝ} (htx : 0 ≤ tx) {n : ℕ} (hn : n ≠ 0)
    (f : ℕ → ℝ≥0∞) :
    (delayedBranch.killedRegion {0}).generatingMap (law tx htx).rows f n =
      ENNReal.ofReal (1 - stay tx n) + ENNReal.ofReal (stay tx n) * f (n + 1) := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_two, killedMult_zero_eq, killedMult_one_eq,
    rows_law, rows_law]
  simp [row, hn, Finsupp.prod_single_index, add_comm]

theorem refCount_killedRegion_le_one (n : ℕ) (p : Fin 2) :
    (delayedBranch.killedRegion {0}).refCount (R := n) p ≤ 1 := by
  rw [refCount]
  fin_cases p
  · change ((delayedBranch.killedRegion {0}).mult n (0 : Fin 2)).degree ≤ 1
    rw [killedMult_zero_eq, Finsupp.degree_single]
  · change ((delayedBranch.killedRegion {0}).mult n (1 : Fin 2)).degree ≤ 1
    rw [killedMult_one_eq]
    simp

/-- The pieces of the killed region at `{o}` from `C_j`, `j ≥ 1`, finish under the delayed branching
law at `tx > 0`. -/
theorem tsum_derivMass_killedRegion {tx : ℝ} (htx : 0 < tx) {j : ℕ} (hj : j ≠ 0) :
    ∑' τ : (delayedBranch.killedRegion {0}).Derivation j,
        (delayedBranch.killedRegion {0}).derivMass (law tx htx.le).rows τ = 1 :=
  InlinedSizeTailWitness.tsum_derivMass_chain htx
    (fun _ hj => generatingMap_killedRegion_of_ne htx.le (by omega))
    (fun j _ => refCount_killedRegion_le_one j) j (by omega)

/-- **The row mass of the blocks at `o` under the delayed branching law is one** at `tx > 0`. -/
theorem rowMass_law {tx : ℝ} (htx : 0 < tx) :
    delayedBranch.rowMass (law tx htx.le).rows {0} 0 = 1 := by
  have h := tsum_derivMass_eq_generatingMap (G := delayedBranch.killedRegion {0})
    (law tx htx.le).rows 0
  rw [generatingMap_killedRegion_zero, tsum_derivMass_killedRegion htx one_ne_zero, mul_one,
    ENNReal.inv_two_add_inv_two] at h
  exact h

/-- **The height-truncated mass along the chain**: on a skeleton on `ℕ` whose rules `j ≥ 1` have the
tree system `f ↦ (1 - (j/(j+1))^tx) + (j/(j+1))^tx · f(j + 1)`, the mass of the derivations from `j`
of height at most `n` is `1 - (j/(j + n))^tx`, for `j ≥ 1` and an exponent `tx ≥ 0`. -/
theorem iterate_generatingMap_chain {H : CountableSkeleton ℕ} {Q : ∀ R, H.Production R → ℝ≥0∞}
    {tx : ℝ} (htx : 0 ≤ tx)
    (hstep : ∀ j, 1 ≤ j → ∀ f : ℕ → ℝ≥0∞, H.generatingMap Q f j =
      ENNReal.ofReal (1 - stay tx j) + ENNReal.ofReal (stay tx j) * f (j + 1)) (n : ℕ) :
    ∀ j, 1 ≤ j → (H.generatingMap Q)^[n] 0 j =
      ENNReal.ofReal (1 - ((j : ℝ) / (j + n)) ^ tx) := by
  induction n with
  | zero =>
    intro j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    simp [div_self hj'.ne']
  | succ n ih =>
    intro j hj
    rw [Function.iterate_succ_apply', hstep j hj, ih (j + 1) (by omega)]
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hq : ((((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + n)) ^ tx) ≤ 1 :=
      Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) htx
    rw [← ENNReal.ofReal_mul (stay_nonneg tx j),
      ← ENNReal.ofReal_add (by linarith [stay_le_one htx j]) (mul_nonneg (stay_nonneg tx j)
        (by linarith))]
    congr 1
    have hsq : stay tx j * (((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + n)) ^ tx =
        ((j : ℝ) / (j + (n + 1 : ℕ))) ^ tx := by
      rw [stay, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    linear_combination -hsq

/-- **The depth tail from the root above the chain** is `n^{-tx}/2` at every `n ≥ 1`: on a skeleton
as in `iterate_generatingMap_chain`, at `tx ≥ 0`, whose rule `0` stops with probability `1/2` and
starts the chain at `1` otherwise, and finishes. -/
theorem tsum_ite_lt_height_chain {H : CountableSkeleton ℕ} {Q : ∀ R, H.Production R → ℝ≥0∞}
    {tx : ℝ} (htx : 0 ≤ tx)
    (hstep : ∀ j, 1 ≤ j → ∀ f : ℕ → ℝ≥0∞, H.generatingMap Q f j =
      ENNReal.ofReal (1 - stay tx j) + ENNReal.ofReal (stay tx j) * f (j + 1))
    (hzero : ∀ f : ℕ → ℝ≥0∞, H.generatingMap Q f 0 = 2⁻¹ * f 1 + 2⁻¹)
    (htot : ∑' τ : H.Derivation 0, H.derivMass Q τ = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑' τ : H.Derivation 0, (if n < τ.height then H.derivMass Q τ else 0) =
      ENNReal.ofReal ((n : ℝ) ^ (-tx) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : ((k + 1 : ℕ) : ℝ) ^ (-tx) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by push_cast; linarith [k.cast_nonneg (α := ℝ)])
      (by linarith)
  have hle : ∑' τ : H.Derivation 0, (if τ.height ≤ k + 1 then H.derivMass Q τ else 0) =
      ENNReal.ofReal (1 - ((k + 1 : ℕ) : ℝ) ^ (-tx) / 2) := by
    rw [tsum_ite_height_le_derivMass, Function.iterate_succ_apply', hzero,
      iterate_generatingMap_chain htx hstep k 1 le_rfl]
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp
    have hx : (((1 : ℕ) : ℝ) / ((1 : ℕ) + k)) ^ tx = ((k + 1 : ℕ) : ℝ) ^ (-tx) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
      congr 1
      push_cast
      rw [one_div, add_comm]
    rw [hx, h2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by nlinarith) (by norm_num)]
    congr 1
    ring
  have hadd : ∑' τ : H.Derivation 0, (if τ.height ≤ k + 1 then H.derivMass Q τ else 0) +
      ∑' τ : H.Derivation 0, (if k + 1 < τ.height then H.derivMass Q τ else 0) = 1 := by
    rw [← ENNReal.tsum_add, ← htot]
    refine tsum_congr fun τ => ?_
    by_cases h : τ.height ≤ k + 1
    · rw [if_pos h, if_neg (not_lt.2 h), add_zero]
    · rw [if_neg h, if_pos (not_le.1 h), zero_add]
  rw [hle, add_comm] at hadd
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hadd, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1
  ring

/-- **The height tail of the blocks at `o`** is `n^{-tx}/2` at every `n ≥ 1`, under the delayed
branching law at an exponent `tx > 0`. -/
theorem tsum_ite_lt_height {tx : ℝ} (htx : 0 < tx) {n : ℕ} (hn : 1 ≤ n) :
    ∑' blk : delayedBranch.Block {0} 0, (if n < Derivation.height blk then
      delayedBranch.blockLaw (law tx htx.le).rows {0} 0 blk else 0) =
      ENNReal.ofReal ((n : ℝ) ^ (-tx) / 2) :=
  tsum_ite_lt_height_chain (H := delayedBranch.killedRegion {0}) htx.le
    (fun _ hj => generatingMap_killedRegion_of_ne htx.le (by omega))
    (generatingMap_killedRegion_zero htx.le) (rowMass_law htx) hn

theorem sup_fin_of_eq_one {n : ℕ} (h : n = 1) (f : Fin n → ℕ) :
    Finset.univ.sup f = f ⟨0, by omega⟩ := by
  subst h
  simp

/-- On the delayed branching grammar cut at `o`, the piece whose root passes on is one node above
the piece of its child: its height and each of its delays are one more. -/
theorem height_blockDelays_node_zero (n : ℕ)
    (ch : ∀ S, Fin ((delayedBranch.killedRegion {0}).mult n (0 : Fin 2) S) →
      delayedBranch.Block {0} S) :
    ∃ c : delayedBranch.Block {0} (n + 1),
      Derivation.height (G := delayedBranch.killedRegion {0}) (.node (0 : Fin 2) ch) =
        Derivation.height c + 1 ∧
      delayedBranch.blockDelays {0} (.node (0 : Fin 2) ch) =
        (delayedBranch.blockDelays {0} c).map (· + 1) ∧
      ∃ i, c = ch (n + 1) i := by
  classical
  have h1 : (delayedBranch.killedRegion {0}).mult n (0 : Fin 2) (n + 1) = 1 := by
    rw [killedMult_zero, if_pos rfl]
  have hsupp : ((delayedBranch.killedRegion {0}).mult n (0 : Fin 2)).support = {n + 1} := by
    rw [killedMult_zero_eq, Finsupp.support_single _ one_ne_zero]
  refine ⟨ch (n + 1) ⟨0, by omega⟩, ?_, ?_, _, rfl⟩
  · rw [Derivation.height_node, hsupp, Finset.sup_singleton, sup_fin_of_eq_one h1]
  · rw [blockDelays_node, hsupp, Finset.sum_singleton, Finset.sum_of_card_one h1]
    have : ∀ _ : DecidablePred (· ∈ ({0} : Set ℕ)),
        (delayedBranch.mult n (0 : Fin 2)).filter (· ∈ ({0} : Set ℕ)) = 0 := fun _ => by
      simp [Finsupp.filter_single_of_neg]
    rw [this]
    simp

/-- On the delayed branching grammar cut at `o`, the piece whose root stops or branches is one node,
with no delay at `o` and two delays of one at `C_k`, `k ≥ 1`. -/
theorem height_blockDelays_node_one (n : ℕ)
    (ch : ∀ S, Fin ((delayedBranch.killedRegion {0}).mult n (1 : Fin 2) S) →
      delayedBranch.Block {0} S) :
    Derivation.height (G := delayedBranch.killedRegion {0}) (.node (1 : Fin 2) ch) = 1 ∧
      delayedBranch.blockDelays {0} (.node (1 : Fin 2) ch) = if n = 0 then 0 else {1, 1} := by
  classical
  have hsupp : ((delayedBranch.killedRegion {0}).mult n (1 : Fin 2)).support = ∅ := by
    rw [killedMult_one_eq, Finsupp.support_zero]
  constructor
  · rw [Derivation.height_node, hsupp]
    simp
  · rw [blockDelays_node, hsupp, Finset.sum_empty, add_zero]
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn]
      have : ∀ _ : DecidablePred (· ∈ ({0} : Set ℕ)),
          (delayedBranch.mult n (1 : Fin 2)).filter (· ∈ ({0} : Set ℕ)) =
            Finsupp.single 0 2 := fun _ => by
        simp [hn, Finsupp.filter_single_of_pos]
      rw [this, Finsupp.degree_single]
      rfl

/-- **The delays of a piece from `C_j`**, `j ≥ 1`, on the delayed branching grammar cut at `o`: two
`o`-leaves, both at the depth of its height. -/
theorem blockDelays_of_ne : ∀ {j : ℕ} (blk : delayedBranch.Block {0} j), j ≠ 0 →
    delayedBranch.blockDelays {0} blk = {Derivation.height blk, Derivation.height blk} := by
  intro j blk
  induction blk with
  | @node n p ch ih =>
    intro hn
    fin_cases p
    · obtain ⟨c, h1, h2, i, rfl⟩ := height_blockDelays_node_zero n ch
      refine h2.trans ?_
      rw [ih _ _ n.succ_ne_zero]
      refine Eq.trans ?_ (congrArg (fun k : ℕ => ({k, k} : Multiset ℕ)) h1.symm)
      simp
    · obtain ⟨h1, h2⟩ := height_blockDelays_node_one n ch
      refine h2.trans ?_
      rw [if_neg hn]
      exact (congrArg (fun k : ℕ => ({k, k} : Multiset ℕ)) h1).symm

/-- **The delays of a block at `o`** on the delayed branching grammar: none for the one-node block,
and otherwise two `o`-leaves, both at the depth of its height. -/
theorem blockDelays_zero (blk : delayedBranch.Block {0} 0) :
    delayedBranch.blockDelays {0} blk =
      if 1 < Derivation.height blk then {Derivation.height blk, Derivation.height blk} else 0 := by
  cases blk with
  | node p ch =>
    fin_cases p
    · obtain ⟨c, h1, h2, -⟩ := height_blockDelays_node_zero 0 ch
      refine h2.trans ?_
      rw [blockDelays_of_ne c one_ne_zero]
      refine Eq.trans ?_ (congrArg (fun k : ℕ => if 1 < k then ({k, k} : Multiset ℕ) else 0)
        h1.symm)
      have : 1 < Derivation.height c + 1 := by have := Derivation.one_le_height c; omega
      simp only [if_pos this]
      simp
    · obtain ⟨h1, h2⟩ := height_blockDelays_node_one 0 ch
      refine h2.trans ?_
      exact (congrArg (fun k : ℕ => if 1 < k then ({k, k} : Multiset ℕ) else 0) h1).symm

theorem blockMult_zero (blk : delayedBranch.Block {0} 0) :
    delayedBranch.blockMult {0} blk 0 = if 1 < Derivation.height blk then 2 else 0 := by
  rw [← card_blockDelays_singleton, blockDelays_zero]
  split_ifs <;> simp

theorem countP_pair (k n : ℕ) : ({k, k} : Multiset ℕ).countP (n ≤ ·) = if n ≤ k then 2 else 0 := by
  rw [Multiset.insert_eq_cons, ← Multiset.cons_zero k, Multiset.countP_cons, Multiset.countP_cons,
    Multiset.countP_zero]
  split_ifs <;> rfl

/-- The mass of the blocks with `o`-leaves under the delayed branching law at `tx > 0` is one half.
-/
theorem tsum_ite_one_lt_height {tx : ℝ} (htx : 0 < tx) :
    ∑' blk : delayedBranch.Block {0} 0, (if 1 < Derivation.height blk then
      delayedBranch.blockLaw (law tx htx.le).rows {0} 0 blk else 0) = 2⁻¹ := by
  rw [tsum_ite_lt_height htx le_rfl, Nat.cast_one, Real.one_rpow,
    ENNReal.ofReal_div_of_pos two_pos]
  simp

/-- **The mean number of `o`-leaves of a block is one** under the delayed branching law at `tx > 0`.
-/
theorem tsum_blockLaw_mul_blockMult {tx : ℝ} (htx : 0 < tx) :
    ∑' blk : delayedBranch.Block {0} 0, delayedBranch.blockLaw (law tx htx.le).rows {0} 0 blk *
      (delayedBranch.blockMult {0} blk 0 : ℝ≥0∞) = 1 := by
  rw [← ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ← tsum_ite_one_lt_height htx,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun blk => ?_
  rw [blockMult_zero]
  split_ifs <;> simp

/-- **The second factorial moment of the number of `o`-leaves of a block is one** under the delayed
branching law at `tx > 0`. -/
theorem tsum_blockLaw_mul_factorial {tx : ℝ} (htx : 0 < tx) :
    ∑' blk : delayedBranch.Block {0} 0, delayedBranch.blockLaw (law tx htx.le).rows {0} 0 blk *
      ((delayedBranch.blockMult {0} blk 0 * (delayedBranch.blockMult {0} blk 0 - 1) : ℕ) :
        ℝ≥0∞) = (1 : ℝ≥0) := by
  rw [ENNReal.coe_one, ← tsum_blockLaw_mul_blockMult htx]
  refine tsum_congr fun blk => ?_
  rw [blockMult_zero]
  split_ifs <;> simp

/-- **The mean delay** of the blocks at `o` is `1 + Σ_{n ≥ 1} n^{-tx}` under the delayed branching
law at `tx > 0`. -/
theorem tsum_blockLaw_mul_sum_blockDelays {tx : ℝ} (htx : 0 < tx) :
    ∑' blk : delayedBranch.Block {0} 0, delayedBranch.blockLaw (law tx htx.le).rows {0} 0 blk *
      ((delayedBranch.blockDelays {0} blk).sum : ℝ≥0∞) =
      1 + ∑' n : ℕ, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-tx)) := by
  set w := delayedBranch.blockLaw (law tx htx.le).rows {0} 0 with hw
  have hpt : ∀ blk : delayedBranch.Block {0} 0,
      w blk * ((delayedBranch.blockDelays {0} blk).sum : ℝ≥0∞) =
        (if 1 < Derivation.height blk then w blk else 0) * 2 +
          2 * ∑' n : ℕ, if n + 1 < Derivation.height blk then w blk else 0 := by
    intro blk
    have hcount : ∑' n : ℕ, (if n + 1 < Derivation.height blk then w blk else 0) =
        ((Derivation.height blk - 1 : ℕ) : ℝ≥0∞) * w blk := by
      rw [tsum_eq_sum (s := Finset.range (Derivation.height blk - 1)) fun n hn => if_neg (by
        rw [Finset.mem_range] at hn; omega), Finset.sum_congr rfl fun n hn => if_pos (by
        rw [Finset.mem_range] at hn; omega), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hcount, blockDelays_zero]
    have := Derivation.one_le_height blk
    split_ifs with h
    · obtain ⟨k, hk⟩ : ∃ k, Derivation.height blk = k + 1 := ⟨Derivation.height blk - 1, by omega⟩
      rw [hk]
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
        Nat.add_sub_cancel]
      push_cast
      ring
    · have : Derivation.height blk - 1 = 0 := by omega
      rw [this]
      simp
  rw [tsum_congr hpt, ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
    tsum_ite_one_lt_height htx, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  rw [tsum_ite_lt_height htx (Nat.le_add_left 1 n), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul two_pos.le]
  congr 1
  ring

/-- The series of the mean delay at `tx > 1`, a finite real. -/
theorem tsum_ofReal_rpow_neg {tx : ℝ} (h1 : 1 < tx) :
    1 + ∑' n : ℕ, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-tx)) =
      ((1 + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-tx)).toNNReal : ℝ≥0∞) := by
  have hs : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-tx) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  have h0 : ∀ n : ℕ, 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-tx) := fun n => by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (tsum_nonneg h0), ENNReal.ofReal]

/-- **No finite limit at `0 < tx < 2`**: under the delayed branching law, from `o`,
`n · Q_o(a node at depth n) → ∞`, although at `1 < tx < 2` the mean delay `1 + Σ n^{-tx}`
(`CountableSkeleton.DelayedBranchWitness.tsum_blockLaw_mul_sum_blockDelays`) is finite. -/
theorem tendsto_mul_one_sub_heightMass_atTop {tx : ℝ} (htx : 0 < tx) (h2 : tx < 2) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (1 - (delayedBranch.heightMass (law tx htx.le).rows n 0).toReal)) atTop atTop := by
  refine tendsto_mul_one_sub_heightMass_atTop_of_heavy_height (law tx htx.le) 0 (rowMass_law htx)
    (tsum_blockLaw_mul_blockMult htx) one_ne_zero (tsum_blockLaw_mul_factorial htx) (K := 2)
    (fun blk => by rw [blockMult_zero]; split_ifs <;> simp) ?_
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 - tx) / 2) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos
  refine (ENNReal.tendsto_ofReal_atTop.comp hr).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [tsum_ite_lt_height htx hn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hn0.le,
    ← ENNReal.ofReal_mul (by positivity), Function.comp_apply]
  congr 1
  rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_two]
  ring

/-- **The limit at `tx > 2`** under the delayed branching law:
`n · Q_o(a node at depth n) → 2 · (1 + Σ_{n ≥ 1} n^{-tx})`, twice the mean delay. -/
theorem tendsto_mul_one_sub_heightMass {tx : ℝ} (h2 : 2 < tx) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (1 - (delayedBranch.heightMass (law tx (by linarith)).rows n 0).toReal)) atTop
      (𝓝 (2 * (1 + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-tx)))) := by
  have htx : 0 < tx := by linarith
  have hr : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) ^ (-tx))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => 4 * (n : ℝ) ^ (-(tx - 2))) atTop (𝓝 (4 * 0)) :=
      ((tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul 4
    rw [mul_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h3
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    rw [show -(tx - 2) = 2 + -tx by ring, Real.rpow_add hn0, Real.rpow_two, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    push_cast
    nlinarith
  have hheight : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ 2 * ∑' blk : delayedBranch.Block {0} 0,
      if n ≤ Derivation.height blk then delayedBranch.blockLaw (law tx htx.le).rows {0} 0 blk
        else 0) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have := (ENNReal.tendsto_ofReal (hr.div_const 2))
    rw [zero_div, ENNReal.ofReal_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Nat.add_one_le_iff]
    rw [tsum_ite_lt_height htx hn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hdelay : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ 2 * ∑' blk : delayedBranch.Block {0} 0,
      delayedBranch.blockLaw (law tx htx.le).rows {0} 0 blk *
        ((delayedBranch.blockDelays {0} blk).countP (n ≤ ·) : ℝ≥0∞)) atTop (𝓝 0) := by
    have h3 := ENNReal.Tendsto.const_mul (a := 2) hheight (Or.inr ENNReal.ofNat_ne_top)
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [mul_left_comm, ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun blk => ?_
    rw [blockDelays_zero]
    by_cases h : n ≤ Derivation.height blk
    · rw [if_pos h, if_pos (by omega), countP_pair, if_pos h, Nat.cast_ofNat, mul_comm]
    · rw [if_neg h, mul_zero]
      split_ifs
      · rw [countP_pair, if_neg h, Nat.cast_zero, mul_zero]
      · simp
  have hs : 0 ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-tx) := tsum_nonneg fun n => by positivity
  have := (tendsto_mul_one_sub_heightMass_of_blockLaw (law tx htx.le) 0 (rowMass_law htx)
    (tsum_blockLaw_mul_blockMult htx) one_ne_zero (tsum_blockLaw_mul_factorial htx)
    ((tsum_blockLaw_mul_sum_blockDelays htx).trans (tsum_ofReal_rpow_neg (by linarith)))
    hheight hdelay).2
  rwa [NNReal.coe_one, div_one, Real.coe_toNNReal _ (by linarith)] at this

end DelayedBranchWitness

end CountableSkeleton

end PricedGrammars

end
