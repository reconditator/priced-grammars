/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Witness.CriticalPairWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Combinatorics.BinaryTreeCount
import PricedGrammars.Classical.Combinatorics.CatalanTail
import PricedGrammars.Countable.CoreRuleOneNodeBlocks
import PricedGrammars.Countable.SizeTruncatedMass

/-!
# One inlined row, two size laws

Two grammars inline onto the rule `o` to the same critical binary row, yet their size tails need not
agree. The first is `o → ⟨o⟩⟨o⟩ | a` at `(1/2, 1/2)`. The second is `o → ⟨o⟩⟨o⟩ | ⟨R_1⟩` at
`(1/2, 1/2)` with the chain `R_n → a | ⟨R_{n+1}⟩` at `(1 − (n/(n + 1))^α, (n/(n + 1))^α)`, so that
the chain from `R_1` passes `R_n` with probability `n^{−α}`. At `{o}` both put block law `1/2` on
the empty reference multiset and `1/2` on two references to `o`. The first has the Catalan size law,
`P(|τ| > n) = binom(2m, m)/4^m ≤ 1/√(n + 1)` at `m = ⌊(n + 1)/2⌋`; the second has
`P(|τ| > n) ≥ n^{−α/2}` at every `α > 0` and `n ≥ 1`. At `α < 1` no constant multiple of the first
tail bounds the second: the size tail is not a reading of the inlined row.

## Main definitions

* `CountableSkeleton.InlinedSizeTailWitness.branchHalt`,
  `CountableSkeleton.InlinedSizeTailWitness.branchHaltLaw` — `o → ⟨o⟩⟨o⟩ | a` at `(1/2, 1/2)`,
  the countable form of `CriticalPair.branchOrHalt` at `CriticalPair.branchOrHaltLaw`.
* `CountableSkeleton.InlinedSizeTailWitness.ofTree`,
  `CountableSkeleton.InlinedSizeTailWitness.treeEquiv` — its derivations are the binary trees.
* `CountableSkeleton.InlinedSizeTailWitness.branchChain` — the grammar with the chain block, on
  `ℕ` (`0` is `o`, `n ≥ 1` is `R_n`).
* `CountableSkeleton.InlinedSizeTailWitness.stay`,
  `CountableSkeleton.InlinedSizeTailWitness.branchChainRow`,
  `CountableSkeleton.InlinedSizeTailWitness.branchChainLaw` — its law at an exponent `α ≥ 0`.

## Main results

* `CountableSkeleton.InlinedSizeTailWitness.tsum_blockLaw_branchHalt`,
  `CountableSkeleton.InlinedSizeTailWitness.tsum_blockLaw_branchChain` — one inlined row: the block
  law at `{o}` summed over the blocks of a given reference multiset is `1/2` at two references to
  `o`, `1/2` at the empty reference multiset and `0` at every other reference multiset (the second
  at `α > 0`).
* `CountableSkeleton.InlinedSizeTailWitness.tsum_ite_nodeCount_eq_branchHalt` — the Catalan size
  law `P(|τ| = 2k + 1) = C_k/2^{2k+1}` of the first grammar;
  `CountableSkeleton.InlinedSizeTailWitness.tsum_derivMass_branchHalt` — its law finishes.
* `CountableSkeleton.InlinedSizeTailWitness.tsum_ite_lt_nodeCount_branchHalt`,
  `CountableSkeleton.InlinedSizeTailWitness.tail_branchHalt_le` — its size tail is
  `binom(2m, m)/4^m` at `m = ⌊(n + 1)/2⌋`, at most `1/√(n + 1)`.
* `CountableSkeleton.InlinedSizeTailWitness.productive_branchChain`,
  `CountableSkeleton.InlinedSizeTailWitness.isPositiveLaw_branchChainLaw`,
  `CountableSkeleton.InlinedSizeTailWitness.isFinishing_branchChainLaw` — the second grammar is
  productive, its law is strictly positive and finishes at `α > 0`.
* `CountableSkeleton.InlinedSizeTailWitness.inv_rpow_le_sq_tail_branchChain`,
  `CountableSkeleton.InlinedSizeTailWitness.rpow_le_tail_branchChain` — its size tail from `o`
  satisfies `P(|τ| > n)² ≥ n^{−α}`, so `P(|τ| > n) ≥ n^{−α/2}`, at every `α > 0` and `n ≥ 1`.
* `CountableSkeleton.InlinedSizeTailWitness.not_exists_tail_branchChain_le_mul_tail_branchHalt` —
  at `0 < α < 1` there is no constant `C` with `P_2(|τ| > n) ≤ C·P_1(|τ| > n)` for every `n`.

## Modeling decisions

* The size of a derivation is its node count, and `P(|τ| > n)` is the mass
  `Σ_{|τ| > n} mass(τ)` of the finite derivations with more than `n` nodes, read in `ℝ` through
  `ENNReal.toReal`, as in `CountableSkeleton.tendsto_mul_tsum_derivMass_nodeCount_tail`. Both laws
  finish (`tsum_derivMass_branchHalt`, `isFinishing_branchChainLaw`), so this equals one minus the
  mass of the derivations with at most `n` nodes: counting infinite derivations as larger than
  every `n` gives the same tail.
* Both laws are given as proper laws, read as they stand; the first is the law
  `CriticalPair.branchOrHaltLaw` through `Skeleton.toProperLaw`. The second is given for every
  `α ≥ 0`; positivity, finishing and the tail bounds take `α > 0`.
* "One inlined row" is stated through the block law at `{o}` summed over the blocks of each
  reference multiset, not as an equality of inlined grammars: the two grammars have different rule
  and block types.
* The chain recursion is proved once for any skeleton on `ℕ` whose rules `j ≥ 1` have linear
  productions and the chain's tree system (`tsum_ite_nodeCount_le_chain`), and applied to the
  grammar and to its killed region at `{o}`.

## Scope

A witness: two grammars, the second for each `α`. The tail of the first is exact; the bound
`1/√(n + 1)` is one-sided and not sharp, and its asymptotic constant is not proved. For the second
only the lower bound `n^{−α/2}` is proved, at every `α > 0`; at `α ≥ 1` it is of no larger order
than the first grammar's `1/√(n + 1)` and separates nothing. No upper bound, no two-sided
asymptotic, and none of the decimal constants of the size tails at other exponents is proved.
Whether a finite mean block size gives the tail `√(2𝔼|blk|/(πσ²))·n^{−1/2}` is not addressed.

## Tags

witness, inlining, core rule set, size tail, Catalan, heavy tail, chain
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InlinedSizeTailWitness

open CriticalPair

/-- The grammar `o → ⟨o⟩⟨o⟩ | a` as a countable skeleton on `Unit`. -/
abbrev branchHalt : CountableSkeleton Unit := branchOrHalt.toCountableSkeleton

/-- The law `(1/2, 1/2)` of `o → ⟨o⟩⟨o⟩ | a` on the countable skeleton. -/
abbrev branchHaltLaw : branchHalt.ProperLaw :=
  branchOrHalt.toProperLaw branchOrHaltLaw isProperLaw_branchOrHaltLaw

theorem branchHalt_mult_zero (S : Unit) : branchHalt.mult () 0 S = 2 := rfl

theorem branchHalt_mult_one (S : Unit) : branchHalt.mult () 1 S = 0 := rfl

/-- The derivation of `o → ⟨o⟩⟨o⟩ | a` with the shape of a binary tree: an internal node applies
`o → ⟨o⟩⟨o⟩`, a leaf applies `o → a`. -/
def ofTree : BinaryTree Unit → branchHalt.Derivation ()
  | .nil => .node 1 fun S i => (Fin.cast (branchHalt_mult_one S) i).elim0
  | .node _ l r => .node 0 fun ⟨⟩ i => if i.val = 0 then ofTree l else ofTree r

theorem branchHalt_support_zero : (branchHalt.mult () 0).support = {()} := by
  ext S
  simp

theorem branchHalt_support_one : (branchHalt.mult () 1).support = ∅ := by
  ext S
  simp

/-- A binary tree with `k` internal nodes gives a derivation with `2k + 1` nodes. -/
theorem nodeCount_ofTree (t : BinaryTree Unit) : (ofTree t).nodeCount = 2 * t.numNodes + 1 := by
  induction t with
  | nil => rw [ofTree, Derivation.nodeCount_node, branchHalt_support_one]; rfl
  | node _ l r hl hr =>
    rw [ofTree, Derivation.nodeCount_node, branchHalt_support_zero, Finset.sum_singleton]
    erw [Fin.sum_univ_two]
    simp [hl, hr]
    ring

theorem rows_branchHaltLaw (p : branchHalt.Production ()) :
    branchHaltLaw.rows () p = ENNReal.ofReal (1 / 2) := by
  rw [Skeleton.rows_toProperLaw]

/-- A binary tree with `k` internal nodes gives a derivation of `o → ⟨o⟩⟨o⟩ | a` of mass
`2^{−(2k+1)}` at the law `(1/2, 1/2)`. -/
theorem derivMass_ofTree (t : BinaryTree Unit) :
    branchHalt.derivMass branchHaltLaw.rows (ofTree t) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * t.numNodes + 1)) := by
  induction t with
  | nil =>
    rw [ofTree, derivMass_node, branchHalt_support_one, Finset.prod_empty, rows_branchHaltLaw]
    simp
  | node _ l r hl hr =>
    rw [ofTree, derivMass_node, branchHalt_support_zero, Finset.prod_singleton,
      rows_branchHaltLaw]
    erw [Fin.prod_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false, hl, hr,
      BinaryTree.numNodes]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

theorem ofTree_injective : Function.Injective ofTree := by
  intro t₁
  induction t₁ with
  | nil =>
    intro t₂ h
    cases t₂ with
    | nil => rfl
    | node _ l r =>
      simp only [ofTree, Derivation.node.injEq] at h
      exact absurd h.1 (by decide)
  | node _ l₁ r₁ hl hr =>
    intro t₂ h
    cases t₂ with
    | nil =>
      simp only [ofTree, Derivation.node.injEq] at h
      exact absurd h.1 (by decide)
    | node _ l₂ r₂ =>
      simp only [ofTree, Derivation.node.injEq, true_and, heq_eq_eq] at h
      have h0 := congrFun (congrFun h ()) ⟨0, by decide⟩
      have h1 := congrFun (congrFun h ()) ⟨1, by decide⟩
      simp only at h0 h1
      rw [hl h0, hr h1]

theorem exists_ofTree_eq : ∀ {R : Unit} (τ : branchHalt.Derivation R), ∃ t, ofTree t = τ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    fin_cases p
    · obtain ⟨l, hl⟩ := ih () ⟨0, Nat.zero_lt_two⟩
      obtain ⟨r, hr⟩ := ih () ⟨1, Nat.one_lt_two⟩
      refine ⟨.node () l r, ?_⟩
      simp only [ofTree]
      congr 1
      funext S i
      cases S
      obtain ⟨_ | _ | k, hk⟩ := i
      · exact hl
      · exact hr
      · exact absurd hk (by simp)
    · refine ⟨.nil, ?_⟩
      simp only [ofTree]
      congr 1
      funext S i
      exact (Fin.cast (branchHalt_mult_one S) i).elim0

theorem ofTree_surjective : Function.Surjective ofTree := fun τ => exists_ofTree_eq τ

/-- **The derivations of `o → ⟨o⟩⟨o⟩ | a` are the binary trees**: an internal node applies
`o → ⟨o⟩⟨o⟩`, a leaf applies `o → a`. -/
def treeEquiv : BinaryTree Unit ≃ branchHalt.Derivation () :=
  Equiv.ofBijective ofTree ⟨ofTree_injective, ofTree_surjective⟩

theorem treeEquiv_apply (t : BinaryTree Unit) : treeEquiv t = ofTree t := rfl

/-- **Every derivation of `o → ⟨o⟩⟨o⟩ | a` has odd size.** -/
theorem odd_nodeCount_branchHalt (τ : branchHalt.Derivation ()) : Odd τ.nodeCount := by
  obtain ⟨t, rfl⟩ := ofTree_surjective τ
  rw [nodeCount_ofTree]
  exact odd_two_mul_add_one _

/-- **The size law of `o → ⟨o⟩⟨o⟩ | a` at `(1/2, 1/2)` is the Catalan law**:
`P(|τ| = 2k + 1) = C_k/2^{2k+1}`. -/
theorem tsum_ite_nodeCount_eq_branchHalt (k : ℕ) :
    ∑' τ : branchHalt.Derivation (),
        (if τ.nodeCount = 2 * k + 1 then branchHalt.derivMass branchHaltLaw.rows τ else 0) =
      ENNReal.ofReal (catalan k / 2 ^ (2 * k + 1)) := by
  rw [← treeEquiv.tsum_eq]
  simp only [treeEquiv_apply, nodeCount_ofTree, derivMass_ofTree]
  rw [tsum_congr (g := fun t : BinaryTree Unit =>
    if t.numNodes = k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * k + 1)) else 0) fun t => by
      by_cases h : t.numNodes = k
      · rw [if_pos (by omega), if_pos h, h]
      · rw [if_neg (by omega), if_neg h],
    BinaryTree.tsum_ite_numNodes_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [one_div_pow]
  ring

/-- The mass of the derivations of `o → ⟨o⟩⟨o⟩ | a` with at most `n` nodes is
`1 − binom(2m, m)/4^m` at `m = ⌊(n + 1)/2⌋`. -/
theorem tsum_ite_nodeCount_le_branchHalt (n : ℕ) :
    ∑' τ : branchHalt.Derivation (),
        (if τ.nodeCount ≤ n then branchHalt.derivMass branchHaltLaw.rows τ else 0) =
      ENNReal.ofReal (1 - ((n + 1) / 2).centralBinom / 4 ^ ((n + 1) / 2)) := by
  set M := (n + 1) / 2
  rw [← treeEquiv.tsum_eq]
  simp only [treeEquiv_apply, nodeCount_ofTree, derivMass_ofTree]
  rw [tsum_congr (g := fun t : BinaryTree Unit => ∑ k ∈ range M,
      if t.numNodes = k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * k + 1)) else 0) fun t => by
      rw [Finset.sum_ite_eq]
      by_cases h : t.numNodes < M
      · rw [if_pos (by omega), if_pos (Finset.mem_range.2 h)]
      · rw [if_neg (by omega), if_neg (by simpa using h)],
    Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [BinaryTree.tsum_ite_numNodes_eq]
  rw [Finset.sum_congr rfl fun k _ => by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)],
    ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  congr 1
  have h := sum_range_catalan_div_four_pow M
  have e : ∀ k : ℕ, (catalan k : ℝ) * (1 / 2) ^ (2 * k + 1) = (catalan k : ℝ) / 4 ^ k / 2 := by
    intro k
    rw [pow_succ, pow_mul]
    norm_num
    rw [one_div_pow]
    ring
  simp only [e, ← Finset.sum_div, h]
  ring

/-- **The law `(1/2, 1/2)` of `o → ⟨o⟩⟨o⟩ | a` finishes**: the finite derivations carry mass
one. -/
theorem tsum_derivMass_branchHalt :
    ∑' τ : branchHalt.Derivation (), branchHalt.derivMass branchHaltLaw.rows τ = 1 := by
  refine le_antisymm (tsum_derivMass_le_one branchHaltLaw ()) ?_
  have hs : ∀ m : ℕ, ENNReal.ofReal (1 - m.centralBinom / 4 ^ m) ≤
      ∑' τ : branchHalt.Derivation (), branchHalt.derivMass branchHaltLaw.rows τ := by
    intro m
    have h := tsum_ite_nodeCount_le_branchHalt (2 * m)
    rw [show (2 * m + 1) / 2 = m by omega] at h
    rw [← h]
    exact ENNReal.tsum_le_tsum fun τ => by split_ifs <;> simp
  have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (1 - m.centralBinom / 4 ^ m)) atTop
      (𝓝 (ENNReal.ofReal (1 - 0))) :=
    ENNReal.tendsto_ofReal (tendsto_const_nhds.sub Nat.tendsto_centralBinom_div_four_pow)
  rw [sub_zero, ENNReal.ofReal_one] at ht
  exact le_of_tendsto' ht hs


/-- **The size tail of `o → ⟨o⟩⟨o⟩ | a` at `(1/2, 1/2)` in closed form**:
`P(|τ| > n) = binom(2m, m)/4^m` at `m = ⌊(n + 1)/2⌋`. -/
theorem tsum_ite_lt_nodeCount_branchHalt (n : ℕ) :
    ∑' τ : branchHalt.Derivation (),
        (if n < τ.nodeCount then branchHalt.derivMass branchHaltLaw.rows τ else 0) =
      ENNReal.ofReal (((n + 1) / 2).centralBinom / 4 ^ ((n + 1) / 2)) := by
  set M := (n + 1) / 2
  have h := tsum_ite_nodeCount_le_add_tsum_ite_lt_nodeCount (R := ())
    (branchHalt.derivMass branchHaltLaw.rows) n
  rw [tsum_derivMass_branchHalt, tsum_ite_nodeCount_le_branchHalt] at h
  have hu : (M.centralBinom : ℝ) / 4 ^ M ≤ 1 :=
    (Nat.centralBinom_div_four_pow_le M).trans
      (div_le_one_of_le₀ (Real.one_le_sqrt.2 (by linarith [M.cast_nonneg (α := ℝ)]))
        (Real.sqrt_nonneg _))
  rw [add_comm] at h
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1
  ring

/-- **The size tail of `o → ⟨o⟩⟨o⟩ | a` at `(1/2, 1/2)` is at most `1/√(n + 1)`.** -/
theorem tail_branchHalt_le (n : ℕ) :
    (∑' τ : branchHalt.Derivation (),
        (if n < τ.nodeCount then branchHalt.derivMass branchHaltLaw.rows τ else 0)).toReal ≤
      1 / √((n : ℝ) + 1) := by
  rw [tsum_ite_lt_nodeCount_branchHalt, ENNReal.toReal_ofReal (by positivity)]
  refine (Nat.centralBinom_div_four_pow_le _).trans
    (one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_))
  have : n ≤ 2 * ((n + 1) / 2) := by omega
  exact_mod_cast (by omega : n + 1 ≤ 2 * ((n + 1) / 2) + 1)

/-! ### The same row with a heavy chain block -/

/-- **The grammar with a chain block**: rule `0` is `o → ⟨o⟩⟨o⟩ | ⟨R_1⟩`, rule `n ≥ 1` is
`R_n → a | ⟨R_{n+1}⟩` (production `0` first). -/
abbrev branchChain : CountableSkeleton ℕ where
  Production _ := Fin 2
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n p := if n = 0 then (if p = 0 then Finsupp.single 0 2 else Finsupp.single 1 1)
    else (if p = 0 then 0 else Finsupp.single (n + 1) 1)

/-- The probability `(n/(n + 1))^α` that the chain passes from `R_n` to `R_{n+1}`. -/
def stay (α : ℝ) (n : ℕ) : ℝ := ((n : ℝ) / (n + 1)) ^ α

theorem stay_nonneg (α : ℝ) (n : ℕ) : 0 ≤ stay α n := by
  unfold stay
  positivity

theorem stay_le_one {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : stay α n ≤ 1 :=
  Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) hα

/-- The row of the chain grammar's law at a rule: `(1/2, 1/2)` at `o`, and
`(1 − (n/(n + 1))^α, (n/(n + 1))^α)` at `R_n`. -/
def branchChainRow (α : ℝ) (n : ℕ) (p : Fin 2) : ℝ≥0∞ :=
  if n = 0 then 2⁻¹ else if p = 0 then ENNReal.ofReal (1 - stay α n) else ENNReal.ofReal (stay α n)

/-- **The law of the chain grammar** at an exponent `α ≥ 0`: the chain from `R_1` passes `R_n`
with probability `n^{−α}`. -/
def branchChainLaw (α : ℝ) (hα : 0 ≤ α) : branchChain.ProperLaw where
  productionLaw n := PMF.ofFintype (branchChainRow α n) (by
    rw [Fin.sum_univ_two]
    unfold branchChainRow
    rcases eq_or_ne n 0 with rfl | h
    · simp only [if_true]
      exact ENNReal.inv_two_add_inv_two
    · rw [if_neg h, if_neg h, if_pos rfl, if_neg (by decide),
        ← ENNReal.ofReal_add (by linarith [stay_le_one hα n]) (stay_nonneg α n)]
      simp)

theorem rows_branchChainLaw {α : ℝ} (hα : 0 ≤ α) (n : ℕ) (p : Fin 2) :
    (branchChainLaw α hα).rows n p = branchChainRow α n p := rfl

/-- **The chain grammar is productive**: `R_n` stops with `a`, and `o` reaches `R_1`. -/
theorem productive_branchChain : branchChain.Productive := by
  have hR : ∀ n, n ≠ 0 → branchChain.IsProductive n := fun n hn =>
    .step (0 : Fin 2) fun S hS => by simp [hn] at hS
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · exact .step (1 : Fin 2) fun S hS => by
      have : S = 1 := by
        by_contra h
        simp [Ne.symm h] at hS
      exact this ▸ hR 1 one_ne_zero
  · exact hR n hn

/-- **The law of the chain grammar is strictly positive** at `α > 0`. -/
theorem isPositiveLaw_branchChainLaw {α : ℝ} (hα : 0 < α) :
    IsPositiveLaw (branchChainLaw α hα.le) := by
  intro n p
  change 0 < branchChainRow α n p
  unfold branchChainRow
  split_ifs with h hp
  · simp
  · refine ENNReal.ofReal_pos.2 (sub_pos.2 (Real.rpow_lt_one (by positivity) ?_ hα))
    exact (div_lt_one (by positivity)).2 (by linarith)
  · refine ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (div_pos ?_ (by positivity)) α)
    exact_mod_cast Nat.pos_of_ne_zero h

/-- **The size-truncated mass along the chain**: on any skeleton on `ℕ` whose rules `j ≥ 1` have
linear productions and the tree system `f ↦ (1 − (j/(j+1))^α) + (j/(j+1))^α·f(j + 1)`, the mass of
the derivations from `R_j` with at most `n` nodes is `1 − (j/(j + n))^α`, at `α ≥ 0`. -/
theorem tsum_ite_nodeCount_le_chain {H : CountableSkeleton ℕ} {Q : ∀ R, H.Production R → ℝ≥0∞}
    {α : ℝ} (hα : 0 ≤ α)
    (hstep : ∀ j, 1 ≤ j → ∀ f : ℕ → ℝ≥0∞, H.generatingMap Q f j =
      ENNReal.ofReal (1 - stay α j) + ENNReal.ofReal (stay α j) * f (j + 1))
    (hlin : ∀ j, 1 ≤ j → ∀ p : H.Production j, H.refCount p ≤ 1) (n : ℕ) :
    ∀ j, 1 ≤ j → ∑' τ : H.Derivation j, (if τ.nodeCount ≤ n then H.derivMass Q τ else 0) =
      ENNReal.ofReal (1 - ((j : ℝ) / (j + n)) ^ α) := by
  induction n with
  | zero =>
    intro j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [ENNReal.tsum_eq_zero.2 fun τ => if_neg (by have := τ.one_le_nodeCount; omega)]
    simp [div_self hj'.ne']
  | succ n ih =>
    intro j hj
    rw [tsum_ite_nodeCount_le_succ_eq_generatingMap Q n (hlin j hj), hstep j hj,
      ih (j + 1) (by omega)]
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hq : ((((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + n)) ^ α) ≤ 1 :=
      Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) hα
    rw [← ENNReal.ofReal_mul (stay_nonneg α j),
      ← ENNReal.ofReal_add (by linarith [stay_le_one hα j]) (mul_nonneg (stay_nonneg α j)
        (by linarith))]
    congr 1
    have hsq : stay α j * (((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) + n)) ^ α =
        ((j : ℝ) / (j + (n + 1 : ℕ))) ^ α := by
      rw [stay, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    linear_combination -hsq

/-- **The chain finishes**: on a skeleton as in `tsum_ite_nodeCount_le_chain`, at `α > 0`, the
finite derivations from `R_j`, `j ≥ 1`, carry mass one. -/
theorem tsum_derivMass_chain {H : CountableSkeleton ℕ} {Q : ∀ R, H.Production R → ℝ≥0∞}
    {α : ℝ} (hα : 0 < α)
    (hstep : ∀ j, 1 ≤ j → ∀ f : ℕ → ℝ≥0∞, H.generatingMap Q f j =
      ENNReal.ofReal (1 - stay α j) + ENNReal.ofReal (stay α j) * f (j + 1))
    (hlin : ∀ j, 1 ≤ j → ∀ p : H.Production j, H.refCount p ≤ 1) (j : ℕ) (hj : 1 ≤ j) :
    ∑' τ : H.Derivation j, H.derivMass Q τ = 1 := by
  rw [tsum_eq_iSup_tsum_ite_nodeCount_le]
  simp only [fun n => tsum_ite_nodeCount_le_chain hα.le hstep hlin n j hj]
  refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_one.2 ?_) ?_
  · linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ j / (j + n)) α]
  · have h0 : Tendsto (fun n : ℕ => (j : ℝ) / (j + n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun n : ℕ => ((j : ℝ) / (j + n)) ^ α) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto).comp h0
      rwa [Real.zero_rpow hα.ne'] at this
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - ((j : ℝ) / (j + n)) ^ α)) atTop
        (𝓝 (ENNReal.ofReal (1 - 0))) :=
      ENNReal.tendsto_ofReal (tendsto_const_nhds.sub h1)
    rw [sub_zero, ENNReal.ofReal_one] at h2
    exact le_of_tendsto' h2 fun n => le_iSup (fun n : ℕ =>
      ENNReal.ofReal (1 - ((j : ℝ) / (j + n)) ^ α)) n

theorem branchChain_mult_of_ne {n : ℕ} (hn : n ≠ 0) (p : Fin 2) :
    branchChain.mult n p = if p = 0 then 0 else Finsupp.single (n + 1) 1 := if_neg hn

theorem killedRegion_branchChain_mult_of_ne {n : ℕ} (hn : n ≠ 0) (p : Fin 2) :
    (branchChain.killedRegion {0}).mult n p = branchChain.mult n p := by
  ext S
  rw [killedRegion_mult_apply]
  split_ifs with hS
  · rw [Set.mem_singleton_iff] at hS
    subst hS
    rw [branchChain_mult_of_ne hn]
    split_ifs <;> simp
  · rfl

theorem generatingMap_branchChain_of_ne {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : n ≠ 0)
    (f : ℕ → ℝ≥0∞) :
    branchChain.generatingMap (branchChainLaw α hα).rows f n =
      ENNReal.ofReal (1 - stay α n) + ENNReal.ofReal (stay α n) * f (n + 1) := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_two, branchChain_mult_of_ne hn,
    branchChain_mult_of_ne hn, rows_branchChainLaw, rows_branchChainLaw]
  simp [branchChainRow, hn, Finsupp.prod_single_index]

theorem generatingMap_killedRegion_branchChain_of_ne {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : n ≠ 0)
    (f : ℕ → ℝ≥0∞) :
    (branchChain.killedRegion {0}).generatingMap (branchChainLaw α hα).rows f n =
      ENNReal.ofReal (1 - stay α n) + ENNReal.ofReal (stay α n) * f (n + 1) := by
  rw [← generatingMap_branchChain_of_ne hα hn, generatingMap_apply, generatingMap_apply]
  refine tsum_congr fun p => ?_
  rw [killedRegion_branchChain_mult_of_ne hn p]

theorem refCount_branchChain_le_one {n : ℕ} (hn : n ≠ 0) (p : Fin 2) :
    branchChain.refCount (R := n) p ≤ 1 := by
  rw [refCount, branchChain_mult_of_ne hn]
  split_ifs <;> simp [Finsupp.degree_single]

theorem refCount_killedRegion_branchChain_le_one {n : ℕ} (hn : n ≠ 0) (p : Fin 2) :
    (branchChain.killedRegion {0}).refCount (R := n) p ≤ 1 := by
  rw [refCount, killedRegion_branchChain_mult_of_ne hn]
  exact refCount_branchChain_le_one hn p

/-- The mass of the derivations from `R_j`, `j ≥ 1`, with at most `n` nodes is `1 − (j/(j + n))^α`:
the chain from `R_j` passes `R_{j+n}` with probability `(j/(j + n))^α`. Here the law is that of the
chain grammar, `branchChainLaw`, at an exponent `α ≥ 0`. -/
theorem tsum_ite_nodeCount_le_branchChain {α : ℝ} (hα : 0 ≤ α) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑' τ : branchChain.Derivation j,
        (if τ.nodeCount ≤ n then branchChain.derivMass (branchChainLaw α hα).rows τ else 0) =
      ENNReal.ofReal (1 - ((j : ℝ) / (j + n)) ^ α) :=
  tsum_ite_nodeCount_le_chain hα
    (fun j hj => generatingMap_branchChain_of_ne hα (by omega))
    (fun j hj => refCount_branchChain_le_one (by omega)) n j hj

theorem tsum_derivMass_branchChain_of_ne {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : j ≠ 0) :
    ∑' τ : branchChain.Derivation j, branchChain.derivMass (branchChainLaw α hα.le).rows τ = 1 :=
  tsum_derivMass_chain hα (fun j hj => generatingMap_branchChain_of_ne hα.le (by omega))
    (fun j hj => refCount_branchChain_le_one (by omega)) j (by omega)

theorem tsum_derivMass_killedRegion_branchChain {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : j ≠ 0) :
    ∑' τ : (branchChain.killedRegion {0}).Derivation j,
        (branchChain.killedRegion {0}).derivMass (branchChainLaw α hα.le).rows τ = 1 :=
  tsum_derivMass_chain hα
    (fun j hj => generatingMap_killedRegion_branchChain_of_ne hα.le (by omega))
    (fun j hj => refCount_killedRegion_branchChain_le_one (by omega)) j (by omega)

theorem generatingMap_branchChain_zero {α : ℝ} (hα : 0 ≤ α) (f : ℕ → ℝ≥0∞) :
    branchChain.generatingMap (branchChainLaw α hα).rows f 0 = 2⁻¹ * f 0 ^ 2 + 2⁻¹ * f 1 := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_two, rows_branchChainLaw,
    rows_branchChainLaw]
  simp [branchChainRow, Finsupp.prod_single_index]

/-- **The law of the chain grammar finishes** at `α > 0`: the finite derivations from every rule
carry mass one. -/
theorem isFinishing_branchChainLaw {α : ℝ} (hα : 0 < α) :
    branchChain.IsFinishing (branchChainLaw α hα.le).rows := by
  have h0 : ∑' τ : branchChain.Derivation 0,
      branchChain.derivMass (branchChainLaw α hα.le).rows τ = 1 := by
    set T := ∑' τ : branchChain.Derivation 0,
      branchChain.derivMass (branchChainLaw α hα.le).rows τ
    have hT1 : T ≤ 1 := tsum_derivMass_le_one _ 0
    have hfix : T = 2⁻¹ * T ^ 2 + 2⁻¹ * 1 := by
      have h := tsum_derivMass_eq_generatingMap (branchChainLaw α hα.le).rows 0
      rw [generatingMap_branchChain_zero, tsum_derivMass_branchChain_of_ne hα one_ne_zero] at h
      exact h
    have hTt : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hT1
    have hr := congrArg ENNReal.toReal hfix
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_pow] at hr
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one] at hr
    have h1 : T.toReal = 1 := by nlinarith [sq_nonneg (T.toReal - 1)]
    rw [← ENNReal.ofReal_toReal hTt, h1, ENNReal.ofReal_one]
  funext n
  rw [← tsum_derivMass, Pi.one_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · exact h0
  · exact tsum_derivMass_branchChain_of_ne hα hn

/-- **The size tail with the chain block, squared, is at least `n^{−α}`**: under the law of the
chain grammar at `α > 0`, `P(|τ| > n)² ≥ n^{−α}` from `o`, for `n ≥ 1`. A node `o` branches with
probability `1/2` (a large child makes a large derivation) or starts a chain longer than `n − 1`
with probability `n^{−α}`; the tail `F` thus satisfies `F ≥ F − F²/2 + n^{−α}/2`. -/
theorem inv_rpow_le_sq_tail_branchChain {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ α)⁻¹ ≤ (∑' τ : branchChain.Derivation 0,
        (if n < τ.nodeCount then branchChain.derivMass (branchChainLaw α hα.le).rows τ
          else 0)).toReal ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set Q := (branchChainLaw α hα.le).rows
  set s : ℕ → ℝ≥0∞ := fun m => ∑' τ : branchChain.Derivation 0,
    if τ.nodeCount ≤ m then branchChain.derivMass Q τ else 0 with hs
  have hT : ∑' τ : branchChain.Derivation 0, branchChain.derivMass Q τ = 1 :=
    (tsum_derivMass Q 0).trans (congrFun (isFinishing_branchChainLaw hα) 0)
  have hsplit := tsum_ite_nodeCount_le_add_tsum_ite_lt_nodeCount (R := 0)
    (branchChain.derivMass Q) (k + 1)
  rw [hT] at hsplit
  have hs1 : s (k + 1) ≤ 1 := hsplit ▸ le_self_add
  have hs01 : s k ≤ s (k + 1) :=
    ENNReal.tsum_le_tsum fun τ => by split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hsub : s (k + 1) ≤ 2⁻¹ * s k ^ 2 +
      2⁻¹ * ENNReal.ofReal (1 - (((1 : ℕ) : ℝ) / ((1 : ℕ) + k)) ^ α) := by
    have h := tsum_ite_nodeCount_le_succ_le_generatingMap Q k 0
    rwa [generatingMap_branchChain_zero, tsum_ite_nodeCount_le_branchChain hα.le k le_rfl] at h
  have hsne : s (k + 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs1
  have hs0ne : s k ≠ ⊤ := ne_top_of_le_ne_top hsne hs01
  have htail : (∑' τ : branchChain.Derivation 0,
      (if k + 1 < τ.nodeCount then branchChain.derivMass Q τ else 0)).toReal =
        1 - (s (k + 1)).toReal := by
    rw [add_comm] at hsplit
    rw [ENNReal.eq_sub_of_add_eq hsne hsplit, ENNReal.toReal_sub_of_le hs1 ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have hε : ((((k + 1 : ℕ) : ℝ)) ^ α)⁻¹ = (((1 : ℕ) : ℝ) / ((1 : ℕ) + k)) ^ α := by
    rw [Real.div_rpow (by norm_num) (by positivity)]
    push_cast
    rw [Real.one_rpow, one_div, add_comm]
  have hεle : (((1 : ℕ) : ℝ) / ((1 : ℕ) + k)) ^ α ≤ 1 :=
    Real.rpow_le_one (by positivity)
      (div_le_one_of_le₀ (by push_cast; linarith [k.cast_nonneg (α := ℝ)]) (by positivity)) hα.le
  have hr := ENNReal.toReal_mono (by finiteness) hsub
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)] at hr
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hr
  have hr01 := ENNReal.toReal_mono hsne hs01
  have ha1 : (s (k + 1)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hs1
  have ha0 : 0 ≤ (s k).toReal := ENNReal.toReal_nonneg
  rw [htail, hε]
  nlinarith

/-- **The size tail with the chain block is at least `n^{−α/2}`** from `o`, under the law of the
chain grammar at every `α > 0`, for `n ≥ 1`. -/
theorem rpow_le_tail_branchChain {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(α / 2)) ≤ (∑' τ : branchChain.Derivation 0,
        (if n < τ.nodeCount then branchChain.derivMass (branchChainLaw α hα.le).rows τ
          else 0)).toReal := by
  have h := inv_rpow_le_sq_tail_branchChain hα hn
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hx : 0 ≤ (n : ℝ) ^ (-(α / 2)) := Real.rpow_nonneg hn0 _
  refine (pow_le_pow_iff_left₀ hx ENNReal.toReal_nonneg two_ne_zero).1 ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, Nat.cast_ofNat,
    show -(α / 2) * 2 = -α by ring, Real.rpow_neg hn0]
  exact h

/-! ### One inlined row -/

theorem branchHalt_mult_eq_zero : branchHalt.mult () 0 = Finsupp.single () 2 := by
  ext
  rw [branchHalt_mult_zero, Finsupp.single_eq_same]

theorem branchHalt_mult_eq_one : branchHalt.mult () 1 = 0 := by
  ext
  rw [branchHalt_mult_one, Finsupp.coe_zero, Pi.zero_apply]

/-- **The inlined row of `o → ⟨o⟩⟨o⟩ | a`** at `{o}`, at the law `(1/2, 1/2)`: the block law puts
`1/2` on the reference multiset of two references to `o` and `1/2` on the empty reference multiset.
-/
theorem tsum_blockLaw_branchHalt (B : Unit →₀ ℕ) :
    ∑' blk : branchHalt.Block {()} (),
        (if branchHalt.blockMult {()} blk = B then
          branchHalt.blockLaw branchHaltLaw.rows {()} () blk else 0) =
      (if Finsupp.single () 2 = B then 2⁻¹ else 0) + (if 0 = B then 2⁻¹ else 0) := by
  have hR : ∀ (p : branchHalt.Production ()) S, branchHalt.mult () p S ≠ 0 →
      S ∈ ({()} : Set Unit) := fun _ _ _ => rfl
  rw [← (blockEquivOfMult {()} hR).tsum_eq, tsum_fintype, Fin.sum_univ_two,
    blockLaw_blockEquivOfMult, blockLaw_blockEquivOfMult, blockMult_blockEquivOfMult,
    blockMult_blockEquivOfMult, rows_branchHaltLaw, rows_branchHaltLaw,
    branchHalt_mult_eq_zero, branchHalt_mult_eq_one,
    one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem killedRegion_branchChain_mult_zero_zero :
    (branchChain.killedRegion {0}).mult 0 0 = 0 := by
  ext S
  rw [killedRegion_mult_apply]
  split_ifs with hS
  · rfl
  · simp [Ne.symm (Set.mem_singleton_iff.not.1 hS)]

theorem killedRegion_branchChain_mult_zero_one :
    (branchChain.killedRegion {0}).mult 0 1 = Finsupp.single 1 1 := by
  ext S
  rw [killedRegion_mult_apply]
  split_ifs with hS
  · rw [Set.mem_singleton_iff.1 hS]
    simp
  · simp

/-- Every block of the chain grammar at `{o}` rooted at a chain rule has an empty reference
multiset. -/
theorem blockMult_branchChain_eq_zero {R : ℕ} (blk : branchChain.Block {0} R) (hR : R ≠ 0) :
    branchChain.blockMult {0} blk = 0 := by
  classical
  induction blk with
  | @node R p ch ih =>
    rw [blockMult_node, Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ => ih S i
      fun hS0 => by
        rw [Finsupp.mem_support_iff, killedRegion_mult_apply, if_pos (by simp [hS0])] at hS
        exact hS rfl, add_zero]
    ext S
    rw [Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply, branchChain_mult_of_ne hR]
    split_ifs with hS hp
    · simp
    · rw [Set.mem_singleton_iff.1 hS, Finsupp.single_apply, if_neg (by omega)]
    · rfl

/-- The reference multiset of a block at `o` is that of its root production read at `o`. -/
theorem blockMult_node_branchChain (p : Fin 2)
    (ch : ∀ S, Fin ((branchChain.killedRegion {0}).mult 0 p S) → branchChain.Block {0} S) :
    branchChain.blockMult {0} (.node p ch) = if p = 0 then Finsupp.single 0 2 else 0 := by
  classical
  rw [blockMult_node, Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ =>
    blockMult_branchChain_eq_zero _ fun hS0 => by
      rw [Finsupp.mem_support_iff, killedRegion_mult_apply, if_pos (by simp [hS0])] at hS
      exact hS rfl, add_zero]
  fin_cases p
  · ext S
    simp [Finsupp.single_apply]
  · ext S
    simp

/-- **The inlined row of the chain grammar** at `{o}`, at `α > 0`: the block law puts `1/2` on
the reference multiset of two references to `o` (the block `o → ⟨o⟩⟨o⟩`) and `1/2` on the empty
reference multiset (the blocks `o → R_1 → ⋯ → R_m → a`, summed over `m`). -/
theorem tsum_blockLaw_branchChain {α : ℝ} (hα : 0 < α) (B : ℕ →₀ ℕ) :
    ∑' blk : branchChain.Block {0} 0,
        (if branchChain.blockMult {0} blk = B then
          branchChain.blockLaw (branchChainLaw α hα.le).rows {0} 0 blk else 0) =
      (if Finsupp.single 0 2 = B then 2⁻¹ else 0) + (if 0 = B then 2⁻¹ else 0) := by
  have hp : ∀ p : Fin 2, ∑' c : (∀ x : Σ S : ((branchChain.killedRegion {0}).mult 0 p).support,
      Fin ((branchChain.killedRegion {0}).mult 0 p S),
        (branchChain.killedRegion {0}).Derivation x.1.1),
      (if branchChain.blockMult {0} (Derivation.node p
          (((branchChain.killedRegion {0}).childrenEquiv p).symm c)) = B then
        branchChain.blockLaw (branchChainLaw α hα.le).rows {0} 0 (Derivation.node p
          (((branchChain.killedRegion {0}).childrenEquiv p).symm c)) else 0) =
      if (if p = 0 then Finsupp.single 0 2 else 0) = B then
        (branchChainLaw α hα.le).rows 0 p * ((branchChain.killedRegion {0}).mult 0 p).prod
          fun S k => (∑' τ : (branchChain.killedRegion {0}).Derivation S,
            (branchChain.killedRegion {0}).derivMass (branchChainLaw α hα.le).rows τ) ^ k
      else 0 := by
    intro p
    simp only [blockMult_node_branchChain]
    by_cases hb : (if p = 0 then Finsupp.single 0 2 else 0) = B
    · simp only [hb, ↓reduceIte, blockLaw, derivMass_node_eq_prod_ref, Equiv.apply_symm_apply]
      rw [ENNReal.tsum_mul_left, tsum_prod_ref p fun S τ =>
        (branchChain.killedRegion {0}).derivMass (branchChainLaw α hα.le).rows τ]
      rfl
    · simp only [hb, ↓reduceIte, tsum_zero]
  rw [tsum_derivation_eq, tsum_fintype, Fin.sum_univ_two, hp, hp, if_pos rfl,
    if_neg (by decide : (1 : Fin 2) ≠ 0), killedRegion_branchChain_mult_zero_zero,
    killedRegion_branchChain_mult_zero_one,
    Finsupp.prod_zero_index, Finsupp.prod_single_index (by simp), pow_one,
    tsum_derivMass_killedRegion_branchChain hα one_ne_zero, rows_branchChainLaw,
    rows_branchChainLaw]
  simp [branchChainRow]

/-! ### Two size tails -/

/-- **One inlined row, two size tails**: at every `α ∈ (0, 1)` no constant `C` bounds the size
tail `P_2(|τ| > n)` of the chain grammar at `branchChainLaw α` by `C·P_1(|τ| > n)`, the size tail
of `o → ⟨o⟩⟨o⟩ | a` at `(1/2, 1/2)`, although both inline onto `{o}` to the same row
(`tsum_blockLaw_branchHalt`, `tsum_blockLaw_branchChain`). -/
theorem not_exists_tail_branchChain_le_mul_tail_branchHalt {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ¬ ∃ C : ℝ, ∀ n : ℕ,
      (∑' τ : branchChain.Derivation 0,
          (if n < τ.nodeCount then branchChain.derivMass (branchChainLaw α hα0.le).rows τ
            else 0)).toReal ≤
        C * (∑' τ : branchHalt.Derivation (),
          (if n < τ.nodeCount then branchHalt.derivMass branchHaltLaw.rows τ else 0)).toReal := by
  rintro ⟨C, hC⟩
  set D := max C 0
  have hD : 0 ≤ D := le_max_right C 0
  have key : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ ((1 - α) / 2) ≤ D := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    have h1 := (rpow_le_tail_branchChain hα0 hn).trans (hC n)
    have h2 : C * (∑' τ : branchHalt.Derivation (),
        (if n < τ.nodeCount then branchHalt.derivMass branchHaltLaw.rows τ else 0)).toReal ≤
        D * (1 / √(n : ℝ)) :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) ENNReal.toReal_nonneg).trans
        (mul_le_mul_of_nonneg_left ((tail_branchHalt_le n).trans
          (one_div_le_one_div_of_le hsq (Real.sqrt_le_sqrt (by linarith)))) hD)
    have he : (n : ℝ) ^ ((1 - α) / 2) = √(n : ℝ) * (n : ℝ) ^ (-(α / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
      ring_nf
    rw [he]
    calc √(n : ℝ) * (n : ℝ) ^ (-(α / 2)) ≤ √(n : ℝ) * (D * (1 / √(n : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hsq.le
      _ = D := by field_simp
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 - α) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn1, hnD⟩ :=
    ((eventually_ge_atTop 1).and (ht.eventually_gt_atTop D)).exists
  exact absurd (key n hn1) (not_le.2 hnD)

end InlinedSizeTailWitness

end CountableSkeleton

end PricedGrammars
