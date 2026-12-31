/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums over binary trees grouped by the number of internal nodes

There are `C_k` binary trees with `k` internal nodes (Mathlib's
`BinaryTree.treesOfNumNodesEq_card_eq_catalan`). Read as sums in `[0, ∞]` over all binary trees: a
constant placed on the trees with `k` internal nodes sums to `C_k` times the constant, and a
function of the number of internal nodes sums to `Σ_k C_k·f(k)`.

## Main results

* `BinaryTree.tsum_ite_numNodes_eq` — `Σ_t [numNodes t = k]·c = C_k·c`, every `k` and `c`.
* `BinaryTree.tsum_comp_numNodes` — `Σ_t f(numNodes t) = Σ_k C_k·f(k)`, every `f : ℕ → [0, ∞]`.

## Modeling decisions

* The trees are Mathlib's `BinaryTree Unit` (unlabelled binary trees), their size Mathlib's
  `BinaryTree.numNodes` (the number of internal nodes), and `catalan k` Mathlib's Catalan number.
* The sums are unconditional sums in `ℝ≥0∞`, so every family is summable and the regrouping needs
  no convergence hypothesis.

## Scope

* Only sums in `ℝ≥0∞` over unlabelled trees; sums in `ℝ` or over labelled trees are not treated.

## Tags

binary trees, Catalan numbers, regrouping a sum
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace BinaryTree

/-- There are `C_k` binary trees with `k` internal nodes. -/
theorem tsum_ite_numNodes_eq (k : ℕ) (c : ℝ≥0∞) :
    ∑' t : BinaryTree Unit, (if t.numNodes = k then c else 0) = catalan k * c := by
  rw [tsum_eq_sum (s := BinaryTree.treesOfNumNodesEq k)
    fun t ht => if_neg (by simpa using ht),
    Finset.sum_congr rfl fun t ht => if_pos (BinaryTree.mem_treesOfNumNodesEq.1 ht),
    Finset.sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul]

/-- Summing a function of the number of internal nodes over the binary trees counts each value
`k` with multiplicity `C_k`. -/
theorem tsum_comp_numNodes (f : ℕ → ℝ≥0∞) :
    ∑' t : BinaryTree Unit, f t.numNodes = ∑' k, catalan k * f k := by
  calc ∑' t : BinaryTree Unit, f t.numNodes
      = ∑' t : BinaryTree Unit, ∑' k, if t.numNodes = k then f k else 0 := by
        refine tsum_congr fun t => ?_
        rw [tsum_eq_single t.numNodes fun k hk => if_neg (Ne.symm hk), if_pos rfl]
    _ = ∑' k, ∑' t : BinaryTree Unit, if t.numNodes = k then f k else 0 := ENNReal.tsum_comm
    _ = ∑' k, catalan k * f k := tsum_congr fun k => tsum_ite_numNodes_eq k (f k)

end BinaryTree

end
