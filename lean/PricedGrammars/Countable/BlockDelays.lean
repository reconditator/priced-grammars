/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses

/-!
# The delays of a block and the block recursion of the height masses

A block at a set `V₀` of rules is a finite derivation of the killed region; each of its core-rule
leaves hangs at a depth of at least one below the block's root, its *delay*. This module defines the
multiset of the delays of a block and proves the recursion that the delays carry: at one core rule
`o`, a derivation from `o` has height at most `n` exactly when its first block has height at most
`n` and the derivation below each `o`-leaf at delay `d` has height at most `n - d`, so
`Q_o(height ≤ n) = Σ_blk Q^{{o}}(blk)·1[height blk ≤ n]·Π_d Q_o(height ≤ n - d)`.

## Main definitions

* `CountableSkeleton.blockDelays` — the multiset of the depths of the core-rule leaves of a block.

## Main results

* `CountableSkeleton.card_blockDelays`, `CountableSkeleton.card_blockDelays_singleton` — a block has
  as many delays as core-rule leaves.
* `CountableSkeleton.one_le_of_mem_blockDelays`, `CountableSkeleton.le_height_of_mem_blockDelays` —
  a delay is at least one and at most the height of the block.
* `CountableSkeleton.heightMass_eq_tsum_blockLaw` — the block recursion of the height masses at one
  core rule, from every rule; any row function.

## Modeling decisions

* The root of a block is at depth zero, so a reference of the root production into `V₀` has delay
  one, and the height counts the nodes on a longest line: a one-node block has height one.
* The delays are recorded without the rules of the leaves; at one core rule nothing is lost.
* The recursion is stated in `[0, ∞]` at every row function; for a law `heightMass` is the
  probability of a height at most `n`.

## Scope

* The recursion is proved at one core rule. No limit theorem is proved here.

## Tags

countable skeleton, core rule set, block, delay, height
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

variable (G) in
open Classical in
/-- **The delays of a block**: the multiset of the depths of its core-rule leaves below its root,
one entry for each cut reference; a reference of the root production into `V₀` has delay one. -/
def blockDelays (V₀ : Set V) : ∀ {R : V}, G.Block V₀ R → Multiset ℕ
  | _, .node p ch => Multiset.replicate ((G.mult _ p).filter (· ∈ V₀)).degree 1 +
      ∑ S ∈ ((G.killedRegion V₀).mult _ p).support, ∑ i,
        (blockDelays V₀ (ch S i)).map (· + 1)

open Classical in
/-- Unfolding the delays of a block at its root. -/
theorem blockDelays_node (V₀ : Set V) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin ((G.killedRegion V₀).mult R p S) → G.Block V₀ S) :
    G.blockDelays V₀ (.node p ch) =
      Multiset.replicate ((G.mult R p).filter (· ∈ V₀)).degree 1 +
        ∑ S ∈ ((G.killedRegion V₀).mult R p).support, ∑ i,
          (G.blockDelays V₀ (ch S i)).map (· + 1) := rfl

/-- **A block has as many delays as core-rule leaves.** -/
theorem card_blockDelays (V₀ : Set V) {R : V} (blk : G.Block V₀ R) :
    (G.blockDelays V₀ blk).card = (G.blockMult V₀ blk).degree := by
  classical
  induction blk with
  | node p ch ih =>
    rw [blockDelays_node, blockMult_node, map_add, map_sum, Multiset.card_add,
      Multiset.card_replicate, ← Multiset.cardHom_apply, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [ih]

/-- At one core rule `o` the number of delays is the number of `o`-leaves. -/
theorem card_blockDelays_singleton (o : V) {R : V} (blk : G.Block {o} R) :
    (G.blockDelays {o} blk).card = G.blockMult {o} blk o := by
  classical
  rw [card_blockDelays, Finsupp.degree_apply]
  refine Finset.sum_eq_single o (fun S _ hS => ?_) fun h => Finsupp.notMem_support_iff.1 h
  exact blockMult_apply_of_notMem {o} (by simpa using hS) blk

/-- **A delay is at least one.** -/
theorem one_le_of_mem_blockDelays (V₀ : Set V) {R : V} (blk : G.Block V₀ R) {d : ℕ}
    (hd : d ∈ G.blockDelays V₀ blk) : 1 ≤ d := by
  classical
  cases blk with
  | node p ch =>
    rw [blockDelays_node, Multiset.mem_add] at hd
    rcases hd with hd | hd
    · exact (Multiset.eq_of_mem_replicate hd).ge
    · obtain ⟨S, _, hd⟩ := Multiset.mem_sum.1 hd
      obtain ⟨i, _, hd⟩ := Multiset.mem_sum.1 hd
      obtain ⟨e, _, rfl⟩ := Multiset.mem_map.1 hd
      omega

/-- **A delay is at most the height of the block.** -/
theorem le_height_of_mem_blockDelays (V₀ : Set V) {R : V} (blk : G.Block V₀ R) {d : ℕ}
    (hd : d ∈ G.blockDelays V₀ blk) : d ≤ Derivation.height blk := by
  classical
  induction blk generalizing d with
  | node p ch ih =>
    rw [blockDelays_node, Multiset.mem_add] at hd
    rcases hd with hd | hd
    · exact (Multiset.eq_of_mem_replicate hd).trans_le (Derivation.one_le_height _)
    · obtain ⟨S, _, hd⟩ := Multiset.mem_sum.1 hd
      obtain ⟨i, _, hd⟩ := Multiset.mem_sum.1 hd
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hd
      exact (Nat.succ_le_succ (ih S i he)).trans (Derivation.height_child_lt p ch S i)

/-- The factor of a block in the height recursion splits at its root: with
`w n blk = 1[height blk ≤ n]·mass(blk)·Π_d x(n - d)`, `w (n + 1)` of a block is the row value of its
root production, a factor `x n` for each `o`-leaf of the root, and the product of `w n` over the
children. -/
theorem ite_height_blockLaw_node (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) (x : ℕ → ℝ≥0∞) (n : ℕ)
    {R : V} (p : G.Production R)
    (ch : ∀ S, Fin ((G.killedRegion {o}).mult R p S) → G.Block {o} S) :
    (if Derivation.height (G := G.killedRegion {o}) (.node p ch) ≤ n + 1 then
      G.blockLaw Q {o} R (.node p ch) *
        ((G.blockDelays {o} (.node p ch)).map fun d => x (n + 1 - d)).prod else 0) =
      Q R p * x n ^ (G.mult R p o) *
        ∏ y, (if ((G.killedRegion {o}).childrenEquiv p ch y).height ≤ n then
          G.blockLaw Q {o} y.1.1 ((G.killedRegion {o}).childrenEquiv p ch y) *
            ((G.blockDelays {o} ((G.killedRegion {o}).childrenEquiv p ch y)).map
              fun d => x (n - d)).prod else 0) := by
  classical
  by_cases h : ∀ y, ((G.killedRegion {o}).childrenEquiv p ch y).height ≤ n
  · rw [if_pos ((height_node_le_succ_iff (G := G.killedRegion {o}) p ch n).mpr h),
      Finset.prod_congr rfl fun y _ => if_pos (h y), Finset.prod_mul_distrib, blockLaw,
      derivMass_node_eq_prod_ref, blockDelays_node, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate]
    have hdeg : ∀ _ : DecidablePred (· ∈ ({o} : Set V)),
        ((G.mult R p).filter (· ∈ ({o} : Set V))).degree = G.mult R p o := by
      intro _
      rw [Finsupp.degree_apply, Finset.sum_eq_single o]
      · exact Finsupp.filter_apply_pos _ _ rfl
      · exact fun S _ hS => Finsupp.filter_apply_neg _ _ (by simpa using hS)
      · exact fun h => Finsupp.notMem_support_iff.1 h
    have hprod : ((∑ S ∈ ((G.killedRegion {o}).mult R p).support, ∑ i,
        (G.blockDelays {o} (ch S i)).map (· + 1)).map fun d => x (n + 1 - d)).prod =
        ∏ y, ((G.blockDelays {o} ((G.killedRegion {o}).childrenEquiv p ch y)).map
              fun d => x (n - d)).prod := by
      rw [Fintype.prod_sigma, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum,
        ← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun S _ => ?_
      rw [map_sum, Multiset.prod_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Multiset.coe_mapAddMonoidHom, Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun d _ => ?_)
      simp only [Function.comp_apply, Nat.add_sub_add_right]
    rw [hdeg, hprod, Nat.add_sub_cancel]
    simp only [blockLaw]
    ring
  · obtain ⟨y, hy⟩ := not_forall.mp h
    rw [if_neg fun hle => hy ((height_node_le_succ_iff (G := G.killedRegion {o}) p ch n).mp hle y),
      Finset.prod_eq_zero (Finset.mem_univ y) (if_neg hy), mul_zero]

/-- **The block recursion of the height masses** at one core rule `o`, from every rule `R`: a
derivation has height at most `n` exactly when the piece above its first `o`-nodes below the root
has height at most `n` and the derivation below each of them, at delay `d`, has height at most
`n - d`. Any row function. -/
theorem heightMass_eq_tsum_blockLaw (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) (n : ℕ) (R : V) :
    G.heightMass Q n R = ∑' blk : G.Block {o} R,
      if Derivation.height blk ≤ n then G.blockLaw Q {o} R blk *
        ((G.blockDelays {o} blk).map fun d => G.heightMass Q (n - d) o).prod else 0 := by
  classical
  induction n generalizing R with
  | zero =>
    rw [heightMass_eq_iterate]
    exact (ENNReal.tsum_eq_zero.mpr fun blk =>
      if_neg (Nat.not_le.mpr (Derivation.one_le_height blk))).symm
  | succ n ih =>
    rw [heightMass_eq_iterate, Function.iterate_succ_apply', generatingMap_apply,
      tsum_derivation_eq]
    refine tsum_congr fun p => ?_
    simp only [ite_height_blockLaw_node Q o (fun k => G.heightMass Q k o) n,
      Equiv.apply_symm_apply]
    rw [ENNReal.tsum_mul_left, tsum_prod_ref (G := G.killedRegion {o}) p fun S blk =>
      if Derivation.height blk ≤ n then G.blockLaw Q {o} S blk *
        ((G.blockDelays {o} blk).map fun d => G.heightMass Q (n - d) o).prod else 0]
    simp only [← ih, mul_assoc]
    congr 1
    simp only [← heightMass_eq_iterate]
    have hsplit := Finsupp.prod_filter_mul_prod_filter_not (· ∈ ({o} : Set V)) (G.mult R p)
      (fun S k => G.heightMass Q n S ^ k)
    rw [← hsplit]
    congr 1
    rw [Finsupp.prod, Finset.prod_eq_single o]
    · rw [Finsupp.filter_apply_pos (· ∈ ({o} : Set V)) _ rfl]
    · intro S _ hS
      rw [Finsupp.filter_apply_neg _ _ (by simpa using hS), pow_zero]
    · intro h
      rw [Finsupp.notMem_support_iff.1 h, pow_zero]

end CountableSkeleton

end PricedGrammars

end
