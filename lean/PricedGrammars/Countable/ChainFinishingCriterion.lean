/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.EscapeEquation
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealProductConvergence
import PricedGrammars.Classical.Analysis.ENNRealProductDivergence
import PricedGrammars.Countable.LeastFixedPoint

/-!
# Finishing of the root-choice law on a linear chain, and the total solved charge

On a chain whose productions reference the next rule at most once, the root-choice law of shares
of share scale one passes from `R_n` with probability `1 − sp_term(R_n)`, so it finishes from
every rule exactly when the terminal shares have a divergent sum, `Σ_k sp_term(R_k) = ∞`. From a
single rule `R_n` it finishes exactly when `Σ_{k ≥ n} sp_term(R_k) = ∞`, provided every level from
`n` on keeps a positive share on its passing productions.

Separately, under a charge floor and at share scale at most one, the least fixed point is at least
the least charge at every rule, so on infinitely many rules its total `Σ_R Γ̄_sp(R)` is infinite.

## Main results

* `CountableSkeleton.chain_isFinishing_iff_tsum_terminalShare_eq_top` — on a chain with
  `k n p ≤ 1`, at shares of share scale one: the root-choice law finishes from every rule iff
  `Σ_k sp_term(R_k) = ∞`; no further hypothesis.
* `CountableSkeleton.chain_extinctionVector_eq_one_iff` — under the same hypotheses and
  `sp_term(R_k) < 1` for every `k ≥ n`: it finishes from `R_n` iff `Σ_j sp_term(R_{n+j}) = ∞`.
* `CountableSkeleton.leastCharge_le_chargedLfp` — at share scale at most one,
  `γ_min ≤ Γ̄_sp(R)` at every rule; `CountableSkeleton.tsum_chargedLfp_eq_top` — under a
  charge floor, at share scale at most one and on infinitely many rules, `Σ_R Γ̄_sp(R) = ∞`.

## Modeling decisions

* **The root-choice law is read from the shares.** Its finishing probabilities are the least fixed
  point of the tree system of the shares, `extinctionVector m`, the finishing probabilities of
  `IsShareProfile.rootChoiceLaw` at a share profile.
* **A production with no reference is terminal**: on a linear chain, at share scale one, the
  terminal share and the chain mean of the shares add to one.

## Scope

The pointwise criterion needs a positive passing share at every level from `n` on: a level with
only terminal productions makes the root-choice law finish from every rule below it whatever the
sum. Chains whose productions reference the next rule more than once are not covered.

## Tags

countable skeleton, chain grammar, root-choice law, finishing probabilities, terminal share, solved
charge
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CountableSkeleton

section Chain

variable {P : ℕ → Type u} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] {k : ∀ n, P n → ℕ}

/-- On a linear chain, at shares of share scale one, the chain mean of the shares is the
complement of the terminal share. -/
theorem chain_chainMean_eq_one_sub_terminalShare (hlin : ∀ n p, k n p ≤ 1)
    {m : ∀ n, P n → ℝ≥0∞} (hm : (chain P k).IsClosedShareProfile m) (n : ℕ) :
    chainMean k m n = 1 - (chain P k).terminalShare m n := by
  classical
  have hterm : ∀ p : P n, (chain P k).IsTerminal p ↔ k n p = 0 := fun p => by
    simp [IsTerminal]
  have hsplit : ∀ p : P n, m n p = m n p * k n p + (if k n p = 0 then m n p else 0) := fun p => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hlin n p) with h | h <;> simp [h]
  have hT : (chain P k).terminalShare m n = ∑' p, (if k n p = 0 then m n p else 0) := by
    rw [terminalShare]
    refine (tsum_subtype {p : P n | (chain P k).IsTerminal p} (m n)).trans
      (tsum_congr fun p => ?_)
    by_cases h : k n p = 0 <;> simp [Set.indicator, hterm, h]
  have h1 : chainMean k m n + (chain P k).terminalShare m n = 1 := by
    rw [chainMean, hT, ← ENNReal.tsum_add, ← hm n, shareScale_apply]
    exact tsum_congr fun p => (hsplit p).symm
  refine ENNReal.eq_sub_of_add_eq ?_ h1
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ le_add_self)

/-- On a linear chain, at shares of share scale one, the root-choice law finishes from `R_n`
exactly when the products `Π_{i<j}(1 − sp_term(R_{n+i}))` have infimum zero. -/
theorem chain_extinctionVector_eq_one_iff_iInf (hlin : ∀ n p, k n p ≤ 1)
    {m : ∀ n, P n → ℝ≥0∞} (hm : (chain P k).IsClosedShareProfile m) (n : ℕ) :
    (chain P k).extinctionVector m n = 1 ↔
      ⨅ j, ∏ i ∈ range j, (1 - (chain P k).terminalShare m (n + i)) = 0 := by
  have hq := chain_extinctionVector_eq_of_linear (⟨hm.toPMF⟩ : (chain P k).ProperLaw) hlin n
  change (chain P k).extinctionVector m n = 1 - ⨅ j, ∏ i ∈ range j, chainMean k m (n + i) at hq
  simp only [chain_chainMean_eq_one_sub_terminalShare hlin hm] at hq
  rw [hq]
  set a := ⨅ j, ∏ i ∈ range j, (1 - (chain P k).terminalShare m (n + i))
  have ha : a ≤ 1 := iInf_le_of_le 0 (by simp)
  constructor
  · intro h
    by_contra h0
    have : 1 - a < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0
    exact absurd h this.ne
  · intro h
    rw [h, tsub_zero]

/-- **From one rule**: on a linear chain, at shares of share scale one, if every level from `n` on
keeps a positive passing share (`sp_term(R_k) < 1` for `k ≥ n`), the root-choice law finishes from
`R_n` exactly when `Σ_j sp_term(R_{n+j}) = ∞`. -/
theorem chain_extinctionVector_eq_one_iff (hlin : ∀ n p, k n p ≤ 1)
    {m : ∀ n, P n → ℝ≥0∞} (hm : (chain P k).IsClosedShareProfile m) {n : ℕ}
    (hlt : ∀ j, (chain P k).terminalShare m (n + j) < 1) :
    (chain P k).extinctionVector m n = 1 ↔
      ∑' j, (chain P k).terminalShare m (n + j) = ⊤ := by
  rw [chain_extinctionVector_eq_one_iff_iInf hlin hm, ENNReal.iInf_prod_one_sub_eq_zero_iff hlt]

/-- At shares of share scale one the terminal share is at most one. -/
theorem terminalShare_le_one_of_isClosedShareProfile {V : Type*} {G : CountableSkeleton V}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsClosedShareProfile m) (R : V) :
    G.terminalShare m R ≤ 1 := by
  rw [terminalShare, ← hm R, shareScale_apply]
  exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (m R)

/-- **The root-choice law finishes on a linear chain iff the terminal shares diverge**: on a
chain whose productions reference the next rule at most once, at shares of share scale one, the
root-choice law finishes from every rule iff `Σ_k sp_term(R_k) = ∞`. -/
theorem chain_isFinishing_iff_tsum_terminalShare_eq_top (hlin : ∀ n p, k n p ≤ 1)
    {m : ∀ n, P n → ℝ≥0∞} (hm : (chain P k).IsClosedShareProfile m) :
    (chain P k).IsFinishing m ↔ ∑' i, (chain P k).terminalShare m i = ⊤ := by
  set t := (chain P k).terminalShare m
  have ht1 : ∀ i, t i ≤ 1 := terminalShare_le_one_of_isClosedShareProfile hm
  have htail : ∀ n, ∑' j, t (n + j) ≤ ∑' i, t i := fun n =>
    ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective n) t
  constructor
  · intro hq
    by_contra hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs).eventually (gt_mem_nhds zero_lt_one))
    have hlt : ∀ j, t (N + j) < 1 := fun j => hN _ (Nat.le_add_right N j)
    have h1 := (chain_extinctionVector_eq_one_iff hlin hm hlt).mp (congrFun hq N)
    exact hs (top_unique (h1.symm.le.trans (htail N)))
  · intro hs
    funext n
    rw [Pi.one_apply, chain_extinctionVector_eq_one_iff_iInf hlin hm]
    have hsum : ∑' j, t (n + j) = ⊤ := by
      have h : ∑ i ∈ range n, t i + ∑' i, t (i + n) = ∑' i, t i :=
        Summable.sum_add_tsum_nat_add' (f := t) (k := n) ENNReal.summable
      have hc : ∑' i, t (i + n) = ∑' j, t (n + j) := tsum_congr fun i => by rw [add_comm]
      rw [hs, hc] at h
      have hfin : ∑ i ∈ range n, t i ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ =>
        ne_top_of_le_ne_top ENNReal.one_ne_top (ht1 i)
      by_contra hne
      exact (ENNReal.add_ne_top.mpr ⟨hfin, hne⟩) h
    have hlim : Tendsto (fun j => ∏ i ∈ range j, (1 - t (n + i))) atTop (𝓝 0) :=
      ENNReal.tendsto_prod_one_sub_of_tsum_eq_top (a := fun j => t (n + j)) (fun j => ht1 (n + j))
        hsum
    exact le_antisymm (ge_of_tendsto' hlim fun j => iInf_le _ j) zero_le

end Chain

/-! ### The total solved charge under a charge floor -/

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The least fixed point is at least the least charge** at every rule, at share scale at most
one. -/
theorem leastCharge_le_chargedLfp (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    G.leastCharge γ ≤ G.chargedLfp γ m R := by
  rw [← chargedPhiAtShares_chargedLfp]
  exact leastCharge_le_chargedPhiAtShares γ (hms R) _

/-- **The total solved charge is infinite on infinitely many rules under a charge floor**: at
share scale at most one at every rule, `Σ_R Γ̄_sp(R) = ∞`. -/
theorem tsum_chargedLfp_eq_top [Infinite V] (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) : ∑' R, G.chargedLfp γ m R = ⊤ := by
  have hpos := (G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl
  exact top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne').symm.le.trans
    (ENNReal.tsum_le_tsum fun R => leastCharge_le_chargedLfp hms R))

end CountableSkeleton

end PricedGrammars

end
