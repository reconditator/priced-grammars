/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainCoreRuleSet
public import PricedGrammars.Countable.PassStopKeepShares
public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Witness.CountableInexactChainCoreRuleSetWitness

/-!
# Choice chains of a terminal rule: the inexact chain is no KEEP chain; the carved pass chain

Two pass/stop chains `R_n → a | ⟨R_{n+1}⟩` read as choice chains of the terminal rule
`R → t_k` (`t_k` = `k` passes, then `a`).

* **The inexact chain** (`PricedGrammars.CountableSkeleton.InexactChainWitness`, shares
  `sp(a at R_n) = 1/(2(2 + 2^n))`): its pass products have infimum above `0.599`, while KEEP's
  choice chain of every summable row of positive shares has pass products tending to zero
  (`CountableSkeleton.tendsto_prod_keepChainShares_true`). So its profile is KEEP's chain of no
  row.
* **The carved pass chain** (`PricedGrammars.CountableSkeleton.SolvedChargeContinuumWitness` with
  one reference in the pass production and
  `c = 4`: `γ(a) = 1`, the pass at `R_n` charged `4^{−n}`): inlined onto `{R_0}` the block `t_k`
  has accumulated charge `1 + Σ_{n<k} 4^{−n}`, in `[1, 7/3]`: the chain is a choice chain of the
  one rule `R → t_k` of charges in `[1, 7/3]`, floored, with the helpers' charges carved out
  of the rule's and tending to zero.

## Main results

* `CountableSkeleton.InexactChainCoreRuleSetWitness.shares_ne_keepChainShares` — the inexact
  chain's shares are KEEP's chain shares of no row.
* `CountableSkeleton.SolvedChargeContinuumWitness.inlineOntoCharge_passCharge_passStopBlockEquiv`
  — the accumulated charge of the block `t_k` at `{R_0}` is `Σ_{n<k} 4^{−n} + 1`.
* `CountableSkeleton.SolvedChargeContinuumWitness.inlineOntoCharge_passCharge_mem` — it lies in
  `[1, 7/3]`.

## Modeling decisions

* "KEEP's chain of a row" is `CountableSkeleton.keepChainShares q` for a row `q : ℕ → [0, ∞]`;
  the statement quantifies over EVERY `q` (positive or not, summable or not).
* The carved pass chain's charge is `SolvedChargeContinuumWitness.passCharge 4`, read on the chain
  with `b.toNat` references (equal to `passChain 1`, `SolvedChargeContinuumWitness.passChain_one`).
* That the carved pass chain has several solved charges and that its least pricing does not finish
  are `SolvedChargeContinuumWitness.isSolvedCharge_least`,
  `SolvedChargeContinuumWitness.isSolvedCharge_greatest` and
  `SolvedChargeContinuumWitness.extinctionVector_pricingOutput_chargedLfp_lt_one`.

## Scope

This module is a witness: two hand-built chain grammars with infinitely many rules; nothing here is
a result about every admissible grammar. The probability that the carved pass chain's least pricing
fails to finish is not computed.

## Tags

witness, countable skeleton, chain grammar, choice chain, KEEP, carved charge
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainCoreRuleSetWitness

open InexactChainWitness

/-- **The inexact chain is KEEP's choice chain of no row**: its shares differ from KEEP's chain
shares of every row `q`. -/
theorem shares_ne_keepChainShares (q : ℕ → ℝ≥0∞) : shares ≠ keepChainShares q := by
  intro h
  have hpos : ∀ n b, 0 < keepChainShares q n b := fun n b => by
    rw [← h]
    exact (isShareProfile_shares.1 n b).1
  have hq : ∀ n, 0 < q n := fun n => by
    have := hpos n false
    simp only [keepChainShares, cond_false] at this
    exact pos_iff_ne_zero.2 (ENNReal.div_pos_iff.1 this).1
  have htop : ∑' j, q j ≠ ⊤ := by
    have := hpos 0 false
    simp only [keepChainShares, cond_false, zero_add] at this
    exact (ENNReal.div_pos_iff.1 this).2
  have hzero : ⨅ j, ∏ i ∈ range j, shares i true = 0 := by
    rw [h]
    exact le_antisymm (ge_of_tendsto (tendsto_prod_keepChainShares_true hq htop)
      (Eventually.of_forall fun j => iInf_le _ j)) zero_le
  have hb := unfinishedMass_shares_bracket.1
  rw [unfinishedMass_shares, hzero] at hb
  exact absurd hb (by simp)

end InexactChainCoreRuleSetWitness

namespace SolvedChargeContinuumWitness

/-- **The carved pass chain's block charges**: inlined onto `{R_0}`, the block `t_k` of the chain at
the charge `γ(a) = 1`, `γ(pass at R_n) = 4^{−n}` has accumulated charge `Σ_{n<k} 4^{−n} + 1`. -/
theorem inlineOntoCharge_passCharge_passStopBlockEquiv (k : ℕ) :
    (passStop.inlineOntoCharge (fun n b => passCharge 4 n b)
        {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 k) : ℝ≥0∞) =
      ∑ i ∈ range k, (4⁻¹ : ℝ≥0∞) ^ i + 1 := by
  rw [inlineOntoCharge_passStopBlockEquiv]
  simp [passCharge, ENNReal.coe_inv, ENNReal.inv_pow]

/-- **The carved pass chain's block charges lie in `[1, 7/3]`**: the charges of the inlined one rule
are floored at `1` and bounded by `7/3`. -/
theorem inlineOntoCharge_passCharge_mem (k : ℕ) :
    1 ≤ (passStop.inlineOntoCharge
        (fun n b => passCharge 4 n b) {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 k) :
          ℝ≥0∞) ∧
      (passStop.inlineOntoCharge
        (fun n b => passCharge 4 n b) {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 k) :
          ℝ≥0∞) ≤ 7 / 3 := by
  rw [inlineOntoCharge_passCharge_passStopBlockEquiv]
  refine ⟨le_add_self, ?_⟩
  have hgeo : ∑ i ∈ range k, (4⁻¹ : ℝ≥0∞) ^ i ≤ 4 / 3 := by
    calc ∑ i ∈ range k, (4⁻¹ : ℝ≥0∞) ^ i ≤ ∑' i, (4⁻¹ : ℝ≥0∞) ^ i :=
          ENNReal.sum_le_tsum _
      _ = (1 - 4⁻¹)⁻¹ := ENNReal.tsum_geometric _
      _ = 4 / 3 := by
        have h4 : (1 : ℝ≥0∞) - 4⁻¹ ≠ 0 :=
          (tsub_pos_iff_lt.2 (ENNReal.inv_lt_one.2 (by norm_num))).ne'
        rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.2 h4) (by finiteness)]
        rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le (by norm_num) (by norm_num)]
        norm_num [ENNReal.toReal_div]
  calc ∑ i ∈ range k, (4⁻¹ : ℝ≥0∞) ^ i + 1 ≤ 4 / 3 + 1 := by gcongr
    _ = 7 / 3 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num [ENNReal.toReal_div]

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars

end
