/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealTail
import PricedGrammars.Countable.ExactnessTest

/-!
# KEEP's choice chain of a row: the pass products telescope to zero

GROUP taken to the limit along a row `q_0, q_1, …` of shares (KEEP's policy: the grouped rule's
shares are the shares of the grouped productions over their total) gives the pass/stop chain
`R_n → a | ⟨R_{n+1}⟩` with the choice share `q_n/tail_n` and the pass share
`tail_{n+1}/tail_n` at `R_n`, `tail_n = Σ_{j ≥ 0} q_{n+j}`. The pass shares telescope:
`Π_{i<n} tail_{i+1}/tail_i = tail_n/tail_0`, which tends to zero. So the root-choice law of KEEP's
chain finishes, and at every solved charge at every charge the chain profile is exact. The
harmonic cone of a chain is therefore not KEEP's: it is born only where a chain profile is not a
KEEP chain.

## Main definitions

* `CountableSkeleton.keepChainShares` — KEEP's shares on the pass/stop chain of a row `q`.

## Main results

* `CountableSkeleton.isShareProfile_keepChainShares` — for a summable row of positive shares,
  KEEP's chain shares are a share profile.
* `CountableSkeleton.prod_keepChainShares_true` — the pass products telescope to
  `tail_n/tail_0`.
* `CountableSkeleton.tendsto_prod_keepChainShares_true` — they tend to zero.
* `CountableSkeleton.extinctionVector_keepChainShares` — the root-choice law of KEEP's chain
  finishes from every rule.
* `CountableSkeleton.isExactAt_keepChainShares` — at every charge and every solved charge, KEEP's
  chain profile is exact.

## Modeling decisions

* The chain is `CountableSkeleton.passStop` (production `true` the pass); the row is a sequence
  `q : ℕ → [0, ∞]`, positive and summable, and the tails are `Σ' j, q (n + j)`.
* The shares are a share vector, not a law: KEEP's chain is the image of the row's shares, and
  exactness is read at every positive solved charge (no charge floor).

## Scope

* Rows with a zero share or of infinite total are not treated (a tail may vanish and the shares
  read `0/0`).
* Only the order of the enumeration is used; other choice tries are not treated.

## Tags

countable skeleton, chain grammar, grouping, KEEP, share profile, exact profile
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

open ENNReal (tsum_nat_add_eq_add_tsum tsum_nat_add_ne_zero_of_pos tsum_ne_zero_of_pos
  tsum_nat_add_ne_top)

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **KEEP's shares on the choice chain of a row `q`**: at `R_n` the choice of `q_n` has
`q_n/tail_n` and the pass has `tail_{n+1}/tail_n`, with `tail_n = Σ_j q_{n+j}`. Both read `0` where
that sum is `0` or `∞`. -/
def keepChainShares (q : ℕ → ℝ≥0∞) :
    ∀ n, passStop.Production n → ℝ≥0∞ :=
  fun n b => cond b ((∑' j, q (n + 1 + j)) / ∑' j, q (n + j)) (q n / ∑' j, q (n + j))

variable {q : ℕ → ℝ≥0∞}

/-- **KEEP's chain shares are a share profile** for a summable row of positive shares. -/
theorem isShareProfile_keepChainShares (hq : ∀ n, 0 < q n) (htop : ∑' j, q j ≠ ⊤) :
    passStop.IsShareProfile (keepChainShares q) := by
  refine ⟨fun n b => ⟨?_, ?_⟩, fun n => ?_⟩
  · cases b
    · exact ENNReal.div_pos (hq n).ne' (tsum_nat_add_ne_top htop n)
    · exact ENNReal.div_pos (tsum_nat_add_ne_zero_of_pos hq (n + 1)) (tsum_nat_add_ne_top htop n)
  · cases b
    · exact ENNReal.div_ne_top (ne_top_of_le_ne_top (tsum_nat_add_ne_top htop n)
        (by rw [tsum_nat_add_eq_add_tsum]; exact le_self_add)) (tsum_nat_add_ne_zero_of_pos hq n)
    · exact ENNReal.div_ne_top (tsum_nat_add_ne_top htop (n + 1)) (tsum_nat_add_ne_zero_of_pos hq n)
  · change ∑' b : Bool, keepChainShares q n b = 1
    rw [tsum_bool]
    simp only [keepChainShares, cond_false, cond_true]
    rw [ENNReal.div_add_div_same, ← tsum_nat_add_eq_add_tsum,
      ENNReal.div_self (tsum_nat_add_ne_zero_of_pos hq n) (tsum_nat_add_ne_top htop n)]

/-- **The pass products telescope**: `Π_{i<n} tail_{i+1}/tail_i = tail_n/tail_0` over the pass
shares of KEEP's chain of a summable row `q` of positive shares, with `tail_n = Σ_j q_{n+j}`. -/
theorem prod_keepChainShares_true (hq : ∀ n, 0 < q n) (htop : ∑' j, q j ≠ ⊤) (n : ℕ) :
    ∏ i ∈ range n, keepChainShares q i true = (∑' j, q (n + j)) / ∑' j, q j := by
  induction n with
  | zero =>
    simp only [range_zero, prod_empty, zero_add]
    exact (ENNReal.div_self (tsum_ne_zero_of_pos hq) htop).symm
  | succ n ih =>
    rw [prod_range_succ, ih]
    simp only [keepChainShares, cond_true]
    simp only [div_eq_mul_inv]
    calc (∑' j, q (n + j)) * (∑' j, q j)⁻¹ * ((∑' j, q (n + 1 + j)) * (∑' j, q (n + j))⁻¹)
        = (∑' j, q (n + 1 + j)) * (∑' j, q j)⁻¹ *
            ((∑' j, q (n + j)) * (∑' j, q (n + j))⁻¹) := by ring
      _ = (∑' j, q (n + 1 + j)) * (∑' j, q j)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (tsum_nat_add_ne_zero_of_pos hq n)
          (tsum_nat_add_ne_top htop n), mul_one]

/-- **The pass products of KEEP's chain tend to zero**, for a summable row of positive shares. -/
theorem tendsto_prod_keepChainShares_true (hq : ∀ n, 0 < q n) (htop : ∑' j, q j ≠ ⊤) :
    Tendsto (fun n => ∏ i ∈ range n, keepChainShares q i true) atTop (𝓝 0) := by
  simp_rw [prod_keepChainShares_true hq htop]
  have h := ENNReal.tendsto_sum_nat_add q htop
  simp_rw [add_comm _ (_ : ℕ)] at h
  have h' := ENNReal.Tendsto.mul_const h (Or.inr (ENNReal.inv_ne_top.2 (tsum_ne_zero_of_pos hq)))
  rw [zero_mul] at h'
  simp only [div_eq_mul_inv]
  exact h'

/-- **KEEP's pass shares telescope to zero**: for a row `q` of positive entries and finite total,
the product of the first `n` pass shares of KEEP's chain is the tail ratio `T_n/T_0`, and it tends
to zero. -/
theorem keepChainShares_pass_product {q : ℕ → ℝ≥0∞} (hq : ∀ n, 0 < q n)
    (htop : ∑' j, q j ≠ ⊤) :
    (∀ n, ∏ i ∈ range n, keepChainShares q i true = (∑' j, q (n + j)) / ∑' j, q j) ∧
      Tendsto (fun n => ∏ i ∈ range n, keepChainShares q i true) atTop (𝓝 0) :=
  ⟨prod_keepChainShares_true hq htop, tendsto_prod_keepChainShares_true hq htop⟩

/-- **The root-choice law of KEEP's chain finishes** from every rule, for a summable row of positive
shares. -/
theorem extinctionVector_keepChainShares (hq : ∀ n, 0 < q n) (htop : ∑' j, q j ≠ ⊤) (n : ℕ) :
    passStop.extinctionVector (keepChainShares q) n = 1 := by
  have hsp := isShareProfile_keepChainShares hq htop
  have h := chain_extinctionVector_eq_of_linear
    (⟨hsp.isClosedShareProfile.toPMF⟩ : passStop.ProperLaw)
    (fun _ b => by cases b <;> simp) n
  change passStop.extinctionVector (keepChainShares q) n =
    1 - ⨅ j, ∏ i ∈ range j, chainMean (fun _ b => b.toNat) (keepChainShares q) (n + i) at h
  rw [h]
  have hmean : ∀ i, chainMean (fun _ b => b.toNat) (keepChainShares q) i =
      keepChainShares q i true := fun i => by
    rw [chainMean, tsum_bool]
    simp
  simp_rw [hmean]
  have hzero : ⨅ j, ∏ i ∈ range j, keepChainShares q (n + i) true = 0 := by
    have ht := (tendsto_add_atTop_iff_nat n).2 (tendsto_prod_keepChainShares_true hq htop)
    have hsplit : ∀ j, ∏ i ∈ range (j + n), keepChainShares q i true =
        (∏ i ∈ range n, keepChainShares q i true) *
          ∏ i ∈ range j, keepChainShares q (n + i) true := fun j => by
      rw [add_comm j n, prod_range_add]
    have hpos : ∏ i ∈ range n, keepChainShares q i true ≠ 0 := by
      rw [prod_keepChainShares_true hq htop]
      exact ENNReal.div_ne_zero.2 ⟨tsum_nat_add_ne_zero_of_pos hq n, htop⟩
    have hfin : ∏ i ∈ range n, keepChainShares q i true ≠ ⊤ := by
      rw [prod_keepChainShares_true hq htop]
      exact ENNReal.div_ne_top (tsum_nat_add_ne_top htop n) (tsum_ne_zero_of_pos hq)
    simp only [hsplit] at ht
    have h2 := ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.inv_ne_top.2 hpos))
    simp only [← mul_assoc, ENNReal.inv_mul_cancel hpos hfin, one_mul, mul_zero] at h2
    exact le_antisymm (ge_of_tendsto h2 (Eventually.of_forall fun j => iInf_le _ j)) zero_le
  rw [hzero, tsub_zero]

/-- **KEEP's chain profile is exact**: at every charge and every solved charge, the harmonic part of
KEEP's chain shares vanishes at every rule, for a summable row of positive shares. -/
theorem isExactAt_keepChainShares (hq : ∀ n, 0 < q n) (htop : ∑' j, q j ≠ ⊤)
    {γ : ∀ n, passStop.Production n → ℝ≥0} {x : ℕ → ℝ≥0∞}
    (hx : passStop.IsSolvedCharge γ (keepChainShares q) x) :
    passStop.IsExactAt γ (keepChainShares q) x := by
  funext n
  exact hx.harmonicPart_eq_zero_of_reach (isShareProfile_keepChainShares hq htop)
    (extinctionVector_keepChainShares hq htop n) Relation.ReflTransGen.refl

end CountableSkeleton

end PricedGrammars

end
