/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableTailChainWitness
import PricedGrammars.Countable.ChainHeights
import PricedGrammars.Countable.LinearSizeMass
import PricedGrammars.Witness.CountableClassTHypothesesWitness

/-!
# Pass/stop chains: every positive depth tail and every size law of full support occurs

On the pass/stop chain `R_n → ⟨R_{n+1}⟩ | a`, the law
`CountableSkeleton.TailChainWitness.tailLaw`
of a positive nonincreasing sequence `Tl` passes at `R_n` with probability `Tl_{n+1}/Tl_n`. From
`R_0` a derivation has a node at depth `n` exactly when it passes `n` times, so
`Q_{R_0}(a node at depth n) = 1 − Q_{R_0}(height ≤ n) = Tl_n/Tl_0`: every nonincreasing positive
tail with `Tl_0 = 1` is the depth tail of such a chain. A derivation that stops after `n` passes
has `n + 1` nodes, so the size law from `R_0` is `Q(size = n + 1) = (Tl_n − Tl_{n+1})/Tl_0`; given
a law on `{1, 2, …}` with full support, its tail sums are such a `Tl`, and the chain's size law is
that law.

## Main definitions

* `CountableSkeleton.TailChainWitness.weightTail` — the tail `Σ_{m > n} w(m)` of a weight
  sequence, the tail whose law has size law proportional to `w`.

## Main results

* `CountableSkeleton.TailChainWitness.one_sub_heightMass_tailLaw` — the depth tail from `R_k` is
  `Tl_{k+n}/Tl_k`; from `R_0` with `Tl_0 = 1` it is `Tl_n`: every tail is a chain's.
* `CountableSkeleton.TailChainWitness.tsum_ite_nodeCount_eq_succ_tailLaw` — the size law from
  `R_k` is `(Tl_{k+n} − Tl_{k+n+1})/Tl_k` at size `n + 1`;
  `CountableSkeleton.TailChainWitness.tsum_derivMass_mul_nodeCount_tailLaw` — sums over the
  derivations read by size.
* `CountableSkeleton.TailChainWitness.tsum_ite_nodeCount_eq_succ_weightTail` — for the tail of a
  weight sequence `w` of finite total, positive on `{1, 2, …}`, the size law from `R_k` is
  `w(k + n + 1)/Σ_{m > k} w(m)`; `CountableSkeleton.TailChainWitness.isPositiveLaw_weightTail` —
  strictly positive.
* `CountableSkeleton.TailChainWitness.exists_tailLaw_sizeLaw_eq` — every law on `{1, 2, …}` with
  full support is the size law from `R_0` of the tail law of its tail sums.

## Modeling decisions

* "A node at depth `n`" is read as height above `n` (`CountableSkeleton.Derivation.height` counts
  levels, a single node having height one): its probability is `1 − Q_{R_0}(height ≤ n)`, the
  mass of the infinite derivations included.
* The size law is the mass `Σ_τ [|τ| = n] Q(τ)` of the finite derivations from `R_0` with `n`
  nodes (`CountableSkeleton.Derivation.nodeCount`); a law on `{1, 2, …}` is a `PMF ℕ` vanishing
  at `0`.

## Scope

A witness family on one chain grammar with infinitely many rules: every positive nonincreasing depth
tail with value one at `0` (`CountableSkeleton.TailChainWitness.one_sub_heightMass_tailLaw`) and
every size law of full support on `{1, 2, …}`
(`CountableSkeleton.TailChainWitness.exists_tailLaw_sizeLaw_eq`) occurs on it. Nothing is claimed
about other grammars.

## Tags

witness, countable skeleton, chain grammar, depth tail, size law
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TailChainWitness

open PassStopChainsWitness

variable {Tl : ℕ → ℝ} {hpos : ∀ n, 0 < Tl n} {hanti : Antitone Tl}

/-- **The pass products from any rule telescope**: `Π_{i<n} p_{k+i} = Tl_{k+n}/Tl_k`. Here `p_i` is
the pass probability at `R_i` of the tail law of `Tl`, and `Tl` is positive and nonincreasing. -/
theorem prod_chainMean_tailLaw_add (k n : ℕ) :
    ∏ i ∈ Finset.range n, chainMean (fun _ b => b.toNat) (tailLaw Tl hpos hanti).rows (k + i) =
      ENNReal.ofReal (Tl (k + n) / Tl k) := by
  induction n with
  | zero => simp [div_self (hpos k).ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, tailLaw, chainMean_passLaw,
      ← ENNReal.ofReal_mul (div_nonneg (hpos _).le (hpos _).le)]
    congr 1
    rw [show k + (n + 1) = k + n + 1 by ring]
    field_simp [(hpos (k + n)).ne', (hpos k).ne']

theorem ofReal_div_le_one (hpos : ∀ n, 0 < Tl n) (hanti : Antitone Tl) (k n : ℕ) :
    ENNReal.ofReal (Tl (k + n) / Tl k) ≤ 1 :=
  ENNReal.ofReal_le_one.2 ((div_le_one (hpos k)).2 (hanti (Nat.le_add_right k n)))

/-- The height masses of a tail law from `R_k`: `Q_{R_k}(height ≤ n) = 1 − Tl_{k+n}/Tl_k`. Here `Tl`
is positive and nonincreasing. -/
theorem heightMass_tailLaw (k n : ℕ) :
    passStop.heightMass (tailLaw Tl hpos hanti).rows n k =
      1 - ENNReal.ofReal (Tl (k + n) / Tl k) := by
  rw [heightMass_eq_iterate, chain_iterate_generatingMap_zero_of_linear _ (tailLaw Tl hpos hanti)
    (fun _ b => Bool.toNat_le b) n k, prod_chainMean_tailLaw_add]

/-- **Every tail is a chain's depth tail**: from `R_k` the tail law reaches depth `n` with
probability `Tl_{k+n}/Tl_k`; from `R_0` with `Tl_0 = 1` this is `Tl_n`. Here `Tl` is positive and
nonincreasing. -/
theorem one_sub_heightMass_tailLaw (k n : ℕ) :
    1 - passStop.heightMass (tailLaw Tl hpos hanti).rows n k =
      ENNReal.ofReal (Tl (k + n) / Tl k) := by
  rw [heightMass_tailLaw,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (ofReal_div_le_one hpos hanti k n)]

/-- No derivation has size zero. Here the law is the tail law of a positive nonincreasing `Tl`. -/
theorem tsum_ite_nodeCount_eq_zero_tailLaw (k : ℕ) :
    ∑' τ : passStop.Derivation k,
      (if τ.nodeCount = 0 then passStop.derivMass (tailLaw Tl hpos hanti).rows τ else 0) = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun τ => ?_
  rcases τ with ⟨p, ch⟩
  rw [if_neg]
  rw [Derivation.nodeCount_node]
  omega

/-- **The size law of a tail law** from `R_k`: `Q(size = n + 1) = (Tl_{k+n} − Tl_{k+n+1})/Tl_k`.
Here `Tl` is positive and nonincreasing. -/
theorem tsum_ite_nodeCount_eq_succ_tailLaw (k n : ℕ) :
    ∑' τ : passStop.Derivation k,
        (if τ.nodeCount = n + 1 then passStop.derivMass (tailLaw Tl hpos hanti).rows τ else 0) =
      ENNReal.ofReal ((Tl (k + n) - Tl (k + (n + 1))) / Tl k) := by
  have h := tsum_ite_nodeCount_eq_succ_add_heightMass (tailLaw Tl hpos hanti).rows
    PassStopChainsWitness.refsBoundedBy_one n k
  rw [heightMass_tailLaw, heightMass_tailLaw] at h
  have ha : ENNReal.ofReal (Tl (k + (n + 1)) / Tl k) ≤ ENNReal.ofReal (Tl (k + n) / Tl k) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hanti (by omega)) (hpos k).le)
  have h1 := ofReal_div_le_one hpos hanti k n
  rw [sub_div, ENNReal.ofReal_sub _ (div_nonneg (hpos _).le (hpos k).le)]
  have hne : 1 - ENNReal.ofReal (Tl (k + n) / Tl k) ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  refine (ENNReal.add_left_inj hne).1 (h.trans ?_)
  rw [add_comm (ENNReal.ofReal (Tl (k + n) / Tl k) - _)]
  exact (tsub_add_tsub_cancel h1 ha).symm

/-- **Sums over the derivations by size**: for any `f`, the sum of `Q(τ)·f(|τ|)` over the
derivations from `R_k` is `Σ_n f(n + 1)·(Tl_{k+n} − Tl_{k+n+1})/Tl_k`. Here `Q` is the tail law of
`Tl`, and `Tl` is positive and nonincreasing. -/
theorem tsum_derivMass_mul_nodeCount_tailLaw (f : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑' τ : passStop.Derivation k, passStop.derivMass (tailLaw Tl hpos hanti).rows τ *
        f τ.nodeCount =
      ∑' n : ℕ, f (n + 1) * ENNReal.ofReal ((Tl (k + n) - Tl (k + (n + 1))) / Tl k) := by
  have hsplit : ∀ τ : passStop.Derivation k,
      passStop.derivMass (tailLaw Tl hpos hanti).rows τ * f τ.nodeCount = ∑' m : ℕ,
        f m * (if τ.nodeCount = m then passStop.derivMass (tailLaw Tl hpos hanti).rows τ
          else 0) := fun τ => by
    rw [tsum_eq_single τ.nodeCount fun m hm => by rw [if_neg (Ne.symm hm), mul_zero],
      if_pos rfl, mul_comm]
  rw [tsum_congr hsplit, ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  rw [tsum_eq_zero_add' ENNReal.summable, tsum_ite_nodeCount_eq_zero_tailLaw, mul_zero,
    zero_add]
  exact tsum_congr fun n => by rw [tsum_ite_nodeCount_eq_succ_tailLaw]

/-- **The tail of a weight sequence** `w` on `ℕ`: `Σ_{m > n} w(m)`, as a real number, which is `0`
where the sum is infinite. -/
def weightTail (w : ℕ → ℝ≥0∞) (n : ℕ) : ℝ := (∑' m, if n < m then w m else 0).toReal

/-- The tail sums of a weight sequence peel off one term:
`Σ_{m > n} w(m) = w(n + 1) + Σ_{m > n+1} w(m)`. -/
theorem tailSum_split (w : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' m, if n < m then w m else 0) = w (n + 1) + ∑' m, if n + 1 < m then w m else 0 := by
  rw [← tsum_ite_eq (n + 1) (fun m => w m), ← ENNReal.tsum_add]
  refine tsum_congr fun m => ?_
  by_cases h : m = n + 1
  · subst h
    simp
  · rw [if_neg h, zero_add]
    by_cases h' : n + 1 < m
    · rw [if_pos h', if_pos (by omega)]
    · rw [if_neg h', if_neg (by omega)]

/-- The tail sums of a weight sequence of finite total are finite. -/
theorem tailSum_ne_top {w : ℕ → ℝ≥0∞} (hw : ∑' m, w m ≠ ⊤) (n : ℕ) :
    (∑' m, if n < m then w m else 0) ≠ ⊤ :=
  ne_top_of_le_ne_top hw (ENNReal.tsum_le_tsum fun m => by split_ifs <;> simp)

theorem ofReal_weightTail {w : ℕ → ℝ≥0∞} (hw : ∑' m, w m ≠ ⊤) (n : ℕ) :
    ENNReal.ofReal (weightTail w n) = ∑' m, if n < m then w m else 0 :=
  ENNReal.ofReal_toReal (tailSum_ne_top hw n)

theorem weightTail_succ {w : ℕ → ℝ≥0∞} (hw : ∑' m, w m ≠ ⊤) (n : ℕ) :
    weightTail w n = (w (n + 1)).toReal + weightTail w (n + 1) := by
  rw [weightTail, weightTail, tailSum_split, ENNReal.toReal_add _ (tailSum_ne_top hw _)]
  exact ne_top_of_le_ne_top hw (ENNReal.le_tsum (n + 1))

theorem weightTail_pos {w : ℕ → ℝ≥0∞} (hw : ∑' m, w m ≠ ⊤) (hfull : ∀ n, 0 < n → w n ≠ 0)
    (n : ℕ) : 0 < weightTail w n := by
  refine ENNReal.toReal_pos (fun h => ?_) (tailSum_ne_top hw n)
  rw [tailSum_split] at h
  exact hfull (n + 1) n.succ_pos (add_eq_zero.1 h).1

theorem weightTail_antitone {w : ℕ → ℝ≥0∞} (hw : ∑' m, w m ≠ ⊤) : Antitone (weightTail w) :=
  antitone_nat_of_succ_le fun n => by
    rw [weightTail_succ hw n]
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem ofReal_weightTail_sub {w : ℕ → ℝ≥0∞} (hw : ∑' m, w m ≠ ⊤) (n : ℕ) :
    ENNReal.ofReal (weightTail w n - weightTail w (n + 1)) = w (n + 1) := by
  rw [weightTail_succ hw n, add_sub_cancel_right, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top hw (ENNReal.le_tsum (n + 1))

theorem ofReal_weightTail_sub_div {w : ℕ → ℝ≥0∞} (hw : ∑' m, w m ≠ ⊤)
    (hfull : ∀ n, 0 < n → w n ≠ 0) (k n : ℕ) :
    ENNReal.ofReal ((weightTail w (k + n) - weightTail w (k + (n + 1))) / weightTail w k) =
      w (k + n + 1) / ∑' m, if k < m then w m else 0 := by
  rw [ENNReal.ofReal_div_of_pos (weightTail_pos hw hfull k), ← ofReal_weightTail hw k,
    ← add_assoc, ofReal_weightTail_sub hw]

/-- **The size law of the tail law of a weight sequence** `w`, of finite sum and with `w(n) ≠ 0` for
every `n > 0`, from `R_k`: with `T_k = Σ_{m > k} w(m)`, `Q(size = n + 1) = w(k + n + 1)/T_k`. -/
theorem tsum_ite_nodeCount_eq_succ_weightTail {w : ℕ → ℝ≥0∞} (hw : ∑' m, w m ≠ ⊤)
    (hfull : ∀ n, 0 < n → w n ≠ 0) (k n : ℕ) :
    ∑' τ : passStop.Derivation k, (if τ.nodeCount = n + 1 then passStop.derivMass
        (tailLaw (weightTail w) (weightTail_pos hw hfull) (weightTail_antitone hw)).rows τ
        else 0) =
      w (k + n + 1) / ∑' m, if k < m then w m else 0 := by
  rw [tsum_ite_nodeCount_eq_succ_tailLaw, ofReal_weightTail_sub_div hw hfull]

/-- **Sums over the derivations by size, for a weight sequence** `w` of finite total, positive on
`{1, 2, …}`: from `R_k`, under the tail law `Q` of its tail sums `T_n = Σ_{m > n} w(m)`,
`Σ_τ Q(τ)·f(|τ|) = Σ_n f(n + 1)·w(k + n + 1)/T_k`. -/
theorem tsum_derivMass_mul_nodeCount_weightTail {w : ℕ → ℝ≥0∞} (hw : ∑' m, w m ≠ ⊤)
    (hfull : ∀ n, 0 < n → w n ≠ 0) (f : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑' τ : passStop.Derivation k, passStop.derivMass
        (tailLaw (weightTail w) (weightTail_pos hw hfull) (weightTail_antitone hw)).rows τ *
        f τ.nodeCount =
      ∑' n : ℕ, f (n + 1) * (w (k + n + 1) / ∑' m, if k < m then w m else 0) := by
  rw [tsum_derivMass_mul_nodeCount_tailLaw]
  exact tsum_congr fun n => by rw [ofReal_weightTail_sub_div hw hfull]

/-- The tail law of a weight sequence of finite total, positive on `{1, 2, …}`, is strictly
positive. -/
theorem isPositiveLaw_weightTail {w : ℕ → ℝ≥0∞} (hw : ∑' m, w m ≠ ⊤)
    (hfull : ∀ n, 0 < n → w n ≠ 0) :
    IsPositiveLaw (tailLaw (weightTail w) (weightTail_pos hw hfull) (weightTail_antitone hw)) := by
  have hpos := weightTail_pos hw hfull
  refine isPositiveLaw_passLaw _ _ _ (fun n => div_pos (hpos _) (hpos _)) fun n => ?_
  rw [div_lt_one (hpos n), weightTail_succ hw n]
  refine lt_add_of_pos_left _ (ENNReal.toReal_pos (hfull _ n.succ_pos) ?_)
  exact ne_top_of_le_ne_top hw (ENNReal.le_tsum (n + 1))

/-- **Every size law is a chain's**: a law `π` on `{1, 2, …}` with full support is the size law
from `R_0` of the tail law of its tail sums `Σ_{m > n} π(m)`, whose value at `0` is one. -/
theorem exists_tailLaw_sizeLaw_eq (π : PMF ℕ) (h0 : π 0 = 0) (hfull : ∀ n, 0 < n → π n ≠ 0) :
    ∃ (Tl : ℕ → ℝ) (hpos : ∀ n, 0 < Tl n) (hanti : Antitone Tl), Tl 0 = 1 ∧
      ∀ n, ∑' τ : passStop.Derivation 0,
        (if τ.nodeCount = n then passStop.derivMass (tailLaw Tl hpos hanti).rows τ else 0) =
          π n := by
  have hw : ∑' m, π m ≠ ⊤ := by rw [π.tsum_coe]; exact ENNReal.one_ne_top
  have hT0 : (∑' m, if 0 < m then π m else 0) = 1 := by
    have h := π.tsum_coe
    rw [ENNReal.tsum_eq_add_tsum_ite 0, h0, zero_add] at h
    rw [← h]
    refine tsum_congr fun m => ?_
    rcases m with _ | m <;> simp
  refine ⟨weightTail π, weightTail_pos hw hfull, weightTail_antitone hw, ?_, fun n => ?_⟩
  · rw [weightTail, hT0, ENNReal.toReal_one]
  rcases n with _ | n
  · rw [h0]
    exact tsum_ite_nodeCount_eq_zero_tailLaw 0
  · rw [tsum_ite_nodeCount_eq_succ_weightTail hw hfull, hT0, div_one, zero_add]

end TailChainWitness

end CountableSkeleton

end PricedGrammars
