/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SingleVectorCertificate
public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountablePassStopChainsWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealProductDivergence
import PricedGrammars.Witness.CountableSafeWallLimitWitness

/-!
# Finishing and infinite expected size are not closed on the pass/stop chain

On the pass/stop chain `R_n → ⟨R_{n+1}⟩ | a` (the skeleton `passStop`), two
sequences of strictly positive laws converge entrywise to strictly positive limits across the
two properties:

* the law passing with probability `1 − 4^{−(n+1)}` at `n < t` and `1/2` at `n ≥ t` finishes
  from every rule, and tends as `t → ∞` to the surviving law `PassStopChainsWitness.survivingLaw`,
  which does not finish;
* the law passing with probability `1/2` at `n < t` and `(n+1)/(n+2)` at `n ≥ t` has infinite
  expected size from `R_t`, and tends to the law `(1/2, 1/2)`, which is safe.

So finishing, and infinite expected size, are not closed under entrywise limits even inside the
strictly positive laws, and no single-vector certificate with compact values and closed
rule-local conditions certifies exactly the strictly positive laws that finish, or exactly those
of infinite expected size.

## Main definitions

* `CountableSkeleton.PassStopChainsWitness.survivingPrefixLaw` — passes `1 − 4^{−(n+1)}` at
  `n < t`, `1/2` beyond.
* `CountableSkeleton.PassStopChainsWitness.harmonicTailLaw` — passes `1/2` at `n < t`,
  `(n+1)/(n+2)` beyond.

## Main results

* `isFinishing_survivingPrefixLaw`, `tendsto_survivingPrefixLaw_rows` — each law finishes; the
  rows tend to those of `PassStopChainsWitness.survivingLaw`.
* `not_hasFiniteExpectedSize_harmonicTailLaw`, `tendsto_harmonicTailLaw_rows` — each law has
  infinite expected size from `R_t`; the rows tend to those of the law `(1/2, 1/2)`.
* `isFinishing_not_closed`, `infiniteExpectedSize_not_closed` — the two sequences with their
  limits, strictly positive throughout.
* `not_complete_singleVectorCertified_isFinishing`,
  `not_complete_singleVectorCertified_infiniteExpectedSize` — no compact single-vector certificate
  with closed conditions certifies exactly the strictly positive finishing laws, or exactly the
  strictly positive laws of infinite expected size.
(All names are in this module's witness namespace.)

## Modeling decisions

* **Pass laws.** Every law here is `passLaw p` for a pass sequence `p`; probabilities are
  `ENNReal.ofReal` of real expressions.
* **Convergence** is entrywise convergence of the rows as `t → ∞`; here every entry is eventually
  constant.

## Scope

This module is a witness: hand-built laws on one chain with finitely many productions at every rule
and infinitely many rules. It shows that two properties are not closed; it says nothing about which
other properties have complete certificates.

## Tags

witness, countable skeleton, chain grammar, certificate, product topology, finishing, expected size
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PassStopChainsWitness

open InexactChainWitness (halfLaw)

/-! ### The two sequences -/

/-- The pass probabilities of `survivingPrefixLaw t`: `1 − 4^{−(n+1)}` at `n < t`, `1/2` beyond. -/
def survivingPrefixPass (t n : ℕ) : ℝ := if n < t then 1 - (4 ^ (n + 1))⁻¹ else 1 / 2

/-- The pass probabilities of `harmonicTailLaw t`: `1/2` at `n < t`, `(n+1)/(n+2)` beyond. -/
def harmonicTailPass (t n : ℕ) : ℝ := if n < t then 1 / 2 else (n + 1) / (n + 2)

theorem survivingPrefixPass_pos (t n : ℕ) : 0 < survivingPrefixPass t n := by
  unfold survivingPrefixPass
  split_ifs
  · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega)))
  · norm_num

theorem survivingPrefixPass_lt_one (t n : ℕ) : survivingPrefixPass t n < 1 := by
  unfold survivingPrefixPass
  split_ifs
  · exact sub_lt_self _ (by positivity)
  · norm_num

theorem harmonicTailPass_pos (t n : ℕ) : 0 < harmonicTailPass t n := by
  unfold harmonicTailPass
  split_ifs
  · norm_num
  · positivity

theorem harmonicTailPass_lt_one (t n : ℕ) : harmonicTailPass t n < 1 := by
  unfold harmonicTailPass
  split_ifs
  · norm_num
  · exact (div_lt_one (by positivity)).mpr (by linarith)

/-- **The surviving law's passes on the first `t` levels, then halves**: the law passing with
probability `1 − 4^{−(n+1)}` at `R_n` for `n < t` and `1/2` for `n ≥ t`. -/
def survivingPrefixLaw (t : ℕ) : passStop.ProperLaw :=
  passLaw (survivingPrefixPass t) (fun n => (survivingPrefixPass_pos t n).le)
    (fun n => (survivingPrefixPass_lt_one t n).le)

/-- **Halves on the first `t` levels, then the harmonic passes**: the law passing with probability
`1/2` at `R_n` for `n < t` and `(n+1)/(n+2)` for `n ≥ t`. -/
def harmonicTailLaw (t : ℕ) : passStop.ProperLaw :=
  passLaw (harmonicTailPass t) (fun n => (harmonicTailPass_pos t n).le)
    (fun n => (harmonicTailPass_lt_one t n).le)

theorem isPositiveLaw_survivingPrefixLaw (t : ℕ) : IsPositiveLaw (survivingPrefixLaw t) :=
  isPositiveLaw_passLaw _ _ _ (survivingPrefixPass_pos t) (survivingPrefixPass_lt_one t)

theorem isPositiveLaw_harmonicTailLaw (t : ℕ) : IsPositiveLaw (harmonicTailLaw t) :=
  isPositiveLaw_passLaw _ _ _ (harmonicTailPass_pos t) (harmonicTailPass_lt_one t)

/-! ### Finishing is not closed -/

/-- **Each law of the first sequence finishes** from every rule: from `R_n` it passes with
probability `1/2` at every level from `max n t` on. -/
theorem isFinishing_survivingPrefixLaw (t : ℕ) :
    passStop.IsFinishing (survivingPrefixLaw t).rows := by
  funext n
  rw [chain_extinctionVector_eq_of_linear _ (fun _ b => Bool.toNat_le b) n, Pi.one_apply]
  simp only [survivingPrefixLaw, chainMean_passLaw]
  have hbound : ∀ k, ⨅ j, ∏ i ∈ range j, ENNReal.ofReal (survivingPrefixPass t (n + i)) ≤
      (2⁻¹ : ℝ≥0∞) ^ k := fun k => by
    refine (iInf_le _ (t + k)).trans ?_
    rw [prod_range_add]
    have h1 : ∏ i ∈ range t, ENNReal.ofReal (survivingPrefixPass t (n + i)) ≤ 1 :=
      prod_le_one' fun i _ => ENNReal.ofReal_le_one.mpr (survivingPrefixPass_lt_one t _).le
    have h2 : ∏ i ∈ range k, ENNReal.ofReal (survivingPrefixPass t (n + (t + i))) =
        (2⁻¹ : ℝ≥0∞) ^ k := by
      rw [show (2⁻¹ : ℝ≥0∞) ^ k = ∏ _i ∈ range k, (2⁻¹ : ℝ≥0∞) by rw [prod_const, card_range]]
      refine prod_congr rfl fun i _ => ?_
      rw [survivingPrefixPass, if_neg (by omega), one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    rw [h2]
    calc _ ≤ 1 * (2⁻¹ : ℝ≥0∞) ^ k := mul_le_mul_left h1 _
      _ = (2⁻¹ : ℝ≥0∞) ^ k := one_mul _
  have h0 : ⨅ j, ∏ i ∈ range j, ENNReal.ofReal (survivingPrefixPass t (n + i)) = 0 :=
    le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num)) hbound) bot_le
  rw [h0, tsub_zero]

/-- **The first sequence tends to the surviving law**, entry by entry. -/
theorem tendsto_survivingPrefixLaw_rows (n : ℕ) (b : passStop.Production n) :
    Tendsto (fun t => (survivingPrefixLaw t).rows n b) atTop (𝓝 (survivingLaw.rows n b)) :=
  tendsto_atTop_of_eventually_const (i₀ := n + 1) fun t ht => by
    simp only [survivingPrefixLaw, survivingLaw, passLaw_rows, survivingPrefixPass,
      if_pos (show n < t by omega)]

/-- **Finishing is not closed under entrywise limits**: strictly positive finishing laws tending to
the strictly positive surviving law, which does not finish. -/
theorem isFinishing_not_closed :
    (∀ t, IsPositiveLaw (survivingPrefixLaw t) ∧
      passStop.IsFinishing (survivingPrefixLaw t).rows) ∧
    (∀ n (b : passStop.Production n),
      Tendsto (fun t => (survivingPrefixLaw t).rows n b) atTop (𝓝 (survivingLaw.rows n b))) ∧
    IsPositiveLaw survivingLaw ∧ ¬ passStop.IsFinishing survivingLaw.rows :=
  ⟨fun t => ⟨isPositiveLaw_survivingPrefixLaw t, isFinishing_survivingPrefixLaw t⟩,
    tendsto_survivingPrefixLaw_rows, isPositiveLaw_survivingLaw, not_isFinishing_survivingLaw⟩

/-! ### Infinite expected size is not closed -/

/-- The passing products of the second sequence from `R_t`: `(t+1)/(t+j+1)`. -/
theorem prod_chainMean_harmonicTailLaw (t j : ℕ) :
    ∏ i ∈ range j, chainMean (fun _ b => b.toNat) (harmonicTailLaw t).rows (t + i) =
      ENNReal.ofReal ((t + 1) / (t + j + 1)) := by
  simp only [harmonicTailLaw, chainMean_passLaw]
  induction j with
  | zero => simp [div_self (by positivity : (t : ℝ) + 1 ≠ 0)]
  | succ j ih =>
    rw [prod_range_succ, ih, harmonicTailPass, if_neg (by omega),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring

/-- **Each law of the second sequence has infinite expected size** from `R_t`: its passing
products from `R_t` are `(t+1)/(t+j+1) ≥ 1/(j+1)`. -/
theorem not_hasFiniteExpectedSize_harmonicTailLaw (t : ℕ) :
    ¬ passStop.HasFiniteExpectedSize (harmonicTailLaw t).rows := by
  intro h
  apply h t
  rw [chain_expectedSize_apply]
  refine top_unique (ENNReal.tsum_inv_nat_add_one_eq_top.symm.le.trans
    (ENNReal.tsum_le_tsum fun j => ?_))
  rw [prod_chainMean_harmonicTailLaw]
  have hj : ((j : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hj]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t), (j.cast_nonneg : (0 : ℝ) ≤ j)]

/-- **The second sequence tends to the law `(1/2, 1/2)`**, entry by entry. -/
theorem tendsto_harmonicTailLaw_rows (n : ℕ) (b : passStop.Production n) :
    Tendsto (fun t => (harmonicTailLaw t).rows n b) atTop (𝓝 (halfLaw.rows n b)) :=
  tendsto_atTop_of_eventually_const (i₀ := n + 1) fun t ht => by
    rw [harmonicTailLaw, passLaw_rows, harmonicTailPass, if_pos (show n < t by omega),
      InexactChainWitness.halfLaw_rows]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    · simp only [if_true]
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- **Infinite expected size is not closed under entrywise limits**: strictly positive laws of
infinite expected size tending to the law `(1/2, 1/2)`, which is safe. -/
theorem infiniteExpectedSize_not_closed :
    (∀ t, IsPositiveLaw (harmonicTailLaw t) ∧
      ¬ passStop.HasFiniteExpectedSize (harmonicTailLaw t).rows) ∧
    (∀ n (b : passStop.Production n),
      Tendsto (fun t => (harmonicTailLaw t).rows n b) atTop (𝓝 (halfLaw.rows n b))) ∧
    passStop.IsSafeLaw halfLaw :=
  ⟨fun t => ⟨isPositiveLaw_harmonicTailLaw t, not_hasFiniteExpectedSize_harmonicTailLaw t⟩,
    tendsto_harmonicTailLaw_rows, SafeWallLimitWitness.isSafeLaw_halfLaw⟩

/-! ### No complete single-vector certificate -/

/-- **No compact single-vector certificate certifies exactly the finishing laws** among the
strictly positive laws of the pass/stop chain, for any compact value space and closed rule-local
conditions. -/
theorem not_complete_singleVectorCertified_isFinishing {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {F : ℕ → Set ℕ}
    {C : ∀ R, Set ((passStop.Production R → ℝ≥0∞) × (F R → Y))} (hC : ∀ R, IsClosed (C R)) :
    ¬ ∀ Q : passStop.ProperLaw, IsPositiveLaw Q →
      (passStop.IsFinishing Q.rows ↔ Q.rows ∈ passStop.singleVectorCertified F C) :=
  ProperLaw.not_forall_iff_mem_singleVectorCertified_of_tendsto hC
    tendsto_survivingPrefixLaw_rows
    (Eventually.of_forall fun t =>
      ⟨isPositiveLaw_survivingPrefixLaw t, isFinishing_survivingPrefixLaw t⟩)
    isPositiveLaw_survivingLaw not_isFinishing_survivingLaw

/-- **No compact single-vector certificate certifies exactly the laws of infinite expected size**
among the strictly positive laws of the pass/stop chain, for any compact value space and closed
rule-local conditions. -/
theorem not_complete_singleVectorCertified_infiniteExpectedSize {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] {F : ℕ → Set ℕ}
    {C : ∀ R, Set ((passStop.Production R → ℝ≥0∞) × (F R → Y))} (hC : ∀ R, IsClosed (C R)) :
    ¬ ∀ Q : passStop.ProperLaw, IsPositiveLaw Q →
      (¬ passStop.HasFiniteExpectedSize Q.rows ↔
        Q.rows ∈ passStop.singleVectorCertified F C) :=
  ProperLaw.not_forall_iff_mem_singleVectorCertified_of_tendsto hC
    tendsto_harmonicTailLaw_rows
    (Eventually.of_forall fun t =>
      ⟨isPositiveLaw_harmonicTailLaw t, not_hasFiniteExpectedSize_harmonicTailLaw t⟩)
    SafeWallLimitWitness.isSafeLaw_halfLaw.1
    (not_not.mpr SafeWallLimitWitness.isSafeLaw_halfLaw.2)

end PassStopChainsWitness

end CountableSkeleton

end PricedGrammars

end
