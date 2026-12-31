/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Countable.TreeSystem
public import PricedGrammars.Witness.CountableEventChainWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ChainFinishingCriterion

/-!
# An irreducible linear chain indexed by an event sequence: finishing

An *event sequence* `ev : ℕ → Bool` marks the stages `t` at which something happens. The return
chain `R_t → ⟨R_{t+1}⟩ | a | ⟨R_0⟩` carries the return law: the exit `a` with the probability of
the finishing family (`1/2` at an event, `2^{−(t+2)}` otherwise), the return to `R_0` with
probability `2^{−(t+3)}`, and the pass with the rest. The skeleton is linear (one reference per
production), every rule returns to `R_0` and `R_0` reaches every rule, so the mean matrix is
irreducible. The law finishes from `R_0` exactly when there are infinitely many events: with
finitely many, its finishing probabilities lie below those of the pass/stop chain stopping at every
exit and return, which survives because the exits and returns have a finite sum; with infinitely
many, the probability of passing `n` consecutive rules tends to zero, and the fixed-point equation
of the tree system forces finishing from `R_0`.

## Main definitions

* `CountableSkeleton.EventChainWitness.returnChain` — the return chain.
* `CountableSkeleton.EventChainWitness.returnLaw` — the return law of an event sequence.
* `CountableSkeleton.EventChainWitness.returnPassLaw` — the pass/stop law stopping at every exit
  and return.

## Main results

* `EventChainWitness.extinctionVector_returnLaw_zero_eq_one_iff` — the return law finishes from
  `R_0` iff there are infinitely many events.
* `EventChainWitness.isIrreducible_meanMatrix_returnLaw` — its mean matrix is irreducible.
* `EventChainWitness.isPositiveLaw_returnLaw`, `productive_returnChain`,
  `refsBoundedBy_one_returnChain` — the law is strictly positive, every rule is productive and
  every production has at most one reference.
* `EventChainWitness.extinctionVector_returnLaw_le` — the finishing probabilities lie below those of
  `returnPassLaw`.

## Modeling decisions

* **Productions `Fin 3`.** `0` the pass, `1` the terminal `a`, `2` the return; the skeleton does
  not depend on the event sequence, only the law does.
* **The fixed point read in reals.** The finishing probabilities take values in `[0, 1]`; the
  argument for infinitely many events reads the fixed-point equation through `ENNReal.toReal`.

## Scope

One skeleton and one family of laws; the event sequence is arbitrary. Finishing is proved from
`R_0`, the start; finishing from the other rules is not stated here. Nothing here formalises
computability or the arithmetical hierarchy: no degree and no completeness is claimed.

## Tags

witness, countable skeleton, event sequence, finishing probabilities, irreducible kernel, linear
skeleton
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EventChainWitness


open PassStopChainsWitness (passLaw passLaw_rows terminalShare_passStop)

/-- The reference multisets of the return chain at `R_t`: `0` the pass `⟨R_{t+1}⟩`, `1` the terminal
`a`, `2` the return `⟨R_0⟩`. -/
def returnMult (t : ℕ) : Fin 3 → ℕ →₀ ℕ
  | 0 => Finsupp.single (t + 1) 1
  | 1 => 0
  | 2 => Finsupp.single 0 1

/-- **The return chain**: `R_t → ⟨R_{t+1}⟩ | a | ⟨R_0⟩` on rules `ℕ`, productions `Fin 3` in this
order. -/
abbrev returnChain : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := ⟨0⟩
  mult t p := returnMult t p

/-- The probability of the return at stage `t`: `2^{−(t+3)}`. -/
def returnProb (t : ℕ) : ℝ := ((2 : ℝ) ^ (t + 3))⁻¹

theorem returnProb_pos (t : ℕ) : 0 < returnProb t := by unfold returnProb; positivity

theorem returnProb_le (t : ℕ) : returnProb t ≤ 1 / 8 := by
  unfold returnProb
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  calc (1 / 8 : ℝ)⁻¹ = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ (t + 3) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem finishExit_pos (ev : ℕ → Bool) (t : ℕ) : 0 < finishExit ev t := by
  unfold finishExit; split_ifs <;> positivity

/-- The probability of the pass of the return law at stage `t`: what the exit and the return
leave. -/
def returnPass (ev : ℕ → Bool) (t : ℕ) : ℝ := 1 - finishExit ev t - returnProb t

theorem returnPass_pos (ev : ℕ → Bool) (t : ℕ) : 0 < returnPass ev t := by
  unfold returnPass; linarith [finishExit_le_half ev t, returnProb_le t]

theorem returnPass_le_one (ev : ℕ → Bool) (t : ℕ) : returnPass ev t ≤ 1 := by
  unfold returnPass; linarith [finishExit_pos ev t, returnProb_pos t]

/-- The probabilities of the return law at `R_t`. -/
def returnRow (ev : ℕ → Bool) (t : ℕ) : Fin 3 → ℝ
  | 0 => returnPass ev t
  | 1 => finishExit ev t
  | 2 => returnProb t

theorem returnRow_pos (ev : ℕ → Bool) (t : ℕ) (p : Fin 3) : 0 < returnRow ev t p := by
  fin_cases p
  · exact returnPass_pos ev t
  · exact finishExit_pos ev t
  · exact returnProb_pos t

/-- **The return law** of an event sequence: at `R_t` the exit of the finishing family
(`1/2` at an event, `2^{−(t+2)}` otherwise), the return to `R_0` with probability `2^{−(t+3)}`, and
the pass with the rest. -/
def returnLaw (ev : ℕ → Bool) : returnChain.ProperLaw where
  productionLaw t := (⟨fun p : Fin 3 => ENNReal.ofReal (returnRow ev t p),
    ENNReal.summable.hasSum_iff.mpr (by
      rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun p _ => (returnRow_pos ev t p).le,
        Fin.sum_univ_three]
      simp only [returnRow, returnPass]
      rw [← ENNReal.ofReal_one]
      congr 1
      ring)⟩ : PMF (Fin 3))

theorem returnLaw_rows (ev : ℕ → Bool) (t : ℕ) (p : Fin 3) :
    (returnLaw ev).rows t p = ENNReal.ofReal (returnRow ev t p) := rfl

/-- The return law is strictly positive. -/
theorem isPositiveLaw_returnLaw (ev : ℕ → Bool) : IsPositiveLaw (returnLaw ev) := fun t p =>
  ENNReal.ofReal_pos.mpr (returnRow_pos ev t p)

/-- Every rule of the return chain is productive (each has the terminal production). -/
theorem productive_returnChain : returnChain.Productive := fun _ =>
  IsProductive.step (G := returnChain) (1 : Fin 3) fun _ h => absurd rfl h

/-- The return chain is linear: every production has at most one reference. -/
theorem refsBoundedBy_one_returnChain : returnChain.RefsBoundedBy 1 := by
  intro t p
  fin_cases p <;> simp [refCount, returnMult, Finsupp.degree_single]

/-- **The mean matrix of the return law is irreducible**: every rule returns to `R_0`, which
reaches every rule along the passes. -/
theorem isIrreducible_meanMatrix_returnLaw (ev : ℕ → Bool) :
    (returnChain.meanMatrix (returnLaw ev).rows).IsIrreducible := by
  set K := returnChain.meanMatrix (returnLaw ev).rows
  have hne : ∀ t S (p : Fin 3), returnMult t p S ≠ 0 → K t S ≠ 0 := by
    intro t S p h
    refine (lt_of_lt_of_le ?_ (ENNReal.le_tsum (f := fun p : Fin 3 =>
      (returnLaw ev).rows t p * (returnMult t p S : ℝ≥0∞)) p)).ne'
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (returnRow_pos ev t p)).ne'
      (by exact_mod_cast h)
  have hret : ∀ i, K i 0 ≠ 0 := fun i => hne i 0 2 (by simp [returnMult])
  have hpass : ∀ j, Relation.ReflTransGen (fun a b => K a b ≠ 0) 0 j := by
    intro j
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih => exact ih.tail (hne j (j + 1) 0 (by simp [returnMult]))
  exact fun i j =>
    (Relation.TransGen.single (r := fun a b => K a b ≠ 0) (hret i)).trans_left (hpass j)

/-- The tree system of the return law: `T(f)(R_t) = π_t f(R_{t+1}) + e_t + rt_t f(R_0)`. Here `π_t`,
`e_t` and `rt_t` are the probabilities of the pass, the exit and the return at `R_t`. -/
theorem generatingMap_returnLaw (ev : ℕ → Bool) (f : ℕ → ℝ≥0∞) (t : ℕ) :
    returnChain.generatingMap (returnLaw ev).rows f t =
      ENNReal.ofReal (returnPass ev t) * f (t + 1) + ENNReal.ofReal (finishExit ev t) +
        ENNReal.ofReal (returnProb t) * f 0 := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_three]
  simp [returnMult]
  rfl

/-- The pass law of the return law read on the pass/stop chain: exits and returns both stop. -/
def returnPassLaw (ev : ℕ → Bool) : passStop.ProperLaw :=
  passLaw (returnPass ev) (fun t => (returnPass_pos ev t).le) (returnPass_le_one ev)

/-- **The finishing probabilities of the return law lie below those of the pass/stop chain** that
stops wherever the return law exits or returns. -/
theorem extinctionVector_returnLaw_le (ev : ℕ → Bool) :
    returnChain.extinctionVector (returnLaw ev).rows ≤
      passStop.extinctionVector (returnPassLaw ev).rows := by
  refine extinctionVector_le_of_generatingMap_le fun t => ?_
  set q := passStop.extinctionVector (returnPassLaw ev).rows
  have hfix := congrFun (generatingMap_extinctionVector (G := passStop) (returnPassLaw ev).rows) t
  rw [generatingMap_returnLaw]
  rw [generatingMap_apply, tsum_bool] at hfix
  simp only [returnPassLaw, passLaw_rows, Bool.false_eq_true, if_false, if_true,
    Bool.toNat_false, Bool.toNat_true, Finsupp.single_zero, Finsupp.prod_zero_index, mul_one,
    Finsupp.prod_single_index, pow_zero, pow_one] at hfix
  change ENNReal.ofReal (1 - returnPass ev t) + ENNReal.ofReal (returnPass ev t) * q (t + 1) =
    q t at hfix
  have hq0 : q 0 ≤ 1 := extinctionVector_le_one (returnPassLaw ev) 0
  calc ENNReal.ofReal (returnPass ev t) * q (t + 1) + ENNReal.ofReal (finishExit ev t) +
        ENNReal.ofReal (returnProb t) * q 0
      ≤ ENNReal.ofReal (returnPass ev t) * q (t + 1) + ENNReal.ofReal (finishExit ev t) +
        ENNReal.ofReal (returnProb t) := by gcongr; exact mul_le_of_le_one_right' hq0
    _ = q t := by
      rw [← hfix, show 1 - returnPass ev t = finishExit ev t + returnProb t by
        unfold returnPass; ring, ENNReal.ofReal_add (finishExit_pos ev t).le
        (returnProb_pos t).le]
      ring

theorem tsum_ofReal_returnProb_ne_top : ∑' t, ENNReal.ofReal (returnProb t) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∑' t : ℕ, (2⁻¹ : ℝ≥0∞) ^ t) ?_ ?_
  · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  · refine ENNReal.tsum_le_tsum fun t => ?_
    have h2 : (2⁻¹ : ℝ≥0∞) ^ t = ENNReal.ofReal ((1 / 2) ^ t) := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    rw [h2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [returnProb, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

/-- **Finitely many events: the return law survives from `R_0`.** -/
theorem extinctionVector_returnLaw_zero_lt_one (ev : ℕ → Bool)
    (hfin : {t | ev t = true}.Finite) :
    returnChain.extinctionVector (returnLaw ev).rows 0 < 1 := by
  refine lt_of_le_of_lt (extinctionVector_returnLaw_le ev 0) ?_
  refine lt_of_le_of_ne (extinctionVector_le_one (returnPassLaw ev) 0) fun h1 => ?_
  have hterm : ∀ j, passStop.terminalShare (returnPassLaw ev).rows j =
      ENNReal.ofReal (finishExit ev j) + ENNReal.ofReal (returnProb j) := by
    intro j
    rw [terminalShare_passStop, returnPassLaw, passLaw_rows, if_neg (by simp),
      ← ENNReal.ofReal_add (finishExit_pos ev j).le (returnProb_pos j).le]
    congr 1
    unfold returnPass
    ring
  have hlt : ∀ j, passStop.terminalShare (returnPassLaw ev).rows (0 + j) < 1 := by
    intro j
    rw [hterm, ← ENNReal.ofReal_add (finishExit_pos ev _).le (returnProb_pos _).le,
      ENNReal.ofReal_lt_one]
    linarith [returnPass_pos ev (0 + j), show returnPass ev (0 + j) =
      1 - finishExit ev (0 + j) - returnProb (0 + j) from rfl]
  have htop := (chain_extinctionVector_eq_one_iff (fun _ b => Bool.toNat_le b)
    (fun n => (returnPassLaw ev).tsum_rows n) hlt).mp h1
  simp_rw [zero_add, hterm, ENNReal.tsum_add] at htop
  rcases ENNReal.add_eq_top.mp htop with h | h
  · exact ((tsum_ofReal_finishExit_eq_top_iff ev).mp h) hfin
  · exact tsum_ofReal_returnProb_ne_top h

/-- **Infinitely many events: the return law finishes from `R_0`.** -/
theorem extinctionVector_returnLaw_zero_eq_one (ev : ℕ → Bool)
    (hinf : {t | ev t = true}.Infinite) :
    returnChain.extinctionVector (returnLaw ev).rows 0 = 1 := by
  set q := returnChain.extinctionVector (returnLaw ev).rows
  have hle : ∀ t, q t ≤ 1 := fun t => extinctionVector_le_one (returnLaw ev) t
  have hne : ∀ t, q t ≠ ⊤ := fun t => ne_top_of_le_ne_top ENNReal.one_ne_top (hle t)
  set Q : ℕ → ℝ := fun t => (q t).toReal
  have hQle : ∀ t, Q t ≤ 1 := fun t =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hle t)
  have hQ0 : ∀ t, 0 ≤ Q t := fun t => ENNReal.toReal_nonneg
  have hfix : ∀ t, Q t = returnPass ev t * Q (t + 1) + finishExit ev t + returnProb t * Q 0 := by
    intro t
    have h := congrFun (generatingMap_extinctionVector (G := returnChain) (returnLaw ev).rows) t
    rw [generatingMap_returnLaw] at h
    have := congrArg ENNReal.toReal h.symm
    have h1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := returnPass ev t)) (hne (t + 1))
    have h2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := returnProb t)) (hne 0)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1, ENNReal.ofReal_ne_top⟩) h2,
      ENNReal.toReal_add h1 ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (returnPass_pos ev t).le,
      ENNReal.toReal_ofReal (finishExit_pos ev t).le,
      ENNReal.toReal_ofReal (returnProb_pos t).le] at this
    exact this
  set u : ℕ → ℝ := fun n => ∏ i ∈ range n, returnPass ev i
  set S : ℕ → ℝ := fun n => ∑ i ∈ range n, u i * finishExit ev i
  have hid : ∀ n, Q 0 * u n = (1 - Q 0) * S n + u n * Q n := by
    intro n
    induction n with
    | zero => simp [u, S]
    | succ n ih =>
      simp only [u, S, prod_range_succ, sum_range_succ] at ih ⊢
      have hf := hfix n
      have hπ : returnPass ev n = 1 - finishExit ev n - returnProb n := rfl
      linear_combination ih + (∏ i ∈ range n, returnPass ev i) * hf +
        Q 0 * (∏ i ∈ range n, returnPass ev i) * hπ
  have hu0 : ∀ n, 0 ≤ u n := fun n => prod_nonneg fun i _ => (returnPass_pos ev i).le
  have hpow : ∀ n, u n ≤ (1 / 2) ^ ((range n).filter fun t => ev t = true).card := by
    intro n
    induction n with
    | zero => simp [u]
    | succ n ih =>
      simp only [u] at ih ⊢
      rw [prod_range_succ, Finset.range_add_one, filter_insert]
      cases hev : ev n
      · simp only [Bool.false_eq_true, if_false]
        exact (mul_le_of_le_one_right (hu0 n) (returnPass_le_one ev n)).trans ih
      · simp only [if_true]
        rw [card_insert_of_notMem (by simp), pow_succ]
        refine mul_le_mul ih ?_ (returnPass_pos ev n).le (by positivity)
        unfold returnPass finishExit
        rw [if_pos hev]
        linarith [returnProb_pos n]
  have hbound : ∀ n, 1 ≤ n → (1 - Q 0) * finishExit ev 0 ≤ u n := by
    intro n hn
    have hS : finishExit ev 0 ≤ S n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      simp only [S]
      rw [add_comm, sum_range_succ']
      simp only [u, range_zero, prod_empty, one_mul]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ =>
        mul_nonneg (hu0 _) (finishExit_pos ev _).le)
    calc (1 - Q 0) * finishExit ev 0 ≤ (1 - Q 0) * S n :=
          mul_le_mul_of_nonneg_left hS (by linarith [hQle 0])
      _ = u n * (Q 0 - Q n) := by linarith [hid n]
      _ ≤ u n * 1 := mul_le_mul_of_nonneg_left (by linarith [hQ0 n, hQle 0]) (hu0 n)
      _ = u n := mul_one _
  have hzero : (1 - Q 0) * finishExit ev 0 ≤ 0 := by
    by_contra hpos'
    have hpos := not_le.mp hpos'
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨F, hFE, hcard⟩ := hinf.exists_subset_card_eq k
    set n := F.sup id + 1
    have hsub : F ⊆ (range n).filter fun t => ev t = true := by
      intro t ht
      simp only [mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le (le_sup (f := id) ht), hFE ht⟩
    have hk' : ((1 : ℝ) / 2) ^ ((range n).filter fun t => ev t = true).card ≤ (1 / 2) ^ k := by
      rw [← hcard]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card hsub)
    linarith [hbound n (by omega), hpow n]
  have hQ : 1 ≤ Q 0 := by
    have := finishExit_pos ev 0
    nlinarith
  refine le_antisymm (hle 0) ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_of_le_toReal hQ

/-- **The return law finishes from `R_0` iff there are infinitely many events.** -/
theorem extinctionVector_returnLaw_zero_eq_one_iff (ev : ℕ → Bool) :
    returnChain.extinctionVector (returnLaw ev).rows 0 = 1 ↔ {t | ev t = true}.Infinite :=
  ⟨fun h hfin => (extinctionVector_returnLaw_zero_lt_one ev hfin).ne h,
    extinctionVector_returnLaw_zero_eq_one ev⟩

end EventChainWitness

end CountableSkeleton

end PricedGrammars
