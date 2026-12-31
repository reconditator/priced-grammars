/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ChainComputablePresentation
public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountableHaltingChainWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Computability.Halting
import PricedGrammars.Classical.Computability.PrimrecElementary
import PricedGrammars.Countable.ProductiveRestriction
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Witness.CountableExactnessHaltingWitness

/-!
# Witness: without a productive skeleton the harmonic part is not upper semicomputable

For every code `c` of a partial recursive function, the chain `R_0, R_1, …` with productions
`Bool` at every level: level `0`, and every level `n` by which `c` has halted on input `0` within
`n` steps, is open, `R_n → a | ⟨R_{n+1}⟩`; every other level is closed, `R_n → ⟨R_{n+1}⟩ |
⟨R_{n+1}⟩`. At the unit charge and the share profile of the pass/stop chain of
`InexactChainWitness` (`sp(a at R_n) = 1/(2(2 + 2^n))`) at every level, the harmonic part of the
solved charge at `R_0` is `0` when `c` does not halt on input `0` (the levels past `0` are not
productive, their solved charge is `∞`, and the pass at `R_0` gets probability `0`), and at least
`1/6` when it halts (past the first open level the chain is the pass/stop chain with harmonic part
`2^n`). The family has a computable presentation with the unit charge and the shares as
computable rows, so an upper semicomputable harmonic part would make non-halting recursively
enumerable.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.HarmonicPartHaltingWitness`.

* `opened`, `haltRefs`, `haltChain` — the open levels, the references, and the chain of a code.
* `levelCharge`, `candidate` — the solved charge of a halting code's chain, level by level.
* `haltChainComputablePresentation` — the computable presentation of the chains over the codes.
* `rootHarmonicPart` — the harmonic part of the solved charge at level `0`.

## Main results

* `haltChain_harmonicPart_not_isUpperSemicomputable` — on the presented chains at the unit charge
  (a charge floor) and a share profile, both computable rows: level `0` is productive in every
  chain, a chain is productive iff its code halts on input `0`, the harmonic part at level `0` is
  `0` or at least `1/6` as the code does not halt or halts, and the harmonic part of the solved
  charge is not upper semicomputable, uniformly in the code and the level.
* `chargedLfp_eq_candidate` — for a halting code the solved charge is `candidate`.
* `harmonicPart_zero_dichotomy`, `productive_iff`, `isComputableRow_shares`.

## Modeling decisions

* **One family over the codes.** Uniformity in the code is the parameter of a
  `ComputablePresentation`; the chain of a code is a `chain` skeleton whose numbers of references
  are computable in the code and the level, presented by `chainComputablePresentation`.
* **The shares do not depend on the code.** They are `InexactChainWitness.shares` at every level
  of every chain; at a closed level both productions reference the next level, so the share
  vector prices the pass of that level at its solved charge `1 + x(n+1)`.
* **The solved charge by uniqueness.** For a halting code the candidate is a solved charge, so it
  is the least fixed point under the unit charge's floor at share scale one
  (`eq_chargedLfp_of_hasChargeFloor`). For a code that does not halt the solved charge at level
  `1` is `∞` because level `1` is not productive (`chargedLfp_eq_top_iff_not_isProductive`).
* **The reduction.** "Not upper semicomputable" is refuted through
  `ENNReal.isUpperSemicomputable_iff_rePred` at the threshold `1/6` and Mathlib's
  `ComputablePred.halting_problem_not_re`.

## Scope

This module is a witness: one hand-built family of chain grammars; nothing here is a result
about every admissible grammar. It shows that productivity cannot be dropped from the upper
semicomputability of the harmonic part on a computable presentation under a charge floor at a
share profile, even read at a rule that is productive in every member of the family. It states
nothing about the lower side, about other charges or shares, or about the degree of the harmonic
part beyond the reduction from the complement of halting. The lower bound `1/6` is not sharp.

## Tags

witness, countable skeleton, chain grammar, computable presentation, harmonic part, upper
semicomputable, halting problem, productive rule
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace HarmonicPartHaltingWitness

open HaltingChainWitness

open InexactChainWitness (shares solvedCharge isShareProfile_shares)

/-- **The open levels** of the chain of a code `c`: level `0`, and every level `n` by which `c`
has halted on input `0` within `n` steps. -/
def opened (c : Code) (n : ℕ) : Bool := decide (n = 0) || halted c 0 n

/-- **The references of the productions of level `n`** in the chain of `c`, productions `Bool`:
at an open level `false` is the terminal `a` and `true` references the next level once; at a
closed level both productions reference the next level once. -/
def haltRefs (c : Code) (n : ℕ) (b : Bool) : ℕ := bif opened c n then b.toNat else 1

/-- **The chain of a code** `c`: `R_n → a | ⟨R_{n+1}⟩` at an open level, `R_n → ⟨R_{n+1}⟩ |
⟨R_{n+1}⟩` at a closed one. -/
abbrev haltChain (c : Code) : CountableSkeleton ℕ := chain (fun _ => Bool) (haltRefs c)

/-- At an open level the references are those of the pass/stop chain. -/
theorem haltRefs_of_opened {c : Code} {n : ℕ} (h : opened c n = true) (b : Bool) :
    haltRefs c n b = b.toNat := by
  simp [haltRefs, h]

/-- At a closed level both productions reference the next level once. -/
theorem haltRefs_of_not_opened {c : Code} {n : ℕ} (h : opened c n = false) (b : Bool) :
    haltRefs c n b = 1 := by
  simp [haltRefs, h]

/-- The shares `InexactChainWitness.shares` are a share profile of the chain of every code. -/
theorem isShareProfile (c : Code) : (haltChain c).IsShareProfile shares :=
  isShareProfile_shares

/-- The pricing step reads only the references of its own level. -/
theorem chainPricingStep_congr {k k' : ℕ → Bool → ℕ} {n : ℕ} (h : ∀ b, k n b = k' n b)
    (γ : ℕ → Bool → ℝ≥0) (m : ℕ → Bool → ℝ≥0∞) (u : ℝ≥0∞) :
    chainPricingStep k γ m n u = chainPricingStep k' γ m n u := by
  simp only [chainPricingStep, h]

/-! ### When the code does not halt -/

theorem opened_eq_false_of_not_dom {c : Code} (hc : ¬ (c.eval 0).Dom) {n : ℕ} (hn : n ≠ 0) :
    opened c n = false := by
  have : halted c 0 n = false := by
    cases h : halted c 0 n
    · rfl
    · exact absurd ((exists_halted_iff c 0).1 ⟨n, h⟩) hc
  simp [opened, hn, this]

theorem not_isProductive_one {c : Code} (hc : ¬ (c.eval 0).Dom) :
    ¬ (haltChain c).IsProductive 1 := by
  rw [chain_isProductive_iff]
  rintro ⟨j, hj, p, hp⟩
  rw [haltRefs_of_not_opened (opened_eq_false_of_not_dom hc (by omega))] at hp
  exact one_ne_zero hp

/-- For a code that does not halt on input `0` the harmonic part at level `0` is `0`. Here the
charge is the unit charge and the shares are `InexactChainWitness.shares`. -/
theorem harmonicPart_zero_of_not_dom {c : Code} (hc : ¬ (c.eval 0).Dom) :
    (haltChain c).harmonicPart (haltChain c).unitCharge shares
      ((haltChain c).chargedLfp (haltChain c).unitCharge shares) 0 = 0 := by
  have h1 : (haltChain c).chargedLfp (haltChain c).unitCharge shares 1 = ⊤ :=
    (chargedLfp_eq_top_iff_not_isProductive (isShareProfile c).1 hasChargeFloor_unitCharge
      (fun R ↦ ((isShareProfile c).2 R).le)).2 (not_isProductive_one hc)
  rw [chain_harmonicPart_apply]
  refine le_antisymm ((iInf_le _ 1).trans (le_of_eq ?_)) zero_le
  have h0 : opened c 0 = true := by simp [opened]
  rw [range_one, prod_singleton, zero_add, chainMean, tsum_bool]
  simp only [chain_pricingOutput_apply, haltRefs_of_opened h0, zero_add, h1]
  simp

/-! ### When the code halts -/

/-- **The charge at level `n ≥ 1`** when the first open level past `0` is `T`: `2 + 2^n` at an
open level, `(T − n) + 2 + 2^T` below it. -/
def levelCharge (T n : ℕ) : ℝ≥0∞ := if T ≤ n then 2 + 2 ^ n else ((T - n : ℕ) : ℝ≥0∞) + 2 + 2 ^ T

/-- **The candidate solved charge** of the chain of `c` when its first open level past `0` is `T`:
`levelCharge T` at every level past `0`, and the pricing step of level `0` at level `0`. Here the
charge is the unit charge and the shares are `InexactChainWitness.shares`. -/
def candidate (c : Code) (T n : ℕ) : ℝ≥0∞ :=
  if n = 0 then chainPricingStep (haltRefs c) (haltChain c).unitCharge shares 0 (levelCharge T 1)
  else levelCharge T n

/-- A halting code has a first step `T ≥ 1` by which it has halted on input `0`. -/
theorem exists_firstHalt {c : Code} (hc : (c.eval 0).Dom) :
    ∃ T, 1 ≤ T ∧ ∀ n, halted c 0 n = true ↔ T ≤ n := by
  classical
  have hex := (exists_halted_iff c 0).2 hc
  refine ⟨Nat.find hex, Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_, fun n ↦
    ⟨fun h ↦ Nat.find_min' hex h, fun h ↦ halted_mono h (Nat.find_spec hex)⟩⟩
  have hT := Nat.find_spec hex
  rw [h0] at hT
  exact absurd hT (by simp [halted, Code.evaln])

section Halting

variable {c : Code} {T : ℕ} (hT : ∀ n, halted c 0 n = true ↔ T ≤ n)

include hT in
theorem opened_iff (n : ℕ) : opened c n = true ↔ n = 0 ∨ T ≤ n := by
  simp [opened, hT]

theorem levelCharge_ne_top (T n : ℕ) : levelCharge T n ≠ ⊤ := by
  unfold levelCharge
  split_ifs <;> finiteness

theorem two_pow_le_levelCharge (T n : ℕ) : (2 : ℝ≥0∞) ^ T ≤ levelCharge T n := by
  unfold levelCharge
  split_ifs with h
  · exact (pow_le_pow_right' one_le_two h).trans le_add_self
  · exact le_add_self

theorem levelCharge_pos (T n : ℕ) : 0 < levelCharge T n :=
  (ENNReal.pow_pos two_pos T).trans_le (two_pow_le_levelCharge T n)

theorem one_add_levelCharge_succ {n : ℕ} (h : n < T) :
    1 + levelCharge T (n + 1) = levelCharge T n := by
  unfold levelCharge
  rw [if_neg (show ¬ T ≤ n by omega)]
  split_ifs with h'
  · obtain rfl : T = n + 1 := by omega
    rw [show n + 1 - n = 1 by omega]
    push_cast
    ring
  · rw [show T - n = T - (n + 1) + 1 by omega]
    push_cast
    ring

theorem shares_false_add_true (n : ℕ) : shares n false + shares n true = 1 := by
  have h : ∑' b : Bool, shares n b = 1 := isShareProfile_shares.2 n
  rwa [tsum_bool] at h

include hT in
/-- `levelCharge T` solves the pricing step at every level past `0` of the chain of `c`, for a code
`c` that has halted on input `0` within `n` steps exactly when `T ≤ n`. Here the charge is the unit
charge and the shares are `InexactChainWitness.shares`. -/
theorem step_levelCharge {n : ℕ} (hn : 1 ≤ n) :
    chainPricingStep (haltRefs c) (haltChain c).unitCharge shares n (levelCharge T (n + 1)) =
      levelCharge T n := by
  by_cases hTn : T ≤ n
  · rw [chainPricingStep_congr (k' := fun _ b ↦ b.toNat)
      (haltRefs_of_opened ((opened_iff hT n).2 (Or.inr hTn)))]
    rw [levelCharge, if_pos (by omega), levelCharge, if_pos hTn]
    exact InexactChainWitness.chainPricingStep_solvedCharge n
  · have hcl : opened c n = false := by
      cases h : opened c n
      · rfl
      · exact absurd ((opened_iff hT n).1 h) (by omega)
    rw [chainPricingStep_congr (k' := fun _ _ ↦ 1) (haltRefs_of_not_opened hcl),
      ← one_add_levelCharge_succ (not_le.1 hTn)]
    simp only [chainPricingStep, tsum_bool, Nat.cast_one, one_mul, unitCharge, ENNReal.coe_one]
    rw [ENNReal.div_add_div_same, shares_false_add_true, one_div, inv_inv]

theorem opened_zero (c : Code) : opened c 0 = true := by simp [opened]

theorem one_le_candidate_zero (c : Code) (T : ℕ) : 1 ≤ candidate c T 0 := by
  rw [candidate, if_pos rfl, chainPricingStep, ENNReal.one_le_inv, tsum_bool,
    ← shares_false_add_true 0]
  gcongr <;> exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' le_self_add)

theorem candidate_zero_ne_top (c : Code) (T : ℕ) : candidate c T 0 ≠ ⊤ := by
  rw [candidate, if_pos rfl, chainPricingStep, ENNReal.inv_ne_top, tsum_bool]
  refine (ne_of_gt ?_)
  refine lt_of_lt_of_le ?_ le_self_add
  simp [haltRefs_of_opened (opened_zero c), shares, unitCharge]
  finiteness

include hT in
theorem isSolvedCharge_candidate :
    (haltChain c).IsSolvedCharge (haltChain c).unitCharge shares (candidate c T) := by
  rw [chain_isSolvedCharge_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · rcases n with _ | n
    · exact one_pos.trans_le (one_le_candidate_zero c T)
    · simpa [candidate] using levelCharge_pos T (n + 1)
  · rcases n with _ | n
    · exact candidate_zero_ne_top c T
    · simpa [candidate] using levelCharge_ne_top T (n + 1)
  · rcases n with _ | n
    · simp [candidate]
    · simpa [candidate] using step_levelCharge hT (n := n + 1) (by omega)

include hT in
/-- **The solved charge of the chain of a halting code**: where `c` has halted on input `0` within
`n` steps exactly when `T ≤ n`, the least fixed point of the chain of `c` is `candidate c T`. Here
the charge is the unit charge and the shares are `InexactChainWitness.shares`. -/
theorem chargedLfp_eq_candidate :
    (haltChain c).chargedLfp (haltChain c).unitCharge shares = candidate c T :=
  (eq_chargedLfp_of_hasChargeFloor hasChargeFloor_unitCharge
    (fun R ↦ ((isShareProfile c).2 R).le) (isSolvedCharge_candidate hT)).symm

/-- The chain mean at level `0` of the law the candidate prices. Here the charge is the unit charge
and the shares are `InexactChainWitness.shares`. -/
theorem chainMean_zero (c : Code) (T : ℕ) :
    chainMean (haltRefs c) ((haltChain c).pricingOutput (haltChain c).unitCharge shares
      (candidate c T)) 0 = shares 0 true * candidate c T 0 / (1 + levelCharge T 1) := by
  rw [chainMean, tsum_bool]
  simp [chain_pricingOutput_apply, haltRefs_of_opened (opened_zero c), unitCharge, candidate]

include hT in
/-- The chain mean past level `0` of the law the candidate prices, where `c` has halted on input `0`
within `n` steps exactly when `T ≤ n`: it is `1/2` from level `T` on and `1` below level `T`. Here
the charge is the unit charge and the shares are `InexactChainWitness.shares`. -/
theorem chainMean_succ (i : ℕ) :
    chainMean (haltRefs c) ((haltChain c).pricingOutput (haltChain c).unitCharge shares
      (candidate c T)) (i + 1) = if T ≤ i + 1 then 2⁻¹ else 1 := by
  have hx : ∀ j, candidate c T (j + 1) = levelCharge T (j + 1) := fun j ↦ by simp [candidate]
  rw [chainMean, tsum_bool]
  simp only [chain_pricingOutput_apply, hx]
  split_ifs with hTi
  · have hop := haltRefs_of_opened ((opened_iff hT (i + 1)).2 (Or.inr hTi))
    have h2 := congrFun (congrFun InexactChainWitness.pricingOutput_solvedCharge (i + 1)) true
    rw [chain_pricingOutput_apply, InexactChainWitness.halfLaw_rows] at h2
    rw [levelCharge, if_pos hTi, levelCharge, if_pos (by omega)]
    simp only [hop, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, mul_zero,
      mul_one, zero_mul, zero_add]
    simpa [solvedCharge, unitCharge] using h2
  · have hcl : opened c (i + 1) = false := by
      cases h : opened c (i + 1)
      · rfl
      · exact absurd ((opened_iff hT (i + 1)).1 h) (by omega)
    simp only [haltRefs_of_not_opened hcl, Nat.cast_one, mul_one, one_mul, unitCharge,
      ENNReal.coe_one]
    rw [one_add_levelCharge_succ (not_le.1 hTi), ENNReal.div_add_div_same, ← add_mul,
      shares_false_add_true, one_mul,
      ENNReal.div_self (levelCharge_pos T _).ne' (levelCharge_ne_top T _)]

include hT in
theorem prod_chainMean_succ (hT1 : 1 ≤ T) (k : ℕ) :
    ∏ i ∈ range k, chainMean (haltRefs c) ((haltChain c).pricingOutput
      (haltChain c).unitCharge shares (candidate c T)) (i + 1) = 2⁻¹ ^ (k + 1 - T) := by
  induction k with
  | zero => simp [show 1 - T = 0 by omega]
  | succ k ih =>
    rw [prod_range_succ, ih, chainMean_succ hT]
    split_ifs with h
    · rw [show k + 1 + 1 - T = k + 1 - T + 1 by omega, pow_succ]
    · rw [show k + 1 + 1 - T = k + 1 - T by omega, mul_one]

theorem two_pow_le_mul_levelCharge (T k : ℕ) :
    (2 : ℝ≥0∞) ^ T ≤ 2⁻¹ ^ (k + 1 - T) * levelCharge T (k + 1) := by
  by_cases h : T ≤ k + 1
  · rw [← InexactChainWitness.inv_two_pow_mul_two_pow_add T (k + 1 - T),
      show T + (k + 1 - T) = k + 1 by omega, levelCharge, if_pos h]
    gcongr
    exact le_add_self
  · rw [show k + 1 - T = 0 by omega, pow_zero, one_mul]
    exact two_pow_le_levelCharge T (k + 1)

theorem one_add_levelCharge_one_le (hT1 : 1 ≤ T) :
    1 + levelCharge T 1 ≤ 3 * 2 ^ T := by
  have hlt := Nat.lt_two_pow_self (n := T)
  have key : 1 + levelCharge T 1 ≤ ((3 * 2 ^ T : ℕ) : ℝ≥0∞) := by
    unfold levelCharge
    split_ifs with h
    · have : T = 1 := by omega
      subst this
      norm_num
    · have h' : (1 : ℝ≥0∞) + (((T - 1 : ℕ) : ℝ≥0∞) + 2 + 2 ^ T) =
          ((1 + (T - 1) + 2 + 2 ^ T : ℕ) : ℝ≥0∞) := by push_cast; ring
      rw [h']
      exact_mod_cast (by omega : 1 + (T - 1) + 2 + 2 ^ T ≤ 3 * 2 ^ T)
  simpa using key

theorem inv_six_le_chainMean_zero_mul (c : Code) (hT1 : 1 ≤ T) :
    6⁻¹ ≤ shares 0 true * candidate c T 0 / (1 + levelCharge T 1) * 2 ^ T := by
  have hs : (2⁻¹ : ℝ≥0∞) ≤ shares 0 true := by
    simp only [shares, if_true, pow_zero]
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
    calc (2⁻¹ : ℝ≥0∞) * 6 = 2⁻¹ * 2 * 3 := by ring
      _ = 3 := by rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 5 := by norm_num
  have h1 : 2⁻¹ * 1 / (3 * 2 ^ T) ≤ shares 0 true * candidate c T 0 / (1 + levelCharge T 1) :=
    ENNReal.div_le_div (mul_le_mul' hs (one_le_candidate_zero c T))
      (one_add_levelCharge_one_le hT1)
  have h3 : (2⁻¹ * 1 / (3 * 2 ^ T) * 2 ^ T : ℝ≥0∞) ≤
      shares 0 true * candidate c T 0 / (1 + levelCharge T 1) * 2 ^ T := by gcongr
  refine le_trans (le_of_eq ?_) h3
  have h2 : (2 : ℝ≥0∞) ^ T ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ T ≠ ⊤ := by finiteness
  rw [mul_one, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_assoc, mul_assoc, ENNReal.inv_mul_cancel h2 h2', mul_one,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

include hT in
/-- For a halting code the harmonic part at level `0` is at least `1/6`. Here the charge is the unit
charge and the shares are `InexactChainWitness.shares`. -/
theorem inv_six_le_harmonicPart (hT1 : 1 ≤ T) :
    6⁻¹ ≤ (haltChain c).harmonicPart (haltChain c).unitCharge shares
      ((haltChain c).chargedLfp (haltChain c).unitCharge shares) 0 := by
  rw [chargedLfp_eq_candidate hT, chain_harmonicPart_apply]
  refine le_iInf fun j ↦ ?_
  rcases j with _ | k
  · simp only [range_zero, prod_empty, one_mul, add_zero]
    exact le_trans (by norm_num) (one_le_candidate_zero c T)
  · simp only [zero_add]
    rw [prod_range_succ', prod_chainMean_succ hT hT1, chainMean_zero,
      show candidate c T (k + 1) = levelCharge T (k + 1) by simp [candidate], mul_comm _ (_ / _),
      mul_assoc]
    refine (inv_six_le_chainMean_zero_mul c hT1).trans ?_
    gcongr
    exact two_pow_le_mul_levelCharge T k

end Halting

/-! ### Productivity and the dichotomy -/

/-- Level `0` is productive in the chain of every code. -/
theorem isProductive_zero (c : Code) : (haltChain c).IsProductive 0 :=
  (chain_isProductive_iff _).2 ⟨0, le_rfl, false, by simp [haltRefs_of_opened (opened_zero c)]⟩

/-- The chain of a code is productive iff the code halts on input `0`. -/
theorem productive_iff (c : Code) : (haltChain c).Productive ↔ (c.eval 0).Dom := by
  refine ⟨fun h ↦ by_contra fun hc ↦ not_isProductive_one hc (h 1), fun hc n ↦ ?_⟩
  obtain ⟨T, -, hT⟩ := exists_firstHalt hc
  exact (chain_isProductive_iff _).2 ⟨max n T, le_max_left _ _, false, by
    rw [haltRefs_of_opened ((opened_iff hT _).2 (Or.inr (le_max_right _ _)))]; rfl⟩

/-- **The dichotomy at level `0`**: the harmonic part of the solved charge at level `0` is `0` when
the code does not halt on input `0`, and at least `1/6` when it halts. Here the charge is the unit
charge and the shares are `InexactChainWitness.shares`. -/
theorem harmonicPart_zero_dichotomy (c : Code) :
    (¬ (c.eval 0).Dom → (haltChain c).harmonicPart (haltChain c).unitCharge shares
      ((haltChain c).chargedLfp (haltChain c).unitCharge shares) 0 = 0) ∧
    ((c.eval 0).Dom → 6⁻¹ ≤ (haltChain c).harmonicPart (haltChain c).unitCharge shares
      ((haltChain c).chargedLfp (haltChain c).unitCharge shares) 0) := by
  refine ⟨harmonicPart_zero_of_not_dom, fun hc ↦ ?_⟩
  obtain ⟨T, hT1, hT⟩ := exists_firstHalt hc
  exact inv_six_le_harmonicPart hT hT1

/-! ### The presentation and the rows -/

theorem computable₂_opened : Computable₂ opened :=
  (Primrec.or.to_comp.comp (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 0))
    (ExactnessHaltingWitness.computable₂_halted 0)).to₂

/-- **The computable presentation of the chains of the codes**: at level `n` of the chain of `c`
the productions are the positions `0` (`false`) and `1` (`true`); at an open level position `i`
lists the next level `i` times, at a closed level once. -/
def haltChainComputablePresentation : ComputablePresentation haltChain :=
  chainComputablePresentation (Pr := fun _ _ ↦ Bool) (k := haltRefs)
    (len := fun _ _ ↦ 2) (refs := fun c q ↦ bif opened c q.1 then q.2 else 1)
    (Computable.const 2).to₂
    (Computable.cond (computable₂_opened.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd) (Computable.const 1)).to₂
    (fun _ _ ↦ finTwoEquiv.symm) fun _ _ b ↦ by cases b <;> rfl

theorem natCast_sub_one_add_one (n : ℕ) :
    ((2 * (2 + 2 ^ n) - 1 : ℕ) : ℝ≥0∞) + 1 = 2 * (2 + 2 ^ n) := by
  have h : 1 ≤ 2 * (2 + 2 ^ n) := Nat.succ_le_of_lt (by positivity)
  rw [← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add, Nat.sub_add_cancel h]
  push_cast
  ring

/-- The shares `InexactChainWitness.shares` are a computable row of the presented chains of the
codes. -/
theorem isComputableRow_shares :
    haltChainComputablePresentation.IsComputableRow fun _ ↦ shares := by
  have hD : Primrec fun q : ℕ × ℕ ↦ 2 * (2 + 2 ^ q.1) - 1 :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp
      (Primrec.const 2) (Primrec.nat_two_pow.comp Primrec.fst))) (Primrec.const 1)
  have hN : Primrec fun q : ℕ × ℕ ↦ 3 + 2 * 2 ^ q.1 :=
    Primrec.nat_add.comp (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_two_pow.comp Primrec.fst))
  have hc : Primrec fun q : ℕ × ℕ ↦ (some (bif decide (q.2 = 0) then 1 else 3 + 2 * 2 ^ q.1,
      2 * (2 + 2 ^ q.1) - 1) : FracCode) :=
    Primrec.option_some.comp ((Primrec.cond (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0))
      (Primrec.const 1) hN).pair hD)
  refine ⟨fun _ q ↦ some (bif decide (q.2 = 0) then 1 else 3 + 2 * 2 ^ q.1,
    2 * (2 + 2 ^ q.1) - 1), (hc.to_comp.comp Computable.snd).to₂, fun c n b ↦ ?_⟩
  cases b
  · change shares n false = ENNReal.ofFracCode (some (1, 2 * (2 + 2 ^ n) - 1))
    rw [ENNReal.ofFracCode_some, natCast_sub_one_add_one]
    simp [shares]
  · change shares n true = ENNReal.ofFracCode (some (3 + 2 * 2 ^ n, 2 * (2 + 2 ^ n) - 1))
    rw [ENNReal.ofFracCode_some, natCast_sub_one_add_one]
    simp [shares]

/-! ### The harmonic part is not upper semicomputable -/

/-- The harmonic part at level `0` of the solved charge of the chain of `c`. Here the charge is the
unit charge and the shares are `InexactChainWitness.shares`. -/
def rootHarmonicPart (c : Code) : ℝ≥0∞ :=
  (haltChain c).harmonicPart (haltChain c).unitCharge shares
    ((haltChain c).chargedLfp (haltChain c).unitCharge shares) 0

/-- The harmonic part of the solved charge of the chains of the codes is not upper semicomputable,
uniformly in the code and the level. Here the charge is the unit charge and the shares are
`InexactChainWitness.shares`. -/
theorem not_isUpperSemicomputable_harmonicPart :
    ¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ ↦
      (haltChain q.1).harmonicPart (haltChain q.1).unitCharge shares
        ((haltChain q.1).chargedLfp (haltChain q.1).unitCharge shares) q.2 := by
  intro h
  have h0 : ENNReal.IsUpperSemicomputable rootHarmonicPart := by
    have := h.comp (f := fun c : Code ↦ (c, 0)) (Computable.id.pair (Computable.const 0))
    exact this
  rw [ENNReal.isUpperSemicomputable_iff_rePred] at h0
  have h1 : REPred fun c : Code ↦ rootHarmonicPart c < ENNReal.ofFracCode (some (1, 5)) :=
    Partrec.comp h0 (g := fun c : Code ↦ (c, ((1, 5) : ℕ × ℕ)))
      (Computable.id.pair (Computable.const _))
  have h6 : ENNReal.ofFracCode (some (1, 5)) = 6⁻¹ := by
    rw [ENNReal.ofFracCode_some]
    norm_num
  refine ComputablePred.halting_problem_not_re 0 (h1.of_eq fun c ↦ ?_)
  rw [h6]
  by_cases hc : (c.eval 0).Dom
  · exact ⟨fun hlt ↦ absurd ((harmonicPart_zero_dichotomy c).2 hc) (not_le.2 hlt),
      fun h' ↦ absurd hc h'⟩
  · simp only [rootHarmonicPart, (harmonicPart_zero_dichotomy c).1 hc, hc, not_false_eq_true,
      iff_true]
    norm_num

/-- **Without a productive skeleton the harmonic part is not upper semicomputable**: the chains of
the codes have a computable presentation on which the unit charge and the shares are computable
rows; the unit charge has a floor and the shares are a share profile in every chain; level `0` is
productive in every chain, and a chain is productive exactly when its code halts on input `0`; the
harmonic part of the solved charge at level `0` is `0` when the code does not halt and at least
`1/6` when it halts; and the harmonic part of the solved charge is not upper semicomputable,
uniformly in the code and the level. Here the shares are `InexactChainWitness.shares`. -/
theorem haltChain_harmonicPart_not_isUpperSemicomputable :
    haltChainComputablePresentation.IsComputableRow
        (fun c R p ↦ ((haltChain c).unitCharge R p : ℝ≥0∞)) ∧
      haltChainComputablePresentation.IsComputableRow (fun _ ↦ shares) ∧
      (∀ c, (haltChain c).HasChargeFloor (haltChain c).unitCharge) ∧
      (∀ c, (haltChain c).IsShareProfile shares) ∧
      (∀ c, (haltChain c).IsProductive 0) ∧
      (∀ c, (haltChain c).Productive ↔ (c.eval 0).Dom) ∧
      (∀ c, ¬ (c.eval 0).Dom → (haltChain c).harmonicPart (haltChain c).unitCharge shares
        ((haltChain c).chargedLfp (haltChain c).unitCharge shares) 0 = 0) ∧
      (∀ c, (c.eval 0).Dom → 6⁻¹ ≤ (haltChain c).harmonicPart (haltChain c).unitCharge shares
        ((haltChain c).chargedLfp (haltChain c).unitCharge shares) 0) ∧
      ¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ ↦
        (haltChain q.1).harmonicPart (haltChain q.1).unitCharge shares
          ((haltChain q.1).chargedLfp (haltChain q.1).unitCharge shares) q.2 :=
  ⟨haltChainComputablePresentation.isComputableRow_unitCharge, isComputableRow_shares,
    fun _ ↦ hasChargeFloor_unitCharge, isShareProfile, isProductive_zero, productive_iff,
    fun c ↦ (harmonicPart_zero_dichotomy c).1, fun c ↦ (harmonicPart_zero_dichotomy c).2,
    not_isUpperSemicomputable_harmonicPart⟩

end HarmonicPartHaltingWitness

end CountableSkeleton

end PricedGrammars
