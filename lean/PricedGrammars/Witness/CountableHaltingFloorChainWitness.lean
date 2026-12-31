/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CodedHypothesisRefutation
public import PricedGrammars.Witness.CountableComputablePresentationWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Computability.Halting
import PricedGrammars.Countable.PassStopHarmonicRay
import PricedGrammars.Witness.CountableExactnessHaltingWitness

/-!
# Witness: the charge floor is neither semi-decidable nor co-semi-decidable

On the pass/stop chain `R_k → a | ⟨R_{k+1}⟩`, presented computably over the codes of partial
recursive functions, two charges read the halting of a code `c` on an input `n`. The first, the drop
charge, charges both productions of `R_k` with `1` while `c` has not halted on `n` within `k` steps
and with `2^{-k}` once it has; the second, the rise charge, does the reverse. Both are positive
charges and computable rows. The drop charge has a floor exactly when `c` never halts on `n`, the
rise charge exactly when it halts. Hence on one presented family with a computable positive charge
row, over a productive skeleton, "some positive constant is at most every charge" is not recursively
enumerable and neither is its negation.

The floor given as a code behaves differently: by
`CountableSkeleton.EnumeratedPresentation.rePred_not_isChargeFloorCode` a wrong code is refuted
in finite time. It is never confirmed: on the drop charges the code of `1/2` is a floor code
exactly when `c` never halts, which is not recursively enumerable.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.HaltingFloorChainWitness`.

* `halfPowCharge` — on the pass/stop chain, the charge `2^{-k}` at the levels `k` where a
  Boolean sequence holds and `1` elsewhere, on both productions.
* `dropCharge`, `riseCharge` — the halfPow charges of the sequence "`c` has halted on `n` within
  `k` steps" and of its negation.
* `floorChainCharge` — the two as one family over `Bool × Code`: the drop charge at `false`, the
  rise charge at `true`.

## Main results

* `isPositiveCharge_halfPowCharge`, `isComputableRow_halfPowCharge` — the halfPow charge is
  positive, and over a coded parameter it is a computable row of the presented pass/stop chain
  when the sequence is computable.
* `hasChargeFloor_halfPowCharge_iff` — it has a charge floor exactly when the sequence holds at
  finitely many levels.
* `hasChargeFloor_dropCharge_iff`, `hasChargeFloor_riseCharge_iff` — the drop charge has a floor
  exactly when `c` never halts on `n`; the rise charge exactly when it halts.
* `not_rePred_hasChargeFloor_dropCharge`, `rePred_not_hasChargeFloor_dropCharge`,
  `rePred_hasChargeFloor_riseCharge`, `not_rePred_not_hasChargeFloor_riseCharge` — the floor of
  the drop charges is co-semi-decidable and not semi-decidable as a predicate of the code; the
  floor of the rise charges is semi-decidable and not co-semi-decidable.
* `floorChainCharge_hasChargeFloor_not_rePred` — on the one family over `Bool × Code`: the
  skeleton is productive, the charge is a positive computable row, and neither the floor nor its
  negation is recursively enumerable.
* `isChargeFloorCode_dropCharge_iff`, `not_rePred_isChargeFloorCode_dropCharge` — the code of
  `1/2` is a floor code of the drop charge exactly when `c` never halts on `n`, so being a floor
  code is not recursively enumerable.

## Modeling decisions

* **One skeleton, charges that read the code.** The skeleton is the shipped pass/stop chain
  `CountableSkeleton.passStop`, the same for every code; only the charge
  depends on the code, through the shipped bounded halting test
  `CountableSkeleton.HaltingChainWitness.halted`. Both productions of a rule carry the same
  charge.
* **Uniformity in the code.** The predicates are predicates of the code at a fixed input `n`, so
  the statements are reductions from the halting problem on input `n` (Mathlib's
  `ComputablePred.halting_problem_re` and `ComputablePred.halting_problem_not_re`).

## Scope

This module is a witness: one hand-built chain grammar with charges built from the halting
problem; nothing here is a result about every admissible grammar. It shows that the floor, as a
property of the charge, admits neither a semi-decision nor a co-semi-decision procedure that is
uniform over presented families with computable positive charge rows
(`CountableSkeleton.HaltingFloorChainWitness.not_rePred_hasChargeFloor_dropCharge`,
`CountableSkeleton.HaltingFloorChainWitness.not_rePred_not_hasChargeFloor_riseCharge`). No level
of the arithmetical hierarchy is stated.

## Tags

witness, countable skeleton, pass/stop chain, charge floor, floor code, halting problem,
recursively enumerable, computable presentation
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace HaltingFloorChainWitness

open HaltingChainWitness (halted halted_mono exists_halted_iff)


open ComputablePresentationWitness (passStopComputablePresentation)

/-- **The halfPow charge** of a Boolean sequence `t` on the pass/stop chain: both productions of
`R_k` are charged `2^{-k}` where `t k` holds and `1` where it does not. -/
def halfPowCharge (t : ℕ → Bool) : ∀ k, passStop.Production k → ℝ≥0 :=
  fun k _ ↦ bif t k then 2⁻¹ ^ k else 1

/-- **The drop charge** of a code `c` at input `n`: `1` at the levels before `c` halts on `n`,
`2^{-k}` at the levels `k` from the halt on. -/
def dropCharge (n : ℕ) (c : Code) : ∀ k, passStop.Production k → ℝ≥0 :=
  halfPowCharge (halted c n)

/-- **The rise charge** of a code `c` at input `n`: `2^{-k}` at the levels `k` before `c` halts
on `n`, `1` from the halt on. -/
def riseCharge (n : ℕ) (c : Code) : ∀ k, passStop.Production k → ℝ≥0 :=
  halfPowCharge fun k ↦ !halted c n k

/-- **The floor chain charges** as one family over `Bool × Code`: the drop charge of the code at
`false`, the rise charge at `true`. -/
def floorChainCharge (n : ℕ) (x : Bool × Code) : ∀ k, passStop.Production k → ℝ≥0 :=
  halfPowCharge fun k ↦ bif x.1 then !halted x.2 n k else halted x.2 n k

/-- At `false` the floor chain charge is the drop charge. -/
theorem floorChainCharge_false (n : ℕ) (c : Code) :
    floorChainCharge n (false, c) = dropCharge n c := by
  funext k p
  simp [floorChainCharge, dropCharge]

/-- At `true` the floor chain charge is the rise charge. -/
theorem floorChainCharge_true (n : ℕ) (c : Code) :
    floorChainCharge n (true, c) = riseCharge n c := by
  funext k p
  simp [floorChainCharge, riseCharge]

/-- The halfPow charge is a positive charge. -/
theorem isPositiveCharge_halfPowCharge (t : ℕ → Bool) :
    passStop.IsPositiveCharge (halfPowCharge t) := by
  intro k p
  unfold halfPowCharge
  cases t k <;> simp

/-- **The halfPow charge is a computable row** of the presented pass/stop chain over a coded
parameter, when the Boolean sequence is computable jointly in the parameter and the level. -/
theorem isComputableRow_halfPowCharge {α : Type*} [Primcodable α] {t : α → ℕ → Bool}
    (ht : Computable₂ t) :
    (passStopComputablePresentation α).IsComputableRow
      fun a k p ↦ (halfPowCharge (t a) k p : ℝ≥0∞) := by
  refine ⟨fun a q ↦ bif t a q.1 then FracCode.pow (some (1, 1)) q.1 else FracCode.ofNat 1,
    ?_, fun a k p ↦ ?_⟩
  · exact (Computable.cond (ht.comp Computable.fst (Computable.fst.comp Computable.snd))
      (FracCode.primrec₂_pow.to_comp.comp (Computable.const _)
        (Computable.fst.comp Computable.snd)) (Computable.const _)).to₂
  · unfold halfPowCharge
    cases h : t a k
    · simp [h]
    · simp [h, ENNReal.coe_inv, ENNReal.inv_pow, one_add_one_eq_two]

/-- **The halfPow charge has a floor exactly when the sequence holds at finitely many levels**:
from some level on the sequence is false. -/
theorem hasChargeFloor_halfPowCharge_iff (t : ℕ → Bool) :
    passStop.HasChargeFloor (halfPowCharge t) ↔ ∃ K, ∀ k, K ≤ k → t k = false := by
  constructor
  · rintro ⟨c, hc, hle⟩
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hc (show (2⁻¹ : ℝ≥0) < 1 by norm_num)
    refine ⟨K, fun k hk ↦ ?_⟩
    by_contra h
    have h' : t k = true := by simpa using h
    have := hle k false
    simp only [halfPowCharge, h', cond_true] at this
    exact absurd ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_lt hK)
      (not_lt.2 this)
  · rintro ⟨K, hK⟩
    refine ⟨2⁻¹ ^ K, by positivity, fun k p ↦ ?_⟩
    unfold halfPowCharge
    by_cases hk : K ≤ k
    · simp only [hK k hk, cond_false]
      exact pow_le_one₀ (by positivity) (by norm_num)
    · cases t k
      · simp only [cond_false]
        exact pow_le_one₀ (by positivity) (by norm_num)
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_le.1 hk).le

/-- **The drop charge has a floor exactly when the code never halts** on the input. -/
theorem hasChargeFloor_dropCharge_iff (n : ℕ) (c : Code) :
    passStop.HasChargeFloor (dropCharge n c) ↔ ¬ (c.eval n).Dom := by
  rw [dropCharge, hasChargeFloor_halfPowCharge_iff, ← exists_halted_iff]
  constructor
  · rintro ⟨K, hK⟩ ⟨k, hk⟩
    have := hK (max K k) (le_max_left _ _)
    rw [halted_mono (le_max_right _ _) hk] at this
    exact absurd this (by simp)
  · intro h
    exact ⟨0, fun k _ ↦ by simpa using fun hk ↦ h ⟨k, hk⟩⟩

/-- **The rise charge has a floor exactly when the code halts** on the input. -/
theorem hasChargeFloor_riseCharge_iff (n : ℕ) (c : Code) :
    passStop.HasChargeFloor (riseCharge n c) ↔ (c.eval n).Dom := by
  rw [riseCharge, hasChargeFloor_halfPowCharge_iff, ← exists_halted_iff]
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K, by simpa using hK K le_rfl⟩
  · rintro ⟨K, hK⟩
    exact ⟨K, fun k hk ↦ by simp [halted_mono hk hK]⟩

/-- **The floor of the drop charges is not semi-decidable**: as a predicate of the code, "the
drop charge has a charge floor" is not recursively enumerable. -/
theorem not_rePred_hasChargeFloor_dropCharge (n : ℕ) :
    ¬ REPred fun c ↦ passStop.HasChargeFloor (dropCharge n c) := fun h ↦
  ComputablePred.halting_problem_not_re n (h.of_eq fun c ↦ hasChargeFloor_dropCharge_iff n c)

/-- **The floor of the drop charges is co-semi-decidable**: its failure is recursively
enumerable. -/
theorem rePred_not_hasChargeFloor_dropCharge (n : ℕ) :
    REPred fun c ↦ ¬ passStop.HasChargeFloor (dropCharge n c) :=
  (ComputablePred.halting_problem_re n).of_eq fun c ↦ by
    rw [hasChargeFloor_dropCharge_iff, not_not]

/-- **The floor of the rise charges is semi-decidable**: it is recursively enumerable. -/
theorem rePred_hasChargeFloor_riseCharge (n : ℕ) :
    REPred fun c ↦ passStop.HasChargeFloor (riseCharge n c) :=
  (ComputablePred.halting_problem_re n).of_eq fun c ↦ (hasChargeFloor_riseCharge_iff n c).symm

/-- **The floor of the rise charges is not co-semi-decidable**: its failure is not recursively
enumerable. -/
theorem not_rePred_not_hasChargeFloor_riseCharge (n : ℕ) :
    ¬ REPred fun c ↦ ¬ passStop.HasChargeFloor (riseCharge n c) := fun h ↦
  ComputablePred.halting_problem_not_re n
    (h.of_eq fun c ↦ by rw [hasChargeFloor_riseCharge_iff])

/-- **The charge floor is neither semi-decidable nor co-semi-decidable**: on the pass/stop chain,
a productive skeleton presented computably over `Bool × Code`, the floor chain charges are a
positive charge and a computable row, and neither "the charge has a floor" nor its negation is a
recursively enumerable predicate of the parameter. -/
theorem floorChainCharge_hasChargeFloor_not_rePred (n : ℕ) :
    passStop.Productive ∧
      (passStopComputablePresentation (Bool × Code)).IsComputableRow
        (fun x k p ↦ (floorChainCharge n x k p : ℝ≥0∞)) ∧
      (∀ x, passStop.IsPositiveCharge (floorChainCharge n x)) ∧
      ¬ REPred (fun x ↦ passStop.HasChargeFloor (floorChainCharge n x)) ∧
      ¬ REPred (fun x ↦ ¬ passStop.HasChargeFloor (floorChainCharge n x)) := by
  have hpair : ∀ b : Bool, Computable fun c : Code ↦ (b, c) :=
    fun b ↦ (Computable.const b).pair Computable.id
  refine ⟨passStop_productive, isComputableRow_halfPowCharge ?_,
    fun x ↦ isPositiveCharge_halfPowCharge _, fun h ↦ ?_, fun h ↦ ?_⟩
  · have H : Computable fun y : (Bool × Code) × ℕ ↦ halted y.1.2 n y.2 :=
      (ExactnessHaltingWitness.computable₂_halted n).comp (Computable.snd.comp Computable.fst)
        Computable.snd
    exact (Computable.cond (Computable.fst.comp Computable.fst) (Primrec.not.to_comp.comp H)
      H).to₂
  · have h' : REPred fun c ↦ passStop.HasChargeFloor (floorChainCharge n (false, c)) :=
      Partrec.comp h (hpair false)
    exact not_rePred_hasChargeFloor_dropCharge n
      (h'.of_eq fun c ↦ by rw [floorChainCharge_false])
  · have h' : REPred fun c ↦ ¬ passStop.HasChargeFloor (floorChainCharge n (true, c)) :=
      Partrec.comp h (hpair true)
    exact not_rePred_not_hasChargeFloor_riseCharge n
      (h'.of_eq fun c ↦ by rw [floorChainCharge_true])

/-- **The code of `1/2` is a floor code of the drop charge exactly when the code never halts** on
the input. -/
theorem isChargeFloorCode_dropCharge_iff (n : ℕ) (c : Code) :
    passStop.IsChargeFloorCode (dropCharge n c) (some (1, 1)) ↔ ¬ (c.eval n).Dom := by
  have hhalf : ENNReal.ofFracCode (some (1, 1)) = 2⁻¹ := by
    simp [one_add_one_eq_two]
  rw [← exists_halted_iff]
  constructor
  · rintro ⟨-, -, hle⟩ ⟨k, hk⟩
    have hK := hle (max k 2) false
    simp only [dropCharge, halfPowCharge, halted_mono (le_max_left k 2) hk, cond_true,
      hhalf] at hK
    have h2 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 2⁻¹ := by simp
    rw [← h2, ENNReal.coe_le_coe] at hK
    have h4 := hK.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right k 2))
    rw [← NNReal.coe_le_coe] at h4
    norm_num at h4
  · intro h
    refine ⟨by simp [hhalf], by simp [hhalf], fun k p ↦ ?_⟩
    have hk : halted c n k = false := by simpa using fun hk ↦ h ⟨k, hk⟩
    simp [dropCharge, halfPowCharge, hk, hhalf]

/-- **A floor code is never confirmed**: as a predicate of the code `c`, "the code of `1/2` is a
floor code of the drop charge" is not recursively enumerable, although its failure is
(`CountableSkeleton.ComputablePresentation.rePred_not_isChargeFloorCode`). -/
theorem not_rePred_isChargeFloorCode_dropCharge (n : ℕ) :
    ¬ REPred fun c ↦ passStop.IsChargeFloorCode (dropCharge n c) (some (1, 1)) := fun h ↦
  ComputablePred.halting_problem_not_re n (h.of_eq fun c ↦ isChargeFloorCode_dropCharge_iff n c)

end HaltingFloorChainWitness

end CountableSkeleton

end PricedGrammars
