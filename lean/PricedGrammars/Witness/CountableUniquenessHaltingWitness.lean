/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopChainUniqueness
public import PricedGrammars.Witness.CountableComputablePresentationWitness
public import PricedGrammars.Witness.CountableMissingCentreWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Computability.Halting
import PricedGrammars.Countable.PassStopChainTwoSolvedCharges
import PricedGrammars.Countable.PassStopHarmonicRay
import PricedGrammars.Witness.CountableExactnessHaltingWitness

/-!
# Witness: uniqueness of the solved charge is neither semi-decidable nor co-semi-decidable

On the pass/stop chain `R_k → a | ⟨R_{k+1}⟩` at equal shares `(1/2, 1/2)`, presented computably
over the codes of partial recursive functions, charge every terminal production `1` and the pass
production of `R_k` either `1` or `4^{-k}`, according to a Boolean sequence. At these shares the
share product is `2^{-k}`, so the stop conductances `2^{-k-1}` always have a finite sum, and the
pass resistances `2^{k+1}·γ(p_k)` have a finite sum exactly when the pass charge is `4^{-k}` from
some level on. By the chain criterion on the pass/stop chain, the solved charge is unique exactly
when the pass charge is `1` at infinitely many levels.

Reading the sequence off the halting of a code `c` on an input `n` gives two reductions. With the
pass charge `1` before the halt and `4^{-k}` from the halt on, the solved charge is unique exactly
when `c` never halts; with the reverse, exactly when `c` halts. Hence, on one presented family
over `Bool × Code` with a computable positive charge row and computable equal shares over a
productive skeleton, "the solved charge is unique" is not recursively enumerable and neither is
its negation.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.UniquenessHaltingWitness`.

* `quarterPassCharge` — on the pass/stop chain, the charge `4^{-k}` on the pass production of
  `R_k` at the levels where a Boolean sequence holds, and `1` everywhere else.
* `uniquenessChainCharge` — the quarter pass charges of "`c` has halted on `n` within `k`
  steps" (at `false`) and of its negation (at `true`), as one family over `Bool × Code`.

## Main results

* `isPositiveCharge_quarterPassCharge`, `isComputableRow_quarterPassCharge` — the quarter pass
  charge is positive, and over a coded parameter a computable row of the presented pass/stop
  chain when the sequence is computable.
* `summable_passStopPassResistance_quarterPassCharge_iff`,
  `summable_passStopStopConductance_quarterPassCharge` — at equal shares the pass resistances
  have a finite sum exactly when the sequence holds from some level on; the stop conductances
  always do.
* `existsUnique_isSolvedCharge_quarterPassCharge_iff` — at equal shares the solved charge is
  unique exactly when the sequence fails at infinitely many levels.
* `existsUnique_isSolvedCharge_halted_iff`, `existsUnique_isSolvedCharge_not_halted_iff` — with
  the sequence "`c` has halted on `n` within `k` steps" the solved charge is unique exactly when
  `c` never halts on `n`; with its negation, exactly when `c` halts on `n`.
* `uniquenessChainCharge_existsUnique_not_rePred` — on the one family over `Bool × Code`: the
  skeleton is productive, the charge is a positive computable row, the equal shares are a
  computable share profile, and neither the uniqueness of the solved charge nor its negation is
  a recursively enumerable predicate of the parameter.

## Modeling decisions

* **One skeleton, one share vector, charges that read the code.** The skeleton is the pass/stop
  chain `CountableSkeleton.passStop` and the shares are the equal shares
  `CountableSkeleton.EqualShareChainWitness.halfShares`, the same for every code; only the pass
  charges depend on the code, through the bounded halting test
  `CountableSkeleton.HaltingChainWitness.halted`. Every terminal production is charged `1`.
* **Uniqueness** is `∃! x, passStop.IsSolvedCharge γ halfShares x`: a solved charge exists on
  every member of the family (the least fixed point is one), so this is the same as "any two
  solved charges are equal".
* **Uniformity in the code.** The predicates are predicates of the parameter at a fixed input
  `n`, so the statements are reductions from the halting problem on input `n` (Mathlib's
  `ComputablePred.halting_problem_not_re`), one for each side.

## Scope

This module is a witness: one hand-built chain grammar, at equal shares, with charges built from
the halting problem; nothing here is a result about every admissible grammar. It shows that
uniqueness of the solved charge, without a charge floor, admits neither a semi-decision nor a
co-semi-decision procedure that is uniform over presented families with computable positive
charge rows and computable share rows. No charge floor is assumed, and none is claimed for the
family's charges; under a floor the question is not treated here.
The statement is
`CountableSkeleton.UniquenessHaltingWitness.uniquenessChainCharge_existsUnique_not_rePred`.
No level of the arithmetical hierarchy is stated.

## Tags

witness, countable skeleton, pass/stop chain, solved charge, uniqueness, halting problem,
recursively enumerable, computable presentation
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace UniquenessHaltingWitness

open HaltingChainWitness (halted halted_mono exists_halted_iff)


open EqualShareChainWitness (halfShares isShareProfile_halfShares)

open ComputablePresentationWitness (passStopComputablePresentation)

/-- **The quarter pass charge** of a Boolean sequence `t` on the pass/stop chain: the pass
production of `R_k` is charged `4^{-k}` where `t k` holds and `1` where it does not; every
terminal production is charged `1`. -/
def quarterPassCharge (t : ℕ → Bool) : ∀ k, passStop.Production k → ℝ≥0 :=
  fun k p ↦ bif p && t k then 4⁻¹ ^ k else 1

/-- **The uniqueness chain charges** as one family over `Bool × Code`: at `false` the quarter
pass charge of "the code has halted on `n` within `k` steps", at `true` that of its negation. -/
def uniquenessChainCharge (n : ℕ) (x : Bool × Code) : ∀ k, passStop.Production k → ℝ≥0 :=
  quarterPassCharge fun k ↦ bif x.1 then !halted x.2 n k else halted x.2 n k

/-- The quarter pass charge on the pass/stop chain is a positive charge. -/
theorem isPositiveCharge_quarterPassCharge (t : ℕ → Bool) :
    passStop.IsPositiveCharge (quarterPassCharge t) := by
  intro k p
  unfold quarterPassCharge
  cases (p && t k) <;> simp

/-- **The quarter pass charge is a computable row** of the presented pass/stop chain over a coded
parameter, when the Boolean sequence is computable jointly in the parameter and the level. -/
theorem isComputableRow_quarterPassCharge {α : Type*} [Primcodable α] {t : α → ℕ → Bool}
    (ht : Computable₂ t) :
    (passStopComputablePresentation α).IsComputableRow
      fun a k p ↦ (quarterPassCharge (t a) k p : ℝ≥0∞) := by
  refine ⟨fun a q ↦ bif decide (q.2 = 0) then FracCode.ofNat 1 else
    bif t a q.1 then FracCode.pow (some (1, 3)) q.1 else FracCode.ofNat 1, ?_, fun a k p ↦ ?_⟩
  · exact (Computable.cond
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
      (Computable.const _)
      (Computable.cond (ht.comp Computable.fst (Computable.fst.comp Computable.snd))
        (FracCode.primrec₂_pow.to_comp.comp (Computable.const _)
          (Computable.fst.comp Computable.snd)) (Computable.const _))).to₂
  · cases p
    · change ((quarterPassCharge (t a) k false : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofFracCode (FracCode.ofNat 1)
      simp [quarterPassCharge]
    · change ((quarterPassCharge (t a) k true : ℝ≥0) : ℝ≥0∞) = ENNReal.ofFracCode
        (bif t a k then FracCode.pow (some (1, 3)) k else FracCode.ofNat 1)
      cases h : t a k
      · simp [quarterPassCharge, h]
      · simp [quarterPassCharge, h, ENNReal.ofFracCode_pow, ENNReal.coe_inv, ENNReal.inv_pow]
        norm_num

/-- At equal shares the share product of the pass/stop chain is `2^{-k}`. -/
theorem passStopShareProduct_halfShares (k : ℕ) :
    passStopShareProduct (fun _ b ↦ b.toNat) halfShares k = 2⁻¹ ^ k := by
  simp [passStopShareProduct, halfShares]

/-- On the pass/stop chain at equal shares the pass resistance of `R_k` under the quarter pass
charge is `2^{k+1}` where the sequence fails and `2^{1-k}` where it holds. -/
theorem passStopPassResistance_quarterPassCharge (t : ℕ → Bool) (k : ℕ) :
    passStopPassResistance (fun _ b ↦ b.toNat) (quarterPassCharge t) halfShares k =
      bif t k then 2 * 2⁻¹ ^ k else 2 * 2 ^ k := by
  rw [passStopPassResistance, passStopShareProduct_halfShares]
  cases h : t k
  · simp [quarterPassCharge, h, halfShares]
    field_simp
  · simp [quarterPassCharge, h, halfShares]
    field_simp
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num

/-- On the pass/stop chain at equal shares the stop conductances of the quarter pass charge have a
finite sum. -/
theorem summable_passStopStopConductance_quarterPassCharge (t : ℕ → Bool) :
    Summable (passStopStopConductance (fun _ b ↦ b.toNat) (quarterPassCharge t) halfShares) := by
  have h : passStopStopConductance (fun _ b ↦ b.toNat) (quarterPassCharge t) halfShares =
      fun k ↦ 2⁻¹ * (2⁻¹ : ℝ) ^ k := by
    funext k
    simp [passStopStopConductance, passStopShareProduct_halfShares, quarterPassCharge,
      halfShares, mul_comm]
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- **On the pass/stop chain at equal shares the pass resistances of the quarter pass charge have a
finite sum exactly when the sequence holds from some level on.** -/
theorem summable_passStopPassResistance_quarterPassCharge_iff (t : ℕ → Bool) :
    Summable (passStopPassResistance (fun _ b ↦ b.toNat) (quarterPassCharge t) halfShares) ↔
      ∃ K, ∀ k, K ≤ k → t k = true := by
  constructor
  · intro hs
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
      (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
    refine ⟨K, fun k hk ↦ ?_⟩
    by_contra h
    have h' : t k = false := by simpa using h
    have := hK k hk
    rw [passStopPassResistance_quarterPassCharge, h', cond_false] at this
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  · rintro ⟨K, hK⟩
    refine (summable_nat_add_iff K).1 ?_
    have h : (fun k ↦ passStopPassResistance (fun _ b ↦ b.toNat) (quarterPassCharge t)
        halfShares (k + K)) = fun k ↦ 2 * (2⁻¹ : ℝ) ^ (k + K) := by
      funext k
      rw [passStopPassResistance_quarterPassCharge, hK (k + K) (Nat.le_add_left K k), cond_true]
    rw [h]
    exact ((summable_nat_add_iff K).2
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left _

/-- **On the pass/stop chain at equal shares the solved charge under the quarter pass charge is
unique exactly when the sequence fails at infinitely many levels.** -/
theorem existsUnique_isSolvedCharge_quarterPassCharge_iff (t : ℕ → Bool) :
    (∃! x, passStop.IsSolvedCharge (quarterPassCharge t) halfShares x) ↔
      ∀ K, ∃ k, K ≤ k ∧ t k = false := by
  have hk : ∀ n, (fun _ b ↦ b.toNat : ℕ → Bool → ℕ) n false = 0 := fun _ ↦ rfl
  have hk1 : ∀ n, (fun _ b ↦ b.toNat : ℕ → Bool → ℕ) n true ≠ 0 := fun _ ↦ one_ne_zero
  have hγ : ∀ n b, 0 < quarterPassCharge t n b := isPositiveCharge_quarterPassCharge t
  have hm : ∀ n b, 0 < halfShares n b ∧ halfShares n b ≠ ⊤ :=
    fun _ _ ↦ ⟨by simp [halfShares], by simp [halfShares]⟩
  have hiff := passStop_eq_of_isSolvedCharge_iff hk hk1 hγ hm
  have hex := isSolvedCharge_chargedLfp_passStop hk hγ hm
  rw [summable_passStopPassResistance_quarterPassCharge_iff] at hiff
  simp only [summable_passStopStopConductance_quarterPassCharge t, not_true_eq_false,
    or_false] at hiff
  constructor
  · rintro ⟨x, -, hx⟩ K
    have hall := hiff.1 fun y y' hy hy' ↦ (hx y hy).trans (hx y' hy').symm
    push Not at hall
    obtain ⟨k, hk, hkt⟩ := hall K
    exact ⟨k, hk, by simpa using hkt⟩
  · intro h
    have hne : ¬ ∃ K, ∀ k, K ≤ k → t k = true := fun ⟨K, hK⟩ ↦ by
      obtain ⟨k, hkK, hkt⟩ := h K
      simp [hK k hkK] at hkt
    exact ⟨_, hex, fun y hy ↦ hiff.2 hne y _ hy hex⟩

/-- **The solved charge is unique exactly when the code never halts**: under the quarter pass charge
of "the code `c` has halted on the input `n` within `k` steps", which is `1` on the pass production
of `R_k` before the halt and `4^{-k}` from the halt on, at equal shares. Here the grammar is the
pass/stop chain and every terminal production is charged `1`. -/
theorem existsUnique_isSolvedCharge_halted_iff (n : ℕ) (c : Code) :
    (∃! x, passStop.IsSolvedCharge (quarterPassCharge (halted c n)) halfShares x) ↔
      ¬ (c.eval n).Dom := by
  rw [existsUnique_isSolvedCharge_quarterPassCharge_iff, ← exists_halted_iff]
  constructor
  · rintro h ⟨k, hk⟩
    obtain ⟨j, hj, hjt⟩ := h k
    simp [halted_mono hj hk] at hjt
  · intro h K
    exact ⟨K, le_rfl, by simpa using fun hK ↦ h ⟨K, hK⟩⟩

/-- **The solved charge is unique exactly when the code halts**: under the quarter pass charge of
the negation of "the code `c` has halted on the input `n` within `k` steps", which is `4^{-k}` on
the pass production of `R_k` before the halt and `1` from the halt on, at equal shares. Here the
grammar is the pass/stop chain and every terminal production is charged `1`. -/
theorem existsUnique_isSolvedCharge_not_halted_iff (n : ℕ) (c : Code) :
    (∃! x, passStop.IsSolvedCharge (quarterPassCharge fun k ↦ !halted c n k) halfShares x) ↔
      (c.eval n).Dom := by
  rw [existsUnique_isSolvedCharge_quarterPassCharge_iff, ← exists_halted_iff]
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := h 0
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨k, hk⟩ K
    exact ⟨max K k, le_max_left _ _, by simp [halted_mono (le_max_right _ _) hk]⟩

/-- At `false` the uniqueness chain charge is the quarter pass charge of the halting test. -/
theorem uniquenessChainCharge_false (n : ℕ) (c : Code) :
    uniquenessChainCharge n (false, c) = quarterPassCharge (halted c n) := by
  funext k p
  simp [uniquenessChainCharge]

/-- At `true` the uniqueness chain charge is the quarter pass charge of the negated halting
test. -/
theorem uniquenessChainCharge_true (n : ℕ) (c : Code) :
    uniquenessChainCharge n (true, c) = quarterPassCharge fun k ↦ !halted c n k := by
  funext k p
  simp [uniquenessChainCharge]

/-- **Uniqueness of the solved charge is neither semi-decidable nor co-semi-decidable**: on the
pass/stop chain, a productive skeleton presented computably over `Bool × Code`, at the equal
shares (a computable share profile), the uniqueness chain charges are a positive charge and a
computable row, and neither "the solved charge is unique" nor its negation is a recursively
enumerable predicate of the parameter. -/
theorem uniquenessChainCharge_existsUnique_not_rePred (n : ℕ) :
    passStop.Productive ∧
      (passStopComputablePresentation (Bool × Code)).IsComputableRow
        (fun x k p ↦ (uniquenessChainCharge n x k p : ℝ≥0∞)) ∧
      (passStopComputablePresentation (Bool × Code)).IsComputableRow (fun _ ↦ halfShares) ∧
      passStop.IsShareProfile halfShares ∧
      (∀ x, passStop.IsPositiveCharge (uniquenessChainCharge n x)) ∧
      ¬ REPred (fun x ↦ ∃! y, passStop.IsSolvedCharge (uniquenessChainCharge n x) halfShares y) ∧
      ¬ REPred
        (fun x ↦ ¬ ∃! y, passStop.IsSolvedCharge (uniquenessChainCharge n x) halfShares y) := by
  have hpair : ∀ b : Bool, Computable fun c : Code ↦ (b, c) :=
    fun b ↦ (Computable.const b).pair Computable.id
  refine ⟨passStop_productive, isComputableRow_quarterPassCharge ?_, ?_,
    isShareProfile_halfShares, fun x ↦ isPositiveCharge_quarterPassCharge _,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · have H : Computable fun y : (Bool × Code) × ℕ ↦ halted y.1.2 n y.2 :=
      (ExactnessHaltingWitness.computable₂_halted n).comp (Computable.snd.comp Computable.fst)
        Computable.snd
    exact (Computable.cond (Computable.fst.comp Computable.fst) (Primrec.not.to_comp.comp H)
      H).to₂
  · have hq : ENNReal.ofFracCode (some (1, 1)) = 2⁻¹ := by
      simp [one_add_one_eq_two]
    have := (passStopComputablePresentation (Bool × Code)).isComputableRow_const (some (1, 1))
    rw [hq] at this
    exact this
  · have h' : REPred fun c ↦
        ∃! y, passStop.IsSolvedCharge (uniquenessChainCharge n (false, c)) halfShares y :=
      Partrec.comp h (hpair false)
    exact ComputablePred.halting_problem_not_re n (h'.of_eq fun c ↦ by
      rw [uniquenessChainCharge_false, existsUnique_isSolvedCharge_halted_iff])
  · have h' : REPred fun c ↦
        ¬ ∃! y, passStop.IsSolvedCharge (uniquenessChainCharge n (true, c)) halfShares y :=
      Partrec.comp h (hpair true)
    exact ComputablePred.halting_problem_not_re n (h'.of_eq fun c ↦ by
      rw [uniquenessChainCharge_true, existsUnique_isSolvedCharge_not_halted_iff])

end UniquenessHaltingWitness

end CountableSkeleton

end PricedGrammars
