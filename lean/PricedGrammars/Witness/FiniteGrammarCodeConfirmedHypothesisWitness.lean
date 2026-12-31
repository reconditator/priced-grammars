/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CodedHypothesisRefutation
public import PricedGrammars.Countable.FiniteGrammarCodeShareScale
import Mathlib.Data.List.GetD

/-!
# Witness: hypotheses on a coded grammar that can be confirmed

On the codes of finite grammars with rational data, "the fraction `q` names a floor of the charge"
and "share scale at most one at every rule" (at the listed shares) are decided by reading the code
(`PricedGrammars.Countable.FiniteGrammarCodeShareScale`). Neither of the two is constant: the floor
is named by one fraction and not by another at one code, and the bound on the share scale holds at
one code and fails at another.

On the codes of finite grammars with rational data, "the first share of the first rule is `1/2`" is
decided by reading the code, so it is confirmed where it holds and refuted where it fails. It holds
at the code `S → a | b` with the shares `(1/2, 1/2)` and fails at the empty code, whose rule has
one production of share one.

## Main definitions

* `CountableSkeleton.ConfirmedHypothesisWitness.HasHalfFirstShare`: the hypothesis.
* `CountableSkeleton.ConfirmedHypothesisWitness.evenCode`: the code `S → a | b`.
* `CountableSkeleton.ConfirmedHypothesisWitness.doubledCode`: the code `S → a` at the share `2`.

## Main results

* `CountableSkeleton.ConfirmedHypothesisWitness.computablePred_hasHalfFirstShare`: the hypothesis
  is decidable, holds at one code and fails at another.
* `CountableSkeleton.ConfirmedHypothesisWitness.isChargeFloorCode_shareScale_evenCode_doubledCode`:
  "the fraction names a charge floor" holds for one fraction and fails for another at `evenCode`,
  and "share scale at most one at every rule" holds at `evenCode` and fails at `doubledCode`.

## Modeling decisions

* **The share** is the listed share `CountableSkeleton.FiniteGrammarCode.listedShares`.

## Scope

This module is a witness: its codes are hand-built, and it treats codes of finite grammars only; a
stage modulus is not treated. On families with infinitely many productions the charge floor and the
bound on the share scale can fail to be recursively enumerable:
`CountableSkeleton.HaltingFloorChainWitness.not_rePred_isChargeFloorCode_dropCharge`,
`ShareScaleNeverConfirmedWitness.not_rePred_forall_shareScale_raisedShares_le_one`.

## Tags

computable, recursively enumerable, charge floor, share scale, share, code, hypothesis, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ConfirmedHypothesisWitness

open FiniteGrammarCode

/-- **The first share of the first rule is `1/2`.** -/
def HasHalfFirstShare (c : FiniteGrammarCode) : Prop :=
  listedShares c 0 ⟨0, length_rows_pos c 0⟩ = 2⁻¹

/-- **The code `S → a | b`** with the charges one and the shares `(1/2, 1/2)`. -/
def evenCode : FiniteGrammarCode := [[([], (0, 0), (0, 1)), ([], (0, 0), (0, 1))]]

/-- **The code `S → a`** with the charge one and the share `2`. -/
def doubledCode : FiniteGrammarCode := [[([], (0, 0), (1, 0))]]

/-- A share numerator is `1/2` exactly when twice its numerator is its denominator. -/
theorem shareNumerator_eq_half_iff (t : List ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :
    shareNumerator t = 2⁻¹ ↔ 2 * (t.2.2.1 + 1) = t.2.2.2 + 1 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (shareNumerator_ne_top t) (by simp), shareNumerator,
    ENNReal.ofFracCode_some, ENNReal.toReal_div, ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ← one_div, div_eq_div_iff (by positivity) two_ne_zero, one_mul, mul_comm]
  norm_cast

/-- The first share of the first rule is `1/2` exactly when, in the first entry of that rule, twice
the numerator of the share is its denominator. -/
theorem hasHalfFirstShare_iff (c : FiniteGrammarCode) :
    HasHalfFirstShare c ↔ 2 * (((rows c 0).getD 0 terminalEntry).2.2.1 + 1) =
      ((rows c 0).getD 0 terminalEntry).2.2.2 + 1 := by
  change shareNumerator ((rows c 0).get ⟨0, length_rows_pos c 0⟩) = 2⁻¹ ↔ _
  rw [shareNumerator_eq_half_iff, List.getD_eq_getElem _ _ (length_rows_pos c 0)]
  rfl

/-- **A hypothesis on a coded grammar that is confirmed where it holds.** On the codes of finite
grammars, "the first share of the first rule is `1/2`" is a computable predicate, so it and its
negation are recursively enumerable; it holds at `S → a | b` with the shares `(1/2, 1/2)` and fails
at the empty code. -/
theorem computablePred_hasHalfFirstShare :
    ComputablePred HasHalfFirstShare ∧ REPred HasHalfFirstShare ∧
      REPred (fun c => ¬ HasHalfFirstShare c) ∧ HasHalfFirstShare evenCode ∧
      ¬ HasHalfFirstShare [] := by
  have hentry : Primrec fun c : FiniteGrammarCode => (rows c 0).getD 0 terminalEntry :=
    (Primrec.list_getD terminalEntry).comp (primrec₂_rows.comp Primrec.id (Primrec.const 0))
      (Primrec.const 0)
  have hshare := Primrec.snd.comp (Primrec.snd.comp hentry)
  have hprim : PrimrecPred HasHalfFirstShare :=
    (Primrec.eq.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.fst.comp hshare)))
      (Primrec.succ.comp (Primrec.snd.comp hshare))).of_eq fun c => (hasHalfFirstShare_iff c).symm
  have hcomp : ComputablePred HasHalfFirstShare := hprim.computablePred
  refine ⟨hcomp, hcomp.to_re, hcomp.not.to_re, ?_, ?_⟩
  · rw [hasHalfFirstShare_iff]
    rfl
  · rw [hasHalfFirstShare_iff]
    decide

/-- **Neither of the two hypotheses is constant.** At the code `S → a | b` with the charges one and
the shares `(1/2, 1/2)` the fraction coded `(1, 1)` names a charge floor and the one coded `(2, 0)`
does not; the share scale is at most one at every rule there, and not at every rule of the code
`S → a` with the share `2`. -/
theorem isChargeFloorCode_shareScale_evenCode_doubledCode :
    (skeleton evenCode).IsChargeFloorCode (charge evenCode) (some (1, 1)) ∧
      ¬ (skeleton evenCode).IsChargeFloorCode (charge evenCode) (some (2, 0)) ∧
      (∀ R, (skeleton evenCode).shareScale (listedShares evenCode) R ≤ 1) ∧
      ¬ ∀ R, (skeleton doubledCode).shareScale (listedShares doubledCode) R ≤ 1 := by
  refine ⟨⟨?_, ?_, fun R p ↦ ?_⟩, fun h ↦ ?_, fun R ↦ ?_, fun h ↦ ?_⟩
  · simp
  · exact ENNReal.ofFracCode_some_ne_top _
  · have h1 : charge evenCode R p = 1 := by
      have := List.get_mem (rows evenCode R) p
      rcases mem_rows this with h | ⟨r, hr, ht⟩
      · simp [charge, h, terminalEntry]
      · simp only [evenCode, List.mem_singleton] at hr
        subst hr
        have h2 : (rows evenCode R).get p = ([], (0, 0), (0, 1)) := by simpa using ht
        simp [charge, h2]
    rw [h1, ENNReal.ofFracCode_some]
    norm_num
  · have h2 := h.2.2 0 ⟨0, length_rows_pos _ _⟩
    rw [ENNReal.ofFracCode_some] at h2
    simp [charge, evenCode, rows] at h2
  · rw [shareScale_listedShares]
    cases R with
    | zero => simp [rows, evenCode, shareNumerator, ENNReal.inv_two_add_inv_two, one_add_one_eq_two]
    | succ n => simp [rows, evenCode, shareNumerator, terminalEntry]
  · have h2 := h 0
    rw [shareScale_listedShares] at h2
    simp [rows, doubledCode, shareNumerator] at h2

end ConfirmedHypothesisWitness

end CountableSkeleton

end PricedGrammars
