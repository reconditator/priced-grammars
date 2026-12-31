/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableShareScaleAboveOneHaltingWitness
import Mathlib.Computability.Halting
import PricedGrammars.Countable.CodedHypothesisRefutation

/-!
# Witness: share scale at most one can be refuted and is never confirmed

On a computable presentation, and on an enumerated one, with the shares a computable row, the
codes at which the share scale exceeds one at some rule form a recursively enumerable set
(`CountableSkeleton.ComputablePresentation.rePred_not_forall_shareScale_le_one`,
`CountableSkeleton.EnumeratedPresentation.rePred_not_forall_shareScale_le_one`). This module
shows that the complementary set, the codes at which the share scale is at most one at every
rule, need not be recursively enumerable: over the codes `e` of partial recursive functions, the
pass/stop chain `R_n → a | ⟨R_{n+1}⟩` carries the share `1/2` on both productions of `R_n` while
`e` has not halted on input `0` within `n` steps, and the share `1` on both once it has. The
share scale is `1` at every rule exactly when `e` never halts on `0`, and `2` from the halting
level on otherwise; a procedure confirming "at most one at every rule" would confirm that a code
never halts.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.ShareScaleNeverConfirmedWitness`.

* `raisedShares` — the shares read from a code.

## Main results

* `forall_shareScale_raisedShares_le_one_iff` — the share scale is at most one at every rule iff
  the code never halts on `0`.
* `not_rePred_forall_shareScale_raisedShares_le_one` — on the presented pass/stop chain over the
  codes, read as a computable and as an enumerated presentation: the shares are a computable row
  of both, positive and finite at every production; the codes at which the share scale exceeds
  one somewhere are recursively enumerable; the codes at which it is at most one everywhere are
  not.

## Modeling decisions

* **The skeleton** is `SolvedChargeContinuumWitness.passChain 1` at every code, presented by
  `ShareScaleAboveOneHaltingWitness.presentation`; its enumerated form is
  `CountableSkeleton.ComputablePresentation.toEnumeratedPresentation`. Only the shares depend on
  the code.
* **Halting** is `HaltingChainWitness.halted e 0 n`, the evaluation of `e` on `0` within `n`
  steps, monotone in `n`.
* **Semi-decidability** is Mathlib's `REPred` over the codes; nothing beyond it is used.

## Scope

This module is a witness: one hand-built chain at one family of share vectors; nothing here is a
result about every admissible grammar. It concerns the share-scale hypothesis alone: no charge is
read and no solved charge is formed. On a finite presentation with computable rows the share
scale is a finite sum, and the question is not treated here.

## Tags

witness, countable skeleton, computable presentation, enumerated presentation, share scale,
recursively enumerable, halting problem
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ShareScaleNeverConfirmedWitness

open SolvedChargeContinuumWitness HaltingChainWitness

/-- **The shares read from a code** `e`, on the pass/stop chain: `1/2` on both productions of
`R_n` while `e` has not halted on input `0` within `n` steps, `1` on both once it has. -/
def raisedShares (e : Code) : ℕ → Bool → ℝ≥0∞ := fun n _ ↦ bif halted e 0 n then 1 else 2⁻¹

/-- The shares `raisedShares e` read from a code `e` are positive and finite at every production of
the pass/stop chain. -/
theorem isUnnormalizedShares_raisedShares (e : Code) :
    (passChain 1).IsUnnormalizedShares (raisedShares e) := fun n b ↦ by
  cases h : halted e 0 n <;> simp [raisedShares, h]

/-- The share scale of `raisedShares e` at `R_n` on the pass/stop chain: `1` while the code `e` has
not halted on `0` within `n` steps, `2` once it has. -/
theorem shareScale_raisedShares (e : Code) (n : ℕ) :
    (passChain 1).shareScale (raisedShares e) n = bif halted e 0 n then 2 else 1 := by
  change ∑' b : Bool, raisedShares e n b = _
  rw [tsum_bool]
  cases h : halted e 0 n <;>
    simp [raisedShares, h, one_add_one_eq_two, ENNReal.inv_two_add_inv_two]

/-- **The share scale of `raisedShares e` is at most one at every rule iff the code `e` never halts
on `0`**, on the pass/stop chain. -/
theorem forall_shareScale_raisedShares_le_one_iff (e : Code) :
    (∀ n, (passChain 1).shareScale (raisedShares e) n ≤ 1) ↔ ¬ (e.eval 0).Dom := by
  rw [← exists_halted_iff e 0, not_exists]
  refine forall_congr' fun n ↦ ?_
  rw [shareScale_raisedShares]
  cases halted e 0 n <;> simp

/-- **The shares read from a code are a computable row** of the presentation. -/
theorem isComputableRow_raisedShares :
    ShareScaleAboveOneHaltingWitness.presentation.IsComputableRow raisedShares := by
  refine ⟨fun e q ↦ bif halted e 0 q.1 then FracCode.ofNat 1 else some (1, 1),
    ?_, fun e n b ↦ ?_⟩
  · exact (Primrec.cond (ShareScaleAboveOneHaltingWitness.primrec_halted.comp
      (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))) (Primrec.const _)
      (Primrec.const _)).to_comp
  · cases h : halted e 0 n <;> simp [raisedShares, h, one_add_one_eq_two]

/-- **Share scale at most one can be refuted and is never confirmed**: on the presented
pass/stop chain over the codes, read as a computable and as an enumerated presentation, the
shares `raisedShares e` are a computable row of both and positive and finite at every
production; the codes at which the share scale exceeds one at some rule are recursively
enumerable, and the codes at which it is at most one at every rule are not. -/
theorem not_rePred_forall_shareScale_raisedShares_le_one :
    ShareScaleAboveOneHaltingWitness.presentation.IsComputableRow raisedShares ∧
      ShareScaleAboveOneHaltingWitness.presentation.toEnumeratedPresentation.IsComputableRow
        raisedShares ∧
      (∀ e, (passChain 1).IsUnnormalizedShares (raisedShares e)) ∧
      REPred (fun e : Code ↦ ¬ ∀ n, (passChain 1).shareScale (raisedShares e) n ≤ 1) ∧
      ¬ REPred (fun e : Code ↦ ∀ n, (passChain 1).shareScale (raisedShares e) n ≤ 1) :=
  ⟨isComputableRow_raisedShares, isComputableRow_raisedShares.toEnumeratedPresentation,
    isUnnormalizedShares_raisedShares,
    ShareScaleAboveOneHaltingWitness.presentation.rePred_not_forall_shareScale_le_one
      isComputableRow_raisedShares,
    fun h ↦ ComputablePred.halting_problem_not_re 0
      (h.of_eq fun e ↦ forall_shareScale_raisedShares_le_one_iff e)⟩

end ShareScaleNeverConfirmedWitness

end CountableSkeleton

end PricedGrammars
