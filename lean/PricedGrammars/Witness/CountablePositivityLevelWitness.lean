/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Witness.CountableShareScaleAboveOneHaltingWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Computability.HaltingLevel

/-!
# Positivity of a charge, of shares and of a law at the first level

On the chain `R_n → ⟨R_{n+1}⟩ | a` a charge is `1` until a given program has halted and `0` from
then on, and a law is `1/2, 1/2` until then and passes with certainty after. Each is positive
everywhere exactly when the program never halts. The rows of the law, read as shares, sum to one at
every rule in every member.

## Main definitions

* `CountableSkeleton.PositivityLevelWitness.dropToZero` — the charge.
* `CountableSkeleton.PositivityLevelWitness.haltLaw` — the law.

## Main results

* `PositivityLevelWitness.isPiComplete_positivity` — "positive everywhere" is `Π⁰₁`-complete for a
  charge, for shares and for a law.

## Modeling decisions

* Zero entries are allowed in the family, since their absence is the question.

## Scope

* The module shows that the level is attained; that positivity rises no higher is proved in another
  module, by `CountableSkeleton.EnumeratedPresentation.isPi_one_forall_pos`.

## Tags

witness, countable skeleton, positive charge, strictly positive law, halting problem
-/

@[expose] public section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PositivityLevelWitness

open HaltingChainWitness SolvedChargeContinuumWitness

/-- The charge `1` before the program has halted on `0` and `0` from the halt on. -/
def dropToZero (e : Code) (n : ℕ) (_ : Bool) : ℝ≥0 := bif halted e 0 n then 0 else 1

/-- The charge is positive everywhere exactly when the program does not halt on `0`. -/
theorem isPositiveCharge_dropToZero_iff (e : Code) :
    (passChain 1).IsPositiveCharge (dropToZero e) ↔ ¬ (e.eval 0).Dom := by
  rw [← exists_halted_iff e 0, not_exists]
  refine forall_congr' fun n ↦ ?_
  cases h : halted e 0 n <;> simp [dropToZero, h]

/-- The entries of the charge `dropToZero` are computable. -/
theorem isComputableRow_dropToZero : ShareScaleAboveOneHaltingWitness.presentation.IsComputableRow
    fun e n b ↦ (dropToZero e n b : ℝ≥0∞) := by
  refine ⟨fun e q ↦ bif halted e 0 q.1 then FracCode.ofNat 0 else FracCode.ofNat 1,
    ?_, fun e n b ↦ ?_⟩
  · exact (Primrec.cond (ShareScaleAboveOneHaltingWitness.primrec_halted.comp
      (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))) (Primrec.const _)
      (Primrec.const _)).to_comp
  · cases h : halted e 0 n <;> simp [dropToZero, h]

/-- `1/2` on both productions before the halt; from the halt on `1` on the pass and `0` on the exit.
-/
noncomputable def haltRows (e : Code) (n : ℕ) (b : Bool) : ℝ≥0∞ :=
  bif halted e 0 n then (bif b then 1 else 0) else 2⁻¹

/-- The rows `haltRows` of the law of a program sum to one. -/
theorem tsum_haltRows (e : Code) (n : ℕ) : ∑' b, haltRows e n b = 1 := by
  rw [tsum_bool]
  cases h : halted e 0 n <;> simp [haltRows, h, ENNReal.inv_two_add_inv_two]

/-- **The law of a program**: `1/2, 1/2` before the halt, `1` on the pass and `0` on the exit from
the halt on. -/
noncomputable def haltLaw (e : Code) : (passChain 1).ProperLaw where
  productionLaw n := (⟨haltRows e n, ENNReal.summable.hasSum_iff.2 (tsum_haltRows e n)⟩ : PMF Bool)

/-- The law of a program is strictly positive exactly when the program does not halt on `0`. -/
theorem isPositiveLaw_haltLaw_iff (e : Code) : IsPositiveLaw (haltLaw e) ↔ ¬ (e.eval 0).Dom := by
  rw [← exists_halted_iff e 0, not_exists]
  refine forall_congr' fun n ↦ ?_
  change (∀ b : Bool, 0 < haltRows e n b) ↔ _
  cases h : halted e 0 n <;> simp [haltRows, h]

/-- The entries of the law `haltLaw` are computable. -/
theorem isComputableRow_haltLaw : ShareScaleAboveOneHaltingWitness.presentation.IsComputableRow
    fun e ↦ (haltLaw e).rows := by
  refine ⟨fun e q ↦ bif halted e 0 q.1 then (bif decide (q.2 = 0) then FracCode.ofNat 0 else
    FracCode.ofNat 1) else some (1, 1), ?_, fun e n b ↦ ?_⟩
  · exact (Primrec.cond (ShareScaleAboveOneHaltingWitness.primrec_halted.comp
      (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))) (Primrec.cond (Primrec.eq.decide.comp
        (Primrec.snd.comp Primrec.snd) (Primrec.const 0)) (Primrec.const _) (Primrec.const _))
      (Primrec.const _)).to_comp
  · change haltRows e n b = _
    cases b
    · change haltRows e n false = ENNReal.ofFracCode (bif halted e 0 n then FracCode.ofNat 0 else
        some (1, 1))
      cases h : halted e 0 n <;> simp [haltRows, h, one_add_one_eq_two]
    · change haltRows e n true = ENNReal.ofFracCode (bif halted e 0 n then FracCode.ofNat 1 else
        some (1, 1))
      cases h : halted e 0 n <;> simp [haltRows, h, one_add_one_eq_two]

/-- On the chain with one pass and one exit `R_0` reaches every rule. -/
theorem reach_passChain_one (n : ℕ) : (SolvedChargeContinuumWitness.passChain 1).Reach 0 n := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail ⟨true, by simp⟩

/-- **"Positive everywhere" is `Π⁰₁`-complete for a charge, for shares and for a law with the start
reaching every rule**, on one computably presented productive chain, with computable entries. The
shares sum to one at every rule in every member, so their positivity alone is in question. Here the
chain is the pass/stop chain with one reference in the pass production, and at a program `e` the
charge is `dropToZero e`, the law is `haltLaw e` and the shares are its rows. -/
theorem isPiComplete_positivity :
    ((∀ n, (passChain 1).Reach 0 n) ∧ (passChain 1).Productive) ∧
    (ShareScaleAboveOneHaltingWitness.presentation.IsComputableRow
      fun e n b ↦ (dropToZero e n b : ℝ≥0∞)) ∧
    (ShareScaleAboveOneHaltingWitness.presentation.IsComputableRow fun e ↦ (haltLaw e).rows) ∧
    (∀ e, (passChain 1).IsClosedShareProfile (haltLaw e).rows) ∧
    IsPiComplete 1 (fun e : Code ↦ (passChain 1).IsPositiveCharge (dropToZero e)) ∧
    IsPiComplete 1 (fun e : Code ↦ (passChain 1).IsUnnormalizedShares (haltLaw e).rows) ∧
    IsPiComplete 1 (fun e : Code ↦ IsPositiveLaw (haltLaw e)) := by
  have hp := isPiComplete_not_eval_dom 0
  refine ⟨⟨reach_passChain_one, productive_passChain⟩, isComputableRow_dropToZero,
    isComputableRow_haltLaw, fun e n ↦ tsum_haltRows e n,
    hp.of_eq fun e ↦ (isPositiveCharge_dropToZero_iff e).symm, hp.of_eq fun e ↦ ?_,
    hp.of_eq fun e ↦ (isPositiveLaw_haltLaw_iff e).symm⟩
  rw [← isPositiveLaw_haltLaw_iff e]
  exact ⟨fun h n b ↦ ⟨h n b, ((haltLaw e).productionLaw n).apply_ne_top b⟩, fun h n b ↦ (h n b).1⟩

end PositivityLevelWitness

end CountableSkeleton

end PricedGrammars
