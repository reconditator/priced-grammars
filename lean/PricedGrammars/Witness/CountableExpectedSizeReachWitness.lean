/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.CoreRuleSetMeans
import PricedGrammars.Countable.InliningMeans

/-!
# Finite reduced size means at a core rule set the start does not pass through

The grammar `T → ⟨T⟩⟨T⟩ | ⟨o⟩`, `o → ε`, at the law `1/2` on each production of `T`, read at the
core rule set `{o}`. Every rule reaches `o`, the skeleton is productive and the law strictly
positive. The reduced size mean at `o` is `1` (the block `o → ε`), yet the expected size at `T`
is infinite: `T` is a critical binary rule (`M(T, T) = 1`) that nothing in `{o}` reaches. So
"finite expected size at every rule" is not "the reduced size means are finite" without the
hypothesis that every rule is reached FROM the core rule set; that every rule reaches the core
rule set does not replace it.

## Main definitions

* `feedT` — the skeleton on `Bool` (`false = o`, `true = T`): at `T` the productions `true`
  (`⟨T⟩⟨T⟩`) and `false` (`⟨o⟩`), at `o` the one production `ε`.
* `halfLaw` — the law `1/2` on each production of `T`, `1` at `o`.
(All names are in the witness namespace
`PricedGrammars.CountableSkeleton.ExpectedSizeReachWitness`.)

## Main results

* `expectedSize_reach_witness` — productive, strictly positive, every rule reaches `o`; the
  reduced size mean at `o` is `1`, and the expected size at `T` is `∞`.

## Modeling decisions

* The reduced size mean is `NonnegKernel.potential` of the first-entrance kernel at the expected
  charge of the piece at the unit charge, as in
  `CountableSkeleton.expectedSize_eq_potential_firstEntranceKernel`.
* The law is assembled by `PMF.ofFintype` at `T` and `PMF.pure` at `o`.

## Scope

This module is a witness: one hand-built grammar with two rules and one law; nothing here is a
result about every admissible grammar.

## Tags

witness, countable skeleton, core rule set, expected size, reachability
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ExpectedSizeReachWitness

/-- The productions: `Bool` at `T = true` (`true` is `⟨T⟩⟨T⟩`, `false` is `⟨o⟩`), `Unit` at
`o = false`. -/
abbrev feedTProds : Bool → Type
  | true => Bool
  | false => Unit

/-- **The skeleton `T → ⟨T⟩⟨T⟩ | ⟨o⟩`, `o → ε`** on the rules `Bool` (`false = o`,
`true = T`). -/
abbrev feedT : CountableSkeleton Bool where
  Production := feedTProds
  countable r := by cases r <;> infer_instance
  nonempty r := by cases r <;> infer_instance
  mult r := match r with
    | true => fun (p : Bool) => cond p (Finsupp.single true 2) (Finsupp.single false 1)
    | false => fun _ => 0

/-- **The law** `1/2` on each production of `T`, `1` at `o`. -/
def halfLaw : feedT.ProperLaw where
  productionLaw r := match r with
    | true => PMF.ofFintype (fun _ : Bool => 2⁻¹) (by
        rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])
    | false => PMF.pure ()

theorem halfLaw_rows_true (p : feedT.Production true) : halfLaw.rows true p = 2⁻¹ := rfl

theorem halfLaw_rows_false (p : feedT.Production false) : halfLaw.rows false p = 1 := by
  change PMF.pure () p = 1
  rw [PMF.pure_apply, if_pos (Subsingleton.elim _ _)]

/-- The mean matrix: `M(T, T) = 1`, `M(T, o) = 1/2`, and the row of `o` is zero. Here the law is
`1/2` on each production of `T` in `T → ⟨T⟩⟨T⟩ | ⟨o⟩`, `o → ε`. -/
theorem meanMatrix_halfLaw (r s : Bool) :
    feedT.meanMatrix halfLaw.rows r s = cond r (cond s 1 2⁻¹) 0 := by
  rw [meanMatrix_apply]
  cases r
  · simp
  · rw [tsum_fintype, Fintype.sum_bool]
    simp only [halfLaw_rows_true]
    cases s <;> simp [ENNReal.inv_mul_cancel]

theorem meanMatrix_pow_apply_true_true (n : ℕ) :
    (feedT.meanMatrix halfLaw.rows ^ n) true true = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_fintype, Fintype.sum_bool, ih,
      meanMatrix_halfLaw, meanMatrix_halfLaw]
    simp

theorem meanMatrix_pow_succ_apply_false (n : ℕ) (s : Bool) :
    (feedT.meanMatrix halfLaw.rows ^ (n + 1)) false s = 0 := by
  rw [pow_succ', NonnegKernel.mul_apply]
  exact ENNReal.tsum_eq_zero.2 fun j => by rw [meanMatrix_halfLaw]; simp

/-- **The witness** `T → ⟨T⟩⟨T⟩ | ⟨o⟩`, `o → ε`, at the law `1/2` on each production of `T`: a
productive skeleton, a strictly positive law, every rule reaching the core rule set `{o}`; the
reduced size mean at `o` is `1`, and the expected size at `T` is `∞`. -/
theorem expectedSize_reach_witness :
    feedT.Productive ∧ IsPositiveLaw halfLaw ∧ (∀ R, feedT.Reach R false) ∧
      ((feedT.meanMatrix halfLaw.rows).firstEntranceKernel {false}).potential
          (feedT.pieceExpectedCharge feedT.unitCharge halfLaw.rows {false})
          ⟨false, Set.mem_singleton _⟩ = 1 ∧
      feedT.expectedSize halfLaw.rows true = ⊤ := by
  have hprod : feedT.IsProductive false := .step (G := feedT) () fun _ h => absurd rfl h
  refine ⟨fun r => ?_, fun r p => ?_, fun r => ?_, ?_, ?_⟩
  · cases r
    · exact hprod
    · refine .step (G := feedT) (false : Bool) fun S hS => ?_
      cases S
      · exact hprod
      · exact absurd (by simp) hS
  · cases r
    · change 0 < halfLaw.rows false p
      rw [halfLaw_rows_false]
      exact one_pos
    · change 0 < halfLaw.rows true p
      rw [halfLaw_rows_true]
      simp
  · cases r
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨(false : Bool), by simp⟩
  · rw [← expectedSize_eq_potential_firstEntranceKernel {false} halfLaw ⟨false, _⟩,
      expectedSize_apply, tsum_eq_single 0 fun n hn => ?_]
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [NonnegKernel.smul_apply]
      exact ENNReal.tsum_eq_zero.2 fun j => by rw [meanMatrix_pow_succ_apply_false, zero_mul]
  · rw [expectedSize_apply, eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ _ := ENNReal.tsum_le_tsum fun n => by
        rw [NonnegKernel.smul_apply, ← meanMatrix_pow_apply_true_true n]
        exact le_trans (le_of_eq (mul_one _).symm)
          (ENNReal.le_tsum (f := fun j => (feedT.meanMatrix halfLaw.rows ^ n) true j * 1) true)

end ExpectedSizeReachWitness

end CountableSkeleton

end PricedGrammars

end
