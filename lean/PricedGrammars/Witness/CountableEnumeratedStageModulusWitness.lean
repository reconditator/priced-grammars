/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedCodedHypothesisRefutation
public import PricedGrammars.Witness.CountableEnumeratedReadOffWitness
import Mathlib.Computability.Halting

/-!
# Witness: a tail bound given as a code is not confirmed in general

One rule with infinitely many terminal productions, `R → a_0 | a_1 | a_2 | …`, presented by
enumeration over the codes `c` of partial recursive functions, with the law `Q(a_k) = 2^{-(k+1)}`
and the charge of `EnumeratedReadOffWitness.charge`: `1` on every production while `c` does not halt
on `0`, and a single large charge on one production once it does, so that the expected charge is `1`
or `2`. The stage function `t (R, k) = k` is a modulus of the stage approximants of the expected
charge (`EnumeratedPresentation.IsExpectedChargeStageModulus`) exactly when `c` never halts. A
machine can refute a wrong modulus in finite time
(`EnumeratedPresentation.rePred_not_isExpectedChargeStageModulus`), but no machine confirms exactly
the right ones: the codes at which this modulus holds do not form a recursively enumerable set.

## Main results

* `CountableSkeleton.EnumeratedStageModulusWitness.isExpectedChargeStageModulus_iff` — the stage
  function `t (R, k) = k` is a modulus at `c` exactly when `c` never halts on `0`.
* `CountableSkeleton.EnumeratedStageModulusWitness.not_rePred_isExpectedChargeStageModulus` —
  the charge and the law are computable rows, the charge is positive on every production, the
  law strictly positive, the stage function computable, and the predicate "the stage function
  is a modulus" of the code is not recursively enumerable.

## Modeling decisions

* **The grammar is the one of `EnumeratedReadOffWitness`**: the same skeleton, presentation,
  charge and law, read here for the stage approximants instead of the read-off.
* **The stage approximants are bounded, not computed**: at stage `0` the approximant is `0`; from
  stage `1` on it is at least the first `k` terms of `Σ 2^{-(p+1)}`, which is all the modulus
  needs where the expected charge is `1`.

## Scope

* One witness family and one stage function; the statement
  (`not_rePred_isExpectedChargeStageModulus`) is that the hypothesis "this stage function is a
  modulus" is not recursively enumerable on this family. Nothing is said about the
  existence of some computable modulus at a code that halts.
* The expected charge is that of a given law presented as a computable row, as in
  `EnumeratedPresentation.IsExpectedChargeStageModulus`; no share vector is priced here.

## Tags

witness, tail bound, modulus, stage approximant, expected charge, enumerated presentation,
recursively enumerable, halting problem
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EnumeratedStageModulusWitness

open Nat.Partrec

open EnumeratedShareScaleWitness (manyTerminals)

open EnumeratedFloorCodeWitness (presentation)

open EnumeratedReadOffWitness (charge law)

/-- The stage approximant of the expected charge at stage `0` is `0`. Here the law is
`Q(a_k) = 2^{-(k+1)}` on `R → a_0 | a_1 | …` and the charge is that of the code. -/
theorem expectedChargeStage_zero (c : Code) (R : Unit) :
    presentation.expectedChargeStage charge (fun _ ↦ law.rows) c 0 R = 0 := by
  simp [EnumeratedPresentation.expectedChargeStage]

/-- The partial sums of `Σ 2^{-(p+1)}` fall short of `1` by `2^{-k}`. -/
theorem sum_inv_two_pow_add (k : ℕ) :
    ∑ p ∈ Finset.range k, (2⁻¹ : ℝ≥0∞) ^ (p + 1) + 2⁻¹ ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (2⁻¹ : ℝ≥0∞) ^ (k + 1) + 2⁻¹ ^ (k + 1) = 2⁻¹ ^ k := by
      rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    rw [Finset.sum_range_succ, add_assoc, h, ih]

/-- From stage `1` on, the stage approximant of the expected charge is at least the first `k` terms
of `Σ 2^{-(p+1)}`. Here `k` is the stage, the law is `Q(a_p) = 2^{-(p+1)}` on `R → a_0 | a_1 | …`
and the charge is that of the code. -/
theorem sum_le_expectedChargeStage (c : Code) {k : ℕ} (hk : k ≠ 0) (R : Unit) :
    ∑ p ∈ Finset.range k, (2⁻¹ : ℝ≥0∞) ^ (p + 1) ≤
      presentation.expectedChargeStage charge (fun _ ↦ law.rows) c k R := by
  rw [EnumeratedPresentation.expectedChargeStage, Finset.sum_apply]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le)
    (Finset.mem_range.2 (Nat.pos_of_ne_zero hk)))
  have h0 := presentation.cutSkeleton_chargePerNode_add_meanMatrix_smul charge
    (fun _ ↦ law.rows) (c, k) 0 R
  rw [pow_zero, one_smul]
  simp only [smul_zero, add_zero] at h0
  rw [h0]
  refine le_trans (Finset.sum_le_sum fun p hp ↦ ?_) (ENNReal.sum_le_tsum (Finset.range k))
  have hmem : p ∈ presentation.keptSet c k R := by
    simp only [EnumeratedPresentation.keptSet, presentation, Set.mem_ofPred_eq]
    exact (Finset.mem_range.1 hp).le
  rw [keptShares_apply, Set.indicator_of_mem hmem, EnumeratedReadOffWitness.law_rows]
  refine le_mul_of_one_le_right' (le_trans ?_ le_self_add)
  exact_mod_cast EnumeratedReadOffWitness.one_le_charge c R p

/-- **The stage function `t R k = k` is a modulus exactly at the codes that never halt.** Here the
stage approximants are those of the expected charge of the law `Q(a_k) = 2^{-(k+1)}` on `R → a_0 |
a_1 | …` at the charge of the code, and halting is on input `0`. -/
theorem isExpectedChargeStageModulus_iff (c : Code) :
    presentation.IsExpectedChargeStageModulus charge (fun _ ↦ law.rows) c (fun _ k ↦ k) ↔
      ¬ (c.eval 0).Dom := by
  constructor
  · intro h hc
    have h0 := h () 0
    rw [EnumeratedReadOffWitness.expectedCharge_eq_two hc, expectedChargeStage_zero, zero_add,
      pow_zero] at h0
    exact absurd h0 (by norm_num)
  · intro hc R k
    rw [EnumeratedReadOffWitness.expectedCharge_eq_one hc]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [← sum_inv_two_pow_add k]
      gcongr
      exact sum_le_expectedChargeStage c hk.ne' R

/-- **Witness: a tail bound given as a code is not confirmed in general.** On `R → a_0 | a_1 | …`
presented by enumeration over the codes `c`, with the law `Q(a_k) = 2^{-(k+1)}` and the charge of
`EnumeratedReadOffWitness.charge` (at least `1` on every production,
`EnumeratedReadOffWitness.one_le_charge`), the charge and the law are computable rows, the charge is
positive, the law strictly positive, and the stage function `t (R, k) = k` is computable; it is a
modulus of the stage approximants of the expected charge exactly at the codes that never halt on
`0`, so the codes at which it is a modulus do not form a recursively enumerable set. -/
theorem not_rePred_isExpectedChargeStageModulus :
    presentation.IsComputableRow (fun c R p ↦ (charge c R p : ℝ≥0∞)) ∧
      presentation.IsComputableRow (fun _ ↦ law.rows) ∧
      (∀ c, manyTerminals.IsPositiveCharge (charge c)) ∧ IsPositiveLaw law ∧
      Computable₂ (fun (_ : Code) (Rk : Unit × ℕ) ↦ Rk.2) ∧
      (∀ c, presentation.IsExpectedChargeStageModulus charge (fun _ ↦ law.rows) c
        (fun _ k ↦ k) ↔ ¬ (c.eval 0).Dom) ∧
      ¬ REPred fun c ↦ presentation.IsExpectedChargeStageModulus charge (fun _ ↦ law.rows) c
        (fun _ k ↦ k) :=
  ⟨EnumeratedReadOffWitness.isComputableRow_charge, EnumeratedReadOffWitness.isComputableRow_law,
    EnumeratedReadOffWitness.isPositiveCharge, EnumeratedReadOffWitness.isPositiveLaw,
    (Computable.snd.comp Computable.snd).to₂, isExpectedChargeStageModulus_iff,
    fun h ↦ ComputablePred.halting_problem_not_re 0
      (h.of_eq fun c ↦ isExpectedChargeStageModulus_iff c)⟩

end EnumeratedStageModulusWitness

end CountableSkeleton

end PricedGrammars
