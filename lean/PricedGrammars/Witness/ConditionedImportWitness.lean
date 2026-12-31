/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Solver.ExpectedChargeCertificates
public import PricedGrammars.Witness.CriticalPairWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.Pricing.ConditionedSkeleton
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# Witnesses for the import conditioned on finishing

Two concrete grammars fix the behaviour of the conditioned law. On the two-branch skeleton
`s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | ε`, `B → ⟨B⟩⟨B⟩ | ε` at `(1/2, 1/2)`, `(1/2, 1/2)`, `(3/5, 2/5)`, the
start finishes with probability `5/6 < 1`, yet the conditioned law keeps the critical row of `A` and
is refused. On "branch or halt" `S → ⟨S⟩⟨S⟩ | ε` at `(3/5, 2/5)`, a supercritical law, the
conditioned law `(2/5, 3/5)` has mean `4/5` and is imported. The first witness shows that the
refusal `ImportedLaw.pricingOutput_ne_of_not_isSubcriticalLaw` (a law that is not subcritical is no
pricing output) is met by the conditioned law of a law that does not finish with probability one;
the second shows that the import of `PricedGrammars.Pricing.ConditionedImport` is attained at a
supercritical law.

## Main definitions

* `ConditionedWitness.refusalSkeleton`, `ConditionedWitness.refusalLaw` — the two-branch witness.
* `ConditionedWitness.importLaw` — the supercritical law on `CriticalPair.branchOrHalt`.

## Main results

* `ConditionedWitness.refusal_extinctionVector_one`,
  `ConditionedWitness.refusal_extinctionVector_two`,
  `ConditionedWitness.refusal_extinctionVector_zero` — `q_A = 1`, `q_B = 2/3`, `q_s = 5/6`.
* `ConditionedWitness.refusal_extinctionDualRows_one`, `ConditionedWitness.refusal_meanMatrix_one`
  — the conditioned row at `A` is the row, and its mean is one.
* `ConditionedWitness.refusal_pricingOutput_ne` — no share vector at any positive charge prices
  to the conditioned law of the two-branch witness.
* `ConditionedWitness.import_extinctionVector`, `ConditionedWitness.import_extinctionDualRows_zero`,
  `ConditionedWitness.import_extinctionDualRows_one`, `ConditionedWitness.import_meanMatrix`,
  `ConditionedWitness.import_isSubcriticalLaw` — `q = 2/3`, the conditioned law is `(2/5, 3/5)`
  with mean `4/5`, and it is subcritical.
* `ConditionedWitness.isShareVector_chartInv_and_chart_eq` — at every positive charge `γ` the
  chart reads off the conditioned law a share vector (`chartInv γ`), which prices back to it.

## Modeling decisions

* **Witnesses only.** Both grammars are witness grammars for the general statements of
  `PricedGrammars.Pricing.ConditionedImport`; nothing general is proved here.
* **Rule and production numbering.** In the two-branch witness rule `0` is `s`, `1` is `A`, `2` is
  `B`, and production `0` of each rule is the first one listed; on "branch or halt" production `0`
  is the branching one.

## Scope

This module is a witness: two hand-built grammars on which the refusal of a law that is not
subcritical meets the conditioned law of a law that does not finish with probability one, and on
which the conditioned import is attained at a supercritical law; nothing here is a result about
every admissible grammar. The values are computed for these two laws only. The finishing
probabilities are identified as the least roots of the finishing equations through the leastness
theorem; no general closed form is claimed.

## Tags

witness, conditioned law, critical, supercritical, import, refusal
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace ConditionedWitness

open Skeleton

/-- **The two-branch witness skeleton**: rules `0 = s`, `1 = A`, `2 = B`, with
`s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | ε` and `B → ⟨B⟩⟨B⟩ | ε` (production `0` of each rule is the
first one listed). -/
abbrev refusalSkeleton : Skeleton (Fin 3) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if R = 0 ∧ p.val = 0 ∧ S = 1 then 1
    else if R = 0 ∧ p.val = 1 ∧ S = 2 then 1
    else if R = 1 ∧ p.val = 0 ∧ S = 1 then 2
    else if R = 2 ∧ p.val = 0 ∧ S = 2 then 2
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **The law of the two-branch witness**: `(1/2, 1/2)` at `s` and at `A`, `(3/5, 2/5)` at
`B`. -/
noncomputable abbrev refusalLaw : refusalSkeleton.ProdFun :=
  fun R p => if R = 2 then (if p.val = 0 then 3 / 5 else 2 / 5) else 1 / 2

/-- **The supercritical law on "branch or halt"**: `3/5` on the branching production, `2/5` on
the halting one. -/
noncomputable abbrev importLaw : CriticalPair.branchOrHalt.ProdFun :=
  fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5

theorem isProperLaw_refusalLaw : refusalSkeleton.IsProperLaw refusalLaw := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [refusalLaw]
    split_ifs <;> norm_num
  · change ∑ p : Fin 2, refusalLaw R p = 1
    fin_cases R <;> simp [Fin.sum_univ_two, refusalLaw]; norm_num

theorem isPositiveLaw_refusalLaw : refusalSkeleton.IsPositiveLaw refusalLaw := by
  intro R p
  simp only [refusalLaw]
  split_ifs <;> norm_num

theorem refusal_fix (R : Fin 3) :
    refusalSkeleton.extinctionVector refusalLaw R = ∑ p : Fin 2, refusalLaw R p *
      ∏ S, refusalSkeleton.extinctionVector refusalLaw S ^ refusalSkeleton.mult R p S :=
  extinctionVector_eq_sum isProperLaw_refusalLaw R

/-- **The finishing probabilities of the two-branch witness**: `q_A = 1`, `q_B = 2/3`,
`q_s = 5/6`. -/
theorem refusal_extinctionVector :
    refusalSkeleton.extinctionVector refusalLaw 1 = 1 ∧
    refusalSkeleton.extinctionVector refusalLaw 2 = 2 / 3 ∧
    refusalSkeleton.extinctionVector refusalLaw 0 = 5 / 6 := by
  have h0 := refusal_fix 0
  have h1 := refusal_fix 1
  have h2 := refusal_fix 2
  simp only [Fin.isValue, refusalLaw, Fin.reduceEq, ↓reduceIte, one_div, Fin.val_eq_zero_iff,
    true_and, zero_ne_one, false_and, pow_ite, pow_one, pow_zero, Fin.prod_univ_three, and_false,
    and_true, mul_ite, one_mul, mul_one, ite_mul, Fin.sum_univ_two, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, Nat.mod_succ, one_ne_zero] at h0 h1 h2
  have hq1 : refusalSkeleton.extinctionVector refusalLaw 1 = 1 := by
    have h : (refusalSkeleton.extinctionVector refusalLaw 1 - 1) ^ 2 = 0 := by nlinarith
    linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h]
  have hle : refusalSkeleton.extinctionVector refusalLaw 2 ≤ 2 / 3 := by
    refine extinctionVector_le_of_eq_sum isProperLaw_refusalLaw.1
      (x := ![5 / 6, 1, 2 / 3]) (fun R => by fin_cases R <;> norm_num) (fun R => ?_) 2
    fin_cases R <;> simp [Fin.sum_univ_two, Fin.prod_univ_three, refusalLaw] <;> norm_num
  have hq2 : refusalSkeleton.extinctionVector refusalLaw 2 = 2 / 3 := by
    have h : (3 * refusalSkeleton.extinctionVector refusalLaw 2 - 2) *
        (refusalSkeleton.extinctionVector refusalLaw 2 - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith
  refine ⟨hq1, hq2, ?_⟩
  rw [h0, hq1, hq2]
  norm_num

/-- On the critical rule of the two-branch witness the conditioned row is the row. -/
theorem refusal_extinctionDualRows_one (p : Fin 2) :
    refusalSkeleton.extinctionDualRows refusalLaw 1 p = refusalLaw 1 p := by
  obtain ⟨hq1, hq2, hq0⟩ := refusal_extinctionVector
  rw [extinctionDualRows_apply, hq1, div_one]
  fin_cases p <;> simp [hq1]

/-- The conditioned law of the two-branch witness keeps a critical row: its mean at `A` is one. -/
theorem refusal_meanMatrix_one :
    refusalSkeleton.meanMatrix (refusalSkeleton.extinctionDualRows refusalLaw) 1 1 = 1 := by
  rw [meanMatrix_apply, Fin.sum_univ_two, refusal_extinctionDualRows_one,
    refusal_extinctionDualRows_one]
  simp [refusalLaw]

/-- The conditioned law of the two-branch witness is not subcritical. -/
theorem refusal_not_isSubcriticalLaw :
    ¬ refusalSkeleton.IsSubcriticalLaw (refusalSkeleton.extinctionDualRows refusalLaw) := by
  have hnn := extinctionDualRows_nonneg isProperLaw_refusalLaw
  rw [isSubcriticalLaw_iff_exists_one_add_mulVec_le _ hnn]
  rintro ⟨x, hx0, hx⟩
  have hle : refusalSkeleton.meanMatrix (refusalSkeleton.extinctionDualRows refusalLaw) 1 1 * x 1
      ≤ (refusalSkeleton.meanMatrix (refusalSkeleton.extinctionDualRows refusalLaw) *ᵥ x) 1 :=
    Finset.single_le_sum (f := fun j =>
      refusalSkeleton.meanMatrix (refusalSkeleton.extinctionDualRows refusalLaw) 1 j * x j)
      (fun j _ => mul_nonneg (refusalSkeleton.meanMatrix_nonneg hnn 1 j) (hx0 j))
      (Finset.mem_univ 1)
  rw [refusal_meanMatrix_one, one_mul] at hle
  linarith [hx 1]

/-- The rule `A` of the two-branch witness finishes with probability one: `q_A = 1`. -/
theorem refusal_extinctionVector_one : refusalSkeleton.extinctionVector refusalLaw 1 = 1 :=
  refusal_extinctionVector.1

/-- The rule `B` of the two-branch witness finishes with probability `q_B = 2/3`. -/
theorem refusal_extinctionVector_two :
    refusalSkeleton.extinctionVector refusalLaw 2 = 2 / 3 :=
  refusal_extinctionVector.2.1

/-- The start of the two-branch witness finishes with probability `q_s = 5/6 < 1`. -/
theorem refusal_extinctionVector_zero :
    refusalSkeleton.extinctionVector refusalLaw 0 = 5 / 6 :=
  refusal_extinctionVector.2.2

/-- **The second refusal**: on the two-branch witness, at every positive charge and share
vector, the pricing output at any nonnegative fixed point differs from the conditioned law. -/
theorem refusal_pricingOutput_ne (γ m : refusalSkeleton.ProdFun)
    (hγ : refusalSkeleton.IsPositiveCharge γ) (hm : refusalSkeleton.IsShareVector m) (Γ : Fin 3 → ℝ)
    (hΓ : refusalSkeleton.IsNonnegFixedPoint γ m Γ) :
    refusalSkeleton.pricingOutput γ m Γ ≠ refusalSkeleton.extinctionDualRows refusalLaw :=
  ImportedLaw.pricingOutput_ne_of_not_isSubcriticalLaw hγ hm hΓ
    refusal_not_isSubcriticalLaw

theorem isProperLaw_importLaw : CriticalPair.branchOrHalt.IsProperLaw importLaw := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [importLaw]
    split_ifs <;> norm_num
  · change ∑ p : Fin 2, importLaw R p = 1
    simp [Fin.sum_univ_two, importLaw]
    norm_num

/-- **The finishing probability of the supercritical law on "branch or halt"** is `2/3`. -/
theorem import_extinctionVector :
    CriticalPair.branchOrHalt.extinctionVector importLaw () = 2 / 3 := by
  have h := extinctionVector_eq_sum isProperLaw_importLaw ()
  simp only [importLaw, Fin.val_eq_zero_iff, Fin.isValue, Finset.univ_unique,
    PUnit.default_eq_unit, pow_ite, pow_zero, Finset.prod_ite_irrel, Finset.prod_singleton,
    Finset.prod_const_one, mul_ite, ite_mul, mul_one, Fin.sum_univ_two, ↓reduceIte,
    one_ne_zero] at h
  have hle : CriticalPair.branchOrHalt.extinctionVector importLaw () ≤ 2 / 3 := by
    refine extinctionVector_le_of_eq_sum
      isProperLaw_importLaw.1 (x := fun _ => 2 / 3) (fun R => by norm_num) (fun R => ?_) ()
    simp [Fin.sum_univ_two, importLaw]
    norm_num
  have h2 : (3 * CriticalPair.branchOrHalt.extinctionVector importLaw () - 2) *
      (CriticalPair.branchOrHalt.extinctionVector importLaw () - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h2 with h | h
  · linarith
  · linarith

/-- **The conditioned law of the supercritical law `(3/5, 2/5)` on "branch or halt" gives the
branching production `2/5`.** -/
theorem import_extinctionDualRows_zero :
    CriticalPair.branchOrHalt.extinctionDualRows importLaw () (0 : Fin 2) = 2 / 5 := by
  rw [extinctionDualRows_apply]
  norm_num [importLaw, import_extinctionVector]

/-- **The conditioned law of the supercritical law `(3/5, 2/5)` on "branch or halt" gives the
halting production `3/5`.** -/
theorem import_extinctionDualRows_one :
    CriticalPair.branchOrHalt.extinctionDualRows importLaw () (1 : Fin 2) = 3 / 5 := by
  rw [extinctionDualRows_apply]
  norm_num [importLaw, import_extinctionVector]

/-- **The conditioned law of the supercritical law `(3/5, 2/5)` on "branch or halt" has mean
`4/5`.** -/
theorem import_meanMatrix :
    CriticalPair.branchOrHalt.meanMatrix (CriticalPair.branchOrHalt.extinctionDualRows importLaw)
      () () = 4 / 5 := by
  rw [meanMatrix_apply, Fin.sum_univ_two, import_extinctionDualRows_zero,
    import_extinctionDualRows_one]
  simp
  norm_num

/-- The conditioned law of the supercritical law on "branch or halt" is subcritical. -/
theorem import_isSubcriticalLaw :
    CriticalPair.branchOrHalt.IsSubcriticalLaw
      (CriticalPair.branchOrHalt.extinctionDualRows importLaw) := by
  rw [isSubcriticalLaw_iff_exists_one_add_mulVec_le _
    (extinctionDualRows_nonneg isProperLaw_importLaw)]
  refine ⟨fun _ => 5, fun _ => by norm_num, fun R => ?_⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_unique]
  rw [show (default : Unit) = () from rfl, show R = () from rfl, import_meanMatrix]
  norm_num

/-- The conditioned law of the supercritical law on "branch or halt" is proper. -/
theorem import_isProperLaw :
    CriticalPair.branchOrHalt.IsProperLaw
      (CriticalPair.branchOrHalt.extinctionDualRows importLaw) := by
  refine ⟨extinctionDualRows_nonneg isProperLaw_importLaw,
    fun R => ?_⟩
  change ∑ p : Fin 2, CriticalPair.branchOrHalt.extinctionDualRows importLaw R p = 1
  rw [Fin.sum_univ_two, show R = () from rfl, import_extinctionDualRows_zero,
    import_extinctionDualRows_one]
  norm_num

/-- The conditioned law of the supercritical law on "branch or halt" is strictly positive. -/
theorem import_isPositiveLaw :
    CriticalPair.branchOrHalt.IsPositiveLaw
      (CriticalPair.branchOrHalt.extinctionDualRows importLaw) := by
  intro R p
  fin_cases p
  · rw [show R = () from rfl]; exact import_extinctionDualRows_zero ▸ by norm_num
  · rw [show R = () from rfl]; exact import_extinctionDualRows_one ▸ by norm_num

/-- The supercritical law on "branch or halt" is strictly positive. -/
theorem isPositiveLaw_importLaw : CriticalPair.branchOrHalt.IsPositiveLaw importLaw := by
  intro R p
  simp only [importLaw]
  split_ifs <;> norm_num

/-- **The conditioned import**: at every positive charge `γ`, what the chart at `γ` reads off the
conditioned law of the supercritical law on "branch or halt" (`chartInv γ`) is a share vector, and
the chart at `γ` prices it to that conditioned law. -/
theorem isShareVector_chartInv_and_chart_eq (γ : CriticalPair.branchOrHalt.ProdFun)
    (hγ : CriticalPair.branchOrHalt.IsPositiveCharge γ) :
    CriticalPair.branchOrHalt.IsShareVector (CriticalPair.branchOrHalt.chartInv γ
        (CriticalPair.branchOrHalt.extinctionDualRows importLaw)) ∧
    CriticalPair.branchOrHalt.chart γ (CriticalPair.branchOrHalt.chartInv γ
        (CriticalPair.branchOrHalt.extinctionDualRows importLaw)) =
      CriticalPair.branchOrHalt.extinctionDualRows importLaw := by
  exact ⟨ChargedChartBijection.isShareVector_chartInv hγ
      import_isProperLaw import_isPositiveLaw import_isSubcriticalLaw,
    ChargedChartBijection.chart_chartInv hγ import_isProperLaw
      import_isPositiveLaw import_isSubcriticalLaw⟩

end ConditionedWitness

end PricedGrammars
