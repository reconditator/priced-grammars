/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.SizeConstantOnLaw
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# A witness: the recursion of the size constant on a law that may never finish

On `A → A | a`, `B → A | b`, at the rows `(1, 0)` and `(1/2, 1/2)`, no derivation from `A` finishes
and a derivation from `B` finishes with probability `1/2`. The recursion of the size constant on
this law has a solution with any given value at `A`, and the value at `B` moves with it. So the
condition that a solution is `0` where the finishing probability is `0` cannot be dropped from
`PricedGrammars.Skeleton.solvesSizeRecursion_iff`.

## Main definitions

* `PricedGrammars.SizeConstantOnLawWitness.loopBelow` — the skeleton.
* `PricedGrammars.SizeConstantOnLawWitness.loopLaw` — the law.

## Main results

* `PricedGrammars.SizeConstantOnLawWitness.extinctionVector_loop`,
  `PricedGrammars.SizeConstantOnLawWitness.extinctionVector_above` — the finishing probabilities `0`
  and `1/2`.
* `PricedGrammars.SizeConstantOnLawWitness.solvesSizeRecursion_loopLaw` — the vector
  `(x, 1/2 + x/2)` is a solution for every real `x`.

## Modeling decisions

* `A = 0` and `B = 1` in `Fin 2`. The `cost` fields are `0` and are not read.

## Scope

* One hand-built skeleton at one law; it is not a result about every grammar.

## Tags

witness, size constant, recursion, finishing probability
-/

@[expose] public section

open Filter Matrix PricedGrammars.DepthTail

noncomputable section

namespace PricedGrammars.SizeConstantOnLawWitness

open Skeleton

/-- **The skeleton** `A → A | a`, `B → A | b` on `Fin 2` (`A = 0`, `B = 1`): production `0` of each
rule is `A`, production `1` its terminal. The `cost` fields are `0` and are not read. -/
def loopBelow : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p S := if p.val = 0 ∧ S = 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law on `loopBelow` with the row `(1, 0)` at `A` and the row `(1/2, 1/2)` at `B`: from `A`
no derivation finishes. -/
def loopLaw : loopBelow.ProdFun := fun R p =>
  if R = 0 then if p.val = 0 then 1 else 0 else 1 / 2

/-- A sum over the productions of a rule. -/
theorem sum_production {M : Type*} [AddCommMonoid M] (R : Fin 2) (f : loopBelow.Production R → M) :
    ∑ p, f p = f (0 : Fin 2) + f (1 : Fin 2) :=
  Fin.sum_univ_two (f := f)

/-- The references of `loopBelow`: production `0` refers to `A` once, and there are no others. -/
theorem mult_loopBelow (R : Fin 2) (p : Fin 2) (S : Fin 2) :
    loopBelow.mult R p S = if p = 0 ∧ S = 0 then 1 else 0 := by
  simp only [loopBelow, Fin.val_eq_zero_iff]

/-- The law `loopLaw` is proper. -/
theorem isProperLaw_loopLaw : loopBelow.IsProperLaw loopLaw := by
  refine ⟨fun R p => by unfold loopLaw; split_ifs <;> norm_num, fun R => ?_⟩
  rw [sum_production]
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;> norm_num [loopLaw]

/-- From `A` the law never finishes. -/
theorem extinctionVector_loop : loopBelow.extinctionVector loopLaw 0 = 0 := by
  have h := (loopBelow.offspringSystem loopLaw isProperLaw_loopLaw.1).leastSolution_le_ofReal
    (b := ![0, 1 / 2]) (fun S => ?_) (fun R => ?_) 0
  · rw [← extinctionProb_offspringSystem isProperLaw_loopLaw, MonotonePolySystem.extinctionProb,
      ENNReal.toReal_eq_zero_iff]
    exact Or.inl (le_antisymm (h.trans (by simp)) zero_le)
  · rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl <;> norm_num
  · change ∑ p : loopBelow.Production R, loopLaw R p * ∏ S, _ ^ loopBelow.mult R p S ≤ _
    rw [sum_production]
    rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;>
      norm_num [loopLaw, mult_loopBelow]

/-- From `B` the law finishes with probability `1/2`. -/
theorem extinctionVector_above : loopBelow.extinctionVector loopLaw 1 = 1 / 2 := by
  refine (extinctionVector_eq_sum isProperLaw_loopLaw 1).trans ?_
  rw [sum_production]
  norm_num [loopLaw, mult_loopBelow, extinctionVector_loop]

/-- The law `loopLaw` on the skeleton `loopBelow` has no critical class that finishes surely. -/
theorem not_isFinishingCriticalClass_loopLaw (C : Set (Fin 2)) :
    ¬ loopBelow.IsFinishingCriticalClass loopLaw C := by
  rintro ⟨hC, h⟩
  obtain ⟨R, hR⟩ := hC.1.nonempty
  have h1 := h R hR
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
  · rw [extinctionVector_loop] at h1
    norm_num at h1
  · rw [extinctionVector_above] at h1
    norm_num at h1

/-- The derivative of the offspring system of `loopLaw`, at any point: the column of `B` is zero and
the column of `A` carries the probabilities of the productions `A`. -/
theorem jacobian_loopLaw (y : Fin 2 → ℝ) (R S : Fin 2) :
    (loopBelow.offspringSystem loopLaw isProperLaw_loopLaw.1).jacobian y R S =
      if S = 0 then loopLaw R (0 : Fin 2) else 0 := by
  rw [MonotonePolySystem.jacobian_apply]
  change ∑ p : loopBelow.Production R, loopLaw R p * ((loopBelow.mult R p S : ℝ) *
    (y S ^ (loopBelow.mult R p S - 1) * ∏ T ∈ _, y T ^ loopBelow.mult R p T)) = _
  rw [sum_production]
  simp only [mult_loopBelow]
  rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl
  · simp
  · simp

/-- **The recursion on the law alone has many solutions.** On `A → A | a`, `B → A | b` with the rows
`(1, 0)` and `(1/2, 1/2)` the vector `γ_A = x`, `γ_B = 1/2 + x/2` solves the recursion on the law
for every real `x`. So the condition `γ_R = 0` where `q_R = 0` cannot be dropped in
`PricedGrammars.Skeleton.solvesSizeRecursion_iff`, and without it the value at a rule that finishes
with positive probability is not determined either. -/
theorem solvesSizeRecursion_loopLaw (u v : Set (Fin 2) → Fin 2 → ℝ) (x : ℝ) :
    loopBelow.SolvesSizeRecursion loopLaw isProperLaw_loopLaw u v ![x, 1 / 2 + x / 2] := by
  have h0 : ∀ R, loopBelow.criticalHeight loopLaw R = 0 := fun R => by
    classical
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun C hC =>
      absurd (Finset.mem_filter.1 hC).2.1 (not_isFinishingCriticalClass_loopLaw C))
  refine ⟨fun R _ => ?_, fun C hC => absurd hC (not_isFinishingCriticalClass_loopLaw C),
    fun R hR => ?_⟩
  · simp only [h0, if_true, jacobian_loopLaw, Fin.sum_univ_two]
    rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
    · norm_num [loopLaw, extinctionVector_loop]
    · norm_num [loopLaw, extinctionVector_above]
      ring
  · rw [h0 R] at hR
    exact absurd hR (by norm_num)

end PricedGrammars.SizeConstantOnLawWitness
