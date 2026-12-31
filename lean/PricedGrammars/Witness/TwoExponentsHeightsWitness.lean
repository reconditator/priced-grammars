/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.SizeLawReducible

/-!
# A witness, first part: the skeleton of two exponents and its critical classes

The skeleton `S → A | W`, `W → C`, `A → AA | BB`, `B → BB | b`, `C → CC | c`, at the uniform law:
its mean matrix, its critical classes `{A}`, `{B}`, `{C}`, their heights, and the critical height of
every rule. The class `{A}` reaches `{B}`; the class `{C}` is reached from `S` by the other
production.

## Main definitions

* `PricedGrammars.TwoExponentsWitness.fork` — the skeleton.
* `PricedGrammars.TwoExponentsWitness.uniformLaw` — the law with equal probabilities at every rule.

## Main results

* `PricedGrammars.TwoExponentsWitness.meanMatrix_uniformLaw` — the mean matrix.
* `PricedGrammars.TwoExponentsWitness.extinctionVector_uniformLaw` — every rule finishes with
  probability one.
* `PricedGrammars.TwoExponentsWitness.isFinishingCriticalClass_uniformLaw_iff` — the critical
  classes that finish surely are `{A}`, `{B}` and `{C}`.
* `PricedGrammars.TwoExponentsWitness.criticalHeight_uniformLaw` — the critical height is `2` at `S`
  and `A` and `1` at `W`, `B` and `C`.

## Modeling decisions

* The rules `S, W, A, B, C` are `0, 1, 2, 3, 4`.
* The `cost` fields of the skeleton are `0` and are not read.

## Scope

* This module is a witness: one hand-built skeleton with one law read on it. The critical heights at
  the residues of the sizes are in `PricedGrammars.Witness.TwoExponentsResidueHeightsWitness`, the
  size laws in `PricedGrammars.Witness.TwoExponentsWitness`. Nothing here is a result about every
  grammar.

## Tags

witness, critical class, critical height
-/

@[expose] public section

open Matrix PricedGrammars.DepthTail

noncomputable section

namespace PricedGrammars.TwoExponentsWitness

open Skeleton

/-- **The skeleton** `S → A | W`, `W → C`, `A → AA | BB`, `B → BB | b`, `C → CC | c` on `Fin 5`
(`S, W, A, B, C = 0, 1, 2, 3, 4`), the productions numbered from `0` in this order. -/
def fork : Skeleton (Fin 5) where
  Production R := Fin (if R = 1 then 1 else 2)
  eFin _ := inferInstance
  nonempty R := ⟨⟨0, by split <;> decide⟩⟩
  mult R p S :=
    if R = 0 ∧ p.val = 0 ∧ S = 2 then 1 else if R = 0 ∧ p.val = 1 ∧ S = 1 then 1
    else if R = 1 ∧ S = 4 then 1
    else if R = 2 ∧ p.val = 0 ∧ S = 2 then 2 else if R = 2 ∧ p.val = 1 ∧ S = 3 then 2
    else if R = 3 ∧ p.val = 0 ∧ S = 3 then 2
    else if R = 4 ∧ p.val = 0 ∧ S = 4 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The uniform law on `fork`: probability `1` at the one production of `W`, `1/2` at every other
production. -/
def uniformLaw : fork.ProdFun := fun R _ => if R = 1 then 1 else 1 / 2

/-- The uniform law on `fork` is proper. -/
theorem isProperLaw_uniformLaw : fork.IsProperLaw uniformLaw := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold uniformLaw
    split <;> norm_num
  · have h : ∑ p, uniformLaw R p =
        ((if R = 1 then 1 else 2 : ℕ) : ℝ) * if R = 1 then 1 else 1 / 2 := by
      rw [← Fintype.card_fin (if R = 1 then 1 else 2), ← nsmul_eq_mul]
      exact Finset.sum_const _
    rw [h]
    split <;> norm_num

/-- The uniform law on `fork` is positive at every production. -/
theorem isPositiveLaw_uniformLaw : fork.IsPositiveLaw uniformLaw := fun R _ => by
  unfold uniformLaw
  split <;> norm_num

/-- The mean matrix of the uniform law on `fork`. -/
theorem meanMatrix_uniformLaw : fork.meanMatrix uniformLaw =
    !![0, 1 / 2, 1 / 2, 0, 0; 0, 0, 0, 0, 1; 0, 0, 1, 1, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1] := by
  have h2 : ∀ (R : Fin 5) (f : Fin 2 → ℝ), ∑ p, f p = f 0 + f 1 := fun _ f => Fin.sum_univ_two f
  ext R S
  rw [meanMatrix_apply]
  fin_cases R
  · refine (h2 0 _).trans ?_
    fin_cases S <;> simp [uniformLaw, fork]
  · refine (Fin.sum_univ_one _).trans ?_
    fin_cases S <;> simp [uniformLaw, fork]
  all_goals
    refine (h2 0 _).trans ?_
    fin_cases S <;> simp [uniformLaw, fork]

/-- The finishing equations of the uniform law on `fork` have the one solution `1`. -/
theorem eq_one_of_finishing_equations {q : Fin 5 → ℝ}
    (hs : ∀ R, q R = ∑ p, uniformLaw R p * ∏ S, q S ^ fork.mult R p S) (R : Fin 5) : q R = 1 := by
  have h2 : ∀ (R : Fin 5) (f : Fin 2 → ℝ), ∑ p, f p = f 0 + f 1 := fun _ f => Fin.sum_univ_two f
  have hB : q 3 = 1 := by
    have h := (hs 3).trans (h2 3 _)
    simp [uniformLaw, fork] at h
    nlinarith [sq_nonneg (q 3 - 1)]
  have hC : q 4 = 1 := by
    have h := (hs 4).trans (h2 4 _)
    simp [uniformLaw, fork] at h
    nlinarith [sq_nonneg (q 4 - 1)]
  have hW : q 1 = 1 := by
    have h := (hs 1).trans (Fin.sum_univ_one _)
    simpa [uniformLaw, fork, Fin.prod_univ_five, hC] using h
  have hA : q 2 = 1 := by
    have h := (hs 2).trans (h2 2 _)
    simp [uniformLaw, fork, hB] at h
    nlinarith [sq_nonneg (q 2 - 1)]
  have hS : q 0 = 1 := by
    have h := (hs 0).trans (h2 0 _)
    simp [uniformLaw, fork, hA, hW] at h
    linarith
  fin_cases R
  exacts [hS, hW, hA, hB, hC]

/-- Every rule finishes with probability one at the uniform law on `fork`. -/
theorem extinctionVector_uniformLaw (R : Fin 5) : fork.extinctionVector uniformLaw R = 1 :=
  eq_one_of_finishing_equations (extinctionVector_eq_sum isProperLaw_uniformLaw) R

/-! ### The classes and their heights -/

/-- The entries of the mean matrix of the uniform law on `fork` are nonnegative. -/
theorem meanMatrix_uniformLaw_nonneg (R S : Fin 5) : 0 ≤ fork.meanMatrix uniformLaw R S :=
  meanMatrix_nonneg_of_isProperLaw isProperLaw_uniformLaw R S

/-- A positive entry of the mean matrix of the uniform law on `fork` is one of the seven references
of the skeleton. -/
theorem of_meanMatrix_uniformLaw_pos {R S : Fin 5} (h : 0 < fork.meanMatrix uniformLaw R S) :
    (R = 0 ∧ (S = 1 ∨ S = 2)) ∨ (R = 1 ∧ S = 4) ∨ (R = 2 ∧ (S = 2 ∨ S = 3)) ∨ (R = 3 ∧ S = 3) ∨
      (R = 4 ∧ S = 4) := by
  rw [meanMatrix_uniformLaw] at h
  revert h
  fin_cases R <;> fin_cases S <;> simp

/-- What a rule can reach under the uniform law on `fork`: `S` the other rules, `W` the rule `C`,
`A` the rules `A` and `B`, and `B` and `C` themselves. -/
theorem of_reachable_uniformLaw {R S : Fin 5} (h : Reachable (fork.meanMatrix uniformLaw) R S) :
    (R = 0 ∧ S ≠ 0) ∨ (R = 1 ∧ S = 4) ∨ (R = 2 ∧ (S = 2 ∨ S = 3)) ∨ (R = 3 ∧ S = 3) ∨
      (R = 4 ∧ S = 4) := by
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction k generalizing S with
  | zero =>
    have h1 := of_meanMatrix_uniformLaw_pos (by simpa using h)
    revert h1
    clear h
    revert R S
    decide
  | succ k ih =>
    rw [Nat.succ_eq_add_one, pow_succ, Matrix.mul_apply] at h
    obtain ⟨T, -, hT⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ : Fin 5 => (0 : ℝ)) (by simpa using h)
    have h1 := ih (pos_of_mul_pos_left hT (meanMatrix_uniformLaw_nonneg T S))
    have h2 := of_meanMatrix_uniformLaw_pos
      (pos_of_mul_pos_right hT (Matrix.pow_apply_nonneg meanMatrix_uniformLaw_nonneg _ R T))
    clear h hT ih
    revert h1 h2
    have key : ∀ R S T : Fin 5, ((R = 0 ∧ T ≠ 0) ∨ (R = 1 ∧ T = 4) ∨ (R = 2 ∧ (T = 2 ∨ T = 3)) ∨
        (R = 3 ∧ T = 3) ∨ (R = 4 ∧ T = 4)) → ((T = 0 ∧ (S = 1 ∨ S = 2)) ∨ (T = 1 ∧ S = 4) ∨
        (T = 2 ∧ (S = 2 ∨ S = 3)) ∨ (T = 3 ∧ S = 3) ∨ (T = 4 ∧ S = 4)) →
        ((R = 0 ∧ S ≠ 0) ∨ (R = 1 ∧ S = 4) ∨ (R = 2 ∧ (S = 2 ∨ S = 3)) ∨ (R = 3 ∧ S = 3) ∨
          (R = 4 ∧ S = 4)) := by decide
    exact key R S T

/-- `{A}`, `{B}` and `{C}` are critical classes of the uniform law on `fork`. -/
theorem isCriticalClass_singleton {R : Fin 5} (hR : R = 2 ∨ R = 3 ∨ R = 4) :
    IsCriticalClass (fork.meanMatrix uniformLaw) {R} := by
  have hd : fork.meanMatrix uniformLaw R R = 1 := by
    rw [meanMatrix_uniformLaw]
    rcases hR with rfl | rfl | rfl <;> simp
  refine ⟨⟨Set.singleton_nonempty R, ?_, fun T h1 h2 => ?_⟩, ?_⟩
  · rintro i rfl j rfl
    exact reachable_of_apply_pos (by rw [hd]; exact one_pos)
  · simp only [Set.mem_singleton_iff, exists_eq_left] at h1 h2 ⊢
    have h1 := of_reachable_uniformLaw h1
    have h2 := of_reachable_uniformLaw h2
    have key : ∀ R T : Fin 5, (R = 2 ∨ R = 3 ∨ R = 4) → ((T = 0 ∧ R ≠ 0) ∨ (T = 1 ∧ R = 4) ∨
        (T = 2 ∧ (R = 2 ∨ R = 3)) ∨ (T = 3 ∧ R = 3) ∨ (T = 4 ∧ R = 4)) → ((R = 0 ∧ T ≠ 0) ∨
        (R = 1 ∧ T = 4) ∨ (R = 2 ∧ (T = 2 ∨ T = 3)) ∨ (R = 3 ∧ T = 3) ∨ (R = 4 ∧ T = 4)) →
        T = R := by decide
    exact key R T hR h1 h2
  · rw [Matrix.spectralRadius_blockOn_singleton meanMatrix_uniformLaw_nonneg R, hd,
      ENNReal.ofReal_one]

/-- A critical class of the uniform law on `fork` is `{A}`, `{B}` or `{C}`. -/
theorem eq_singleton_of_isCriticalClass {C : Set (Fin 5)}
    (hC : IsCriticalClass (fork.meanMatrix uniformLaw) C) : C = {2} ∨ C = {3} ∨ C = {4} := by
  obtain ⟨R, hR⟩ := hC.1.nonempty
  have h : R = 2 ∨ R = 3 ∨ R = 4 := by
    have h1 := of_reachable_uniformLaw (hC.1.connected R hR R hR)
    clear hR
    revert R
    decide
  have h1 : C = {R} := IsClass.eq_of_mem hC.1 (isCriticalClass_singleton h).1 hR rfl
  rcases h with rfl | rfl | rfl
  exacts [Or.inl h1, Or.inr (Or.inl h1), Or.inr (Or.inr h1)]

/-- `{B}` and `{C}` have height one under the uniform law on `fork`. -/
theorem classHeight_of_eq_three_or_eq_four {R : Fin 5} (hR : R = 3 ∨ R = 4) :
    classHeight (fork.meanMatrix uniformLaw) {R} = 1 := by
  refine le_antisymm (not_lt.1 fun h => ?_)
    (one_le_classHeight meanMatrix_uniformLaw_nonneg (isCriticalClass_singleton (Or.inr hR)))
  obtain ⟨C, hC, ⟨hne, c, rfl, c', hc', h1⟩, -⟩ :=
    exists_classAbove_of_two_le meanMatrix_uniformLaw_nonneg h
  have h2 : c' = c := by
    have h2 := of_reachable_uniformLaw h1
    clear h hc' hne h1
    revert c c'
    decide
  subst h2
  exact hne (IsClass.eq_of_mem (isCriticalClass_singleton (Or.inr hR)).1 hC.1 rfl hc')

/-- `{A}` has height two under the uniform law on `fork`. -/
theorem classHeight_two : classHeight (fork.meanMatrix uniformLaw) {2} = 2 := by
  have hA := isCriticalClass_singleton (R := 2) (Or.inl rfl)
  have hB := isCriticalClass_singleton (R := 3) (Or.inr (Or.inl rfl))
  have hB1 := classHeight_of_eq_three_or_eq_four (R := 3) (Or.inl rfl)
  have h23 : Reachable (fork.meanMatrix uniformLaw) 2 3 :=
    reachable_of_apply_pos (by rw [meanMatrix_uniformLaw]; simp)
  have h := classHeight_lt_of_classAbove meanMatrix_uniformLaw_nonneg hA hB
    ⟨by simp, 2, rfl, 3, rfl, h23⟩
  obtain ⟨C, hC, ⟨hne, c, rfl, c', hc', h1⟩, h2⟩ :=
    exists_classAbove_of_two_le meanMatrix_uniformLaw_nonneg (hB1 ▸ h : 1 < _)
  have h3 : c' = 3 := by
    have h3 : c' = 2 ∨ c' = 3 := by simpa using of_reachable_uniformLaw h1
    refine h3.resolve_left fun h => hne ?_
    exact IsClass.eq_of_mem hA.1 hC.1 rfl (h ▸ hc')
  rw [IsClass.eq_of_mem hC.1 hB.1 (h3 ▸ hc') rfl, hB1] at h2
  exact h2.symm

/-- The critical heights of the rules `S, W, A, B, C` of `fork` at the uniform law are
`2, 1, 2, 1, 1`. -/
theorem criticalHeight_uniformLaw (R : Fin 5) :
    fork.criticalHeight uniformLaw R = if R = 0 ∨ R = 2 then 2 else 1 := by
  have hM := meanMatrix_uniformLaw_nonneg
  rw [criticalHeight_eq_ruleHeight isProperLaw_uniformLaw extinctionVector_uniformLaw]
  have hle : ∀ C, IsCriticalClass (fork.meanMatrix uniformLaw) C →
      classHeight (fork.meanMatrix uniformLaw) C ≤ 2 := fun C hC => by
    rcases eq_singleton_of_isCriticalClass hC with rfl | rfl | rfl
    · exact classHeight_two.le
    · exact (classHeight_of_eq_three_or_eq_four (Or.inl rfl)).trans_le one_le_two
    · exact (classHeight_of_eq_three_or_eq_four (Or.inr rfl)).trans_le one_le_two
  have hA := isCriticalClass_singleton (R := 2) (Or.inl rfl)
  have hC := isCriticalClass_singleton (R := 4) (Or.inr (Or.inr rfl))
  have h02 : Reachable (fork.meanMatrix uniformLaw) 0 2 :=
    reachable_of_apply_pos (by rw [meanMatrix_uniformLaw]; simp)
  have h14 : Reachable (fork.meanMatrix uniformLaw) 1 4 :=
    reachable_of_apply_pos (by rw [meanMatrix_uniformLaw]; simp)
  have hS : ruleHeight (fork.meanMatrix uniformLaw) 0 = 2 := by
    have h1 := classHeight_le_ruleHeight hA (Or.inr ⟨2, rfl, h02⟩)
    rw [classHeight_two] at h1
    obtain ⟨C, hC, -, h⟩ := exists_classHeight_eq_ruleHeight (one_le_two.trans h1)
    exact le_antisymm (h ▸ hle C hC) h1
  have hW : ruleHeight (fork.meanMatrix uniformLaw) 1 = 1 := by
    have h1 := classHeight_le_ruleHeight hC (Or.inr ⟨4, rfl, h14⟩)
    rw [classHeight_of_eq_three_or_eq_four (Or.inr rfl)] at h1
    obtain ⟨C, hC', hr, h⟩ := exists_classHeight_eq_ruleHeight h1
    have h4 : (4 : Fin 5) ∈ C := by
      rcases hr with hr | ⟨c, hc, hr⟩
      · rcases eq_singleton_of_isCriticalClass hC' with rfl | rfl | rfl <;> simp at hr
      · have h5 : c = 4 := by simpa using of_reachable_uniformLaw hr
        exact h5 ▸ hc
    rw [← h, IsClass.eq_of_mem hC'.1 hC.1 h4 rfl,
      classHeight_of_eq_three_or_eq_four (Or.inr rfl)]
  have hB := fun R (hR : R = 3 ∨ R = 4) => (ruleHeight_eq_classHeight hM
    (isCriticalClass_singleton (Or.inr hR)) rfl).trans (classHeight_of_eq_three_or_eq_four hR)
  fin_cases R
  exacts [hS, hW, (ruleHeight_eq_classHeight hM hA rfl).trans classHeight_two,
    hB 3 (Or.inl rfl), hB 4 (Or.inr rfl)]

/-- The critical classes that finish surely under the uniform law on `fork` are `{A}`, `{B}` and
`{C}`. -/
theorem isFinishingCriticalClass_uniformLaw_iff (C : Set (Fin 5)) :
    fork.IsFinishingCriticalClass uniformLaw C ↔ C = {2} ∨ C = {3} ∨ C = {4} := by
  refine ⟨fun h => eq_singleton_of_isCriticalClass h.1, fun h => ⟨?_, fun R _ =>
    extinctionVector_uniformLaw R⟩⟩
  rcases h with rfl | rfl | rfl
  exacts [isCriticalClass_singleton (Or.inl rfl), isCriticalClass_singleton (Or.inr (Or.inl rfl)),
    isCriticalClass_singleton (Or.inr (Or.inr rfl))]

end PricedGrammars.TwoExponentsWitness
