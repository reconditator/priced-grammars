/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Growth.LeadingVectors
public import PricedGrammars.Witness.FixedVectorsWitness
public import PricedGrammars.Witness.PeriodTwoEnteredTwiceWitness
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues

/-!
# Witnesses: a leading class entered at two residues, and the vector of a leading class

On `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩⟨A⟩ | b`, at `(1/2, 1/2)` at `s` and `(3/4, 1/4)` at
`A` and at `B`, the pair of `A` and `B` is the one leading class of `s`; it has period two and `s`
enters it at both residues of the period. On a grammar of three rules, every rule at `(3/4, 1/4)`,
in which the leading class `{0}` starts a chain of two, a vector carried by the rules below it and
fixed at the rate of the growth is not a multiple of the vector of the class.

## Main results

* `PricedGrammars.PeriodTwoEnteredTwiceWitness.isLeadingClass_pair` — the leading class of the
  first grammar, its rate, its period and the two entries.
* `PricedGrammars.FixedVectorsWitness.exists_fixed_ne_smul_leadingVector` — the fixed vector of the
  second grammar that is not a multiple of the vector of the leading class.

## Modeling decisions

* The rules of the first grammar are numbered `0` for `s`, `1` for `A` and `2` for `B`.
* The vector of a leading class is any family with `IsLeadingVectorFamily`, read at the class.

## Scope

* Two grammars at one law each.

## Tags

witness, grammar, spectral radius, period, leading class
-/

@[expose] public section

open Matrix PricedGrammars.DepthTail

namespace PricedGrammars.PeriodTwoEnteredTwiceWitness

/-- Off the start `s` a walk of `n` steps ends at the rule it left exactly when `n` is even. Here
the matrix is the mean matrix, over its radius, of `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨B⟩⟨B⟩ | a`,
`B → ⟨A⟩⟨A⟩ | b` at `(1/2, 1/2)` at `s` and `(3/4, 1/4)` at `A` and `B`. -/
theorem parity_of_pow_pos (n : ℕ) : ∀ i j : Fin 3, i ≠ 0 →
    0 < (enteredPairMatrix ^ n) i j → j ≠ 0 ∧ (i = j ↔ n % 2 = 0) := by
  induction n with
  | zero =>
    intro i j hi h
    rw [pow_zero] at h
    obtain rfl : i = j := by
      by_contra hij
      rw [Matrix.one_apply_ne hij] at h
      exact lt_irrefl _ h
    exact ⟨hi, by simp⟩
  | succ n ih =>
    intro i j hi h
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    obtain ⟨hl0, hp⟩ := ih i l hi (lt_of_le_of_ne
      (Matrix.pow_apply_nonneg enteredPairMatrix_nonneg n i l) (left_ne_zero_of_mul hl).symm)
    have h2 : j ≠ 0 ∧ j ≠ l := by
      have h3 := right_ne_zero_of_mul hl
      revert h3 hl0
      fin_cases l <;> fin_cases j <;> simp [enteredPairMatrix]
    refine ⟨h2.1, ?_⟩
    have h4 : i = j ↔ ¬ i = l := by
      have h5 := h2.2
      have h6 := h2.1
      revert hi hl0 h5 h6
      clear hp hl h h2 ih
      revert i j l
      decide
    rw [h4, hp]
    omega

/-- **One leading class of period two, entered at both residues.** On `s → ⟨A⟩ | ⟨B⟩`,
`A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩⟨A⟩ | b` at `(1/2, 1/2)` at `s` and `(3/4, 1/4)` at `A` and at `B`, the
rule `s` has own rate `3/2`, its one leading class is `{A, B}`, of period two, and `s` reaches `A`
by a walk of length one and by a walk of length two. -/
theorem isLeadingClass_pair :
    ownRate (enteredPair.meanMatrix enteredPairLaw) 0 = 3 / 2 ∧
    (∀ C, IsLeadingClass (enteredPair.meanMatrix enteredPairLaw) 0 C ↔ C = {1, 2}) ∧
    (∀ c₀ : ({1, 2} : Set (Fin 3)),
      ((enteredPair.meanMatrix enteredPairLaw).submatrix
        (Subtype.val : ({1, 2} : Set (Fin 3)) → Fin 3) Subtype.val).IsPeriod c₀ 2) ∧
    0 < (enteredPair.meanMatrix enteredPairLaw ^ 1) 0 1 ∧
    0 < (enteredPair.meanMatrix enteredPairLaw ^ 2) 0 1 := by
  have hME := meanMatrix_enteredPairLaw
  have hrad := realRadius_enteredPairLaw
  have hinv := inv_smul_meanMatrix_enteredPairLaw
  set M := enteredPair.meanMatrix enteredPairLaw with hM
  have hc : (0 : ℝ) < 3 / 2 := by norm_num
  have hnn : ∀ i j, 0 ≤ M i j := by
    rw [hME]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hreach : ∀ {a b : Fin 3}, M.Reachable a b ↔ enteredPairMatrix.Reachable a b := by
    intro a b
    rw [← hinv]
    exact (reachable_smul_iff (inv_pos.2 hc)).symm
  have hcl : M.IsClass {1, 2} := by
    refine ⟨⟨1, by simp⟩, fun i hi j hj => ?_, ?_⟩
    · refine hreach.2 (reachable_enteredPairMatrix ?_ ?_)
      · rintro rfl
        simp at hi
      · rintro rfl
        simp at hj
    · rintro v - ⟨c', -, h⟩
      have h0 := ne_zero_of_reachable (hreach.1 h)
      revert h0
      fin_cases v <;> simp
  have honly : ∀ C, M.IsClass C → C = {1, 2} := fun C hC => by
    obtain ⟨x, hx⟩ := hC.nonempty
    have h0 := ne_zero_of_reachable (hreach.1 (hC.connected x hx x hx))
    refine IsClass.eq_of_mem hC hcl hx ?_
    revert h0
    fin_cases x <;> simp
  have hown : ownRate M 0 ≤ 3 / 2 := by
    have h := Matrix.realRadius_mono (Matrix.blockOn_nonneg hnn (M.reachFinset 0 : Set (Fin 3)))
      (Matrix.blockOn_le hnn _)
    rw [← reachedMatrix_eq_blockOn hnn, hrad] at h
    exact h
  have h01 : M.Reachable 0 1 := Matrix.reachable_of_apply_pos (by rw [hME]; norm_num)
  have hblock : (M.blockOn {1, 2}).realRadius = 3 / 2 := by
    obtain ⟨C, hC, h⟩ := Matrix.exists_isClass_componentRadius_eq_realRadius hnn
      (by rw [hrad]; exact hc)
    have h' := honly _ hC
    rw [Matrix.componentRadius_eq, h', hrad] at h
    exact h
  have hown' : ownRate M 0 = 3 / 2 := le_antisymm hown
    (hblock ▸ realRadius_blockOn_le_ownRate hnn hcl (by simp : (1 : Fin 3) ∈ _) (Or.inr h01))
  refine ⟨hown', fun C => ⟨fun h => honly C h.isClass, ?_⟩, fun c₀ => ?_, ?_, ?_⟩
  · rintro rfl
    exact ⟨hcl, hblock.trans hown'.symm, 1, by simp, Or.inr h01⟩
  · have hc0 : (c₀ : Fin 3) ≠ 0 := by
      obtain ⟨x, hx⟩ := c₀
      rintro rfl
      simp at hx
    have hpow : ∀ k, 0 < (M ^ k) (c₀ : Fin 3) c₀ ↔
        0 < (enteredPairMatrix ^ k) (c₀ : Fin 3) c₀ := fun k => by
      rw [← hinv, smul_pow, Matrix.smul_apply, smul_eq_mul]
      exact (mul_pos_iff_of_pos_left (pow_pos (inv_pos.2 hc) k)).symm
    refine ⟨two_pos, fun k hk => ?_, fun e _ he => he 2 ?_⟩
    · rw [IsClass.pow_submatrix_pos_iff hnn hcl, hpow] at hk
      exact Nat.dvd_of_mod_eq_zero ((parity_of_pow_pos k _ _ hc0 hk).2.1 rfl)
    · rw [IsClass.pow_submatrix_pos_iff hnn hcl, hpow]
      have h12 : 0 < (enteredPairMatrix ^ 1) 1 2 := by simp [enteredPairMatrix]
      have h21 : 0 < (enteredPairMatrix ^ 1) 2 1 := by simp [enteredPairMatrix]
      revert hc0
      obtain ⟨x, -⟩ := c₀
      fin_cases x
      · exact fun h => absurd rfl h
      · exact fun _ => Matrix.pow_add_apply_pos enteredPairMatrix_nonneg h12 h21
      · exact fun _ => Matrix.pow_add_apply_pos enteredPairMatrix_nonneg h21 h12
  · rw [pow_one, hME]
    norm_num
  · have h02 : 0 < (M ^ 1) 0 2 := by rw [pow_one, hME]; simp
    have h21 : 0 < (M ^ 1) 2 1 := by rw [pow_one, hME]; simp
    exact Matrix.pow_add_apply_pos hnn h02 h21

end PricedGrammars.PeriodTwoEnteredTwiceWitness

namespace PricedGrammars.FixedVectorsWitness

open PricedGrammars.BranchOrStopWitness

/-- **At own height two the fixed vectors do not determine the vector of a leading class.** On
`0 → ⟨0⟩⟨0⟩⟨1⟩⟨2⟩ | x`, `1 → ⟨1⟩⟨1⟩ | x`, `2 → ⟨2⟩⟨2⟩ | x`, every rule at `(3/4, 1/4)`, the rule `0`
has own rate `3/2` and own height two, `{0}` is a leading class that starts a chain of two, and `1`
is a common multiple of the periods of the leading classes. The vector that counts rule `1` alone is
carried by a rule below the class and is multiplied by `3/2` under the mean matrix; it is not a
multiple of the vector of the class. -/
theorem exists_fixed_ne_smul_leadingVector :
    ownRate ((branchOrStop table).meanMatrix (branchLaw table)) 0 = 3 / 2 ∧
    ownHeight ((branchOrStop table).meanMatrix (branchLaw table)) 0 = 2 ∧
    IsLeadingPeriodMultiple ((branchOrStop table).meanMatrix (branchLaw table)) 0 1 ∧
    IsLeadingCyclicClass ((branchOrStop table).meanMatrix (branchLaw table)) 1 0 {0} ∧
    ∃ x : Fin 3 → ℝ, (∀ T, x T ≠ 0 → T ∈ ({0} : Set (Fin 3)) ∨ ∃ c ∈ ({0} : Set (Fin 3)),
        ((branchOrStop table).meanMatrix (branchLaw table) ^ 1).Reachable c T) ∧
      x ᵥ* (branchOrStop table).meanMatrix (branchLaw table) ^ 1 = (3 / 2 : ℝ) ^ 1 • x ∧
      ∀ w, IsLeadingVectorFamily ((branchOrStop table).meanMatrix (branchLaw table)) 1 0 w →
        ¬ ∃ t : ℝ, x = t • w {0} := by
  have hME := meanMatrix_branchLaw table
  have hrad := realRadius_meanMatrix
  have hinv : (3 / 2 : ℝ)⁻¹ • (branchOrStop table).meanMatrix (branchLaw table) = halfTable table :=
    inv_smul_meanMatrix_branchLaw table
  set M := (branchOrStop table).meanMatrix (branchLaw table) with hM
  have hc : (0 : ℝ) < 3 / 2 := by norm_num
  have hnn : ∀ i j, 0 ≤ M i j := by
    rw [hME]
    exact fun i j => mul_nonneg hc.le (halfTable_nonneg _ i j)
  have hself : ∀ i, M i i = 3 / 2 := fun i => by
    rw [hME]
    change (3 / 2 : ℝ) * halfTable table i i = 3 / 2
    rw [apply_self, mul_one]
  have hcrit : ∀ i, M.IsClass {i} ∧ (M.blockOn {i}).realRadius = 3 / 2 := fun i =>
    (isCriticalClass_inv_smul_iff hnn hc _).1 (hinv ▸ isCriticalClass_singleton i)
  have hown : ownRate M 0 = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · have h := Matrix.realRadius_mono (Matrix.blockOn_nonneg hnn (M.reachFinset 0 : Set (Fin 3)))
        (Matrix.blockOn_le hnn _)
      rw [← reachedMatrix_eq_blockOn hnn, hrad] at h
      exact h
    · rw [← (hcrit 0).2]
      exact realRadius_blockOn_le_ownRate hnn (hcrit 0).1 rfl (Or.inl rfl)
  have hheight : ownHeight M 0 = 2 := by
    rw [ownHeight, hown, hinv, ruleHeight_halfTable_zero]
  have hlead : IsLeadingCyclicClass M 1 0 {0} := isLeadingCyclicClass_one_iff.2
    ⟨⟨(hcrit 0).1, (hcrit 0).2.trans hown.symm, 0, rfl, Or.inl rfl⟩, fun c hc => by
      rw [Set.mem_singleton_iff.1 hc]
      rfl⟩
  have hpos : ∀ S : Fin 3, S ≠ 0 → HasClassWalk ((ownRate M 0)⁻¹ • M) (ownHeight M 0) 1 0 S := by
    intro S hS
    rw [hown, hinv, hheight]
    refine ⟨fun i => if i = 0 then 0 else S, rfl, rfl, fun i hi => ?_, {{0}, {S}}, ?_, ?_⟩
    · obtain rfl : i = 0 := by omega
      refine (halfTable_pos_iff _).2 ?_
      revert hS
      fin_cases S <;> simp [table]
    · exact Finset.card_pair fun h => hS (Set.singleton_eq_singleton_iff.1 h).symm
    · intro C hC
      rcases Finset.mem_insert.1 hC with rfl | hC
      · exact ⟨isCriticalClass_singleton 0, 0, Nat.zero_le _, rfl⟩
      · rw [Finset.mem_singleton.1 hC]
        exact ⟨isCriticalClass_singleton S, 1, le_rfl, rfl⟩
  refine ⟨hown, hheight, ?_, hlead, Pi.single 1 1, fun T hT => Or.inr ⟨0, rfl, ?_⟩, ?_,
    fun w hw => ?_⟩
  · refine (isLeadingPeriodMultiple_one_iff hnn (by rw [hown]; exact hc)).2 fun C hC =>
      ⟨1, one_pos, fun a ha b hb => ?_⟩
    have hab : a = b := by
      have h1 := (hC.isClass.connected a ha b hb)
      have h2 := (hC.isClass.connected b hb a ha)
      rw [← reachable_smul_iff (inv_pos.2 hc), hinv] at h1 h2
      exact eq_of_reachable h1 h2
    rw [pow_one, hab, hself]
    exact hc
  · have h1 : T = 1 := by
      by_contra h
      exact hT (Pi.single_eq_of_ne h _)
    rw [h1, pow_one]
    refine Matrix.reachable_of_apply_pos ?_
    rw [hME]
    exact mul_pos hc ((halfTable_pos_iff _).2 (by decide))
  · rw [pow_one, pow_one, Matrix.single_one_vecMul]
    funext S
    rw [hME]
    fin_cases S <;> simp [Matrix.row, halfTable, table]
  · rintro ⟨t, ht⟩
    have h1 := (hw.pos_iff {0} hlead 0 rfl 1).2 ⟨1, one_dvd _, hpos 1 (by decide)⟩
    have h2 := (hw.pos_iff {0} hlead 0 rfl 2).2 ⟨1, one_dvd _, hpos 2 (by decide)⟩
    have e1 := congrFun ht 1
    have e2 := congrFun ht 2
    rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at e1
    rw [Pi.smul_apply, Pi.single_eq_of_ne (by decide), smul_eq_mul] at e2
    rcases mul_eq_zero.1 e2.symm with h | h
    · rw [h, zero_mul] at e1
      exact one_ne_zero e1
    · exact h2.ne' h

end PricedGrammars.FixedVectorsWitness
