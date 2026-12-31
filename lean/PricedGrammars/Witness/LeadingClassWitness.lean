/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Growth.LeadingClasses
public import PricedGrammars.Witness.ReducibleSurvivalRateWitness
public import PricedGrammars.Witness.ResidueOrderWitness
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues

/-!
# Witnesses: the leading classes, their periods and the own height on two grammars

On `A → ⟨A⟩ | ⟨B⟩ | a` at `(1/2, 1/4, 1/4)`, `B → ⟨B⟩ | b` at `(1/2, 1/2)` the rule `A` has own rate
`1/2` and own height two. On the grammar of five rules in which the order of a count depends on the
residue of the generation, the first rule has own rate `3/2`, and its leading classes are the two
pairs, each of period two.

## Main results

* `PricedGrammars.ResidueConstantsWitness.ownRate_and_ownHeight_chainPair` — the own rate and the
  own height of the first grammar.
* `PricedGrammars.ResidueOrderWitness.isLeadingClass_rank` — the two leading classes of the second
  grammar, their rate and their period.

## Modeling decisions

* The rules of the second grammar are numbered `0` to `4`; the pairs are the rules of rank one,
  `{1, 2}`, and of rank zero, `{3, 4}`.

## Scope

* Two grammars at one law each.

## Tags

witness, grammar, spectral radius, period, leading class
-/

@[expose] public section

open Matrix PricedGrammars.DepthTail

namespace PricedGrammars.ResidueConstantsWitness

open PricedGrammars.ReducibleSurvivalRateWitness

/-- **The own rate and the own height with two classes of one rate in a chain**: on
`A → ⟨A⟩ | ⟨B⟩ | a` at `(1/2, 1/4, 1/4)`, `B → ⟨B⟩ | b` at `(1/2, 1/2)`, the rule `A` has own rate
`1/2` and own height two. -/
theorem ownRate_and_ownHeight_chainPair :
    ownRate (chainPair.meanMatrix (chainPairLaw (1 / 2))) 0 = 1 / 2 ∧
      ownHeight (chainPair.meanMatrix (chainPairLaw (1 / 2))) 0 = 2 := by
  have hnn := meanMatrix_chainPairLaw_nonneg (β := 1 / 2) (by norm_num)
  have hME := meanMatrix_chainPairLaw (1 / 2)
  have hrad := realRadius_chainPairLaw (β := 1 / 2) (by norm_num) le_rfl
  set M := chainPair.meanMatrix (chainPairLaw (1 / 2)) with hM
  have h01 : M.Reachable 0 1 := Matrix.reachable_of_apply_pos (by rw [hME]; norm_num)
  have hfull : M.reachFinset 0 = Finset.univ := Finset.eq_univ_iff_forall.2 fun i => by
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exact Matrix.self_mem_reachFinset M 0
    · exact Matrix.mem_reachFinset.2 (Or.inr h01)
  have hr : ownRate M 0 = 1 / 2 := by
    rw [ownRate, reachedMatrix, hfull, ← hrad]
    exact congrArg Matrix.realRadius
      (funext fun i => funext fun j => rowsOn_apply_of_mem (Finset.mem_univ i) j)
  have hA := inv_smul_apply_nonneg hnn (ρ := ownRate M 0) (by rw [hr]; norm_num)
  have hself : ∀ i, ((ownRate M 0)⁻¹ • M) i i = 1 := fun i => by
    rw [Matrix.smul_apply, hr, hME]
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> norm_num
  have hback : ∀ n : ℕ, (((ownRate M 0)⁻¹ • M) ^ n) 1 0 = 0 := fun n =>
    pow_apply_eq_zero_of_row (fun T hT => by
      rw [Matrix.smul_apply, hME]
      rcases Fin.exists_fin_two.1 ⟨T, rfl⟩ with rfl | rfl
      · norm_num
      · exact absurd rfl hT) n (by decide)
  have hcl : ∀ i : Fin 2, IsCriticalClass ((ownRate M 0)⁻¹ • M) {i} := fun i =>
    isCriticalClass_singleton_of_apply_eq_one hA (hself i) fun v h1 h2 => by
      by_contra hv
      obtain ⟨n, -, hn⟩ | ⟨n, -, hn⟩ :
          ((ownRate M 0)⁻¹ • M).Reachable 1 0 ∨ ((ownRate M 0)⁻¹ • M).Reachable 1 0 := by
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with rfl | rfl
        · exact absurd rfl hv
        · exact Or.inl h2
        · exact Or.inl h1
        · exact absurd rfl hv
      all_goals exact hn.ne' (hback n)
  refine ⟨hr, le_antisymm ?_ ?_⟩
  · exact (ruleHeight_le_card hA le_rfl).trans (Finset.card_le_univ _)
  · refine (add_one_le_ruleHeight_iff hA (k := 1)).2 ⟨{0}, hcl 0, 0, rfl,
      (hcl 0).1.connected 0 rfl 0 rfl, Or.inr ⟨1, by simp,
        (reachable_smul_iff (inv_pos.2 (by rw [hr]; norm_num))).2 h01, ?_⟩⟩
    exact (one_le_ruleHeight_iff hA).2 ⟨{1}, hcl 1, 1, rfl, (hcl 1).1.connected 1 rfl 1 rfl⟩

end PricedGrammars.ResidueConstantsWitness

namespace PricedGrammars.ResidueOrderWitness

open PricedGrammars.BranchOrStopWitness

/-- Away from rule `0` every step changes the place of the rule inside its pair. Here the steps are
those of the table of counts, halved, of the five-rule grammar in which the order of a count depends
on the residue. -/
private theorem parity_of_pow_pos (n : ℕ) : ∀ i j : Fin 5, i ≠ 0 →
    0 < ((halfTable table) ^ n) i j → j ≠ 0 ∧ parity j % 2 = (parity i + n) % 2 := by
  induction n with
  | zero =>
    intro i j hi h
    rw [pow_zero] at h
    obtain rfl : i = j := by
      by_contra hij
      rw [Matrix.one_apply_ne hij] at h
      exact lt_irrefl _ h
    exact ⟨hi, rfl⟩
  | succ n ih =>
    intro i j hi h
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    have h1 : 0 < ((halfTable table) ^ n) i l :=
      lt_of_le_of_ne (Matrix.pow_apply_nonneg (halfTable_nonneg _) n i l)
        (left_ne_zero_of_mul hl).symm
    have h2 : 0 < halfTable table l j :=
      lt_of_le_of_ne (halfTable_nonneg _ l j) (right_ne_zero_of_mul hl).symm
    obtain ⟨hl0, hp⟩ := ih i l hi h1
    obtain ⟨-, hj, hs, -⟩ := table_pos l j ((halfTable_pos_iff _).1 h2)
    have := hs hl0
    exact ⟨hj, by omega⟩

open scoped Classical in
/-- **The two pairs are the leading classes of rule `0`, of rate `3/2` and period two.** On
`0 → ⟨1⟩⟨3⟩ | x`, `1 → ⟨2⟩⟨2⟩⟨3⟩ | x`, `2 → ⟨1⟩⟨1⟩ | x`, `3 → ⟨4⟩⟨4⟩ | x`, `4 → ⟨3⟩⟨3⟩ | x`, every
rule at `(3/4, 1/4)`, the own rate of rule `0` is `3/2`, and `{1, 2}` and `{3, 4}` are its leading
classes, each of period two at every one of its rules. -/
theorem isLeadingClass_rank :
    ownRate ((branchOrStop table).meanMatrix (branchLaw table)) 0 = 3 / 2 ∧
    IsLeadingClass ((branchOrStop table).meanMatrix (branchLaw table)) 0 {1, 2} ∧
    IsLeadingClass ((branchOrStop table).meanMatrix (branchLaw table)) 0 {3, 4} ∧
    (∀ C, IsLeadingClass ((branchOrStop table).meanMatrix (branchLaw table)) 0 C →
      C = {1, 2} ∨ C = {3, 4}) ∧
    (∀ C, IsLeadingClass ((branchOrStop table).meanMatrix (branchLaw table)) 0 C → ∀ c₀ : C,
      (((branchOrStop table).meanMatrix (branchLaw table)).submatrix (Subtype.val : C → Fin 5)
        Subtype.val).IsPeriod c₀ 2) := by
  have hME := meanMatrix_branchLaw table
  set M := (branchOrStop table).meanMatrix (branchLaw table) with hM
  have hc : (0 : ℝ) < 3 / 2 := by norm_num
  have hnn : ∀ i j, 0 ≤ M i j := by
    rw [hME]
    exact fun i j => mul_nonneg hc.le (halfTable_nonneg _ i j)
  have hinv : (3 / 2 : ℝ)⁻¹ • M = halfTable table := inv_smul_meanMatrix_branchLaw table
  have hset1 : ({1, 2} : Set (Fin 5)) = {x | rank x = 1} := by
    ext x
    fin_cases x <;> simp [rank]
  have hset0 : ({3, 4} : Set (Fin 5)) = {x | rank x = 0} := by
    ext x
    fin_cases x <;> simp [rank]
  have hcrit : ∀ k < 2, M.IsClass {x | rank x = k} ∧
      (M.blockOn {x | rank x = k}).realRadius = 3 / 2 := fun k hk =>
    (isCriticalClass_inv_smul_iff hnn hc _).1 (hinv ▸ isCriticalClass_rank hk)
  have hpos : ∀ i j, 0 < table i j → 0 < M i j := fun i j h => by
    rw [hME]
    exact mul_pos hc ((halfTable_pos_iff _).2 h)
  have hreach : ∀ k < 2, ∃ c ∈ {x | rank x = k}, c = 0 ∨ M.Reachable 0 c := fun k hk => by
    interval_cases k
    · exact ⟨3, rfl, Or.inr (Matrix.reachable_of_apply_pos (hpos 0 3 (by decide)))⟩
    · exact ⟨1, rfl, Or.inr (Matrix.reachable_of_apply_pos (hpos 0 1 (by decide)))⟩
  have hown : ownRate M 0 = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · have h := Matrix.realRadius_mono (Matrix.blockOn_nonneg hnn (M.reachFinset 0 : Set (Fin 5)))
        (Matrix.blockOn_le hnn _)
      rw [← reachedMatrix_eq_blockOn hnn] at h
      refine h.trans ?_
      rw [hME, Matrix.realRadius_smul_of_nonneg (halfTable_nonneg _) hc]
      linarith [realRadius_halfTable_le]
    · obtain ⟨d, hd, h⟩ := hreach 0 (by norm_num)
      rw [← (hcrit 0 (by norm_num)).2]
      exact realRadius_blockOn_le_ownRate hnn (hcrit 0 (by norm_num)).1 hd h
  have hlead : ∀ k < 2, IsLeadingClass M 0 {x | rank x = k} := fun k hk =>
    ⟨(hcrit k hk).1, (hcrit k hk).2.trans hown.symm, hreach k hk⟩
  have honly : ∀ C, IsLeadingClass M 0 C → C = {x | rank x = 0} ∨ C = {x | rank x = 1} :=
    fun C hC => eq_rank_of_isClass (by
      have h := (isCriticalClass_inv_smul_iff hnn hc C).2 ⟨hC.isClass, hC.realRadius_eq.trans hown⟩
      rw [hinv] at h
      exact h.1)
  refine ⟨hown, hset1 ▸ hlead 1 (by norm_num), hset0 ▸ hlead 0 (by norm_num), fun C hC => ?_,
    fun C hC c₀ => ?_⟩
  · rw [hset1, hset0]
    exact (honly C hC).symm
  · have hc0 : (c₀ : Fin 5) ≠ 0 := by
      intro h
      have h1 : (0 : Fin 5) ∈ C := h ▸ c₀.2
      rcases honly C hC with rfl | rfl <;> exact absurd h1 (by change ¬ rank 0 = _; decide)
    have hpow : ∀ k, 0 < (M ^ k) (c₀ : Fin 5) c₀ ↔ 0 < ((halfTable table) ^ k) (c₀ : Fin 5) c₀ :=
      fun k => by
        rw [hME, smul_pow, Matrix.smul_apply, smul_eq_mul]
        exact mul_pos_iff_of_pos_left (pow_pos hc k)
    refine ⟨two_pos, fun k hk => ?_, fun e _ he => he 2 ?_⟩
    · rw [IsClass.pow_submatrix_pos_iff hnn hC.isClass, hpow] at hk
      have := (parity_of_pow_pos k _ _ hc0 hk).2
      omega
    · rw [IsClass.pow_submatrix_pos_iff hnn hC.isClass, hpow]
      obtain ⟨k, h1, h2⟩ : ∃ k, 0 < table c₀ k ∧ 0 < table k c₀ := by
        generalize (c₀ : Fin 5) = c at hc0
        revert c
        decide
      exact Matrix.pow_add_apply_pos (a := 1) (b := 1) (j := k) (halfTable_nonneg _)
        (by rw [pow_one]; exact (halfTable_pos_iff _).2 h1)
        (by rw [pow_one]; exact (halfTable_pos_iff _).2 h2)

end PricedGrammars.ResidueOrderWitness
