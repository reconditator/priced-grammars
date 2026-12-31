/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.Witness.BranchOrStopWitness
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.Growth.CountsOverRate
import PricedGrammars.DerivationLaw.Growth.GrowthPeriodMultiple

/-!
# Witness: two classes of the radius, one above the other

Two rules: `0 → ⟨0⟩⟨0⟩⟨1⟩ | x` and `1 → ⟨1⟩⟨1⟩ | x`, the first production with probability `3/4` and
the second with probability `1/4` at both. The mean matrix has radius `3/2`, each rule alone is a
class of that radius, and the first refers to the second. In the mean matrix divided by `3/2` the
critical height of rule `0` is two, and it is not almost sure that the counts from rule `0` converge
when divided by `(3/2) ^ n` alone.

## Main definitions

* `table` — the table of counts of the first productions.

## Main results

* `realRadius_meanMatrix` — the mean matrix has radius `3/2`.
* `ruleHeight_zero` — rule `0` has critical height two in the mean matrix divided by `3/2`.
* `not_ae_exists_tendsto` — it is not almost sure that the counts of the generations from rule `0`,
  divided by `(3/2) ^ n`, converge.

## Modeling decisions

* The grammar is `BranchOrStopWitness.branchOrStop` of the table.

## Scope

* One grammar: a witness that the factor `n ^ j` of the growth theorems cannot be dropped.

## Tags

witness, grammar, equal rates, branching process
-/

@[expose] public section

open PricedGrammars.BranchOrStopWitness Filter MultitypeGaltonWatson PricedGrammars.DepthTail
open scoped Topology MeasureTheory

namespace PricedGrammars.ChainedPairWitness

/-- Rule `0` refers twice to itself and once to rule `1`; rule `1` refers twice to itself. -/
def table : Fin 2 → Fin 2 → ℕ := ![![2, 1], ![0, 2]]

/-- No walk leads from rule `1` to rule `0`. Here the rules are `0 → ⟨0⟩⟨0⟩⟨1⟩` and `1 → ⟨1⟩⟨1⟩`. -/
theorem pow_one_zero (k : ℕ) : (halfTable table ^ k) 1 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, zero_mul, zero_add]
    simp [halfTable, table]

/-- Rules that reach each other are equal. Here the rules are `0 → ⟨0⟩⟨0⟩⟨1⟩` and `1 → ⟨1⟩⟨1⟩`. -/
theorem eq_of_reachable {i j : Fin 2} (h : (halfTable table).Reachable i j)
    (h' : (halfTable table).Reachable j i) : i = j := by
  obtain ⟨k, -, h⟩ := h
  obtain ⟨l, -, h'⟩ := h'
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd h (pow_one_zero k).not_gt | exact absurd h' (pow_one_zero l).not_gt

/-- The diagonal entries at the rate `3/2` are one. Here the rules are `0 → ⟨0⟩⟨0⟩⟨1⟩` and
`1 → ⟨1⟩⟨1⟩`. -/
theorem apply_self (i : Fin 2) : halfTable table i i = 1 := by
  fin_cases i <;> simp [halfTable, table]

/-- Each rule alone is a critical class at the rate `3/2`. Here the rules are `0 → ⟨0⟩⟨0⟩⟨1⟩` and
`1 → ⟨1⟩⟨1⟩`. -/
theorem isCriticalClass_singleton (i : Fin 2) : IsCriticalClass (halfTable table) {i} :=
  isCriticalClass_singleton_of_apply_eq_one (halfTable_nonneg _) (apply_self i)
    fun _ h h' => (eq_of_reachable h h').symm

/-- The table over two has radius one. Here the rules are `0 → ⟨0⟩⟨0⟩⟨1⟩` and `1 → ⟨1⟩⟨1⟩`. -/
theorem realRadius_halfTable : (halfTable table).realRadius = 1 := by
  have hA := halfTable_nonneg table
  have h1 : 1 ≤ (halfTable table).realRadius := by
    have h := Matrix.componentRadius_singleton hA 0
    rw [Matrix.componentRadius_eq, apply_self] at h
    rw [← h]
    exact Matrix.realRadius_mono (Matrix.blockOn_nonneg hA _) (Matrix.blockOn_le hA _)
  obtain ⟨C, hC, h⟩ := Matrix.exists_isClass_componentRadius_eq_realRadius hA
    (one_pos.trans_le h1)
  obtain ⟨i, hi⟩ := hC.nonempty
  have e : C = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_coe.1 hi, fun k hk =>
    eq_of_reachable (hC.connected k (Finset.mem_coe.2 hk) i hi)
      (hC.connected i hi k (Finset.mem_coe.2 hk))⟩
  rw [← h, e, Matrix.componentRadius_singleton hA, apply_self]

/-- **The mean matrix has radius `3/2`.** Here the rules are `0 → ⟨0⟩⟨0⟩⟨1⟩ | x` and
`1 → ⟨1⟩⟨1⟩ | x`, each with probability `3/4` on its first production. -/
theorem realRadius_meanMatrix :
    ((branchOrStop table).meanMatrix (branchLaw table)).realRadius = 3 / 2 :=
  realRadius_meanMatrix_branchLaw realRadius_halfTable

/-- Rule `0` has critical height two at the rate `3/2`. Here the rules are `0 → ⟨0⟩⟨0⟩⟨1⟩` and
`1 → ⟨1⟩⟨1⟩`. -/
theorem ruleHeight_halfTable_zero : ruleHeight (halfTable table) 0 = 2 := by
  have hA := halfTable_nonneg table
  have h1 : ∀ k, k + 1 ≤ ruleHeight (halfTable table) 1 → k = 0 := fun k hk => by
    obtain ⟨C, hC, c, hc, h1c, h⟩ := (add_one_le_ruleHeight_iff hA).1 hk
    refine h.resolve_right ?_
    rintro ⟨S, hS, hcS, -⟩
    have hz : ∀ i, (halfTable table).Reachable 1 i → i = 1 := fun i hi => by
      obtain ⟨k, -, h⟩ := hi
      fin_cases i
      · exact absurd h (pow_one_zero k).not_gt
      · rfl
    refine hS ?_
    rw [hz S (h1c.trans hA hcS), ← hz c h1c]
    exact hc
  refine le_antisymm ?_ ?_
  · by_contra h
    obtain ⟨C, hC, c, hc, h0c, h'⟩ := (add_one_le_ruleHeight_iff hA (k := 2) (R := 0)).1 (by omega)
    obtain ⟨S, hS, hcS, h2⟩ := h'.resolve_left two_ne_zero
    have hcc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    have hSS : S = 0 ∨ S = 1 := by fin_cases S <;> simp
    rcases hSS with rfl | rfl
    · exact hS (eq_of_reachable hcS h0c ▸ hc)
    · exact absurd (h1 1 h2) one_ne_zero
  · refine (add_one_le_ruleHeight_iff hA (k := 1)).2 ⟨{0}, isCriticalClass_singleton 0, 0, rfl,
      Matrix.reachable_of_apply_pos (by rw [apply_self]; exact one_pos), Or.inr ⟨1, by simp,
        Matrix.reachable_of_apply_pos ((halfTable_pos_iff _).2 (by decide)), ?_⟩⟩
    exact (one_le_ruleHeight_iff hA).2 ⟨{1}, isCriticalClass_singleton 1, 1, rfl,
      Matrix.reachable_of_apply_pos (by rw [apply_self]; exact one_pos)⟩

/-- **Rule `0` has critical height two.** Here the rules are `0 → ⟨0⟩⟨0⟩⟨1⟩ | x` and
`1 → ⟨1⟩⟨1⟩ | x`, each with probability `3/4` on its first production. -/
theorem ruleHeight_zero :
    ruleHeight (((branchOrStop table).meanMatrix (branchLaw table)).realRadius⁻¹ •
      (branchOrStop table).meanMatrix (branchLaw table)) 0 = 2 := by
  rw [realRadius_meanMatrix, inv_smul_meanMatrix_branchLaw, ruleHeight_halfTable_zero]

/-- **The counts of the pair over `(3/2) ^ n` do not converge almost surely**: it is not almost sure
that, at both rules, the counts of generation `n` from rule `0`, divided by `(3/2) ^ n`, converge.
Here the rules are `0 → ⟨0⟩⟨0⟩⟨1⟩ | x` and `1 → ⟨1⟩⟨1⟩ | x`, each with probability `3/4` on its
first production.
-/
theorem not_ae_exists_tendsto :
    ¬ ∀ᵐ ω ∂offspringArrayLaw ((branchOrStop table).offspringSystem (branchLaw table)
        (isProperLaw_branchLaw table).1).offspringMeasure,
      ∀ S, ∃ y : ℝ, Tendsto (fun n : ℕ =>
        (generationVector (Pi.single 0 1) n ω S : ℝ) / (3 / 2 : ℝ) ^ n) atTop (𝓝 y) := by
  intro h
  have hM : IsPeriodMultiple (((branchOrStop table).meanMatrix (branchLaw table)).realRadius⁻¹ •
      (branchOrStop table).meanMatrix (branchLaw table)) 1 := by
    rw [realRadius_meanMatrix, inv_smul_meanMatrix_branchLaw]
    exact isPeriodMultiple_of_loop (halfTable_nonneg _) fun C _ c _ => by
      rw [pow_one, apply_self]; exact one_pos
  have hi : ∀ R,
    MeasureTheory.IsProbabilityMeasure (((branchOrStop table).offspringSystem (branchLaw table)
      (isProperLaw_branchLaw table).1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem (isProperLaw_branchLaw table))
  have h1 := Skeleton.hasGrowthAt_of_periodMultiple (branchLaw table) (isProperLaw_branchLaw table)
    (by rw [realRadius_meanMatrix]; norm_num) one_pos hM (j := 1) ruleHeight_zero 0
  refine h1.not_ae_exists_tendsto_div_pow one_pos ?_
  rw [realRadius_meanMatrix]
  simpa only [one_mul, add_zero] using h

end PricedGrammars.ChainedPairWitness
