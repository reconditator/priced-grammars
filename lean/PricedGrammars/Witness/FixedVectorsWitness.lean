/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Growth.CyclicClassVectors
public import PricedGrammars.Witness.BranchOrStopWitness
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps

/-!
# Witness: below a class of height two the fixed vectors are not unique

Three rules: `0 → ⟨0⟩⟨0⟩⟨1⟩⟨2⟩ | x`, `1 → ⟨1⟩⟨1⟩ | x` and `2 → ⟨2⟩⟨2⟩ | x`, the first production
with probability `3/4` and the second with probability `1/4` at each. Each rule alone is a critical
class of rate `3/2`; rule `0` refers to the two others, which do not refer to each other. The class
of rule `0` has critical height two. The vector that counts rule `1` alone is nonnegative, carried
by the rules below the class and fixed by the mean matrix at the rate `3/2`, and it is not a
multiple of the vector of the class.

## Main definitions

* `table` — the table of counts of the first productions.

## Main results

* `not_forall_eq_smul_of_fixed` — a nonnegative fixed vector carried by the rules below a class of
  critical height two need not be a multiple of the vector of that class.

## Modeling decisions

* The grammar is `BranchOrStopWitness.branchOrStop` of the table; the period is one.

## Scope

* One grammar: a witness that, where the powers grow at the scale `n ^ j` with `j ≥ 1`, the vectors
  of the classes cannot be characterised as the fixed vectors below the class.

## Tags

witness, grammar, left eigenvector, branching process
-/

@[expose] public section

open PricedGrammars.BranchOrStopWitness PricedGrammars.DepthTail
open scoped Matrix

namespace PricedGrammars.FixedVectorsWitness

/-- The table of counts of the first productions: every rule refers twice to itself; rule `0` refers
once to each of the others. -/
def table : Fin 3 → Fin 3 → ℕ := ![![2, 1, 1], ![0, 2, 0], ![0, 0, 2]]

/-- In the powers of the table over two, from the rules `1` and `2` no walk leads to another rule.
-/
theorem pow_apply_eq_zero {i j : Fin 3} (hi : i ≠ 0) (hij : i ≠ j) (k : ℕ) :
    (halfTable table ^ k) i j = 0 := by
  induction k with
  | zero => rw [pow_zero, Matrix.one_apply_ne hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : i = l
    · rw [← hl, ih, mul_zero]
    · have h : table i l = 0 := by
        clear ih hij
        revert i l
        decide
      rw [halfTable, h, Nat.cast_zero, zero_div, zero_mul]

/-- In the table over two only rule `0` reaches another rule. -/
theorem eq_zero_or_eq_of_reachable {i j : Fin 3} (h : (halfTable table).Reachable i j) :
    i = 0 ∨ i = j := by
  obtain ⟨k, -, h⟩ := h
  by_contra hne
  rw [not_or] at hne
  exact h.ne' (pow_apply_eq_zero hne.1 hne.2 k)

/-- In the table over two, rules that reach each other are equal. -/
theorem eq_of_reachable {i j : Fin 3} (h : (halfTable table).Reachable i j)
    (h' : (halfTable table).Reachable j i) : i = j := by
  rcases eq_zero_or_eq_of_reachable h with h1 | h1
  · rcases eq_zero_or_eq_of_reachable h' with h2 | h2
    · rw [h1, h2]
    · exact h2.symm
  · exact h1

/-- The diagonal entries of the table over two are one. -/
theorem apply_self (i : Fin 3) : halfTable table i i = 1 := by
  fin_cases i <;> simp [halfTable, table]

/-- In the table over two each rule reaches itself. -/
theorem reachable_self (i : Fin 3) : (halfTable table).Reachable i i :=
  Matrix.reachable_of_apply_pos (by rw [apply_self]; exact one_pos)

/-- Each rule alone is a critical class of the table over two (the rate `3/2` of the mean matrix).
-/
theorem isCriticalClass_singleton (i : Fin 3) : IsCriticalClass (halfTable table) {i} :=
  isCriticalClass_singleton_of_apply_eq_one (halfTable_nonneg _) (apply_self i)
    fun _ h h' => (eq_of_reachable h h').symm

/-- The table over two has radius one. -/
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

/-- The mean matrix of `branchOrStop table` under `branchLaw table` has radius `3/2`. -/
theorem realRadius_meanMatrix :
    ((branchOrStop table).meanMatrix (branchLaw table)).realRadius = 3 / 2 :=
  realRadius_meanMatrix_branchLaw realRadius_halfTable

/-- Rule `0` has critical height two in the table over two. -/
theorem ruleHeight_halfTable_zero : ruleHeight (halfTable table) 0 = 2 := by
  have hA := halfTable_nonneg table
  refine le_antisymm ?_ ?_
  · by_contra h
    obtain ⟨C, hC, c, hc, h0c, h'⟩ := (add_one_le_ruleHeight_iff hA (k := 2) (R := 0)).1 (by omega)
    obtain ⟨S, hS, hcS, h2⟩ := h'.resolve_left two_ne_zero
    have hcS' : c ≠ S := fun e => hS (e ▸ hc)
    have hS0 : S ≠ 0 := fun e => hcS' (eq_of_reachable hcS (e ▸ h0c))
    obtain ⟨D, hD, d, hd, hSd, h3⟩ := (add_one_le_ruleHeight_iff hA (k := 1) (R := S)).1 h2
    obtain ⟨T, hT, hdT, -⟩ := h3.resolve_left one_ne_zero
    have e1 := (eq_zero_or_eq_of_reachable hSd).resolve_left hS0
    have e2 := (eq_zero_or_eq_of_reachable hdT).resolve_left (e1 ▸ hS0)
    exact hT (e2 ▸ hd)
  · exact (add_one_le_ruleHeight_iff hA (k := 1)).2
      ⟨{0}, isCriticalClass_singleton 0, 0, rfl, reachable_self 0,
      Or.inr ⟨1, by simp, Matrix.reachable_of_apply_pos ((halfTable_pos_iff _).2 (by decide)),
        (one_le_ruleHeight_iff hA).2 ⟨{1}, isCriticalClass_singleton 1, 1, rfl, reachable_self 1⟩⟩⟩

/-- The powers of the table over two give the same mean count to the rules `1` and `2` from rule
`0`. -/
theorem pow_zero_one_eq (k : ℕ) :
    (halfTable table ^ k) 0 1 = (halfTable table ^ k) 0 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three, ih]
    simp [halfTable, table]

/-- **Below a class of critical height two the fixed vectors are not unique.** On the grammar
`branchOrStop table` under `branchLaw table`, at the rate `3/2` of its mean matrix, the class of
rule `0` is critical, of critical height two, and has a vector. For each such vector `v`: the vector
that counts rule `1` alone is carried by a rule below the class and fixed by the matrix over its
radius, and it is not a multiple of `v`. -/
theorem not_forall_eq_smul_of_fixed {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A = ((branchOrStop table).meanMatrix (branchLaw table)).realRadius⁻¹ •
      (branchOrStop table).meanMatrix (branchLaw table)) :
    IsCriticalClass A {0} ∧ ruleHeight A 0 = 2 ∧ IsPeriodMultiple A 1 ∧
      (∃ v, IsCyclicClassVector A 1 1 {0} v) ∧ ∀ v, IsCyclicClassVector A 1 1 {0} v →
        A.Reachable 0 1 ∧ (Pi.single 1 1 : Fin 3 → ℝ) ᵥ* A ^ 1 = Pi.single 1 1 ∧
          ¬ ∃ t : ℝ, (Pi.single 1 1 : Fin 3 → ℝ) = t • v := by
  rw [realRadius_meanMatrix, inv_smul_meanMatrix_branchLaw] at hA
  subst hA
  have hnn := halfTable_nonneg table
  have hM : IsPeriodMultiple (halfTable table) 1 := isPeriodMultiple_of_loop hnn fun C _ c _ => by
    rw [pow_one, apply_self]; exact one_pos
  have hOL := hM.hasPowerLimitsMod hnn
    ((Matrix.realRadius_le_one_iff _).1 realRadius_halfTable.le) one_pos
  refine ⟨isCriticalClass_singleton 0, ruleHeight_halfTable_zero, hM,
    ⟨fun S => powerLimit (halfTable table) 1 1 0 0 S, fun c hc => ⟨1, one_pos, fun S => by
      rw [Set.mem_singleton_iff.1 hc, one_mul]⟩⟩, fun v hv => ⟨Matrix.reachable_of_apply_pos
        ((halfTable_pos_iff _).2 (by decide)), ?_, ?_⟩⟩
  · rw [pow_one, Matrix.single_one_vecMul]
    funext S
    fin_cases S <;> simp [Matrix.row, halfTable, table]
  · rintro ⟨t, ht⟩
    have hlim := fun S => tendsto_powerLimit hnn hOL 1 0 (R := 0) ruleHeight_halfTable_zero.le S
    have h12 := tendsto_nhds_unique (hlim 1) ((hlim 2).congr fun m => by rw [pow_zero_one_eq])
    obtain ⟨a, ha, hav⟩ := hv 0 rfl
    rw [hav, hav] at h12
    have hv12 := mul_left_cancel₀ ha.ne' h12
    have h1 := congrFun ht 1
    have h2 := congrFun ht 2
    rw [Pi.smul_apply, hv12, Pi.single_eq_same] at h1
    rw [Pi.smul_apply, ← h1, Pi.single_eq_of_ne (by decide)] at h2
    exact one_ne_zero h2.symm

end PricedGrammars.FixedVectorsWitness
