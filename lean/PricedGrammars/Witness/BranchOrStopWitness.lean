/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput

/-!
# Grammars whose rules branch or stop

For a table `m` of counts, each rule `R` has two productions: one refers `m R S` times to each rule
`S`, the other has no reference. The law gives them `3/4` and `1/4`. The mean matrix is `(3/4) m`,
so at the rate `3/2` the rules are read in the matrix `m / 2`: a rule that calls itself twice, and
that no other rule it reaches leads back to, is a critical class. Several witness grammars of the
growth theorems are of this form.

## Main definitions

* `branchOrStop`, `branchLaw` — the skeleton and the law.
* `halfTable` — the matrix `m / 2`.

## Main results

* `isProperLaw_branchLaw`, `meanMatrix_branchLaw`, `inv_smul_meanMatrix_branchLaw`.

## Modeling decisions

* The charges of the productions are zero: no statement about these grammars reads them.

## Scope

* Finitely many rules.

## Tags

witness, grammar, branching process
-/

@[expose] public section

namespace PricedGrammars.BranchOrStopWitness

section

variable {V : Type*} [Fintype V]

/-- **The skeleton of the table `m`**: production `0` of the rule `R` refers `m R S` times to the
rule `S`, production `1` refers to no rule. -/
def branchOrStop (m : V → V → ℕ) : Skeleton V where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p = 0 then m R S else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The law**: `3/4` on the production that branches, `1/4` on the one that stops. -/
noncomputable def branchLaw (m : V → V → ℕ) : (branchOrStop m).ProdFun :=
  fun _ (p : Fin 2) => if p = 0 then 3 / 4 else 1 / 4

/-- The law `branchLaw` on the skeleton `branchOrStop m` is proper. -/
theorem isProperLaw_branchLaw (m : V → V → ℕ) : (branchOrStop m).IsProperLaw (branchLaw m) :=
  ⟨fun _ (p : Fin 2) => by fin_cases p <;> norm_num [branchLaw],
    fun _ => (Fin.sum_univ_two _).trans (by norm_num [branchLaw])⟩

/-- The table over two. -/
noncomputable def halfTable (m : V → V → ℕ) : Matrix V V ℝ := fun R S => (m R S : ℝ) / 2

/-- The mean matrix is `(3/2) (m / 2)`. Here the mean matrix is that of `branchLaw` on the skeleton
`branchOrStop m`. -/
theorem meanMatrix_branchLaw (m : V → V → ℕ) :
    (branchOrStop m).meanMatrix (branchLaw m) = (3 / 2 : ℝ) • halfTable m := by
  ext R S
  rw [Skeleton.meanMatrix_apply]
  refine (Fin.sum_univ_two _).trans ?_
  change (3 / 4 : ℝ) * (m R S : ℝ) + 1 / 4 * ((0 : ℕ) : ℝ) = 3 / 2 * ((m R S : ℝ) / 2)
  rw [Nat.cast_zero]
  ring

/-- **At the rate `3/2` the mean matrix is the table over two.** Here the mean matrix is that of
`branchLaw` on the skeleton `branchOrStop m`. -/
theorem inv_smul_meanMatrix_branchLaw (m : V → V → ℕ) :
    (3 / 2 : ℝ)⁻¹ • (branchOrStop m).meanMatrix (branchLaw m) = halfTable m := by
  rw [meanMatrix_branchLaw, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

omit [Fintype V] in
/-- The table over two is nonnegative. -/
theorem halfTable_nonneg (m : V → V → ℕ) : ∀ i j, 0 ≤ halfTable m i j := fun i j =>
  div_nonneg (Nat.cast_nonneg (m i j)) zero_le_two

omit [Fintype V] in
/-- An entry of the table over two is positive exactly when the table's is. -/
theorem halfTable_pos_iff (m : V → V → ℕ) {i j : V} : 0 < halfTable m i j ↔ 0 < m i j := by
  unfold halfTable
  rw [div_pos_iff_of_pos_right two_pos, Nat.cast_pos]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The mean matrix has radius `3/2` when the table over two has radius one. Here the mean matrix is
that of `branchLaw` on the skeleton `branchOrStop m`. -/
theorem realRadius_meanMatrix_branchLaw {m : V → V → ℕ} (h : (halfTable m).realRadius = 1) :
    ((branchOrStop m).meanMatrix (branchLaw m)).realRadius = 3 / 2 := by
  rw [meanMatrix_branchLaw, Matrix.realRadius_smul_of_nonneg (halfTable_nonneg m) (by norm_num),
    h, mul_one]

end

end PricedGrammars.BranchOrStopWitness
