/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount
import PricedGrammars.Classical.PolynomialSystem.LeastSolution

/-!
# The geometric count: a phase-type count produced by one helper rule

The one-rule helper grammar `H → ⟨child⟩ H | ε` with rows `(c, 1 − c)`, `0 ≤ c < 1`: each visit
to `H` either emits one child and continues, or stops. It finishes almost surely, and its count
has the geometric law `P(count = k) = (1 − c) c^k`, with generating function `(1 − c)/(1 − cX)`
exactly. It shows that the right-linear (phase-type) case of
`PricedGrammars.Skeleton.exists_mul_mk_emittedCountLaw_eq_of_linear` is not vacuous.

## Main definitions

* `PricedGrammars.GeometricCountWitness.helper` — the skeleton `H → H | ε` on one rule.
* `PricedGrammars.GeometricCountWitness.emission` — the first production emits one child.
* `PricedGrammars.GeometricCountWitness.rows` — the rows `(c, 1 − c)`.

## Main results

* `PricedGrammars.GeometricCountWitness.emittedCountLaw_eq` — for `0 ≤ c < 1`, the count's law
  is `(1 − c) c^k`.
* `PricedGrammars.GeometricCountWitness.mass_rowsLaw` — for `0 ≤ c < 1`, the helper finishes
  almost surely.
* `PricedGrammars.GeometricCountWitness.one_sub_mul_mk_emittedCountLaw` — for `0 ≤ c < 1`,
  `(1 − cX) · Σ_k P(count = k) X^k = 1 − c`.

## Modeling decisions

* The law is read through the bridge identity
  `PricedGrammars.Skeleton.emittedCountLaw_rowsLaw` and the fixed-point equation
  `h = (1 − c) + cXh` of the formal least solution; no derivation is enumerated.

## Scope

* A single concrete helper grammar, a witness only; the general statements are in
  `PricedGrammars/DerivationLaw/BranchingProcess/HelperCount.lean`.

## Tags

witness, geometric law, phase-type count, helper rules
-/

@[expose] public section

open scoped ENNReal

open PowerSeries

noncomputable section

namespace PricedGrammars.GeometricCountWitness

open DerivationLaw Skeleton

/-- The one-rule helper grammar `H → ⟨child⟩ H | ε`: one production references `H` once, the
other references nothing. -/
@[reducible] def helper : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The emission data: the production `H → ⟨child⟩ H` emits one child, `H → ε` none. -/
def emission : ∀ R, helper.Production R → ℕ := fun _ p ↦ if p then 1 else 0

/-- The rows `(c, 1 − c)` on the two productions. -/
def rows (c : ℝ) : helper.ProdFun := fun _ p ↦ if p then c else 1 - c

theorem isProperLaw_rows {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : helper.IsProperLaw (rows c) :=
  ⟨fun _ p ↦ by cases p <;> simp [rows, hc0, hc1], fun _ ↦ by simp [rows]⟩

variable {c : ℝ}

/-- The formal least solution of the marked offspring system satisfies `h = (1 − c) + c X h`. Here
`0 ≤ c < 1`. -/
theorem markedLeastSolution_eq (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (helper.offspringSystem (rows c) (isProperLaw_rows hc0 hc1.le).1).markedLeastSolution
        emission () =
      C (1 - c) + C c * X *
        (helper.offspringSystem (rows c) (isProperLaw_rows hc0 hc1.le).1).markedLeastSolution
          emission () := by
  have hP := isProperLaw_rows hc0 hc1.le
  have hfin : ∀ R, (helper.offspringSystem (rows c) hP.1).leastSolution R ≠ ⊤ := fun R ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (MonotonePolySystem.leastSolution_le_one _
      (isProbabilistic_offspringSystem hP) R)
  have hfix := congrFun (MonotonePolySystem.markedEval_markedLeastSolution_of_ne_top
    (m := emission) hfin) ()
  refine hfix.symm.trans ?_
  unfold MonotonePolySystem.markedEval
  erw [Fintype.sum_bool]
  simp [rows, emission, offspringSystem]
  ring

/-- The coefficients of the formal least solution are `(1 − c) c^k`. Here `0 ≤ c < 1`. -/
theorem coeff_markedLeastSolution (hc0 : 0 ≤ c) (hc1 : c < 1) (k : ℕ) :
    coeff k ((helper.offspringSystem (rows c) (isProperLaw_rows hc0 hc1.le).1).markedLeastSolution
      emission ()) = (1 - c) * c ^ k := by
  induction k with
  | zero =>
    rw [markedLeastSolution_eq hc0 hc1]
    simp
  | succ k ih =>
    rw [markedLeastSolution_eq hc0 hc1, map_add, coeff_C, if_neg (Nat.succ_ne_zero k), zero_add,
      mul_assoc, coeff_C_mul, coeff_succ_X_mul, ih]
    ring

/-- **The geometric count**: for `0 ≤ c < 1`, the count of `H → ⟨child⟩ H | ε` with rows
`(c, 1 − c)` has the law `P(count = k) = (1 − c) c^k`. -/
theorem emittedCountLaw_eq (hc0 : 0 ≤ c) (hc1 : c < 1) (k : ℕ) :
    emittedCountLaw (helper.rowsLaw (rows c) (isProperLaw_rows hc0 hc1.le)) emission () k =
      ENNReal.ofReal ((1 - c) * c ^ k) := by
  rw [emittedCountLaw_rowsLaw (isProperLaw_rows hc0 hc1.le), coeff_markedLeastSolution hc0 hc1]

/-- **The geometric helper finishes almost surely** for `0 ≤ c < 1`. -/
theorem mass_rowsLaw (hc0 : 0 ≤ c) (hc1 : c < 1) (R : Unit) :
    mass (helper.rowsLaw (rows c) (isProperLaw_rows hc0 hc1.le)) R = 1 := by
  rw [← tsum_emittedCountLaw _ emission R]
  simp_rw [emittedCountLaw_eq hc0 hc1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (by linarith) (pow_nonneg hc0 k))
    ((summable_geometric_of_lt_one hc0 hc1).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one hc0 hc1, mul_inv_cancel₀ (by linarith), ENNReal.ofReal_one]

/-- **The geometric count's generating function is `(1 − c)/(1 − cX)`, exactly**: for
`0 ≤ c < 1`, `(1 − cX) · Σ_k P(count = k) X^k = 1 − c`. -/
theorem one_sub_mul_mk_emittedCountLaw (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (1 - C c * X) * PowerSeries.mk (fun k ↦
      (emittedCountLaw (helper.rowsLaw (rows c) (isProperLaw_rows hc0 hc1.le)) emission ()
        k).toReal) = C (1 - c) := by
  rw [mk_toReal_emittedCountLaw_rowsLaw]
  have h := markedLeastSolution_eq hc0 hc1
  linear_combination h

end PricedGrammars.GeometricCountWitness
