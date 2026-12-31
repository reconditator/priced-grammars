/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.LeastShareScale
import PricedGrammars.Classical.Analysis.ENNRealPowerSeriesFactorial
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# An irreducible law where every rule has finitely many productions with infinite local and global
rates

The skeleton `R_k → ⟨R_{k+1}⟩^{3(k+1)} | ⟨R_0⟩ | ε` (`k ≥ 0`) at the law `(1/3, 1/3, 1/3)` at every
rule: productive, with three productions per rule; the law is proper and strictly positive, and
its mean matrix is irreducible (`M(R_k, R_0) ≥ 1/3`, `M(R_k, R_{k+1}) = k + 1`). Climbing `n` levels
from `R_0` and returning gives `M^{n+1}(R_0, R_0) ≥ n!/3`: the local rate at `R_0` is `∞`, so is the
global rate, every least share scale over a class of charges is `∞`, and none is attained. The
hypotheses of the identification of the least share scales (a proper strictly positive law on a
productive skeleton with finitely many productions at every rule with irreducible mean matrix) allow
an infinite rate.

## Main definitions

* `climbReturn` — the skeleton, productions `Fin 3`: `0` the `3(k+1)` references to `R_{k+1}`,
  `1` the reference to `R_0`, `2` the terminal.
* `thirdLaw` — the law `(1/3, 1/3, 1/3)` at every rule.

## Main results

* `productive_climbReturn`, `hasFiniteProductions_climbReturn`, `isPositiveLaw_thirdLaw`,
  `isIrreducible_meanMatrix_thirdLaw` — the hypotheses.
* `factorial_le_meanMatrix_pow_apply` — `n! ≤ M^n(R_0, R_n)`;
  `inv_three_mul_factorial_le_meanMatrix_pow_succ_apply` — `n!/3 ≤ M^{n+1}(R_0, R_0)`.
* `localRate_thirdLaw`, `globalRate_thirdLaw` — both rates at `R_0` are `∞`.
* `leastShareScale_thirdLaw`, `not_isLeastShareScaleAttained_thirdLaw` — for every class of
  charges the least share scale is `∞` and is not attained.
(All names are in this module's witness namespace.)

## Modeling decisions

* **Productions with `3(k+1)` references** make the climbing mean `M(R_k, R_{k+1}) = k + 1` at the
  law `1/3`, so the climb to `R_n` has mean `n!`; any superexponential growth of the climbing means
  would do.
* **The rates** are read through `PowerSeries.coeffGrowthRate_eq_top_of_mul_factorial_le` on the
  return series and the row-sum series of the mean matrix.

## Scope

This module is a witness: one hand-built skeleton with infinitely many rules and one law; nothing
here is a result about every admissible grammar.

## Tags

witness, countable skeleton, local rate, global rate, least share scale, irreducible
-/

@[expose] public section

noncomputable section

open PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InfiniteRateWitness

/-- **The skeleton `R_k → ⟨R_{k+1}⟩^{3(k+1)} | ⟨R_0⟩ | ε`**: productions `Fin 3` at every rule. -/
abbrev climbReturn : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult k p := if p = 0 then Finsupp.single (k + 1) (3 * (k + 1))
    else if p = 1 then Finsupp.single 0 1 else 0

/-- **The law `(1/3, 1/3, 1/3)`** at every rule. -/
def thirdLaw : climbReturn.ProperLaw where
  productionLaw _ := ⟨fun _ => 3⁻¹, ENNReal.summable.hasSum_iff.mpr (by
    change ∑' _ : Fin 3, (3⁻¹ : ℝ≥0∞) = 1
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))⟩

theorem thirdLaw_rows (k : ℕ) (p : climbReturn.Production k) : thirdLaw.rows k p = 3⁻¹ := rfl

/-- Every rule is productive (the terminal production). -/
theorem productive_climbReturn : climbReturn.Productive := fun k =>
  .step (2 : Fin 3) fun S hS => absurd hS (by simp)

/-- Three productions per rule. -/
theorem hasFiniteProductions_climbReturn : climbReturn.HasFiniteProductions := fun _ =>
  inferInstanceAs (Finite (Fin 3))

/-- The law `(1/3, 1/3, 1/3)` at every rule is strictly positive. -/
theorem isPositiveLaw_thirdLaw : IsPositiveLaw thirdLaw := fun _ _ => by
  change (0 : ℝ≥0∞) < 3⁻¹
  simp

/-- The climbing mean: `k + 1 ≤ M(R_k, R_{k+1})`. Here the law is `(1/3, 1/3, 1/3)` at every rule.
-/
theorem le_meanMatrix_succ (k : ℕ) :
    ((k : ℝ≥0∞) + 1) ≤ climbReturn.meanMatrix thirdLaw.rows k (k + 1) := by
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (0 : Fin 3))
  simp only [thirdLaw_rows, if_true, Finsupp.single_eq_same]
  push_cast
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The return mean: `1/3 ≤ M(R_k, R_0)`. Here the law is `(1/3, 1/3, 1/3)` at every rule. -/
theorem le_meanMatrix_zero (k : ℕ) : (3⁻¹ : ℝ≥0∞) ≤ climbReturn.meanMatrix thirdLaw.rows k 0 := by
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (1 : Fin 3))
  simp
  rfl

/-- **The climb from `R_0` to `R_n` has mean at least `n!`.** Here the law is `(1/3, 1/3, 1/3)` at
every rule. -/
theorem factorial_le_meanMatrix_pow_apply (n : ℕ) :
    (n.factorial : ℝ≥0∞) ≤ (climbReturn.meanMatrix thirdLaw.rows ^ n) 0 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply]
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    push_cast
    exact mul_le_mul' ih (le_meanMatrix_succ n)

/-- **The return to `R_0` in `n + 1` steps has mean at least `n!/3`.** Here the law is
`(1/3, 1/3, 1/3)` at every rule. -/
theorem inv_three_mul_factorial_le_meanMatrix_pow_succ_apply (n : ℕ) :
    3⁻¹ * (n.factorial : ℝ≥0∞) ≤ (climbReturn.meanMatrix thirdLaw.rows ^ (n + 1)) 0 0 := by
  rw [pow_succ, NonnegKernel.mul_apply]
  refine le_trans ?_ (ENNReal.le_tsum n)
  rw [mul_comm]
  exact mul_le_mul' (factorial_le_meanMatrix_pow_apply n) (le_meanMatrix_zero n)

/-- **The mean matrix is irreducible**: every rule returns to `R_0` and climbs to every rule. Here
the law is `(1/3, 1/3, 1/3)` at every rule. -/
theorem isIrreducible_meanMatrix_thirdLaw :
    (climbReturn.meanMatrix thirdLaw.rows).IsIrreducible := by
  have hup : ∀ k, climbReturn.meanMatrix thirdLaw.rows k (k + 1) ≠ 0 := fun k =>
    (lt_of_lt_of_le (by positivity) (le_meanMatrix_succ k)).ne'
  have hdown : ∀ k, climbReturn.meanMatrix thirdLaw.rows k 0 ≠ 0 := fun k =>
    (lt_of_lt_of_le (by simp) (le_meanMatrix_zero k)).ne'
  have hclimb : ∀ j, Relation.TransGen
      (fun a b => climbReturn.meanMatrix thirdLaw.rows a b ≠ 0) 0 (j + 1) := by
    intro j
    induction j with
    | zero => exact .single (hup 0)
    | succ j ih => exact .tail ih (hup (j + 1))
  intro i j
  rcases j with _ | j
  · exact .single (hdown i)
  · exact .head (hdown i) (hclimb j)

/-- The generation means are finite. Here the law is `(1/3, 1/3, 1/3)` at every rule. -/
theorem meanMatrix_pow_apply_ne_top (n : ℕ) (k S : ℕ) :
    (climbReturn.meanMatrix thirdLaw.rows ^ n) k S ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (pow_smul_one_ne_top_of_hasFiniteProductions hasFiniteProductions_climbReturn thirdLaw n k) ?_
  rw [NonnegKernel.smul_apply]
  exact le_trans (by simp) (ENNReal.le_tsum S)

/-- **The local rate at `R_0` is `∞`.** Here the law is `(1/3, 1/3, 1/3)` at every rule. -/
theorem localRate_thirdLaw : climbReturn.localRate thirdLaw.rows 0 = ⊤ := by
  rw [localRate_eq, NonnegKernel.convergenceNorm_eq_coeffGrowthRate]
  refine coeffGrowthRate_eq_top_of_mul_factorial_le (c := 3⁻¹) (by simp) (by simp)
    (fun n => ?_) (fun n => ?_)
  · rw [NonnegKernel.coeff_transitionSeries]
    exact meanMatrix_pow_apply_ne_top n 0 0
  · rw [NonnegKernel.coeff_transitionSeries]
    exact inv_three_mul_factorial_le_meanMatrix_pow_succ_apply n

/-- **The global rate at `R_0` is `∞`.** Here the law is `(1/3, 1/3, 1/3)` at every rule. -/
theorem globalRate_thirdLaw : climbReturn.globalRate thirdLaw.rows 0 = ⊤ := by
  rw [globalRate_eq, NonnegKernel.rowGrowthRate_eq_coeffGrowthRate]
  refine coeffGrowthRate_eq_top_of_mul_factorial_le (c := 3⁻¹) (by simp) (by simp)
    (fun n => ?_) (fun n => ?_)
  · rw [NonnegKernel.coeff_rowSumSeries]
    exact pow_smul_one_ne_top_of_hasFiniteProductions hasFiniteProductions_climbReturn thirdLaw n 0
  · rw [NonnegKernel.coeff_rowSumSeries, NonnegKernel.smul_apply]
    refine le_trans (inv_three_mul_factorial_le_meanMatrix_pow_succ_apply n)
      (le_trans (by simp) (ENNReal.le_tsum 0))

/-- **Every least share scale is `∞`**, whatever the class of charges. Here the law is
`(1/3, 1/3, 1/3)` at every rule. -/
theorem leastShareScale_thirdLaw (C : climbReturn.ChargeClass) :
    climbReturn.leastShareScale C thirdLaw.rows = ⊤ :=
  top_unique (localRate_thirdLaw ▸ localRate_le_leastShareScale C thirdLaw.rows 0)

/-- **No least share scale is attained**, whatever the class of charges. Here the law is
`(1/3, 1/3, 1/3)` at every rule. -/
theorem not_isLeastShareScaleAttained_thirdLaw (C : climbReturn.ChargeClass) :
    ¬ climbReturn.IsLeastShareScaleAttained C thirdLaw.rows :=
  not_isLeastShareScaleAttained_of_localRate_eq_top C localRate_thirdLaw

end InfiniteRateWitness

end CountableSkeleton

end PricedGrammars

end
