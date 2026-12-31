/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.ChargedOperator.Moments

/-!
# The two-rule witness skeleton `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b`

The skeleton on `Fin 2` (`A = 0`, `B = 1`) whose rule `A` has the three productions `⟨A⟩⟨B⟩`
(production `0`), `⟨B⟩` (production `1`) and the terminal `a` (production `2`), and whose rule
`B` has the two productions `⟨A⟩` (production `0`) and the terminal `b` (production `1`). This
module records its shape: the sums over the productions, the reference sums of every production,
the entries of the mean matrix of any rows, and its admissibility at every positive charge from
`A`. The out-degrees `n_A = 3`, `n_B = 2` and the single numbers of references hold by computation
(`rfl`) and are not stated separately.

## Main definitions

* `WallTwoTablesWitness.skeleton` — the skeleton.

## Main results

* `WallTwoTablesWitness.sum_production_zero`, `WallTwoTablesWitness.sum_production_one` — a sum
  over the productions of a rule, written out.
* `WallTwoTablesWitness.sum_mult_mul` — the reference sums `Σ_S c_p(S)·y(S)` of the five
  productions: `y(A) + y(B)`, `y(B)`, `0`, `y(A)`, `0`.
* `WallTwoTablesWitness.meanMatrix_zero_zero` … `WallTwoTablesWitness.meanMatrix_one_one` — the
  mean matrix of rows `Q`: `M(A,A) = Q(⟨A⟩⟨B⟩|A)`, `M(A,B) = Q(⟨A⟩⟨B⟩|A) + Q(⟨B⟩|A)`,
  `M(B,A) = Q(⟨A⟩|B)`, `M(B,B) = 0`.
* `WallTwoTablesWitness.productive`,
  `WallTwoTablesWitness.isPreconditioned` — every rule is productive, every rule
  is reachable from `A`.
* `WallTwoTablesWitness.isAdmissibleGrammar` — the skeleton is an admissible grammar from `A` at
  every positive charge.

## Modeling decisions

* The production type of a rule is `Fin (if R = 0 then 3 else 2)`; the named productions are
  `WallTwoTablesWitness.pAB`, `WallTwoTablesWitness.pB`, `WallTwoTablesWitness.pa` at `A` and
  `WallTwoTablesWitness.qA`, `WallTwoTablesWitness.qb` at `B`.
* The cost field is `0`; it is never read by the results here.

## Scope

* This is one witness skeleton; nothing here is about other grammars.

## Tags

witness
-/

@[expose] public section

namespace PricedGrammars

namespace WallTwoTablesWitness

open Skeleton

/-- **The two-rule witness skeleton** `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` on `Fin 2` (`A = 0`,
`B = 1`): at `A` production `0` is `⟨A⟩⟨B⟩`, `1` is `⟨B⟩`, `2` is `a`; at `B` production `0` is
`⟨A⟩`, `1` is `b`. -/
def skeleton : Skeleton (Fin 2) where
  Production R := Fin (if R = 0 then 3 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then (if p.val = 0 then 1 else if p.val = 1 then (if S = 1 then 1 else 0) else 0)
    else (if p.val = 0 ∧ S = 0 then 1 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The production `⟨A⟩⟨B⟩` of `A` in the two-rule witness skeleton. -/
def pAB : skeleton.Production 0 := ⟨0, by decide⟩

/-- The production `⟨B⟩` of `A` in the two-rule witness skeleton. -/
def pB : skeleton.Production 0 := ⟨1, by decide⟩

/-- The terminal production `a` of `A` in the two-rule witness skeleton. -/
def pa : skeleton.Production 0 := ⟨2, by decide⟩

/-- The production `⟨A⟩` of `B` in the two-rule witness skeleton. -/
def qA : skeleton.Production 1 := ⟨0, by decide⟩

/-- The terminal production `b` of `B` in the two-rule witness skeleton. -/
def qb : skeleton.Production 1 := ⟨1, by decide⟩

/-- A sum over the productions of `A` in the two-rule witness skeleton. -/
theorem sum_production_zero {M : Type*} [AddCommMonoid M] (f : skeleton.Production 0 → M) :
    ∑ p, f p = f pAB + f pB + f pa := by
  exact Fin.sum_univ_three (f := f)

/-- A sum over the productions of `B` in the two-rule witness skeleton. -/
theorem sum_production_one {M : Type*} [AddCommMonoid M] (f : skeleton.Production 1 → M) :
    ∑ p, f p = f qA + f qb := by
  exact Fin.sum_univ_two (f := f)

/-- **The reference sums** `Σ_S c_p(S)·y(S)` of the five productions of the two-rule witness
skeleton: `y(A) + y(B)` for `⟨A⟩⟨B⟩`, `y(B)` for `⟨B⟩`, `y(A)` for `⟨A⟩`, and `0` for the exits `a`
and `b`. -/
theorem sum_mult_mul {M : Type*} [CommSemiring M] (y : Fin 2 → M) :
    ∑ S, (skeleton.mult 0 pAB S : M) * y S = y 0 + y 1 ∧
    ∑ S, (skeleton.mult 0 pB S : M) * y S = y 1 ∧
    ∑ S, (skeleton.mult 0 pa S : M) * y S = 0 ∧
    ∑ S, (skeleton.mult 1 qA S : M) * y S = y 0 ∧
    ∑ S, (skeleton.mult 1 qb S : M) * y S = 0 := by
  simp [Fin.sum_univ_two, skeleton, pAB, pB, pa, qA, qb]

/-- The mean matrix entry `M(A,A) = Q(⟨A⟩⟨B⟩|A)` on the two-rule witness skeleton. -/
theorem meanMatrix_zero_zero (Q : skeleton.ProdFun) : skeleton.meanMatrix Q 0 0 = Q 0 pAB := by
  have h := sum_mult_mul (M := ℝ) ![1, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, Fin.sum_univ_two,
    add_zero] at h
  rw [meanMatrix_apply, sum_production_zero, h.1, h.2.1, h.2.2.1]
  ring

/-- The mean matrix entry `M(A,B) = Q(⟨A⟩⟨B⟩|A) + Q(⟨B⟩|A)` on the two-rule witness skeleton. -/
theorem meanMatrix_zero_one (Q : skeleton.ProdFun) :
    skeleton.meanMatrix Q 0 1 = Q 0 pAB + Q 0 pB := by
  have h := sum_mult_mul (M := ℝ) ![0, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, Fin.sum_univ_two,
    zero_add] at h
  rw [meanMatrix_apply, sum_production_zero, h.1, h.2.1, h.2.2.1]
  ring

/-- The mean matrix entry `M(B,A) = Q(⟨A⟩|B)` on the two-rule witness skeleton. -/
theorem meanMatrix_one_zero (Q : skeleton.ProdFun) : skeleton.meanMatrix Q 1 0 = Q 1 qA := by
  have h := sum_mult_mul (M := ℝ) ![1, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, Fin.sum_univ_two,
    add_zero] at h
  rw [meanMatrix_apply, sum_production_one, h.2.2.2.1, h.2.2.2.2]
  ring

/-- The mean matrix entry `M(B,B) = 0` on the two-rule witness skeleton. -/
theorem meanMatrix_one_one (Q : skeleton.ProdFun) : skeleton.meanMatrix Q 1 1 = 0 := by
  have h := sum_mult_mul (M := ℝ) ![0, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, Fin.sum_univ_two,
    zero_add] at h
  rw [meanMatrix_apply, sum_production_one, h.2.2.2.1, h.2.2.2.2]
  ring

/-- Every rule of the two-rule witness skeleton is productive: `a` closes `A` and `b` closes `B`. -/
theorem productive : skeleton.Productive := by
  intro R
  fin_cases R
  · exact IsProductive.step pa fun S h => absurd rfl h
  · exact IsProductive.step qb fun S h => absurd rfl h

/-- Every rule of the two-rule witness skeleton is reachable from `A`. -/
theorem isPreconditioned : skeleton.IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl pAB trivial
      (by decide)

/-- **The two-rule witness skeleton is an admissible grammar** from `A` at every positive charge. -/
theorem isAdmissibleGrammar {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) :
    skeleton.IsAdmissibleGrammar 0 γ :=
  ⟨isPreconditioned, productive, hγ.isActiveCharge 0⟩

end WallTwoTablesWitness

end PricedGrammars
