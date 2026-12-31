/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Witness.CriticalPairWitness
import PricedGrammars.Pricing.LawFamilyShares

/-!
# Witnesses for the family of a law

On the one-rule skeleton `S → ⟨S⟩⟨S⟩ | ε` (`CriticalPair.branchOrHalt`) at unit charge, the
family point of a law `Q` at a constant point `y > 0` is computed in closed form, at the
critical law `(1/2, 1/2)`, at the supercritical law `(3/5, 2/5)` and at the law of stay
`(9 − √17)/8`. On the two-rule skeleton `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` at stay rows `1/√2`, a
critical law, the share scale is exactly one at `B` and above one at `A` along a line of points.

## Main definitions

* `LawFamilyWitness.crossPair` — the skeleton `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b`.

## Main results

* `LawFamilyWitness.critical_lawFamily` — at `(1/2, 1/2)` the family point at `y > 0` is
  `((1 + 2y)/y, 1/y)`, of share scale `1 + 1/y > 1`: this critical law is priced only by shares of
  share scale above one (by `Skeleton.lawFamily_bij` every pricing of it is a family point).
* `LawFamilyWitness.super_lawFamily` — at `(3/5, 2/5)` the family point at `y > 0` is
  `((6/5)(1 + 2y)/y, (4/5)/y)` of share scale `6/5 + 1/y`; at `y = 2` it is `(3, 2/5)`, of share
  scale `17/10`, with solve `2` and chart the law; `17/10 − d^{γ_u}_Q/2 = ρ(M_Q) = 6/5`.
* `LawFamilyWitness.root17_lawFamily` — the shares `(4, 1)` are the family point of the law of
  stay `(9 − √17)/8` at `y = (√17 − 1)/4`, of share scale `5/2`, with solve `y` and chart the law.
* `LawFamilyWitness.crossPair_lawFamily` — `crossPair` is productive, the law of stay rows `1/√2` is
  proper, strictly positive and critical (`ρ(M_Q) = 1`), and along `y(B) = 1 + y(A)/√2` with
  `y(A) > 0` the share scale is one at `B` and `1 + (1 + √2)/y(A)` at `A`.

## Modeling decisions

* **Witness data is literal.** The laws and shares are written in place as functions of the
  production index (production `0` the stay, `1` the exit); the family point is written out as in
  `PricedGrammars.Pricing.LawFamilyShares`. The `cost` fields are `0` and are not read; the charge
  is the unit charge.
* **Solve and chart** are read through `Skeleton.lawFamily_prices`, not computed by iteration.

## Scope

This module is a witness: hand-built grammars at the unit charge illustrating the family of a law;
nothing here is a result about every admissible grammar or every charge.

## Tags

witness, share scale, critical law, supercritical law, family of a law
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace LawFamilyWitness

open Skeleton CriticalPair

/-! ### One rule: `S → ⟨S⟩⟨S⟩ | ε` -/

/-- The unit charge on `S → ⟨S⟩⟨S⟩ | ε` is positive. -/
lemma isPositiveCharge_unitCharge : branchOrHalt.IsPositiveCharge branchOrHalt.unitCharge :=
  fun _ _ => one_pos

/-- The share scale of a family point on `S → ⟨S⟩⟨S⟩ | ε` at unit charge and constant `y > 0`:
`(Q(stay)·(1 + 2y) + Q(exit)) / y`. -/
lemma branchOrHalt_shareScale (Q : branchOrHalt.ProdFun) (y : ℝ) (hy : 0 < y) :
    branchOrHalt.shareScale (fun R p => (branchOrHalt.n R : ℝ) * Q R p *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => y) R p / y) () =
      (Q () 0 * (1 + 2 * y) + Q () 1) / y := by
  rw [shareScale_apply]
  simp [Skeleton.n, Skeleton.unitCharge, Fin.sum_univ_two]
  field_simp

/-- The stay entry of a family point on `S → ⟨S⟩⟨S⟩ | ε` at the unit charge and a constant point
`y`: `2·Q(stay)·(1 + 2y)/y`. -/
lemma branchOrHalt_family_zero (Q : branchOrHalt.ProdFun) (y : ℝ) :
    (branchOrHalt.n () : ℝ) * Q () 0 *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => y) () 0 / y =
      2 * Q () 0 * (1 + 2 * y) / y := by
  simp [Skeleton.n, Skeleton.unitCharge]

/-- The exit entry of a family point on `S → ⟨S⟩⟨S⟩ | ε` at the unit charge and a constant point
`y`: `2·Q(exit)/y`. -/
lemma branchOrHalt_family_one (Q : branchOrHalt.ProdFun) (y : ℝ) :
    (branchOrHalt.n () : ℝ) * Q () 1 *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => y) () 1 / y =
      2 * Q () 1 / y := by
  simp [Skeleton.n, Skeleton.unitCharge]

/-- **The critical law's family.** On `S → ⟨S⟩⟨S⟩ | ε` at unit charge and `Q = (1/2, 1/2)`,
the family point at `y > 0` is `((1 + 2y)/y, 1/y)`, of share scale `1 + 1/y > 1`. -/
theorem critical_lawFamily : ∀ y : ℝ, 0 < y →
    (branchOrHalt.n () : ℝ) * branchOrHaltLaw () (0 : Fin 2) *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => y) () (0 : Fin 2) /
          y = (1 + 2 * y) / y ∧
    (branchOrHalt.n () : ℝ) * branchOrHaltLaw () (1 : Fin 2) *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => y) () (1 : Fin 2) /
          y = 1 / y ∧
    branchOrHalt.shareScale (fun R p => (branchOrHalt.n R : ℝ) * branchOrHaltLaw R p *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => y) R p / y) () =
      1 + 1 / y ∧
    1 < branchOrHalt.shareScale (fun R p => (branchOrHalt.n R : ℝ) * branchOrHaltLaw R p *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => y) R p / y) () := by
  intro y hy
  have hs : branchOrHalt.shareScale (fun R p => (branchOrHalt.n R : ℝ) * branchOrHaltLaw R p *
      branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => y) R p / y) () =
        1 + 1 / y := by
    rw [branchOrHalt_shareScale _ _ hy]
    field_simp
    ring
  refine ⟨?_, ?_, hs, ?_⟩
  · rw [branchOrHalt_family_zero]
    norm_num
  · rw [branchOrHalt_family_one]
    norm_num
  · rw [hs]
    have := one_div_pos.2 hy
    linarith

/-- **The supercritical law's family.** On `S → ⟨S⟩⟨S⟩ | ε` at unit charge and
`Q = (3/5, 2/5)`, the family point at `y > 0` is `((6/5)(1 + 2y)/y, (4/5)/y)`, of share scale
`6/5 + 1/y`; at `y = 2` it is `(3, 2/5)`, of share scale `17/10`, its solve is `2` and its chart
is `Q`; and `17/10 − d^{γ_u}_Q/2 = ρ(M_Q) = 6/5`. -/
theorem super_lawFamily :
    (∀ y : ℝ, 0 < y →
      (branchOrHalt.n () : ℝ) *
          (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) () (0 : Fin 2) *
          branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => y) () (0 : Fin 2) /
            y = 6 / 5 * (1 + 2 * y) / y ∧
      (branchOrHalt.n () : ℝ) *
          (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) () (1 : Fin 2) *
          branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => y) () (1 : Fin 2) /
            y = 4 / 5 / y ∧
      branchOrHalt.shareScale (fun R p => (branchOrHalt.n R : ℝ) *
          (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) R p *
          branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => y) R p / y) () =
        6 / 5 + 1 / y) ∧
    (branchOrHalt.n () : ℝ) *
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) () (0 : Fin 2) *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => 2) () (0 : Fin 2) /
          2 = 3 ∧
    (branchOrHalt.n () : ℝ) *
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) () (1 : Fin 2) *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => 2) () (1 : Fin 2) /
          2 = 2 / 5 ∧
    branchOrHalt.shareScale (fun R p => (branchOrHalt.n R : ℝ) *
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) R p *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => 2) R p / 2) () =
      17 / 10 ∧
    branchOrHalt.chargedLfp branchOrHalt.unitCharge (fun R p => (branchOrHalt.n R : ℝ) *
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) R p *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => 2) R p / 2) =
      (fun _ => 2) ∧
    branchOrHalt.chart branchOrHalt.unitCharge (fun R p => (branchOrHalt.n R : ℝ) *
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) R p *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => 2) R p / 2) =
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) ∧
    (branchOrHalt.meanMatrix
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun)).realRadius =
      17 / 10 - branchOrHalt.chargePerNode branchOrHalt.unitCharge
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) () / 2 ∧
    (branchOrHalt.meanMatrix
        (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun)).realRadius =
      6 / 5 := by
  have hQ : branchOrHalt.IsProperLaw
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · beta_reduce
      split <;> norm_num
    · change ∑ p : Fin 2, (if (p : ℕ) = 0 then (3 / 5 : ℝ) else 2 / 5) = 1
      rw [Fin.sum_univ_two]
      norm_num
  have hQpos : branchOrHalt.IsPositiveLaw
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) := fun R p => by
    change 0 < (if (p : ℕ) = 0 then (3 / 5 : ℝ) else 2 / 5)
    split <;> norm_num
  obtain ⟨-, -, hsolve, -, hchart⟩ := lawFamily_prices branchOrHalt
    branchOrHalt.unitCharge isPositiveCharge_unitCharge _ hQ hQpos (fun _ => 2)
    fun _ => two_pos
  have hM : branchOrHalt.meanMatrix
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) () () = 6 / 5 := by
    rw [meanMatrix_apply]
    change ∑ p : Fin 2, (if (p : ℕ) = 0 then (3 / 5 : ℝ) else 2 / 5) *
      ((if (p : ℕ) = 0 then 2 else 0 : ℕ) : ℝ) = 6 / 5
    rw [Fin.sum_univ_two]
    norm_num
  have hρ : (branchOrHalt.meanMatrix
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun)).realRadius =
        6 / 5 := by
    rw [Matrix.realRadius_unit (by rw [hM]; norm_num), hM]
  have hd : branchOrHalt.chargePerNode branchOrHalt.unitCharge
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5 : branchOrHalt.ProdFun) () = 1 := by
    change ∑ p : Fin 2, (if (p : ℕ) = 0 then (3 / 5 : ℝ) else 2 / 5) * 1 = 1
    rw [Fin.sum_univ_two]
    norm_num
  refine ⟨fun y hy => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hsolve, hchart, ?_, hρ⟩
  · refine (branchOrHalt_family_zero
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) y).trans ?_
    norm_num
  · refine (branchOrHalt_family_one
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) y).trans ?_
    norm_num
  · rw [branchOrHalt_shareScale _ _ hy]
    norm_num
    field_simp
    ring
  · refine (branchOrHalt_family_zero
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) 2).trans ?_
    norm_num
  · refine (branchOrHalt_family_one
      (fun _ p => if (p : ℕ) = 0 then 3 / 5 else 2 / 5) 2).trans ?_
    norm_num
  · rw [branchOrHalt_shareScale _ _ two_pos]
    norm_num
  · rw [hρ, hd]
    norm_num

/-- **The shares `(4, 1)` on the family.** On `S → ⟨S⟩⟨S⟩ | ε` at unit charge, the family point
of the law of stay `(9 − √17)/8` at `y = (√17 − 1)/4` is `(4, 1)`, of share scale `5/2`; the
solve at `(4, 1)` is that `y` and its chart is that law. -/
theorem root17_lawFamily :
    (fun R p => (branchOrHalt.n R : ℝ) *
        (fun _ p => if (p : ℕ) = 0 then (9 - √17) / 8 else (√17 - 1) / 8 :
          branchOrHalt.ProdFun) R p *
        branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => (√17 - 1) / 4) R p /
          ((√17 - 1) / 4)) =
      (fun _ p => if (p : ℕ) = 0 then 4 else 1 : branchOrHalt.ProdFun) ∧
    branchOrHalt.shareScale (fun _ p => if (p : ℕ) = 0 then 4 else 1 : branchOrHalt.ProdFun) () =
      5 / 2 ∧
    branchOrHalt.chargedLfp branchOrHalt.unitCharge
        (fun _ p => if (p : ℕ) = 0 then 4 else 1 : branchOrHalt.ProdFun) =
      (fun _ => (√17 - 1) / 4) ∧
    branchOrHalt.chart branchOrHalt.unitCharge
        (fun _ p => if (p : ℕ) = 0 then 4 else 1 : branchOrHalt.ProdFun) =
      (fun _ p => if (p : ℕ) = 0 then (9 - √17) / 8 else (√17 - 1) / 8 :
        branchOrHalt.ProdFun) := by
  have h17 : (1 : ℝ) < √17 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h17' : √17 < 9 := by
    rw [show (9 : ℝ) = √81 by rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : √17 * √17 = 17 := Real.mul_self_sqrt (by norm_num)
  have hy : (0 : ℝ) < (√17 - 1) / 4 := by linarith
  have hQ : branchOrHalt.IsProperLaw
      (fun _ p => if (p : ℕ) = 0 then (9 - √17) / 8 else (√17 - 1) / 8 :
        branchOrHalt.ProdFun) := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · beta_reduce
      split <;> linarith
    · change ∑ p : Fin 2, (if (p : ℕ) = 0 then (9 - √17) / 8 else (√17 - 1) / 8) = 1
      rw [Fin.sum_univ_two]
      norm_num
      ring
  have hQpos : branchOrHalt.IsPositiveLaw
      (fun _ p => if (p : ℕ) = 0 then (9 - √17) / 8 else (√17 - 1) / 8 :
        branchOrHalt.ProdFun) := fun R p => by
    change 0 < (if (p : ℕ) = 0 then (9 - √17) / 8 else (√17 - 1) / 8)
    split <;> linarith
  have hfam : (fun R p => (branchOrHalt.n R : ℝ) *
      (fun _ p => if (p : ℕ) = 0 then (9 - √17) / 8 else (√17 - 1) / 8 :
        branchOrHalt.ProdFun) R p *
      branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => (√17 - 1) / 4) R p /
        ((√17 - 1) / 4)) =
      (fun _ p => if (p : ℕ) = 0 then 4 else 1 : branchOrHalt.ProdFun) := by
    funext R p
    fin_cases R
    fin_cases p
    · refine (branchOrHalt_family_zero
        (fun _ p => if (p : ℕ) = 0 then (9 - √17) / 8 else (√17 - 1) / 8) _).trans ?_
      norm_num
      rw [div_eq_iff hy.ne']
      linear_combination (-1 / 8 : ℝ) * hsq
    · refine (branchOrHalt_family_one
        (fun _ p => if (p : ℕ) = 0 then (9 - √17) / 8 else (√17 - 1) / 8) _).trans ?_
      norm_num
      rw [div_eq_iff hy.ne']
      ring
  obtain ⟨-, -, hsolve, -, hchart⟩ := lawFamily_prices branchOrHalt
    branchOrHalt.unitCharge isPositiveCharge_unitCharge _ hQ hQpos (fun _ => (√17 - 1) / 4)
    fun _ => hy
  rw [hfam] at hsolve hchart
  refine ⟨hfam, ?_, hsolve, hchart⟩
  rw [shareScale_apply, show branchOrHalt.n () = 2 from Fintype.card_fin 2, Fin.sum_univ_two]
  norm_num

/-! ### Two rules: `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` -/

/-- **The witness skeleton `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b`**: rules `0 = A` and `1 = B`,
production `0` the stay (`⟨B⟩⟨B⟩` at `A`, `⟨A⟩` at `B`) and production `1` the exit. -/
@[reducible] def crossPair : Skeleton (Fin 2) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if p.val = 0 then (if R = 0 then (if S = 1 then 2 else 0) else (if S = 0 then 1 else 0))
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- **A share scale above one at one rule only.** On `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` with stay rows
`1/√2` at both rules: the skeleton is productive, the law is proper and strictly positive and
critical (`ρ(M_Q) = 1`), and along `y(B) = 1 + y(A)/√2`, `y(A) > 0`, the family point at unit charge
has share scale exactly one at `B` and `1 + (1 + √2)/y(A)` at `A`. -/
theorem crossPair_lawFamily :
    crossPair.Productive ∧
    crossPair.IsProperLaw
      (fun _ p => if p.val = 0 then 1 / √2 else 1 - 1 / √2 : crossPair.ProdFun) ∧
    crossPair.IsPositiveLaw
      (fun _ p => if p.val = 0 then 1 / √2 else 1 - 1 / √2 : crossPair.ProdFun) ∧
    (crossPair.meanMatrix
      (fun _ p => if p.val = 0 then 1 / √2 else 1 - 1 / √2 : crossPair.ProdFun)).realRadius = 1 ∧
    ∀ yA : ℝ, 0 < yA →
      crossPair.shareScale (fun R p => (crossPair.n R : ℝ) *
          (fun _ p => if p.val = 0 then 1 / √2 else 1 - 1 / √2 : crossPair.ProdFun) R p *
          crossPair.prodChargeFun crossPair.unitCharge ![yA, 1 + yA / √2] R p /
            ![yA, 1 + yA / √2] R) 1 = 1 ∧
      crossPair.shareScale (fun R p => (crossPair.n R : ℝ) *
          (fun _ p => if p.val = 0 then 1 / √2 else 1 - 1 / √2 : crossPair.ProdFun) R p *
          crossPair.prodChargeFun crossPair.unitCharge ![yA, 1 + yA / √2] R p /
            ![yA, 1 + yA / √2] R) 0 = 1 + (1 + √2) / yA := by
  have hs : (0 : ℝ) < √2 := by positivity
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv : 1 / √2 < 1 := by rw [div_lt_one hs]; exact h1
  have hinv0 : 0 < 1 / √2 := one_div_pos.2 hs
  have hA : crossPair.meanMatrix
      (fun _ p => if p.val = 0 then 1 / √2 else 1 - 1 / √2 : crossPair.ProdFun) 0 1 *
      crossPair.meanMatrix
      (fun _ p => if p.val = 0 then 1 / √2 else 1 - 1 / √2 : crossPair.ProdFun) 1 0 = 1 := by
    simp [meanMatrix_apply]
    field_simp
    linear_combination (-1 : ℝ) * hsq
  refine ⟨fun _ => .step (1 : Fin 2) fun _ hS => absurd rfl hS,
    ⟨fun R p => ?_, fun R => ?_⟩, fun R p => ?_, ?_, fun yA hyA => ⟨?_, ?_⟩⟩
  · beta_reduce
    split <;> linarith
  · change ∑ p : Fin 2, (if p.val = 0 then 1 / √2 else 1 - 1 / √2) = 1
    rw [Fin.sum_univ_two]
    norm_num
  · beta_reduce
    split <;> linarith
  · rw [Matrix.realRadius_antidiag _ (by simp [meanMatrix_apply]) (by simp [meanMatrix_apply])
      (by simp [meanMatrix_apply]) (by simp [meanMatrix_apply]), hA, Real.sqrt_one]
  · rw [shareScale_apply, show crossPair.n _ = 2 from Fintype.card_fin 2]
    simp [Fin.sum_univ_two, Skeleton.unitCharge]
    field_simp
    ring
  · rw [shareScale_apply, show crossPair.n _ = 2 from Fintype.card_fin 2]
    simp [Fin.sum_univ_two, Skeleton.unitCharge]
    field_simp
    linear_combination (-(yA + √2)) * hsq

end LawFamilyWitness

end PricedGrammars
