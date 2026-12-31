/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.BottleneckCharge
public import PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Census.BottleneckBounds
import PricedGrammars.DerivationLaw.Census.CheapestDerivations

/-!
# Witnesses for the bottleneck charge

Two hand-built grammars show what the bottleneck charge does and does not do.

The loop with an exit `A → ⟨A⟩ | a`, at the charges `1` on the stay and `5` on the exit, shows
that the min–max system has more solutions than the bottleneck charge: every constant in `[1, 5]`
solves it, while `bt(A) = 5`, the greatest solution.

The skeleton `S → ⟨A⟩ | b`, `A → c` with exponents `a(S → ⟨A⟩) = a(A → c) = 2`, `a(S → b) = 3`
separates the dearest step from the total: `S → ⟨A⟩` has the smaller dearest step (`2` against
`3`) and the larger total (`4` against `3`). At the charges `e^{θa}` and equal shares the pricing
output gives `S → ⟨A⟩` the row `1/(1 + 2e^{−θ})`, which tends to `1`, while the maximum-entropy
rows at the charge `a` give `S → b` the row `1/(1 + e^{−θ})`, which also tends to `1`.

## Main definitions

* `BottleneckWitness.loopExit`, `BottleneckWitness.loopExitCharge` — the loop with an exit and
  its charges `(1, 5)`.
* `BottleneckWitness.stepTotal`, `BottleneckWitness.stepTotalExponents` — the step-or-total
  skeleton and its exponents.
* `BottleneckWitness.refS`, `BottleneckWitness.exitS`, `BottleneckWitness.termA` — its three
  productions.

## Main results

* `BottleneckWitness.loopExit_witness` — on the loop with an exit at the charges `(1, 5)`, every
  constant `y ∈ [1, 5]` solves the min–max system and `bt(A) = 5`.
* `BottleneckWitness.stepTotal_witness` — on the step-or-total skeleton: the dearest steps through
  the productions of `S` are `2` and `3`; `S → b` is the one cheapest production; at every real
  `θ`, `P_{e^{θa},𝟙}(S → ⟨A⟩ | S) = 1/(1 + 2e^{−θ})` and `Q_θ(S → b | S) = 1/(1 + e^{−θ})`; both
  tend to `1`.

## Modeling decisions

* The loop with an exit has one rule and productions `Bool`, `true` the exit and `false` the
  stay. The step-or-total skeleton has rules `Fin 2` (`S = 0`, `A = 1`) and productions
  `Fin (![2, 1] R)`; production `0` of `S` references `A` once.
* The pricing output at equal shares is computed through the unique nonnegative fixed point,
  `Γ̄(A) = e^{2θ}` and `Γ̄(S) = 2/((2e^{2θ})⁻¹ + e^{−3θ})`; the maximum-entropy row through the
  census `Z(A) = e^{−2θ}`, `Z(S) = e^{−4θ} + e^{−3θ}`.

## Scope

Witness grammars only: each statement is about the one grammar it names, at the stated charges.

## Tags

witness, bottleneck charge, minimax, maximum entropy
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace PricedGrammars

namespace BottleneckWitness

open Skeleton

/-! ### A loop with an exit: the least solution can be smaller -/

/-- **The loop with an exit** `A → ⟨A⟩ | a`, one rule: production `true` is the exit, `false`
the stay, which references `A` once. -/
def loopExit : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 0 else 1
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The charges `(1, 5)`** on the loop with an exit: `1` on the stay, `5` on the exit. -/
noncomputable def loopExitCharge : loopExit.ProdFun :=
  fun (_ : Unit) (p : Bool) => if p then 5 else 1

/-- **The least solution of the min–max system can be smaller than the bottleneck charge.** On
`A → ⟨A⟩ | a` at the charges `(1, 5)`, every constant `y ∈ [1, 5]` solves the min–max system,
while `bt(A) = 5`. -/
theorem loopExit_witness :
    (∀ y ∈ Set.Icc (1 : EReal) 5, (fun _ : Unit => y) ∈ {y' : Unit → EReal | ∀ R,
      y' R = ⨅ p : loopExit.Production R, (loopExitCharge R p : EReal) ⊔
        ⨆ S, ⨆ (_ : loopExit.mult R p S ≠ 0), y' S}) ∧
    loopExit.bottleneckCharge loopExitCharge () = 5 := by
  refine ⟨fun y hy R => ?_, ?_⟩
  · simp only [loopExit, loopExitCharge, iInf_bool_eq]
    simp only [if_true, Bool.false_eq_true, if_false, ne_eq, not_true_eq_false, one_ne_zero,
      not_false_eq_true, iSup_false, ciSup_const, sup_bot_eq]
    rw [max_eq_right (by exact_mod_cast hy.1), min_eq_right (by exact_mod_cast hy.2)]
  · refine le_antisymm ?_ ?_
    · rw [bottleneckCharge_eq_iInf_prodBottleneckCharge _]
      refine iInf_le_of_le true (sup_le ?_ (iSup₂_le fun S h => absurd rfl h))
      simp only [loopExitCharge, if_true]
      exact le_of_eq (by norm_cast)
    · refine le_bottleneckCharge_of_le loopExitCharge (fun _ => 5) (fun R => ?_) ()
      simp only [loopExit, loopExitCharge, iInf_bool_eq]
      simp only [if_true, Bool.false_eq_true, if_false, ne_eq, not_true_eq_false, one_ne_zero,
        not_false_eq_true, iSup_false, ciSup_const, sup_bot_eq]
      exact le_min (le_of_eq (by norm_cast)) le_sup_right

/-! ### The dearest step against the total -/

/-- **The step-or-total skeleton** `S → ⟨A⟩ | b`, `A → c` on `Fin 2` (`S = 0`, `A = 1`): the
productions of `S` are `0` (`⟨A⟩`) and `1` (`b`), `A` has the one terminal production `0`. -/
def stepTotal : Skeleton (Fin 2) where
  Production R := Fin (![2, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if R = 0 ∧ p.val = 0 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The exponents** on the step-or-total skeleton: `a(S → ⟨A⟩) = 2`, `a(A → c) = 2`,
`a(S → b) = 3`. -/
noncomputable def stepTotalExponents : stepTotal.ProdFun :=
  fun R p => if R = 0 ∧ p.val = 1 then 3 else 2

/-- The references of the step-or-total skeleton: only `S → ⟨A⟩` references `A`, once. -/
@[simp]
theorem stepTotal_mult (R : Fin 2) (p : stepTotal.Production R) (S : Fin 2) :
    stepTotal.mult R p S = if R = 0 ∧ p.val = 0 ∧ S = 1 then 1 else 0 := rfl

/-- The step-or-total skeleton is productive. -/
theorem stepTotal_productive : stepTotal.Productive := by
  intro R
  fin_cases R
  · exact .step (⟨1, by decide⟩ : Fin 2) fun S h => absurd (by simp [stepTotal]) h
  · exact .step (⟨0, by decide⟩ : Fin 1) fun S h => absurd (by simp [stepTotal]) h

/-- The exponents on the step-or-total skeleton are positive. -/
theorem stepTotalExponents_pos (R : Fin 2) (p : stepTotal.Production R) :
    0 < stepTotalExponents R p := by
  simp only [stepTotalExponents]
  split_ifs <;> norm_num

/-- The bottleneck charge of `A` is `2`. Here the charge is given by the exponents
`a(S → ⟨A⟩) = a(A → c) = 2`, `a(S → b) = 3` on the step-or-total skeleton. -/
theorem bottleneckCharge_stepTotal_one :
    stepTotal.bottleneckCharge stepTotalExponents 1 = 2 := by
  have : Nonempty (stepTotal.Production 1) := ⟨(⟨0, by decide⟩ : Fin 1)⟩
  rw [bottleneckCharge_eq_iInf_prodBottleneckCharge _]
  refine le_antisymm (iInf_le_of_le (⟨0, by decide⟩ : Fin 1) (sup_le ?_ (iSup₂_le fun S h =>
    absurd (by simp [stepTotal]) h))) (le_iInf fun p => le_sup_of_le_left ?_)
  · simp only [stepTotalExponents]
    exact le_of_eq (by norm_cast)
  · simp only [stepTotalExponents]
    exact le_of_eq (by norm_cast)

/-- The bottleneck charges through the productions of `S`: `2` through `S → ⟨A⟩`, `3` through
`S → b`. Here the charge is given by the exponents `a(S → ⟨A⟩) = a(A → c) = 2`, `a(S → b) = 3` on
the step-or-total skeleton. -/
theorem prodBottleneckCharge_stepTotal (p : stepTotal.Production 0) :
    stepTotal.prodBottleneckCharge stepTotalExponents p = if p.val = 0 then 2 else 3 := by
  obtain ⟨k, hk⟩ := p
  have hk' : k < 2 := hk
  interval_cases k
  · simp only [prodBottleneckCharge, if_true]
    refine le_antisymm (sup_le ?_ (iSup₂_le fun S h => ?_)) (le_sup_of_le_left ?_)
    · simp only [stepTotalExponents]
      exact le_of_eq (by norm_cast)
    · have hS : S = 1 := by
        by_contra hS
        exact h (by simp [stepTotal, hS])
      subst hS
      rw [bottleneckCharge_stepTotal_one]
    · simp only [stepTotalExponents]
      exact le_of_eq (by norm_cast)
  · simp only [prodBottleneckCharge, one_ne_zero, if_false]
    refine le_antisymm (sup_le ?_ (iSup₂_le fun S h => absurd (by simp [stepTotal]) h))
      (le_sup_of_le_left ?_)
    · simp only [stepTotalExponents]
      exact le_of_eq (by norm_cast)
    · simp only [stepTotalExponents]
      exact le_of_eq (by norm_cast)

/-- A production of `S` on the step-or-total skeleton is `0` or `1`. -/
theorem val_cases (p : stepTotal.Production 0) : p.val = 0 ∨ p.val = 1 := by
  have h : p.val < 2 := p.isLt
  omega

/-- The least accumulated charges: `Γ_min(A) = 2` and `Γ_min(S) = 3`. Here the charge is given by
the exponents `a(S → ⟨A⟩) = a(A → c) = 2`, `a(S → b) = 3` on the step-or-total skeleton. -/
theorem minDerivationCharge_stepTotal :
    stepTotal.minDerivationCharge stepTotalExponents 1 = 2 ∧
      stepTotal.minDerivationCharge stepTotalExponents 0 = 3 := by
  have h1 : stepTotal.minDerivationCharge stepTotalExponents 1 = 2 := by
    obtain ⟨q, hq⟩ := exists_isCheapestProduction stepTotal_productive
      stepTotalExponents_pos 1
    unfold IsCheapestProduction at hq
    rw [hq]
    simp [stepTotalExponents]
  have hle : stepTotal.minDerivationCharge stepTotalExponents 0 ≤ 3 := by
    obtain ⟨p, hp⟩ : ∃ p : stepTotal.Production 0, p.val = 1 := ⟨⟨1, by decide⟩, rfl⟩
    have := minDerivationCharge_le_prodCharge stepTotal_productive stepTotalExponents_pos p
    simpa [stepTotalExponents, hp] using this
  refine ⟨h1, ?_⟩
  obtain ⟨q, hq⟩ := exists_isCheapestProduction stepTotal_productive
    stepTotalExponents_pos 0
  unfold IsCheapestProduction at hq
  rcases val_cases q with h | h
  · simp [stepTotalExponents, h, h1] at hq
    linarith
  · simpa [stepTotalExponents, h] using hq

/-- `S → b` is the one cheapest production of `S`. Here the charge is given by the exponents
`a(S → ⟨A⟩) = a(A → c) = 2`, `a(S → b) = 3` on the step-or-total skeleton. -/
theorem isCheapestProduction_stepTotal_iff (p : stepTotal.Production 0) :
    stepTotal.IsCheapestProduction stepTotalExponents 0 p ↔ p.val = 1 := by
  obtain ⟨h1, h0⟩ := minDerivationCharge_stepTotal
  unfold IsCheapestProduction
  rcases val_cases p with h | h
  · simp [stepTotalExponents, h, h1, h0]
    norm_num
  · simp [stepTotalExponents, h, h0]

/-- The production `S → ⟨A⟩`. -/
def refS : stepTotal.Production 0 := (0 : Fin 2)

/-- The production `S → b`. -/
def exitS : stepTotal.Production 0 := (1 : Fin 2)

/-- The production `A → c`. -/
def termA : stepTotal.Production 1 := (0 : Fin 1)

@[simp] lemma refS_val : refS.val = 0 := rfl

@[simp] lemma exitS_val : exitS.val = 1 := rfl

@[simp] lemma termA_val : termA.val = 0 := rfl

/-- A sum over the productions of `S` on the step-or-total skeleton is the sum of its two terms. -/
lemma sum_production_zero {M : Type*} [AddCommMonoid M] (f : stepTotal.Production 0 → M) :
    ∑ p, f p = f refS + f exitS :=
  Fin.sum_univ_two f

/-- A sum over the productions of `A` on the step-or-total skeleton is its one term. -/
lemma sum_production_one {M : Type*} [AddCommMonoid M] (f : stepTotal.Production 1 → M) :
    ∑ p, f p = f termA :=
  Fin.sum_univ_one f

/-- **The pricing output at equal shares and the charges `e^{θa}`**:
`P(S → ⟨A⟩ | S) = 1/(1 + 2e^{−θ})`, at every real `θ`. Here the exponents are
`a(S → ⟨A⟩) = a(A → c) = 2`, `a(S → b) = 3` on the step-or-total skeleton. -/
theorem chart_stepTotal (θ : ℝ) (p : stepTotal.Production 0) (hp : p.val = 0) :
    stepTotal.chart (fun T q => Real.exp (θ * stepTotalExponents T q)) stepTotal.equalShares 0 p =
      1 / (1 + 2 * Real.exp (-θ)) := by
  set γ : stepTotal.ProdFun := fun T q => Real.exp (θ * stepTotalExponents T q) with hγdef
  set u := Real.exp θ with hu_def
  have hu : 0 < u := Real.exp_pos θ
  have e2 : Real.exp (θ * 2) = u ^ 2 := by
    rw [hu_def, ← Real.exp_nat_mul]; push_cast; ring_nf
  have e3 : Real.exp (θ * 3) = u ^ 3 := by
    rw [hu_def, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hpc0 : ∀ (x : Fin 2 → ℝ) (q : stepTotal.Production 0), q.val = 0 →
      stepTotal.prodCharge γ x q = u ^ 2 + x 1 := by
    intro x q hq
    simp [prodCharge, hq, γ, stepTotalExponents, e2]
  have hpc1 : ∀ (x : Fin 2 → ℝ) (q : stepTotal.Production 0), q.val = 1 →
      stepTotal.prodCharge γ x q = u ^ 3 := by
    intro x q hq
    simp [prodCharge, hq, γ, stepTotalExponents, e3]
  have hpcA : ∀ (x : Fin 2 → ℝ) (q : stepTotal.Production 1),
      stepTotal.prodCharge γ x q = u ^ 2 := by
    intro x q
    simp [prodCharge, γ, stepTotalExponents, e2]
  have hn0 : stepTotal.n 0 = 2 := rfl
  have hn1 : stepTotal.n 1 = 1 := rfl
  set Γ : Fin 2 → ℝ := ![2 / ((2 * u ^ 2)⁻¹ + (u ^ 3)⁻¹), u ^ 2] with hΓ
  have hfix : stepTotal.IsNonnegFixedPoint γ stepTotal.equalShares Γ := by
    refine ⟨fun R => ?_, fun R => ?_⟩
    · fin_cases R
      · simp only [hΓ]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        positivity
      · simp only [hΓ]
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        positivity
    · fin_cases R
      · change stepTotal.chargedPhiAtShares γ stepTotal.equalShares Γ 0 = Γ 0
        rw [chargedPhiAtShares, hn0, sum_production_zero, hpc0 _ _ rfl,
          hpc1 _ _ rfl]
        simp only [equalShares, unitCharge, one_mul, hΓ, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        push_cast
        ring_nf
      · change stepTotal.chargedPhiAtShares γ stepTotal.equalShares Γ 1 = Γ 1
        rw [chargedPhiAtShares, hn1, sum_production_one, hpcA]
        simp only [equalShares, unitCharge, one_mul, hΓ, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        push_cast
        field_simp
  have hsolve : stepTotal.chargedLfp γ stepTotal.equalShares = Γ :=
    ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
      (fun _ _ => Real.exp_pos _) (fun _ _ => one_pos) hfix
  rw [chart_eq, hsolve, pricingOutput_apply, hpc0 _ _ hp, hn0, Real.exp_neg]
  simp only [equalShares, unitCharge, one_mul, hΓ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← hu_def]
  field_simp
  ring

/-- **The maximum-entropy row of the cheapest production**: `Q_θ(S → b | S) = 1/(1 + e^{−θ})`, at
every real `θ`. Here the charge is given by the exponents `a(S → ⟨A⟩) = a(A → c) = 2`,
`a(S → b) = 3` on the step-or-total skeleton. -/
theorem maxEntropyRows_stepTotal (θ : ℝ) (p : stepTotal.Production 0) (hp : p.val = 1) :
    stepTotal.maxEntropyRows stepTotalExponents θ 0 p = 1 / (1 + Real.exp (-θ)) := by
  set ω : stepTotal.ProdFun := fun T q => Real.exp (-(θ * stepTotalExponents T q)) with hωdef
  set v := Real.exp (-θ) with hv_def
  have hv : 0 < v := Real.exp_pos _
  have e2 : Real.exp (-(θ * 2)) = v ^ 2 := by
    rw [hv_def, ← Real.exp_nat_mul]; push_cast; ring_nf
  have e3 : Real.exp (-(θ * 3)) = v ^ 3 := by
    rw [hv_def, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hω : ∀ (R : Fin 2) (q : stepTotal.Production R), 0 ≤ ω R q :=
    fun _ _ => (Real.exp_pos _).le
  have hZ1 : BranchingGap.sizeTransform stepTotal ω 1 1 = ENNReal.ofReal (v ^ 2) := by
    rw [BranchingGap.sizeTransform_node hω 1 _,
      sum_production_one]
    simp [ω, stepTotalExponents, e2]
  have hZ0 : BranchingGap.sizeTransform stepTotal ω 1 0 =
      ENNReal.ofReal (v ^ 2 * v ^ 2 + v ^ 3) := by
    rw [BranchingGap.sizeTransform_node hω 1 _,
      sum_production_zero, Fin.prod_univ_two, Fin.prod_univ_two, hZ1]
    simp only [hωdef, stepTotalExponents, ENNReal.ofReal_one, Fin.isValue, one_mul,
      stepTotal_mult, Matrix.cons_val_zero, refS_val, zero_ne_one, and_false, ↓reduceIte,
      pow_zero, and_self, pow_one, exitS_val, one_ne_zero, and_true, mul_one, e2, e3]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
  rw [maxEntropyRows_eq, namedRows_apply, hZ0, ENNReal.toReal_ofReal (by positivity)]
  simp [hp, stepTotalExponents, e3]
  field_simp
  ring

/-- **The dearest step against the total.** On the step-or-total skeleton `S → ⟨A⟩ | b`, `A → c`
with the exponents `a(S → ⟨A⟩) = 2`, `a(A → c) = 2`, `a(S → b) = 3`: the dearest steps through the
productions of `S` are `2` and `3`, `S → b` is the one cheapest production of `S` (total `3` against
`4`), and at every real `θ` the pricing output at equal shares gives `S → ⟨A⟩` the row `1/(1 +
2e^{−θ}) → 1`, while the maximum-entropy row of `S → b` is `1/(1 + e^{−θ}) → 1`. -/
theorem stepTotal_witness :
    (∀ p : stepTotal.Production 0,
      stepTotal.prodBottleneckCharge stepTotalExponents p = if p.val = 0 then 2 else 3) ∧
    (∀ p : stepTotal.Production 0,
      stepTotal.IsCheapestProduction stepTotalExponents 0 p ↔ p.val = 1) ∧
    (∀ (θ : ℝ) (p : stepTotal.Production 0), p.val = 0 →
      stepTotal.chart (fun T q => Real.exp (θ * stepTotalExponents T q))
        stepTotal.equalShares 0 p = 1 / (1 + 2 * Real.exp (-θ))) ∧
    (∀ (θ : ℝ) (p : stepTotal.Production 0), p.val = 1 →
      stepTotal.maxEntropyRows stepTotalExponents θ 0 p = 1 / (1 + Real.exp (-θ))) ∧
    Tendsto (fun θ : ℝ => 1 / (1 + 2 * Real.exp (-θ))) atTop (𝓝 1) ∧
    Tendsto (fun θ : ℝ => 1 / (1 + Real.exp (-θ))) atTop (𝓝 1) := by
  refine ⟨prodBottleneckCharge_stepTotal, isCheapestProduction_stepTotal_iff, chart_stepTotal,
    maxEntropyRows_stepTotal, ?_, ?_⟩
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
    simpa using h.inv₀ (by norm_num)
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).add Real.tendsto_exp_neg_atTop_nhds_zero
    simpa using h.inv₀ (by norm_num)

end BottleneckWitness

end PricedGrammars
