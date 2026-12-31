/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# Witness: a supersolution that the pricing output raises

On `R → ⟨A⟩ | b`, `A → a | c` at the unit charge and equal shares the solved charges are `4/3` at
`R` and `1` at `A`. The state `y = (2, 100)` is a supersolution of the pricing equation, yet one
step of the pricing output from `R`, read at `y`, costs `103/3`, more than `y(R) = 2`. So a
supersolution need not be one for the affine equation of the pricing output.

## Main definitions

* `SupersolutionWitness.twoRules` — the skeleton, with `R = 0` and `A = 1`.

## Main results

* `SupersolutionWitness.chargedLfp_twoRules` — the solved charges `(4/3, 1)`.
* `SupersolutionWitness.pricingOutput_raises_supersolution` — `y = (2, 100)` is a supersolution, and
  `Σ_p P(p|R)·γ_y(p) = 103/3` for the pricing output `P`.

## Modeling decisions

* The charge and the shares are the constant `1`; the shares are a share vector.
* The first production of each rule is the one written first.

## Scope

* One grammar, one charge, one share vector and one state.

## Tags

witness, supersolution, pricing output, solved charge
-/

@[expose] public section

namespace PricedGrammars

namespace SupersolutionWitness

open Skeleton

/-- The skeleton `R → ⟨A⟩ | b`, `A → a | c`, with `R = 0` and `A = 1`. -/
def twoRules : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ p = 0 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

theorem prodCharge_twoRules (y : Fin 2 → ℝ) (R p : Fin 2) :
    twoRules.prodCharge (R := R) (fun _ _ => 1) y p = 1 + if R = 0 ∧ p = 0 then y 1 else 0 := by
  change 1 + ∑ S : Fin 2, ((if R = 0 ∧ p = 0 ∧ S = 1 then 1 else 0 : ℕ) : ℝ) * y S = _
  rw [Fin.sum_univ_two]
  by_cases h : R = 0 ∧ p = 0 <;> simp [h]

theorem chargedPhiAtShares_twoRules (y : Fin 2 → ℝ) :
    twoRules.chargedPhiAtShares (fun _ _ => 1) (fun _ _ => 1) y =
      ![2 / ((1 + y 1)⁻¹ + 1), 1] := by
  funext R
  rw [chargedPhiAtShares_apply]
  change ((Fintype.card (Fin 2) : ℕ) : ℝ) / ∑ p : Fin 2, _ = _
  rw [Fin.sum_univ_two, prodCharge_twoRules, prodCharge_twoRules]
  fin_cases R <;> norm_num

/-- **The solved charges** of `R → ⟨A⟩ | b`, `A → a | c` at the unit charge and equal shares are
`4/3` at `R` and `1` at `A`. -/
theorem chargedLfp_twoRules :
    twoRules.chargedLfp (fun _ _ => 1) (fun _ _ => 1) = ![4 / 3, 1] := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _ _ => one_pos)
    (fun _ _ => one_pos) ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R <;> norm_num
  · rw [chargedPhiAtShares_twoRules]
    fin_cases R <;> norm_num

/-- **A supersolution the pricing output raises.** On `R → ⟨A⟩ | b`, `A → a | c` at the unit charge
and equal shares, `y = (2, 100)` is a supersolution, and one step of the pricing output from `R`
costs `Σ_p P(p|R)·γ_y(p) = 103/3`, above `y(R) = 2`. -/
theorem pricingOutput_raises_supersolution :
    twoRules.IsShareVector (fun _ _ => 1) ∧
      twoRules.IsSupersolution (fun _ _ => 1) (fun _ _ => 1) ![2, 100] ∧
      ∑ p, twoRules.pricingOutput (fun _ _ => 1) (fun _ _ => 1)
          (twoRules.chargedLfp (fun _ _ => 1) (fun _ _ => 1)) 0 p *
        twoRules.prodCharge (fun _ _ => 1) ![2, 100] p = 103 / 3 := by
  refine ⟨⟨fun _ _ => one_pos, fun R => ?_⟩, ⟨fun R => ?_, fun R => ?_⟩, ?_⟩
  · simp [Skeleton.n]
  · fin_cases R <;> norm_num
  · rw [chargedPhiAtShares_twoRules]
    fin_cases R <;> norm_num
  · rw [chargedLfp_twoRules]
    simp only [pricingOutput_apply]
    change ∑ p : Fin 2, _ = _
    rw [Fin.sum_univ_two, prodCharge_twoRules, prodCharge_twoRules, prodCharge_twoRules,
      prodCharge_twoRules, show twoRules.n 0 = 2 from rfl]
    norm_num

end SupersolutionWitness

end PricedGrammars
