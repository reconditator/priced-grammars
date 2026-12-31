/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# Witness: the production that references a rule most can gain when that rule is made dearer

When a rule is made dearer, the number of references to it does not decide which productions lose
probability. On `S → ⟨T⟩⟨T⟩ | ⟨T⟩`, `T → t | t'`, let the first production of `S` have own charge
`a`, the second own charge `b`, and `2b < a`, for instance `1000` and `1`. When `T` is made dearer
the solved charge of the first production grows by the smaller factor, and its probability rises, at
every share vector.

## Main definitions

* `ReferenceCountShareGainWitness.skeleton`: the skeleton.

## Main results

* `ReferenceCountShareGainWitness.skeleton_isAdmissibleGrammar`: the skeleton is admissible at
  every positive charge.
* `ReferenceCountShareGainWitness.chart_twoReferences`: the row of `S` in closed form.
* `ReferenceCountShareGainWitness.chart_lt_chart_of_raise`: the production with two references
  gains.

## Modeling decisions

* **The rule `T`** has two terminal productions, so that every rule of the skeleton has two; it is
  made dearer by raising both of their charges.

## Scope

One skeleton, every charge with `2b < a`, and every share vector.

## Tags

charge, growth factor, references, share vector, witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ReferenceCountShareGainWitness

open Skeleton

/-- **The witness skeleton** `S → ⟨T⟩⟨T⟩ | ⟨T⟩`, `T → t | t'`: rule `0` is `S`, rule `1` is `T`; the
first production of `S` references `T` twice, the second once. -/
def skeleton : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ S = 1 then (if p = 0 then 2 else 1) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The multiplicities of the witness skeleton. -/
theorem skeleton_mult (R p S : Fin 2) :
    skeleton.mult R p S = if R = 0 ∧ S = 1 then (if p = 0 then 2 else 1) else 0 := rfl

/-- Every rule of the witness skeleton has two productions. -/
theorem skeleton_n (R : Fin 2) : skeleton.n R = 2 := rfl

/-- Every rule of the witness skeleton is productive. -/
theorem skeleton_productive : skeleton.Productive := by
  have h1 : skeleton.IsProductive 1 :=
    .step (0 : Fin 2) fun S h => absurd (by rw [skeleton_mult]; simp) h
  intro R
  fin_cases R
  · refine .step (0 : Fin 2) fun S h => ?_
    fin_cases S
    · exact absurd (by decide) h
    · exact h1
  · exact h1

/-- **The witness skeleton is admissible** at the start `S` and every positive charge. -/
theorem skeleton_isAdmissibleGrammar {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) :
    skeleton.IsAdmissibleGrammar 0 γ := by
  refine ⟨fun R => ?_, skeleton_productive, fun R _ p => hγ R p⟩
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (show Fin 2 from 0) trivial
      (by decide)

/-- **The row of `S` in closed form**: the entry of the production with two references, with `t` the
solved charge of `T`. Here the grammar is the witness skeleton, the charge is positive and the
shares are a share vector. -/
theorem chart_twoReferences {γ m : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ)
    (hm : skeleton.IsShareVector m) :
    0 < skeleton.chargedLfp γ m 1 ∧
      skeleton.chargedLfp γ m 1 =
        2 / (m 1 (0 : Fin 2) / γ 1 (0 : Fin 2) + m 1 (1 : Fin 2) / γ 1 (1 : Fin 2)) ∧
      skeleton.chart γ m 0 (0 : Fin 2) =
        m 0 (0 : Fin 2) * (γ 0 (1 : Fin 2) + skeleton.chargedLfp γ m 1) /
          (m 0 (0 : Fin 2) * (γ 0 (1 : Fin 2) + skeleton.chargedLfp γ m 1) +
            m 0 (1 : Fin 2) * (γ 0 (0 : Fin 2) + 2 * skeleton.chargedLfp γ m 1)) := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 skeleton_productive
  set Γ := skeleton.chargedLfp γ m with hΓ
  have hm0 : (0 : ℝ) < m 0 (0 : Fin 2) := hm.1 _ _
  have hm1 : (0 : ℝ) < m 0 (1 : Fin 2) := hm.1 _ _
  have hm2 : (0 : ℝ) < m 1 (0 : Fin 2) := hm.1 _ _
  have hm3 : (0 : ℝ) < m 1 (1 : Fin 2) := hm.1 _ _
  have hg0 : (0 : ℝ) < γ 0 (0 : Fin 2) := hγ _ _
  have hg1 : (0 : ℝ) < γ 0 (1 : Fin 2) := hγ _ _
  have hg2 : (0 : ℝ) < γ 1 (0 : Fin 2) := hγ _ _
  have hg3 : (0 : ℝ) < γ 1 (1 : Fin 2) := hγ _ _
  have e1 : ∀ p : Fin 2, skeleton.prodCharge γ Γ (R := 1) p = γ 1 p := fun p => by
    simp [prodCharge, skeleton_mult]
  have e0 : skeleton.prodCharge γ Γ (R := 0) (0 : Fin 2) = γ 0 (0 : Fin 2) + 2 * Γ 1 := by
    simp [prodCharge, skeleton_mult]
  have e0' : skeleton.prodCharge γ Γ (R := 0) (1 : Fin 2) = γ 0 (1 : Fin 2) + Γ 1 := by
    simp [prodCharge, skeleton_mult]
  have h1 : Γ 1 = 2 / (m 1 (0 : Fin 2) / γ 1 (0 : Fin 2) + m 1 (1 : Fin 2) / γ 1 (1 : Fin 2)) := by
    have h := hfix.2 1
    change (2 : ℕ) / ∑ p : Fin 2, m 1 p * (skeleton.prodCharge γ Γ (R := 1) p)⁻¹ = Γ 1 at h
    rw [Fin.sum_univ_two, e1, e1] at h
    rw [← h, div_eq_mul_inv (m 1 (0 : Fin 2)), div_eq_mul_inv (m 1 (1 : Fin 2))]
    norm_num
  have ht : 0 < Γ 1 := by
    rw [h1]
    positivity
  refine ⟨ht, h1, ?_⟩
  have h0 := hfix.2 0
  change (2 : ℕ) / ∑ p : Fin 2, m 0 p * (skeleton.prodCharge γ Γ (R := 0) p)⁻¹ = Γ 0 at h0
  rw [Fin.sum_univ_two, e0, e0'] at h0
  change m 0 (0 : Fin 2) * Γ 0 / ((2 : ℕ) * skeleton.prodCharge γ Γ (R := 0) (0 : Fin 2)) = _
  rw [e0, ← h0]
  generalize Γ 1 = t at ht
  generalize m 0 (0 : Fin 2) = x at hm0
  generalize m 0 (1 : Fin 2) = y at hm1
  generalize γ 0 (0 : Fin 2) = a at hg0
  generalize γ 0 (1 : Fin 2) = b at hg1
  push_cast
  field_simp

/-- **The production with the most references gains.** Let the own charge of `S → ⟨T⟩⟨T⟩` exceed
twice the own charge of `S → ⟨T⟩`. On the witness skeleton at positive charges, when both charges of
`T` are raised and those of `S` are kept, the probability of `S → ⟨T⟩⟨T⟩` rises, at every share
vector. So the production that references `T` most need not be the one that loses when `T` is made
dearer. -/
theorem chart_lt_chart_of_raise {γ γ' m : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ)
    (hγ' : skeleton.IsPositiveCharge γ') (hm : skeleton.IsShareVector m)
    (hS : γ' 0 = γ 0) (hT : ∀ p, γ 1 p < γ' 1 p)
    (hab : 2 * γ 0 (1 : Fin 2) < γ 0 (0 : Fin 2)) :
    skeleton.chart γ m 0 (0 : Fin 2) < skeleton.chart γ' m 0 (0 : Fin 2) := by
  obtain ⟨ht, h1, h0⟩ := chart_twoReferences hγ hm
  obtain ⟨ht', h1', h0'⟩ := chart_twoReferences hγ' hm
  have hm0 : (0 : ℝ) < m 0 (0 : Fin 2) := hm.1 _ _
  have hm1 : (0 : ℝ) < m 0 (1 : Fin 2) := hm.1 _ _
  have hm2 : (0 : ℝ) < m 1 (0 : Fin 2) := hm.1 _ _
  have hm3 : (0 : ℝ) < m 1 (1 : Fin 2) := hm.1 _ _
  have hg0 : (0 : ℝ) < γ 0 (0 : Fin 2) := hγ _ _
  have hg1 : (0 : ℝ) < γ 0 (1 : Fin 2) := hγ _ _
  have hg2 : (0 : ℝ) < γ 1 (0 : Fin 2) := hγ _ _
  have hg3 : (0 : ℝ) < γ 1 (1 : Fin 2) := hγ _ _
  have hg2' : (0 : ℝ) < γ' 1 (0 : Fin 2) := hγ' _ _
  have hg3' : (0 : ℝ) < γ' 1 (1 : Fin 2) := hγ' _ _
  have hlt : skeleton.chargedLfp γ m 1 < skeleton.chargedLfp γ' m 1 := by
    rw [h1, h1']
    refine div_lt_div_of_pos_left two_pos (by positivity) (add_lt_add ?_ ?_)
    · exact div_lt_div_of_pos_left hm2 hg2 (hT _)
    · exact div_lt_div_of_pos_left hm3 hg3 (hT _)
  rw [h0, h0', hS]
  generalize skeleton.chargedLfp γ m 1 = t at ht hlt
  generalize skeleton.chargedLfp γ' m 1 = t' at ht' hlt
  generalize m 0 (0 : Fin 2) = x at hm0
  generalize m 0 (1 : Fin 2) = y at hm1
  generalize γ 0 (0 : Fin 2) = a at hg0 hab
  generalize γ 0 (1 : Fin 2) = b at hg1 hab
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h2 : 0 < x * y * ((t' - t) * (a - 2 * b)) :=
    mul_pos (mul_pos hm0 hm1) (mul_pos (sub_pos.2 hlt) (sub_pos.2 hab))
  nlinarith

end ReferenceCountShareGainWitness

end PricedGrammars
