/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.Diversity.DiversityBaseClosedForm
import PricedGrammars.Diversity.DiversityLevelFairness
import PricedGrammars.Diversity.DiversityLevelFairnessWitness
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket

/-!
# A witness: two kinds of stay with one factor keep level fairness

A single-rule component whose stays are of two kinds — stays that keep one occurrence in the
component and leave one below it, and stays that keep two occurrences in the component — computed
exactly at the Diversity base. On
`A → ⟨A⟩⟨T⟩ | ⟨A⟩⟨T⟩ | ⟨A⟩⟨A⟩ | ⟨A⟩⟨A⟩ | ⟨A⟩⟨A⟩ | ⟨U⟩`, `T → t₁ | … | t₁₀`, `U → u₁ | u₂`
the two kinds have the same stay factor `1/64`, so the derivations from `A` with a given number
of stays are equiprobable at the base, for every number of stays.

It attains the equal-factor case of the level-fairness criterion
`Skeleton.diversityBase_levelFair_iff` with stays of two kinds.

## Main definitions

* `TwoKindStayWitness.skeleton` — the three-rule skeleton above (rule `0` is `A`, rule `1` is
  `T`, rule `2` is `U`; the productions of `A` are numbered in the order written).

## Main results

* `TwoKindStayWitness.component_eq`, `TwoKindStayWitness.isAcyclicStrictlyBelow` — `C(A) = {A}`
  with nothing cyclic strictly below.
* `TwoKindStayWitness.diversityCharge_zero` — the Diversity charge of `A` is `1/10` on the mixed
  stays, `1` on the branching stays and `1/2` on the exit.
* `TwoKindStayWitness.solvedCharge_zero` — `Γ̄_D(A) = 3/2`, the positive root of the
  harmonic-mean equation `6/Γ̄ = 2/(1/10 + Γ̄) + 3/(1 + 2Γ̄) + 2`.
* `TwoKindStayWitness.rows_zero` — the base row of `A` is `(5/32, 5/32, 1/16, 1/16, 1/16, 1/2)`.
* `TwoKindStayWitness.stayFactor_zero` — every stay `s` of `A` has the factor
  `(Γ̄_D(A)/n_A)^{k_s}·e^{−g(s)} = 1/64`.
* `TwoKindStayWitness.prob_eq` — every derivation from `A` with `j` stays has base probability
  `(1/4)·(1/64)^j`.

## Modeling decisions

* **Pricing coordinates only.** Everything is read off the Diversity base: the Diversity field
  and charge, the base solved charges, and the base rows as the output of the pricing at equal
  shares.
* **The stay factor** of a stay `s` is `(Γ̄_D(A)/n_A)^{k_s}·e^{−g(s)}`, with `k_s` the in-component
  multiplicity (`Condensation.stayMult`) and `g` the stay gain at the base; the probability clause
  comes from the factorisation `Skeleton.diversityBase_prob_eq_mul_prod_stayFactor`.
* **Stays are counted** by `Skeleton.stayCount`, once per application inside the component.

## Scope

This is one concrete skeleton, a labelled witness: it shows that stays of different kinds can
share a factor, so the equal-factor condition of level fairness does not require a single kind of
stay. Nothing here is claimed for other skeletons or other pricings.
## Tags

witness, Diversity base, level fairness, stay factor
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace TwoKindStayWitness

open Skeleton

/-- The skeleton `A → ⟨A⟩⟨T⟩ | ⟨A⟩⟨T⟩ | ⟨A⟩⟨A⟩ | ⟨A⟩⟨A⟩ | ⟨A⟩⟨A⟩ | ⟨U⟩`, `T → t₁ | … | t₁₀`,
`U → u₁ | u₂`: rule `0` is `A` (productions `0`, `1` the mixed stays, `2`, `3`, `4` the branching
stays, `5` the exit), rule `1` is `T`, rule `2` is `U`. -/
abbrev skeleton : Skeleton (Fin 3) where
  Production := fun R => Fin (if R = 0 then 6 else if R = 1 then 10 else 2)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if R = 0 then
      (if p.val < 2 then (if S = 0 ∨ S = 1 then 1 else 0)
        else if p.val < 5 then (if S = 0 then 2 else 0)
        else (if S = 2 then 1 else 0))
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The witness skeleton is productive. -/
theorem productive : skeleton.Productive := by
  have h12 : ∀ R : Fin 3, R ≠ 0 → skeleton.IsProductive R := fun R hR =>
    .step ⟨0, by fin_cases R <;> simp_all⟩ fun _ h => absurd (if_neg hR) h
  intro R
  by_cases hR : R = 0
  · subst hR
    refine .step (5 : Fin 6) fun T _ => h12 T ?_
    rintro rfl
    simp_all
  · exact h12 R hR

/-- Rules `1` and `2` of the witness skeleton reach nothing. -/
theorem not_reach {S : Fin 3} (hS : S ≠ 0) (T : Fin 3) :
    ¬ Condensation.ReachByStep skeleton S T := by
  suffices h : ∀ S T, Condensation.ReachByStep skeleton S T → S = 0 from fun h1 => hS (h S T h1)
  intro S T h
  induction h with
  | single h =>
    obtain ⟨p, hp⟩ := h
    by_contra hS'
    exact hp (if_neg hS')
  | tail _ _ ih => exact ih

/-- The component of every rule of the witness skeleton is the rule alone. -/
theorem component_eq (R : Fin 3) : Condensation.component skeleton R = {R} := by
  ext S
  rw [Condensation.mem_component_iff, Finset.mem_singleton]
  refine ⟨fun h => h.elim id fun ⟨hRS, hSR⟩ => ?_, Or.inl⟩
  by_cases hR : R = 0
  · by_cases hS : S = 0
    · rw [hR, hS]
    · exact absurd hSR (not_reach hS R)
  · exact absurd hRS (not_reach hR S)

/-- Nothing cyclic lies strictly below rule `0` of the witness skeleton. -/
theorem isAcyclicStrictlyBelow : Condensation.IsAcyclicStrictlyBelow skeleton 0 := by
  intro S hS
  have h := hS.2
  rw [component_eq, Finset.mem_singleton] at h
  exact ⟨component_eq S, fun ⟨_, hp⟩ => hp (if_neg h)⟩

/-- The Diversity fields of the terminal rules of the witness skeleton: `eff_D(T) = 10`,
`eff_D(U) = 2`. -/
theorem field : skeleton.diversityExportVector 1 = 10 ∧ skeleton.diversityExportVector 2 = 2 := by
  constructor
  · rw [skeleton.diversityExportVector_eq_n_of_forall_mult_eq_zero productive
      fun _ _ => if_neg (by decide)]
    simp [Skeleton.n]
  · rw [skeleton.diversityExportVector_eq_n_of_forall_mult_eq_zero productive
      fun _ _ => if_neg (by decide)]
    simp [Skeleton.n]

/-- The charges of rule `0` of the witness skeleton at any field `eff`: `1/eff(T)` on the mixed
stays, `1` on the branching stays and `1/eff(U)` on the exit. -/
theorem charge_zero (pool : Fin 3 → ℝ) (p : skeleton.Production 0) :
    Condensation.charge skeleton pool 0 p =
      if p.val < 2 then (pool 1)⁻¹ else if p.val < 5 then 1 else (pool 2)⁻¹ := by
  have he : Finset.univ.filter (fun S : Fin 3 => S ∉ Condensation.component skeleton 0) = {1, 2}
      := by
    rw [component_eq]; decide
  rw [Condensation.charge, Condensation.below, he, Finset.prod_pair (by decide)]
  fin_cases p <;> simp

/-- **The Diversity charges of rule `0`** of the witness skeleton: `1/10` on the mixed stays, `1` on
the branching stays, `1/2` on the exit. -/
theorem diversityCharge_zero (p : skeleton.Production 0) :
    skeleton.diversityCharge 0 p =
      if p.val < 2 then 1 / 10 else if p.val < 5 then 1 else 1 / 2 := by
  rw [diversityCharge_eq, charge_zero, field.1, field.2]
  norm_num

/-- The solved charges through the productions of rule `0` at the Diversity base of the witness
skeleton: `1/10 + Γ̄_D(A)` on the mixed stays, `1 + 2Γ̄_D(A)` on the branching stays and `1/2` on
the exit. -/
theorem prodSolvedCharge_zero (p : skeleton.Production 0) :
    skeleton.diversityBase.prodSolvedCharge 0 p =
      if p.val < 2 then 1 / 10 + skeleton.diversityBase.solvedCharge 0
      else if p.val < 5 then 1 + 2 * skeleton.diversityBase.solvedCharge 0 else 1 / 2 := by
  have hc := diversityCharge_zero p
  rw [diversityCharge_eq] at hc
  simp only [diversityBase_prodSolvedCharge, diversityBase_solvedCharge,
    diversityProdCharge_eq_charge_add_inSum, diversityInSum_apply, component_eq,
    Finset.sum_singleton, hc]
  fin_cases p <;> norm_num

/-- **The solved charge of rule `0` at the Diversity base of the witness skeleton is `3/2`**: the
positive root of `6/Γ̄ = 2/(1/10 + Γ̄) + 3/(1 + 2Γ̄) + 2`. -/
theorem solvedCharge_zero : skeleton.diversityBase.solvedCharge 0 = 3 / 2 := by
  have h := skeleton.diversityBase_solvedCharge_mul_sum_inv productive 0
  have hΓ := (skeleton.diversityChargedLfp_isNonnegFixedPoint_and_pos productive
    skeleton.diversityExportVector_pos skeleton.isShareVector_equalShares.1).2 0
  rw [← diversityBase_solvedCharge] at hΓ
  change _ * ∑ p : Fin 6, _ = _ at h
  simp only [Fin.sum_univ_six] at h
  simp only [prodSolvedCharge_zero] at h
  have hn : (skeleton.n 0 : ℝ) = 6 := by simp [Skeleton.n]
  rw [hn] at h
  set Γ := skeleton.diversityBase.solvedCharge 0
  norm_num at h
  have e : (2 * Γ - 3) * (20 * Γ ^ 2 + 17 * Γ + 2) = 0 := by
    field_simp at h
    nlinarith
  rcases mul_eq_zero.mp e with e | e
  · linarith
  · nlinarith

/-- **The row of rule `0` at the Diversity base of the witness skeleton**: `5/32` on each mixed
stay, `1/16` on each branching stay and `1/2` on the exit. -/
theorem rows_zero (p : skeleton.Production 0) :
    skeleton.diversityBase.rows 0 p =
      if p.val < 2 then 5 / 32 else if p.val < 5 then 1 / 16 else 1 / 2 := by
  have hn : (skeleton.n 0 : ℝ) = 6 := by simp [Skeleton.n]
  have hr : skeleton.diversityBase.rows 0 p = skeleton.diversityBase.solvedCharge 0 /
      (6 * skeleton.diversityBase.prodSolvedCharge 0 p) := by
    rw [diversityBase_rows, diversityRows_apply, hn]
    change 1 * _ / _ = _
    rw [one_mul]
    rfl
  rw [hr, prodSolvedCharge_zero, solvedCharge_zero]
  fin_cases p <;> norm_num

/-- The in-component multiplicity of the productions of rule `0` of the witness skeleton: `1` on the
mixed stays, `2` on the branching stays, `0` on the exit. -/
theorem stayMult_zero (p : skeleton.Production 0) :
    Condensation.stayMult skeleton 0 p = if p.val < 2 then 1 else if p.val < 5 then 2 else 0 := by
  rw [Condensation.stayMult, component_eq, Finset.sum_singleton]
  fin_cases p <;> simp

/-- **Both kinds of stay have the factor `1/64`**: `(Γ̄_D(A)/n_A)^{k_s}·e^{−g(s)} = 1/64` at every
stay `s` of rule `0`, `k_s` its in-component multiplicity and `g` the stay gain at the Diversity
base, `Γ̄_D(A)` the solved charge of rule `0` there and `n_A = 6` its number of productions. Here
the grammar is the witness skeleton. -/
theorem stayFactor_zero (p : skeleton.Production 0) (hp : Condensation.IsStay skeleton 0 p) :
    (skeleton.diversityBase.solvedCharge 0 / skeleton.n 0) ^ Condensation.stayMult skeleton 0 p *
      Real.exp (-skeleton.stayGain skeleton.diversityExportVector skeleton.equalShares 0 p) =
        1 / 64 := by
  have hn : (skeleton.n 0 : ℝ) = 6 := by simp [Skeleton.n]
  have hu := (skeleton.diversityBase_rows_mul_charge productive 0 p).2
  rw [rows_zero, diversityCharge_zero, solvedCharge_zero, hn] at hu
  have hk := (Condensation.isStay_iff_stayMult_pos skeleton 0 p).mp hp
  rw [stayMult_zero] at hk ⊢
  rw [solvedCharge_zero, hn]
  set e := Real.exp (-skeleton.stayGain skeleton.diversityExportVector skeleton.equalShares 0 p)
  fin_cases p <;> simp at hk hu ⊢ <;> linarith

/-- **Every derivation from rule `0` with `j` stays in the witness skeleton has Diversity base
probability `(1/4)·(1/64)^j`.** -/
theorem prob_eq (j : ℕ) (τ : skeleton.Derivation 0) (hj : skeleton.stayCount τ = j) :
    τ.prob skeleton.diversityBase.rows = 1 / 4 * (1 / 64) ^ j := by
  classical
  have hn : (skeleton.n 0 : ℝ) = 6 := by simp [Skeleton.n]
  rw [skeleton.diversityBase_prob_eq_mul_prod_stayFactor productive 0
      isAcyclicStrictlyBelow (component_eq 0) τ,
    skeleton.prod_map_filter_isStay_piece_eq_pow (component_eq 0) _ (1 / 64) stayFactor_zero τ,
    solvedCharge_zero, hn, hj]
  norm_num

end TwoKindStayWitness

end PricedGrammars
