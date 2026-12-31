/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
import PricedGrammars.DerivationLaw.Census.CensusShapeTheory
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Witness.CornerPressureWitness
import PricedGrammars.Witness.TiedBranchOrderOneGapWitness
import PricedGrammars.Witness.TiedBranchSizeWitness

/-!
# The discovery exponent of a start choosing between a rigid cyclic component and a two-stay one

On the three-rule grammar `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃`
(`TiedBranchWitness.skeleton`, `S = 0`, `A = 1`, `B = 2`) the cyclic components are `{A}` and `{B}`;
`{A}` is rigid and `{B}` is not. At the pricing `chart γ w` of any share vector `w` at any strictly
positive charge `γ` whose output has rows `(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B`
(`a, b ∈ (0, 1)`, the start row whatever it prices to), the pressure from the start is
`max(β ln a, ln 2 + β ln(b/2))` at every real order, and the discovery exponent from the start is
`ln 2 / ln(2/b)`, which does not depend on `a`.

So the rigid cyclic component at `A`, however heavy, does not move the discovery exponent from the
start: the two-stay cyclic component at `B` alone sets it.

## Main results

* `TiedBranchExponent.component_zero`, `component_one`, `component_two` — each rule's component is
  the rule alone.
* `TiedBranchExponent.cycComponents_eq` — the cyclic components are `{A}` and `{B}` (the start's
  component is acyclic: no production references the start).
* `TiedBranchExponent.isRigid_one` — `{A}` is rigid.
* `TiedBranchExponent.not_isRigid_two` — `{B}` is not rigid: it has two stay productions.
* `TiedBranchExponent.pressure_and_discoveryExponent` — at a strictly positive charge and a share
  vector whose pricing has the rows above, the pressure identity at every real order and the
  discovery exponent `ln 2 / ln(2/b)`.
* `TiedBranchExponent.tied_branch_exponent_witness` — the four facts together.

## Modeling decisions

* **The rows are pricing outputs.** The law is `chart γ w` at a strictly positive charge `γ` and
  a share vector `w`; the hypotheses fix its rows at `A` and `B` only.
* **The pressure** is `Skeleton.pressure` from the start (in `EReal`), the identity read off
  `TiedBranchGap.pressure_zero_eq_of_rows`; the discovery exponent is
  `Skeleton.discoveryExponent` from the start, identified as the unique nonnegative root of
  the real pressure (`Skeleton.discoveryExponent_root`). The census grows because the
  non-rigid component `{B}` is reachable from the start.

## Scope

One concrete grammar, used as a witness grammar showing that the rigid component `{A}` does not
carry the discovery exponent. The rows at `B` are of the special form with equal stays and equal
exits; no statement is made about other rows or other grammars.

## Tags

witness, rigid component, cyclic component, pressure, discovery exponent
-/

@[expose] public section

namespace PricedGrammars

namespace TiedBranchExponent

open Skeleton TiedBranchWitness Condensation

/-! ### The components -/

/-- No production of the three-rule grammar references the start rule. -/
theorem mult_zero {T : Fin 3} (p : skeleton.Production T) : skeleton.mult T p 0 = 0 := by
  simp

/-- No rule of the three-rule grammar reaches the start rule. -/
theorem not_reach_zero {T : Fin 3} : ¬ Condensation.ReachByStep skeleton T 0 := fun h => by
  obtain ⟨_, _, p, hp⟩ := Relation.TransGen.tail'_iff.1 h
  exact hp (mult_zero p)

/-- A rule of the three-rule grammar referencing nothing outside itself is its component alone. -/
theorem component_eq_self {R : Fin 3} (hR : ∀ (p : skeleton.Production R) (U : Fin 3), U ≠ R →
    skeleton.mult R p U = 0) : component skeleton R = {R} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self _ _, fun _ hS =>
    ((mem_component_iff _ _ _).1 hS).elim id fun h => TiedBranchGap.reach_self_only hR h.1⟩

/-- The start's component in the three-rule grammar is the start alone. -/
theorem component_zero : component skeleton 0 = {0} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self _ _, fun _ hS =>
    ((mem_component_iff _ _ _).1 hS).elim id fun h => absurd h.2 not_reach_zero⟩

/-- The repeating rule's component in the three-rule grammar is the rule alone. -/
theorem component_one : component skeleton 1 = {1} := component_eq_self TiedBranchGap.mult_one_ne

/-- The two-stay rule's component in the three-rule grammar is the rule alone. -/
theorem component_two : component skeleton 2 = {2} := component_eq_self TiedBranchGap.mult_two_ne

/-- The start's component in the three-rule grammar is acyclic. -/
theorem isAcyclicComponent_zero : IsAcyclicComponent skeleton 0 :=
  ⟨component_zero, fun h => not_reach_zero (Relation.TransGen.single h)⟩

/-- The repeating rule's component in the three-rule grammar is cyclic. -/
theorem not_isAcyclicComponent_one : ¬ IsAcyclicComponent skeleton 1 :=
  fun h => h.2 ⟨stayOne, by rw [mult_stayOne]; decide⟩

/-- The two-stay rule's component in the three-rule grammar is cyclic. -/
theorem not_isAcyclicComponent_two : ¬ IsAcyclicComponent skeleton 2 :=
  fun h => h.2 ⟨stayTwoA, by rw [mult_stayTwoA]; decide⟩

/-- **The cyclic components of the three-rule grammar are `{A}` and `{B}`.** -/
theorem cycComponents_eq : cycComponents skeleton = {{1}, {2}} := by
  ext C
  rw [mem_cycComponents, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨R, hR, rfl⟩
    fin_cases R
    · exact absurd isAcyclicComponent_zero hR
    · exact Or.inl component_one
    · exact Or.inr component_two
  · rintro (rfl | rfl)
    · exact ⟨1, not_isAcyclicComponent_one, component_one⟩
    · exact ⟨2, not_isAcyclicComponent_two, component_two⟩

/-! ### Rigidity -/

/-- The repeating rule's one stay production in the three-rule grammar is its repeating one. -/
theorem isStay_one_iff (p : skeleton.Production 1) : IsStay skeleton 1 p ↔ p = stayOne := by
  constructor
  · rintro ⟨S, hS, hm⟩
    rw [component_one, Finset.mem_singleton] at hS
    subst hS
    rcases cover_one p with h | h
    · exact Finset.mem_singleton.1 h
    · rw [Finset.mem_singleton.1 h, mult_exitOne] at hm
      exact absurd rfl hm
  · rintro rfl
    exact ⟨1, mem_component_self _ _, by rw [mult_stayOne]; decide⟩

/-- **The component `{A}` of the three-rule grammar is rigid**: linear, with exactly one stay, which
references nothing outside the component. -/
theorem isRigid_one : IsRigid skeleton {1} := by
  refine ⟨by
      rw [cycComponents_eq]; simp, fun R hR => ?_, fun R hR => ?_, fun R hR p _ S hS hm => ?_⟩
  · rw [Finset.mem_singleton.1 hR]
    refine ⟨not_isAcyclicComponent_one, fun S hS p => ?_⟩
    rw [component_one, Finset.mem_singleton] at hS
    subst hS
    rw [stayMult, component_one, Finset.sum_singleton]
    change (if _ then 1 else 0) ≤ 1
    split_ifs <;> norm_num
  · rw [Finset.mem_singleton.1 hR]
    exact ⟨stayOne, (isStay_one_iff _).2 rfl, fun p hp => (isStay_one_iff p).1 hp⟩
  · obtain rfl := Finset.mem_singleton.1 hR
    exact absurd (TiedBranchGap.mult_one_ne p S fun h => hS (Finset.mem_singleton.2 h)) hm

/-- **The component `{B}` of the three-rule grammar is not rigid**: both repeating productions are
stays. -/
theorem not_isRigid_two : ¬ IsRigid skeleton {2} := fun h => by
  obtain ⟨p, -, hp⟩ := h.2.2.1 2 (Finset.mem_singleton_self 2)
  have hA := hp stayTwoA ⟨2, mem_component_self _ _, by rw [mult_stayTwoA]; decide⟩
  have hB := hp stayTwoB ⟨2, mem_component_self _ _, by rw [mult_stayTwoB]; decide⟩
  exact absurd (hA.trans hB.symm) (by simp [stayTwoA, stayTwoB])

/-! ### The pressure and the discovery exponent -/

/-- **The pressure and the discovery exponent at the pricing of a share vector.** On the three-rule
grammar, at a strictly positive charge `γ` and a share vector `m` whose pricing has rows
`(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B`, `a, b ∈ (0, 1)`, the pressure from the
start is `max(β ln a, ln 2 + β ln(b/2))` at every real `β`, and the discovery exponent from the
start is `ln 2 / ln(2/b)`, whatever `a` is. -/
theorem pressure_and_discoveryExponent {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) {γ m : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ)
    (hm : skeleton.IsShareVector m)
    (hA : ∀ e : skeleton.Production 1, skeleton.chart γ m 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2,
      skeleton.chart γ m 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3) :
    (∀ β : ℝ, skeleton.pressure (skeleton.chart γ m) 0 β =
      ((max (β * Real.log a) (Real.log 2 + β * Real.log (b / 2)) : ℝ) : EReal)) ∧
      skeleton.discoveryExponent (skeleton.chart γ m) 0 = Real.log 2 / Real.log (2 / b) := by
  obtain ⟨hp, hpos, hsub⟩ :=
    ChargedChartBijection.chart_mem skeleton_productive hγ hm
  have hP := TiedBranchGap.pressure_zero_eq_of_rows ha0 ha1 hb0 hb1 hp hpos hsub hA hB
  refine ⟨hP, ?_⟩
  obtain ⟨PG, -, hout⟩ :=
    exists_pricedGrammar_charge_output skeleton_productive hγ hp hpos hsub
  have hdrawn : Skeleton.IsDrawnRows skeleton (skeleton.chart γ m) := Or.inl ⟨PG, hout⟩
  have : Nonempty ((R : Fin 3) × skeleton.Production R) := ⟨⟨0, toOne⟩⟩
  have hgrow : 0 < skeleton.censusGrowth (skeleton.chart γ m) 0 :=
    CensusShape.zero_lt_censusGrowth_of_not_isRigid skeleton_productive _
      (C := {2}) (by rw [cycComponents_eq]; simp)
      ⟨2, Finset.mem_singleton_self 2, (mem_downClosure _ _ _).2
        (Or.inr (Relation.TransGen.single ⟨toTwo, by rw [mult_toTwo]; decide⟩))⟩
      not_isRigid_two
  have hr := CornerPressureWitness.root_pos hb0 hb1
  have hroot : skeleton.realPressure (skeleton.chart γ m) 0
      (Real.log 2 / Real.log (2 / b)) = 0 := by
    rw [realPressure_apply, hP, EReal.toReal_coe, CornerPressureWitness.rate_root_eq_zero hb0 hb1]
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.le (Real.log_neg ha0 ha1).le)
  exact ((discoveryExponent_root hdrawn hgrow
    TiedBranchSize.not_isAcyclicBelow_zero).2.2.2 _ hr.le hroot).symm

/-- **The rigid component never carries the exponent.** On the three-rule grammar the cyclic
components are `{A}` and `{B}`, `{A}` rigid and `{B}` not; at every strictly positive charge and
share vector whose pricing has rows `(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B`, `a, b
∈ (0, 1)`, the pressure from the start is `max(β ln a, ln 2 + β ln(b/2))` and the discovery exponent
is `ln 2 / ln(2/b)`, independent of `a`. -/
theorem tied_branch_exponent_witness :
    cycComponents skeleton = {{1}, {2}} ∧ IsRigid skeleton {1} ∧ ¬ IsRigid skeleton {2} ∧
    ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
      ∀ γ m : skeleton.ProdFun, skeleton.IsPositiveCharge γ → skeleton.IsShareVector m →
        (∀ e : skeleton.Production 1, skeleton.chart γ m 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : skeleton.Production 2,
          skeleton.chart γ m 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3) →
          (∀ β : ℝ, skeleton.pressure (skeleton.chart γ m) 0 β =
            ((max (β * Real.log a) (Real.log 2 + β * Real.log (b / 2)) : ℝ) : EReal)) ∧
          skeleton.discoveryExponent (skeleton.chart γ m) 0 = Real.log 2 / Real.log (2 / b) :=
  ⟨cycComponents_eq, isRigid_one, not_isRigid_two, fun _ _ ha0 ha1 hb0 hb1 _ _ hγ hm hA hB =>
    pressure_and_discoveryExponent ha0 ha1 hb0 hb1 hγ hm hA hB⟩

end TiedBranchExponent

end PricedGrammars
