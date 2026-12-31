/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Census.DominantComponentPressure
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.DerivationLaw.Census.PaddedSelfLoopCensus
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.SelfLoopCensus
import PricedGrammars.DerivationLaw.Census.StratumRecursion
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# A skeleton whose growth-rate curve has a corner at the discovery exponent

A rule that repeats itself by either of two productions, and stops by a third, has a growth rate
that is affine in the order: `log 2` for the branching, plus the order times the logarithm of a
repetition's row. Pad each repetition with a reference to a rule whose only production is a leaf
and nothing else changes — the same number of chains, each of the same likelihood — except that
every chain is now twice as long. The same mass is earned over twice the size, so the padded
rule's growth rate is exactly half the unpadded one's.

This file builds the skeleton in which a start rule chooses between such a rule and its padded copy
— the first and the second cyclic rule, each a cyclic component on its own — at rows that make the
two cyclic rules' repetitions carry the same value, and computes everything about it: each cyclic
rule's growth rate in closed form at every real order, the growth rate from the start as the greater
of the two, the order at which both vanish, the two one-sided slopes there, and the failure of
differentiability. Both rates vanish at the same order, because one is half the other; below it the
unpadded rate is the greater, above it the padded one is, so the curve is the unpadded rate on the
left and half of it on the right. The slopes are therefore in the ratio two, and the curve has a
genuine corner at the order where it vanishes — which is the order the discovery exponent names.

It guards every reading of the slope of the growth-rate curve at the discovery exponent: the curve
need not be differentiable there (`CornerPressureWitness.not_differentiableAt`).

## Main results

Here the prescribed rows are `(τ/2, τ/2, 1 − τ)` at each cyclic rule, with `0 < τ < 1`.

* `CornerPressureWitness.skeleton`, `CornerPressureWitness.skeleton_productive`,
  `CornerPressureWitness.skeleton_preconditioned` —
  the four-rule skeleton and its admissibility data.
* `CornerPressureWitness.cycComponent_one`, `CornerPressureWitness.cycComponent_two` — each cyclic
  rule is a cyclic
  component on its own.
* `CornerPressureWitness.exists_pricedGrammar` — at every strictly positive charge a priced
  grammar carrying the prescribed rows exists, obtained through the chart from a share vector.
* `CornerPressureWitness.pressure_one_eq`, `CornerPressureWitness.pressure_two_eq` — the two
  cyclic rules' growth rates, the second exactly half the first.
* `CornerPressureWitness.pressure_zero_eq` — the growth rate from the start is the greater of the
  two; `CornerPressureWitness.realPressure_root` — the real-valued reading vanishes at the common
  root.
* `CornerPressureWitness.discoveryExponent_eq`, `CornerPressureWitness.leftDeriv_eq`,
  `CornerPressureWitness.rightDeriv_eq`, `CornerPressureWitness.not_differentiableAt` — the common
  root, the two one-sided slopes there in the ratio two, and the corner.
* `CornerPressureWitness.corner_pressure_witness` — everything assembled.

## Modeling decisions

* **Pricing coordinates.** The priced grammar is produced by the chart from a strictly positive
  charge and a share vector; the prescribed rows are named by the pricing output. No probability row
  is written, edited, tilted, floored or mixed anywhere in this file.
* **Every priced grammar, not a chosen one.** The conclusions are proved for an arbitrary priced
  grammar whose two cyclic rules carry the prescribed rows; the charge, the shares, and the rows of
  the start rule are left free, and the terminal rule's row is forced by normalisation.
* **Closed forms, not estimates.** Each growth rate is computed exactly, at every real order, from
  the stratum recursion; the one-sided slopes are derivatives within the two rays, not limits of
  difference quotients taken by hand.

## Scope

This module is a witness: a hand-built skeleton showing that the growth-rate curve need not be
differentiable at the discovery exponent, the hypothesis under which
`PricedGrammars.Skeleton.tangentIntercept_discoveryExponent` reads the slope there;
nothing here is a result about every admissible grammar.

1. **One skeleton.** Nothing here classifies the skeletons whose growth-rate curve has a corner;
   this is one of them, exhibited, and the corner is at the order where the curve vanishes.
2. **The size of the pad.** The pad is one node per repetition, which halves the rate. Other pad
   sizes would give other ratios; none is treated.
3. **No converse.** That a corner forces this shape is neither claimed nor proved, and nothing here
   says where else a corner may sit.

## Tags

skeleton, witness, growth rate, corner, one-sided derivative, discovery exponent, padded
cyclic rule
-/

@[expose] public section

open Filter

open scoped ENNReal Topology

namespace PricedGrammars

namespace CornerPressureWitness

/-! ### The skeleton -/

/-- **Four rules**: the start chooses between the two cyclic rules; the first cyclic rule repeats
itself by either of two productions or stops by a third; the second cyclic rule does the same, but
each of its repetitions also references the fourth rule, whose single production is a leaf. -/
abbrev skeleton : Skeleton (Fin 4) where
  Production R := Fin (![2, 3, 3, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S :=
    if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) ∨
      (R = 1 ∧ p.val ≤ 1 ∧ S = 1) ∨ (R = 2 ∧ p.val ≤ 1 ∧ (S = 2 ∨ S = 3)) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The production of the start rule that enters the first cyclic rule. -/
def toOne : skeleton.Production 0 := ⟨0, by norm_num⟩

/-- The production of the start rule that enters the second cyclic rule. -/
def toTwo : skeleton.Production 0 := ⟨1, by norm_num⟩

/-- The first repeating production of the first cyclic rule. -/
def stayOneA : skeleton.Production 1 := ⟨0, by norm_num⟩

/-- The second repeating production of the first cyclic rule. -/
def stayOneB : skeleton.Production 1 := ⟨1, by norm_num⟩

/-- The terminating production of the first cyclic rule. -/
def exitOne : skeleton.Production 1 := ⟨2, by norm_num⟩

/-- The first repeating production of the second cyclic rule. -/
def stayTwoA : skeleton.Production 2 := ⟨0, by decide⟩

/-- The second repeating production of the second cyclic rule. -/
def stayTwoB : skeleton.Production 2 := ⟨1, by decide⟩

/-- The terminating production of the second cyclic rule. -/
def exitTwo : skeleton.Production 2 := ⟨2, by decide⟩

/-- The single production of the fourth rule. -/
def leaf : skeleton.Production 3 := ⟨0, by decide⟩

/-- The first cyclic rule derives a finite tree. -/
theorem productive_one : skeleton.IsProductive 1 :=
  Skeleton.IsProductive.step (G := skeleton) (R := 1) exitOne fun _ h => absurd rfl h

/-- The fourth rule derives a finite tree. -/
theorem productive_three : skeleton.IsProductive 3 :=
  Skeleton.IsProductive.step (G := skeleton) (R := 3) leaf fun _ h => absurd rfl h

/-- The second cyclic rule derives a finite tree. -/
theorem productive_two : skeleton.IsProductive 2 :=
  Skeleton.IsProductive.step (G := skeleton) (R := 2) exitTwo fun _ h => absurd rfl h

/-- Every rule derives a finite tree. -/
theorem skeleton_productive : skeleton.Productive := by
  intro R
  fin_cases R
  · refine Skeleton.IsProductive.step (G := skeleton) (R := 0) toOne fun S h => ?_
    have hS : S = 1 := by
      by_contra hne
      exact h (by simp [toOne, hne])
    rw [hS]
    exact productive_one
  · exact productive_one
  · exact productive_two
  · exact productive_three

/-! ### What each production references -/

/-- The start rule's first production references the first cyclic rule once. -/
theorem mult_toOne (T : Fin 4) : skeleton.mult 0 toOne T = if T = 1 then 1 else 0 := by
  by_cases h : T = 1 <;> simp [toOne, h]

/-- The start rule's second production references the second cyclic rule once. -/
theorem mult_toTwo (T : Fin 4) : skeleton.mult 0 toTwo T = if T = 2 then 1 else 0 := by
  by_cases h : T = 2 <;> simp [toTwo, h]

/-- A repeating production of the first cyclic rule references it once and nothing else. -/
theorem mult_stayOne {p : skeleton.Production 1} (hp : p.val ≤ 1) (T : Fin 4) :
    skeleton.mult 1 p T = if T = 1 then 1 else 0 := by
  by_cases h : T = 1 <;> simp [h, hp]

/-- The terminating production of the first cyclic rule references nothing. -/
theorem mult_exitOne (T : Fin 4) : skeleton.mult 1 exitOne T = 0 := by
  simp [exitOne]

/-- A repeating production of the second cyclic rule references it once. -/
theorem mult_stayTwo_self {p : skeleton.Production 2} (hp : p.val ≤ 1) :
    skeleton.mult 2 p 2 = 1 := by
  simp [hp]

/-- A repeating production of the second cyclic rule references the fourth rule once: this is the
pad that doubles the size of a chain. -/
theorem mult_stayTwo_pad {p : skeleton.Production 2} (hp : p.val ≤ 1) :
    skeleton.mult 2 p 3 = 1 := by
  simp [hp]

/-- A repeating production of the second cyclic rule references nothing besides itself and the
pad. -/
theorem mult_stayTwo_other {p : skeleton.Production 2} (T : Fin 4) (h2 : T ≠ 2) (h3 : T ≠ 3) :
    skeleton.mult 2 p T = 0 := by
  simp [h2, h3]

/-- The terminating production of the second cyclic rule references nothing. -/
theorem mult_exitTwo (T : Fin 4) : skeleton.mult 2 exitTwo T = 0 := by
  simp [exitTwo]

/-- The fourth rule's production references nothing. -/
theorem mult_leaf (T : Fin 4) : skeleton.mult 3 leaf T = 0 := by
  simp [leaf]

/-! ### The productions of each rule, listed -/

/-- The first cyclic rule's productions are its two repeating ones and its terminating one. -/
theorem cover_one (p : skeleton.Production 1) :
    p ∈ ({stayOneA, stayOneB} : Finset (skeleton.Production 1)) ∨
      p ∈ ({exitOne} : Finset (skeleton.Production 1)) := by
  have h : p.val < 3 := p.isLt
  rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2) with h0 | h0 | h0
  · exact Or.inl (by rw [Fin.ext h0 (b := stayOneA)]; exact Finset.mem_insert_self _ _)
  · exact Or.inl (by
      rw [Fin.ext h0 (b := stayOneB)]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact Or.inr (Finset.mem_singleton.2 (Fin.ext h0))

/-- The second cyclic rule's productions are its two repeating ones and its terminating one. -/
theorem cover_two (p : skeleton.Production 2) :
    p ∈ ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2)) ∨
      p ∈ ({exitTwo} : Finset (skeleton.Production 2)) := by
  have h : p.val < 3 := p.isLt
  rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2) with h0 | h0 | h0
  · exact Or.inl (by rw [Fin.ext h0 (b := stayTwoA)]; exact Finset.mem_insert_self _ _)
  · exact Or.inl (by
      rw [Fin.ext h0 (b := stayTwoB)]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact Or.inr (Finset.mem_singleton.2 (Fin.ext h0))

/-- The fourth rule has one production. -/
theorem eq_leaf (p : skeleton.Production 3) : p = leaf := by
  refine Fin.ext ?_
  have h := p.isLt
  have h1 : ![2, 3, 3, 1] (3 : Fin 4) = 1 := by decide
  have h2 : (leaf : skeleton.Production 3).val = 0 := rfl
  omega

/-- A sum over the start rule's productions is the first term plus the second. -/
theorem sum_production_zero {M : Type*} [AddCommMonoid M] (f : skeleton.Production 0 → M) :
    ∑ p, f p = f toOne + f toTwo :=
  Fin.sum_univ_two f

/-- The four rules, listed. -/
theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have hx := x.isLt
  rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3) with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

/-- The productions of the first cyclic rule, as a finite set. -/
theorem univ_production_one :
    (Finset.univ : Finset (skeleton.Production 1)) = {stayOneA, stayOneB, exitOne} := by decide

/-- The productions of the second cyclic rule, as a finite set. -/
theorem univ_production_two :
    (Finset.univ : Finset (skeleton.Production 2)) = {stayTwoA, stayTwoB, exitTwo} := by decide

/-- A sum over the first cyclic rule's productions is its three terms. -/
theorem sum_production_one {M : Type*} [AddCommMonoid M] (f : skeleton.Production 1 → M) :
    ∑ p, f p = f stayOneA + f stayOneB + f exitOne := by
  rw [univ_production_one, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← add_assoc]

/-- A sum over the second cyclic rule's productions is its three terms. -/
theorem sum_production_two {M : Type*} [AddCommMonoid M] (f : skeleton.Production 2 → M) :
    ∑ p, f p = f stayTwoA + f stayTwoB + f exitTwo := by
  rw [univ_production_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← add_assoc]

/-- A sum over the pad's productions is its single term. -/
theorem sum_production_three {M : Type*} [AddCommMonoid M] (f : skeleton.Production 3 → M) :
    ∑ p, f p = f leaf := by
  rw [show (Finset.univ : Finset (skeleton.Production 3)) = {leaf} from by
      decide, Finset.sum_singleton]

/-- A repeating production of the first cyclic rule references it exactly once. -/
theorem mult_stayOne_self {p : skeleton.Production 1} (hp : p.val ≤ 1) :
    skeleton.mult 1 p 1 = 1 := by
  simp [hp]

/-! ### Reach, the components, and admissibility -/

/-- The first cyclic rule is reachable from the start. -/
theorem reach_one : skeleton.Reach 0 1 :=
  CountFlow.UsedReaches.step CountFlow.UsedReaches.refl toOne trivial (by decide)

/-- The second cyclic rule is reachable from the start. -/
theorem reach_two : skeleton.Reach 0 2 :=
  CountFlow.UsedReaches.step CountFlow.UsedReaches.refl toTwo trivial (by decide)

/-- The fourth rule is reachable from the start, through the second cyclic rule. -/
theorem reach_three : skeleton.Reach 0 3 :=
  CountFlow.UsedReaches.step reach_two stayTwoA trivial (by decide)

/-- Every rule is reachable from the start. -/
theorem skeleton_preconditioned : skeleton.IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact reach_one
  · exact reach_two
  · exact reach_three

/-- The first cyclic rule references exactly itself. -/
theorem refs_one_iff (S : Fin 4) : Condensation.Refs skeleton 1 S ↔ S = 1 := by
  constructor
  · rintro ⟨p, hp⟩
    by_contra h
    exact hp (by simp [h])
  · rintro rfl
    exact ⟨stayOneA, by decide⟩

/-- The second cyclic rule references exactly itself and the pad. -/
theorem refs_two_iff (S : Fin 4) : Condensation.Refs skeleton 2 S ↔ (S = 2 ∨ S = 3) := by
  constructor
  · rintro ⟨p, hp⟩
    by_contra h
    obtain ⟨h2, h3⟩ := not_or.1 h
    exact hp (mult_stayTwo_other S h2 h3)
  · rintro (rfl | rfl)
    · exact ⟨stayTwoA, by decide⟩
    · exact ⟨stayTwoA, by decide⟩

/-- The fourth rule references nothing. -/
theorem not_refs_three (S : Fin 4) : ¬ Condensation.Refs skeleton 3 S := by
  rintro ⟨p, hp⟩
  exact hp (by rw [eq_leaf p]; exact mult_leaf S)

/-- The start references the first cyclic rule. -/
theorem refs_zero_one : Condensation.Refs skeleton 0 1 := ⟨toOne, by decide⟩

/-- Only the first cyclic rule is reachable from the first cyclic rule. -/
theorem reach_from_one {S : Fin 4} (h : Condensation.ReachByStep skeleton 1 S) : S = 1 := by
  induction h with
  | single hr => exact (refs_one_iff _).1 hr
  | tail _ hbc ih => exact (refs_one_iff _).1 (ih ▸ hbc)

/-- Nothing is reachable from the fourth rule. -/
theorem not_reach_from_three {S : Fin 4} (h : Condensation.ReachByStep skeleton 3 S) : False := by
  induction h with
  | single hr => exact not_refs_three _ hr
  | tail _ _ ih => exact ih

/-- Only the second cyclic rule and the pad are reachable from the second cyclic rule. -/
theorem reach_from_two {S : Fin 4} (h : Condensation.ReachByStep skeleton 2 S) : S = 2 ∨ S = 3 := by
  induction h with
  | single hr => exact (refs_two_iff _).1 hr
  | tail _ hbc ih =>
      rcases ih with h2 | h3
      · exact (refs_two_iff _).1 (h2 ▸ hbc)
      · exact absurd (h3 ▸ hbc) (not_refs_three _)

/-- The component of the first cyclic rule is itself alone. -/
theorem component_one : Condensation.component skeleton 1 = {1} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨Condensation.mem_component_self _ _, fun S hS => ?_⟩
  rcases (Condensation.mem_component_iff _ _ _).1 hS with h | ⟨h1, _⟩
  · exact h
  · exact reach_from_one h1

/-- The component of the second cyclic rule is itself alone: the pad references nothing back. -/
theorem component_two : Condensation.component skeleton 2 = {2} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨Condensation.mem_component_self _ _, fun S hS => ?_⟩
  rcases (Condensation.mem_component_iff _ _ _).1 hS with h | ⟨h1, h2⟩
  · exact h
  · rcases reach_from_two h1 with h | h
    · exact h
    · exact absurd (h ▸ h2) (fun hr => not_reach_from_three hr)

/-- The component of the first cyclic rule is cyclic. -/
theorem not_isAcyclicComponent_one : ¬ Condensation.IsAcyclicComponent skeleton 1 :=
  fun h => h.2 ((refs_one_iff 1).2 rfl)

/-- The component of the second cyclic rule is cyclic. -/
theorem not_isAcyclicComponent_two : ¬ Condensation.IsAcyclicComponent skeleton 2 :=
  fun h => h.2 ((refs_two_iff 2).2 (Or.inl rfl))

/-- **The first cyclic rule is a cyclic component on its own.** -/
theorem cycComponent_one : ∃ C : skeleton.CycComponent, C.1 = {1} :=
  ⟨⟨{1}, (Condensation.mem_cycComponents _ _).2 ⟨1, not_isAcyclicComponent_one, component_one⟩⟩,
      rfl⟩

/-- **The second cyclic rule is a cyclic component on its own.** -/
theorem cycComponent_two : ∃ C : skeleton.CycComponent, C.1 = {2} :=
  ⟨⟨{2}, (Condensation.mem_cycComponents _ _).2 ⟨2, not_isAcyclicComponent_two, component_two⟩⟩,
      rfl⟩

/-- A cyclic component is reachable from the start. -/
theorem not_isAcyclicBelow_zero : ¬ Condensation.IsAcyclicBelow skeleton 0 := fun h =>
  not_isAcyclicComponent_one
    (h 1 ((Condensation.mem_downClosure _ _ _).2 (Or.inr (Relation.TransGen.single refs_zero_one))))

/-- **The grammar is admissible at the start** at every strictly positive charge. -/
theorem isAdmissibleGrammar {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) :
    skeleton.IsAdmissibleGrammar 0 γ :=
  ⟨skeleton_preconditioned, skeleton_productive, hγ.isActiveCharge 0⟩

/-! ### No rule references the start -/

/-- No production references the start rule. -/
theorem mult_zero {T : Fin 4} (p : skeleton.Production T) : skeleton.mult T p 0 = 0 := by
  simp

/-- Nothing references the start rule. -/
theorem not_refs_zero (T : Fin 4) : ¬ Condensation.Refs skeleton T 0 := by
  rintro ⟨p, hp⟩
  exact hp (mult_zero p)

/-- The start rule is not reachable from anywhere. -/
theorem not_reach_zero {S : Fin 4} (h : Condensation.ReachByStep skeleton S 0) : False := by
  obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 h
  exact not_refs_zero b hb

/-- The component of the start rule is itself alone. -/
theorem component_zero : Condensation.component skeleton 0 = {0} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨Condensation.mem_component_self _ _, fun S hS => ?_⟩
  rcases (Condensation.mem_component_iff _ _ _).1 hS with h | ⟨_, h2⟩
  · exact h
  · exact absurd h2 fun hr => not_reach_zero hr

/-- The component of the pad is itself alone. -/
theorem component_three : Condensation.component skeleton 3 = {3} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨Condensation.mem_component_self _ _, fun S hS => ?_⟩
  rcases (Condensation.mem_component_iff _ _ _).1 hS with h | ⟨h1, _⟩
  · exact h
  · exact absurd h1 fun hr => not_reach_from_three hr

/-! ### The prescribed rows, and their subcriticality -/

/-- **The rows the witness prescribes**: the start splits evenly, each cyclic rule carries
`(τ/2, τ/2, 1 − τ)`, and the pad has no choice. -/
noncomputable def rows (τ : ℝ) : skeleton.ProdFun := fun R p =>
  if R = 0 then 1 / 2 else if R = 3 then 1 else if p.val ≤ 1 then τ / 2 else 1 - τ

/-- The prescribed row of the first cyclic rule. -/
theorem rows_one (τ : ℝ) (p : skeleton.Production 1) :
    rows τ 1 p = if p.val ≤ 1 then τ / 2 else 1 - τ := by
  simp [rows]

/-- The prescribed row of the second cyclic rule. -/
theorem rows_two (τ : ℝ) (p : skeleton.Production 2) :
    rows τ 2 p = if p.val ≤ 1 then τ / 2 else 1 - τ := by
  simp [rows]

/-- The prescribed rows are strictly positive. Here `0 < τ < 1` and each cyclic rule has the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem rows_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (R : Fin 4) (p : skeleton.Production R) :
    0 < rows τ R p := by
  unfold rows
  split
  · norm_num
  · split
    · norm_num
    · split
      · linarith
      · linarith

/-- The prescribed rows sum to one at the start. -/
theorem sum_rows_zero (τ : ℝ) : ∑ p : skeleton.Production 0, rows τ 0 p = 1 := by
  rw [sum_production_zero]
  norm_num [rows]

/-- The prescribed rows sum to one at the first cyclic rule. -/
theorem sum_rows_one (τ : ℝ) : ∑ p : skeleton.Production 1, rows τ 1 p = 1 := by
  rw [sum_production_one, rows_one, rows_one, rows_one,
    if_pos (by decide : (stayOneA : skeleton.Production 1).val ≤ 1),
    if_pos (by decide : (stayOneB : skeleton.Production 1).val ≤ 1),
    if_neg (by decide : ¬ (exitOne : skeleton.Production 1).val ≤ 1)]
  ring

/-- The prescribed rows sum to one at the second cyclic rule. -/
theorem sum_rows_two (τ : ℝ) : ∑ p : skeleton.Production 2, rows τ 2 p = 1 := by
  rw [sum_production_two, rows_two, rows_two, rows_two,
    if_pos (by decide : (stayTwoA : skeleton.Production 2).val ≤ 1),
    if_pos (by decide : (stayTwoB : skeleton.Production 2).val ≤ 1),
    if_neg (by decide : ¬ (exitTwo : skeleton.Production 2).val ≤ 1)]
  ring

/-- The prescribed row of the pad is forced to one. -/
theorem rows_three (τ : ℝ) (p : skeleton.Production 3) : rows τ 3 p = 1 := by
  simp [rows]

/-- The prescribed row of the pad sums to one: it has a single production. -/
theorem sum_rows_three (τ : ℝ) : ∑ p : skeleton.Production 3, rows τ 3 p = 1 := by
  rw [sum_production_three, rows_three]

/-- The prescribed rows are a probability row at every rule. Here `0 < τ < 1` and each cyclic rule
has the row `(τ/2, τ/2, 1 − τ)`. -/
theorem isProperLaw_rows {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    skeleton.IsProperLaw (rows τ) := by
  refine ⟨fun R p => (rows_pos hτ0 hτ1 R p).le, fun R => ?_⟩
  fin_cases R
  · exact sum_rows_zero τ
  · exact sum_rows_one τ
  · exact sum_rows_two τ
  · exact sum_rows_three τ

/-- The start rule is referenced by no production, so its diagonal mean entry vanishes. -/
theorem meanMatrix_zero_zero (Q : skeleton.ProdFun) : skeleton.meanMatrix Q 0 0 = 0 := by
  rw [Skeleton.meanMatrix_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [mult_zero p]
  norm_num

/-- The pad references nothing, so its diagonal mean entry vanishes. -/
theorem meanMatrix_three_three (Q : skeleton.ProdFun) : skeleton.meanMatrix Q 3 3 = 0 := by
  rw [Skeleton.meanMatrix_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [eq_leaf p, mult_leaf]
  norm_num

/-- **The diagonal mean entry of the first cyclic rule is `τ`**: its two repetitions each reference
it once, at the value `τ/2`. -/
theorem meanMatrix_one_one {τ : ℝ} (Q : skeleton.ProdFun)
    (h : ∀ p, Q 1 p = if p.val ≤ 1 then τ / 2 else 1 - τ) :
    skeleton.meanMatrix Q 1 1 = τ := by
  rw [Skeleton.meanMatrix_apply, sum_production_one, h stayOneA, h stayOneB, h exitOne,
    mult_stayOne_self (p := stayOneA) (by decide),
    mult_stayOne_self (p := stayOneB) (by decide), mult_exitOne 1,
    if_pos (by decide : (stayOneA : skeleton.Production 1).val ≤ 1),
    if_pos (by decide : (stayOneB : skeleton.Production 1).val ≤ 1),
    if_neg (by decide : ¬ (exitOne : skeleton.Production 1).val ≤ 1)]
  push_cast
  ring

/-- **The diagonal mean entry of the second cyclic rule is `τ`**: the pad is a separate rule, so the
rule's own diagonal entry is unchanged by it. Here `Q` gives the second cyclic rule the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem meanMatrix_two_two {τ : ℝ} (Q : skeleton.ProdFun)
    (h : ∀ p, Q 2 p = if p.val ≤ 1 then τ / 2 else 1 - τ) :
    skeleton.meanMatrix Q 2 2 = τ := by
  rw [Skeleton.meanMatrix_apply, sum_production_two, h stayTwoA, h stayTwoB, h exitTwo,
    mult_stayTwo_self (p := stayTwoA) (by decide),
    mult_stayTwo_self (p := stayTwoB) (by decide), mult_exitTwo 2,
    if_pos (by decide : (stayTwoA : skeleton.Production 2).val ≤ 1),
    if_pos (by decide : (stayTwoB : skeleton.Production 2).val ≤ 1),
    if_neg (by decide : ¬ (exitTwo : skeleton.Production 2).val ≤ 1)]
  push_cast
  ring

/-- **The law is subcritical.** The mean matrix is block-triangular over the four singleton
components, whose diagonal entries are `0`, `τ`, `τ` and `0`, so its spectral radius is `τ < 1`. The
rows of the start rule and of the pad are not read. Here `Q` is nonnegative, its diagonal mean
entries at the two cyclic rules are `τ`, and `τ < 1`. -/
theorem isSubcriticalLaw_of_diag {τ : ℝ} (hτ1 : τ < 1) {Q : skeleton.ProdFun}
    (hnn : ∀ (R : Fin 4) (p : skeleton.Production R), 0 ≤ Q R p)
    (h1 : skeleton.meanMatrix Q 1 1 = τ) (h2 : skeleton.meanMatrix Q 2 2 = τ) :
    skeleton.IsSubcriticalLaw Q := by
  have hM : ∀ i j, 0 ≤ skeleton.meanMatrix Q i j := skeleton.meanMatrix_nonneg hnn
  refine skeleton.spectralRadius_meanMatrix_lt_one_of_forall_blockOn_component hnn fun x => ?_
  have hlt : ENNReal.ofReal τ < 1 := ENNReal.ofReal_lt_one.2 hτ1
  rcases fin4_cases x with rfl | rfl | rfl | rfl
  · rw [component_zero, Finset.coe_singleton, Matrix.spectralRadius_blockOn_singleton hM,
      meanMatrix_zero_zero, ENNReal.ofReal_zero]
    exact zero_lt_one
  · rw [component_one, Finset.coe_singleton, Matrix.spectralRadius_blockOn_singleton hM, h1]
    exact hlt
  · rw [component_two, Finset.coe_singleton, Matrix.spectralRadius_blockOn_singleton hM, h2]
    exact hlt
  · rw [component_three, Finset.coe_singleton, Matrix.spectralRadius_blockOn_singleton hM,
      meanMatrix_three_three, ENNReal.ofReal_zero]
    exact zero_lt_one

/-- The prescribed rows are subcritical. Here `0 < τ < 1` and each cyclic rule has the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem isSubcriticalLaw_rows {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    skeleton.IsSubcriticalLaw (rows τ) :=
  isSubcriticalLaw_of_diag hτ1 (fun R p => (rows_pos hτ0 hτ1 R p).le)
    (meanMatrix_one_one (rows τ) (rows_one τ)) (meanMatrix_two_two (rows τ) (rows_two τ))

/-- **At every strictly positive charge on the four-rule skeleton a priced grammar carrying the
prescribed rows `(τ/2, τ/2, 1 − τ)` at the two cyclic rules exists**, for `0 < τ < 1`. The shares
are the share vector the chart reads off those rows at that charge; no probability row is written.
-/
theorem exists_pricedGrammar {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (γ : skeleton.ProdFun)
    (hγ : skeleton.IsPositiveCharge γ) :
    ∃ P : skeleton.PricedGrammar, P.charge = γ ∧
      (∀ p, P.output 1 p = if p.val ≤ 1 then τ / 2 else 1 - τ) ∧
      ∀ p, P.output 2 p = if p.val ≤ 1 then τ / 2 else 1 - τ := by
  obtain ⟨P, hcharge, hout⟩ := skeleton.exists_pricedGrammar_charge_output
    skeleton_productive hγ (isProperLaw_rows hτ0 hτ1) (rows_pos hτ0 hτ1)
    (isSubcriticalLaw_rows hτ0 hτ1)
  refine ⟨P, hcharge, fun p => ?_, fun p => ?_⟩
  · rw [hout]
    exact rows_one τ p
  · rw [hout]
    exact rows_two τ p

/-! ### The two sides of each cyclic rule -/

/-- The repetitions of the first cyclic rule reference it once and nothing else. -/
theorem stays_one_spec : ∀ p ∈ ({stayOneA, stayOneB} : Finset (skeleton.Production 1)), ∀ T,
    skeleton.mult 1 p T = if T = 1 then 1 else 0 := by
  intro p hp T
  rcases Finset.mem_insert.1 hp with h | h
  · rw [h]
    exact mult_stayOne (p := stayOneA) (by decide) T
  · rw [Finset.mem_singleton.1 h]
    exact mult_stayOne (p := stayOneB) (by decide) T

/-- The terminating production of the first cyclic rule references nothing. -/
theorem exit_one_spec : ∀ p ∈ ({exitOne} : Finset (skeleton.Production 1)), ∀ T,
    skeleton.mult 1 p T = 0 := by
  intro p hp T
  rw [Finset.mem_singleton.1 hp]
  exact mult_exitOne T

/-- The repetitions of the second cyclic rule reference it once, the pad once, and nothing else. -/
theorem stays_two_spec : ∀ p ∈ ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2)),
    skeleton.mult 2 p 2 = 1 ∧ skeleton.mult 2 p 3 = 1 ∧
      ∀ T, T ≠ 2 → T ≠ 3 → skeleton.mult 2 p T = 0 := by
  intro p hp
  rcases Finset.mem_insert.1 hp with h | h
  · rw [h]
    exact ⟨mult_stayTwo_self (p := stayTwoA) (by decide),
      mult_stayTwo_pad (p := stayTwoA) (by decide), fun T h2 h3 => mult_stayTwo_other T h2 h3⟩
  · rw [Finset.mem_singleton.1 h]
    exact ⟨mult_stayTwo_self (p := stayTwoB) (by decide),
      mult_stayTwo_pad (p := stayTwoB) (by decide), fun T h2 h3 => mult_stayTwo_other T h2 h3⟩

/-- The terminating production of the second cyclic rule references nothing. -/
theorem exit_two_spec : ∀ p ∈ ({exitTwo} : Finset (skeleton.Production 2)), ∀ T,
    skeleton.mult 2 p T = 0 := by
  intro p hp T
  rw [Finset.mem_singleton.1 hp]
  exact mult_exitTwo T

/-! ### The census of each rule at the prescribed rows -/

section Strata

variable {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (P : skeleton.PricedGrammar)
  (hA : ∀ p, P.output 1 p = if p.val ≤ 1 then τ / 2 else 1 - τ)
  (hB : ∀ p, P.output 2 p = if p.val ≤ 1 then τ / 2 else 1 - τ)

/-- The rows of a priced grammar are drawn rows. -/
theorem isDrawnRows : Skeleton.IsDrawnRows skeleton P.output := Or.inl ⟨P, rfl⟩

/-- The rows of a priced grammar are nonnegative. -/
theorem output_nonneg : ∀ (R : Fin 4) (p : skeleton.Production R), 0 ≤ P.output R p :=
  (Skeleton.isProperLaw_of_isDrawnRows (isDrawnRows P)).1

/-- **The pad's row is forced to one**: it has a single production. -/
theorem output_pad (p : skeleton.Production 3) : P.output 3 p = 1 := by
  have h := (Skeleton.isProperLaw_of_isDrawnRows (isDrawnRows P)).2 3
  rw [sum_production_three] at h
  rw [eq_leaf p]
  exact h

/-- **The pad's census sits at size one**: its only derivation is a single leaf. -/
theorem strataSum_pad (β : ℝ) (m : ℕ) :
    skeleton.strataSum P.output 3 m β = if m = 1 then 1 else 0 := by
  have hnn := output_nonneg P
  rcases m with _ | _ | k
  · rw [if_neg (by decide : ¬ (0 : ℕ) = 1)]
    exact skeleton.strataSum_zero P.output β
  · rw [if_pos rfl, SelfLoopCensus.strataSum_size_one P.output hnn β 3,
      sum_production_three, if_pos (fun T => mult_leaf T), output_pad P leaf, ENNReal.ofReal_one,
      ENNReal.one_rpow]
  · rw [if_neg (by omega : ¬ k + 1 + 1 = 1),
      SelfLoopCensus.strataSum_root_split P.output hnn β
        (by omega : 1 ≤ k + 1 + 1), sum_production_three,
      SelfLoopCensus.tsum_offspring_exit (fun T => mult_leaf T) P.output β
        (by omega : k + 1 + 1 - 1 ≠ 0), mul_zero]

include hA in
/-- The repeating row mass of the first cyclic rule. Here the first cyclic rule has the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem sum_stays_one (β : ℝ) :
    ∑ p ∈ ({stayOneA, stayOneB} : Finset (skeleton.Production 1)),
        ENNReal.ofReal (P.output 1 p) ^ β = 2 * ENNReal.ofReal (τ / 2) ^ β := by
  rw [Finset.sum_pair (by decide : stayOneA ≠ stayOneB), hA stayOneA, hA stayOneB,
    if_pos (by decide : (stayOneA : skeleton.Production 1).val ≤ 1),
    if_pos (by decide : (stayOneB : skeleton.Production 1).val ≤ 1), two_mul]

include hA in
/-- The terminating row mass of the first cyclic rule. Here the first cyclic rule has the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem sum_exit_one (β : ℝ) :
    ∑ p ∈ ({exitOne} : Finset (skeleton.Production 1)),
        ENNReal.ofReal (P.output 1 p) ^ β = ENNReal.ofReal (1 - τ) ^ β := by
  rw [Finset.sum_singleton, hA exitOne,
    if_neg (by decide : ¬ (exitOne : skeleton.Production 1).val ≤ 1)]

include hB in
/-- The repeating row mass of the second cyclic rule. Here the second cyclic rule has the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem sum_stays_two (β : ℝ) :
    ∑ p ∈ ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2)),
        ENNReal.ofReal (P.output 2 p) ^ β = 2 * ENNReal.ofReal (τ / 2) ^ β := by
  rw [Finset.sum_pair (by decide : stayTwoA ≠ stayTwoB), hB stayTwoA, hB stayTwoB,
    if_pos (by decide : (stayTwoA : skeleton.Production 2).val ≤ 1),
    if_pos (by decide : (stayTwoB : skeleton.Production 2).val ≤ 1), two_mul]

include hB in
/-- The terminating row mass of the second cyclic rule. Here the second cyclic rule has the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem sum_exit_two (β : ℝ) :
    ∑ p ∈ ({exitTwo} : Finset (skeleton.Production 2)),
        ENNReal.ofReal (P.output 2 p) ^ β = ENNReal.ofReal (1 - τ) ^ β := by
  rw [Finset.sum_singleton, hB exitTwo,
    if_neg (by decide : ¬ (exitTwo : skeleton.Production 2).val ≤ 1)]

include hτ0 in
/-- **The logarithm of the repeating row mass**: the logarithm of two, for the two repetitions, plus
the order times the logarithm of a repetition's row. Here a repetition's row is `τ/2`, with `0 < τ`.
-/
theorem log_stayMass (β : ℝ) :
    ENNReal.log (2 * ENNReal.ofReal (τ / 2) ^ β)
      = ((Real.log 2 + β * Real.log (τ / 2) : ℝ) : EReal) := by
  have hτ2 : (0 : ℝ) < τ / 2 := by linarith
  rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_ofReal_of_pos hτ2,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ENNReal.log_ofReal_of_pos (by norm_num),
    ← EReal.coe_mul, ← EReal.coe_add]

include hA in
/-- **The census of the first cyclic rule**: a run of repetitions and one stop. Here the first
cyclic rule has the row `(τ/2, τ/2, 1 − τ)`. -/
theorem strataSum_one_eq (β : ℝ) (n : ℕ) :
    skeleton.strataSum P.output 1 (n + 1) β
      = (2 * ENNReal.ofReal (τ / 2) ^ β) ^ n * ENNReal.ofReal (1 - τ) ^ β := by
  rw [SelfLoopCensus.strataSum_eq P.output (output_nonneg P) β
    ({stayOneA, stayOneB} : Finset (skeleton.Production 1)) ({exitOne} : Finset (skeleton.Production
        1))
    stays_one_spec exit_one_spec cover_one n, sum_stays_one P hA β, sum_exit_one P hA β]

include hB in
/-- **The census of the second cyclic rule at an odd size**: a run of repetitions, each hanging one
leaf beside the continuation, and one stop. Here the second cyclic rule has the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem strataSum_two_odd (β : ℝ) (k : ℕ) :
    skeleton.strataSum P.output 2 (2 * k + 1) β
      = (2 * ENNReal.ofReal (τ / 2) ^ β) ^ k * ENNReal.ofReal (1 - τ) ^ β := by
  rw [PaddedSelfLoopCensus.strataSum_two_mul_add_one P.output (isDrawnRows P) β
    (by decide : (2 : Fin 4) ≠ 3) ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2))
    ({exitTwo} : Finset (skeleton.Production 2)) stays_two_spec exit_two_spec cover_two
    (strataSum_pad P β) k, sum_stays_two P hB β, sum_exit_two P hB β, mul_one]

/-- **The census of the second cyclic rule at an even size vanishes.** -/
theorem strataSum_two_even (β : ℝ) (k : ℕ) : skeleton.strataSum P.output 2 (2 * k) β = 0 :=
  PaddedSelfLoopCensus.strataSum_two_mul P.output (isDrawnRows P) β
    (by decide : (2 : Fin 4) ≠ 3) ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2))
    ({exitTwo} : Finset (skeleton.Production 2)) stays_two_spec exit_two_spec cover_two
    (strataSum_pad P β) k

include hτ0 hτ1 hA in
/-- **The growth rate of the first cyclic rule** is the logarithm of its repeating row mass. Here
`0 < τ < 1` and the first cyclic rule has the row `(τ/2, τ/2, 1 − τ)`. -/
theorem pressure_one_eq (β : ℝ) :
    skeleton.pressure P.output 1 β = ((Real.log 2 + β * Real.log (τ / 2) : ℝ) : EReal) := by
  have hτ2 : (0 : ℝ) < τ / 2 := by linarith
  have hτe : (0 : ℝ) < 1 - τ := by linarith
  have hs := sum_stays_one P hA β
  have he := sum_exit_one P hA β
  rw [SelfLoopCensus.pressure_eq_log P.output (output_nonneg P) β
      ({stayOneA, stayOneB} : Finset (skeleton.Production 1)) ({exitOne} : Finset
          (skeleton.Production 1))
      stays_one_spec exit_one_spec cover_one
      (by rw [hs]; exact mul_ne_zero two_ne_zero (ENNReal.ofReal_rpow_pos hτ2 β).ne')
      (by rw [hs]; exact ENNReal.mul_ne_top (by norm_num) (ENNReal.ofReal_rpow_ne_top hτ2 β))
      (by rw [he]; exact (ENNReal.ofReal_rpow_pos hτe β).ne')
      (by rw [he]; exact ENNReal.ofReal_rpow_ne_top hτe β),
    hs, log_stayMass hτ0 β]

include hτ0 hτ1 hB in
/-- **The growth rate of the second cyclic rule** is half the logarithm of its repeating row mass:
the same mass over twice the size. Here `0 < τ < 1` and the second cyclic rule has the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem pressure_two_eq (β : ℝ) :
    skeleton.pressure P.output 2 β
      = (((Real.log 2 + β * Real.log (τ / 2)) / 2 : ℝ) : EReal) := by
  have hτ2 : (0 : ℝ) < τ / 2 := by linarith
  have hτe : (0 : ℝ) < 1 - τ := by linarith
  have hs := sum_stays_two P hB β
  have he := sum_exit_two P hB β
  refine PaddedSelfLoopCensus.pressure_eq_half_log P.output (isDrawnRows P) β
    (by decide : (2 : Fin 4) ≠ 3) ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2))
    ({exitTwo} : Finset (skeleton.Production 2)) stays_two_spec exit_two_spec cover_two
    (strataSum_pad P β) ?_ ?_ ?_ ?_ ?_
  · rw [mul_one, hs]
    exact log_stayMass hτ0 β
  · rw [mul_one, hs]
    exact mul_ne_zero two_ne_zero (ENNReal.ofReal_rpow_pos hτ2 β).ne'
  · rw [mul_one, hs]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.ofReal_rpow_ne_top hτ2 β)
  · rw [he]
    exact (ENNReal.ofReal_rpow_pos hτe β).ne'
  · rw [he]
    exact ENNReal.ofReal_rpow_ne_top hτe β

/-- **The census of the start rule** is the sum of the two cyclic rules' censuses one size down,
each weighted by the row of the production that enters it, raised to the order `β`. -/
theorem strataSum_zero_eq (β : ℝ) (n : ℕ) :
    skeleton.strataSum P.output 0 (n + 1) β
      = ENNReal.ofReal (P.output 0 toOne) ^ β * skeleton.strataSum P.output 1 n β
        + ENNReal.ofReal (P.output 0 toTwo) ^ β * skeleton.strataSum P.output 2 n β := by
  rw [SelfLoopCensus.strataSum_root_split P.output (output_nonneg P) β
      (by omega : 1 ≤ n + 1), sum_production_zero,
    SelfLoopCensus.tsum_offspring_single mult_toOne P.output β (n + 1 - 1),
    SelfLoopCensus.tsum_offspring_single mult_toTwo P.output β (n + 1 - 1),
    show n + 1 - 1 = n from rfl]

include hτ0 hτ1 hA hB in
/-- **The growth rate from the start is the greater of the two cyclic rules' rates.** Here
`0 < τ < 1` and each cyclic rule has the row `(τ/2, τ/2, 1 − τ)`. -/
theorem pressure_zero_eq (β : ℝ) :
    skeleton.pressure P.output 0 β
      = ((max (Real.log 2 + β * Real.log (τ / 2))
          ((Real.log 2 + β * Real.log (τ / 2)) / 2) : ℝ) : EReal) := by
  have hτ2 : (0 : ℝ) < τ / 2 := by linarith
  have hτe : (0 : ℝ) < 1 - τ := by linarith
  have ha : (0 : ℝ) < P.output 0 toOne := P.output_pos 0 toOne
  have hb : (0 : ℝ) < P.output 0 toTwo := P.output_pos 0 toTwo
  have heven : ∀ k : ℕ, skeleton.strataSum P.output 0 (2 * k + 2) β
      = ENNReal.ofReal (P.output 0 toOne) ^ β * ENNReal.ofReal (1 - τ) ^ β
          * (2 * ENNReal.ofReal (τ / 2) ^ β) ^ (2 * k)
        + ENNReal.ofReal (P.output 0 toTwo) ^ β * ENNReal.ofReal (1 - τ) ^ β
          * (2 * ENNReal.ofReal (τ / 2) ^ β) ^ k := by
    intro k
    rw [show 2 * k + 2 = 2 * k + 1 + 1 from by ring, strataSum_zero_eq P β (2 * k + 1),
      strataSum_one_eq P hA β (2 * k), strataSum_two_odd P hB β k]
    ring
  have hodd : ∀ k : ℕ, skeleton.strataSum P.output 0 (2 * k + 3) β
      = ENNReal.ofReal (P.output 0 toOne) ^ β * ENNReal.ofReal (1 - τ) ^ β
          * (2 * ENNReal.ofReal (τ / 2) ^ β) ^ (2 * k + 1) := by
    intro k
    have e1 : skeleton.strataSum P.output 1 (2 * k + 2) β
        = (2 * ENNReal.ofReal (τ / 2) ^ β) ^ (2 * k + 1) * ENNReal.ofReal (1 - τ) ^ β := by
      rw [show 2 * k + 2 = 2 * k + 1 + 1 from by ring]
      exact strataSum_one_eq P hA β (2 * k + 1)
    have e2 : skeleton.strataSum P.output 2 (2 * k + 2) β = 0 := by
      rw [show 2 * k + 2 = 2 * (k + 1) from by ring]
      exact strataSum_two_even P β (k + 1)
    rw [show 2 * k + 3 = 2 * k + 2 + 1 from by ring, strataSum_zero_eq P β (2 * k + 2), e1, e2,
      mul_zero, add_zero]
    ring
  rw [skeleton.pressure_eq P.output 0 β]
  exact PaddedSelfLoopCensus.expGrowthSup_of_branch
    (mul_ne_zero two_ne_zero (ENNReal.ofReal_rpow_pos hτ2 β).ne')
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.ofReal_rpow_ne_top hτ2 β)) (log_stayMass hτ0 β)
    (mul_ne_zero (ENNReal.ofReal_rpow_pos ha β).ne' (ENNReal.ofReal_rpow_pos hτe β).ne')
    (ENNReal.mul_ne_top (ENNReal.ofReal_rpow_ne_top ha β) (ENNReal.ofReal_rpow_ne_top hτe β))
    (mul_ne_zero (ENNReal.ofReal_rpow_pos hb β).ne' (ENNReal.ofReal_rpow_pos hτe β).ne')
    (ENNReal.mul_ne_top (ENNReal.ofReal_rpow_ne_top hb β) (ENNReal.ofReal_rpow_ne_top hτe β)) heven
        hodd

end Strata

/-! ### The order where both rates vanish -/

section Root

variable {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)

include hτ0 hτ1 in
/-- A repetition's row is below one, so its logarithm is negative. Here a repetition's row is `τ/2`,
with `0 < τ < 1`. -/
theorem log_half_neg : Real.log (τ / 2) < 0 := Real.log_neg (by linarith) (by linarith)

include hτ0 hτ1 in
/-- The reciprocal of a repetition's row is above one, so its logarithm is positive. Here a
repetition's row is `τ/2`, with `0 < τ < 1`. -/
theorem log_inv_half_pos : 0 < Real.log (2 / τ) :=
  Real.log_pos (by rw [lt_div_iff₀ hτ0]; linarith)

/-- The logarithms of `τ/2` and of `2/τ` are opposite. -/
theorem log_half_eq_neg : Real.log (τ / 2) = -Real.log (2 / τ) := by
  rw [← Real.log_inv, inv_div]

include hτ0 hτ1 in
/-- The common root of the two rates is a positive order. Here it is `log 2 / log (2/τ)`, with
`0 < τ < 1`. -/
theorem root_pos : 0 < Real.log 2 / Real.log (2 / τ) :=
  div_pos (Real.log_pos one_lt_two) (log_inv_half_pos hτ0 hτ1)

include hτ0 hτ1 in
/-- **Both rates vanish at the common root**: the branching gain is exactly cancelled there. Here
the root is `log 2 / log (2/τ)`, with `0 < τ < 1`. -/
theorem rate_root_eq_zero :
    Real.log 2 + Real.log 2 / Real.log (2 / τ) * Real.log (τ / 2) = 0 := by
  have h : Real.log (2 / τ) ≠ 0 := (log_inv_half_pos hτ0 hτ1).ne'
  rw [log_half_eq_neg]
  field_simp
  ring

end Root

/-! ### The corner -/

section Corner

variable {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (P : skeleton.PricedGrammar)
  (hA : ∀ p, P.output 1 p = if p.val ≤ 1 then τ / 2 else 1 - τ)
  (hB : ∀ p, P.output 2 p = if p.val ≤ 1 then τ / 2 else 1 - τ)

include hτ0 hτ1 hA in
/-- **The component rate of the first cyclic rule's component** is the rate read at its only rule.
Here `0 < τ < 1` and the first cyclic rule has the row `(τ/2, τ/2, 1 − τ)`. -/
theorem componentPressure_one_eq (C : skeleton.CycComponent) (hC : C.1 = {1}) (β : ℝ) :
    skeleton.componentPressure P.output C β
      = ((Real.log 2 + β * Real.log (τ / 2) : ℝ) : EReal) := by
  rw [Skeleton.componentPressure_eq, hC]
  simp only [Finset.mem_singleton, iSup_iSup_eq_left]
  exact pressure_one_eq hτ0 hτ1 P hA β

include hτ0 hτ1 hB in
/-- **The component rate of the second cyclic rule's component** is the rate read at its only rule,
`(log 2 + β·log(τ/2))/2`. Here `0 < τ < 1` and the second cyclic rule has the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem componentPressure_two_eq (C : skeleton.CycComponent) (hC : C.1 = {2}) (β : ℝ) :
    skeleton.componentPressure P.output C β
      = (((Real.log 2 + β * Real.log (τ / 2)) / 2 : ℝ) : EReal) := by
  rw [Skeleton.componentPressure_eq, hC]
  simp only [Finset.mem_singleton, iSup_iSup_eq_left]
  exact pressure_two_eq hτ0 hτ1 P hB β

include hτ0 hτ1 hA hB in
/-- **At and below the common root the curve is the unpadded rate**: that rate is nonnegative there,
so it is the greater of the two. Here `0 < τ < 1` and each cyclic rule has the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem realPressure_le_root (β : ℝ) (h : β ≤ Real.log 2 / Real.log (2 / τ)) :
    skeleton.realPressure P.output 0 β = Real.log 2 + β * Real.log (τ / 2) := by
  have hs := log_half_neg hτ0 hτ1
  have hr := rate_root_eq_zero hτ0 hτ1 (τ := τ)
  have key : Real.log 2 + β * Real.log (τ / 2)
      = (Real.log 2 / Real.log (2 / τ) - β) * -Real.log (τ / 2) := by
    linear_combination hr
  have hnn : 0 ≤ Real.log 2 + β * Real.log (τ / 2) := by
    rw [key]
    exact mul_nonneg (by linarith) (by linarith)
  rw [Skeleton.realPressure_apply, pressure_zero_eq hτ0 hτ1 P hA hB β, EReal.toReal_coe,
    max_eq_left (by linarith)]

include hτ0 hτ1 hA hB in
/-- **At and above the common root the curve is half the unpadded rate**: that rate is nonpositive
there, so half of it is the greater of the two. Here `0 < τ < 1` and each cyclic rule has the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem realPressure_ge_root (β : ℝ) (h : Real.log 2 / Real.log (2 / τ) ≤ β) :
    skeleton.realPressure P.output 0 β = (Real.log 2 + β * Real.log (τ / 2)) / 2 := by
  have hs := log_half_neg hτ0 hτ1
  have hr := rate_root_eq_zero hτ0 hτ1 (τ := τ)
  have key : Real.log 2 + β * Real.log (τ / 2)
      = (Real.log 2 / Real.log (2 / τ) - β) * -Real.log (τ / 2) := by
    linear_combination hr
  have hnp : Real.log 2 + β * Real.log (τ / 2) ≤ 0 := by
    rw [key]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Skeleton.realPressure_apply, pressure_zero_eq hτ0 hτ1 P hA hB β, EReal.toReal_coe,
    max_eq_right (by linarith)]

include hτ0 hτ1 hA hB in
/-- **The curve vanishes at the common root.** Here `0 < τ < 1` and each cyclic rule has the row
`(τ/2, τ/2, 1 − τ)`. -/
theorem realPressure_root :
    skeleton.realPressure P.output 0 (Real.log 2 / Real.log (2 / τ)) = 0 := by
  rw [realPressure_le_root hτ0 hτ1 P hA hB _ le_rfl]
  exact rate_root_eq_zero hτ0 hτ1

include hτ0 hτ1 hA hB in
/-- **The census grows**: the branching gain is the growth rate at order zero. Here `0 < τ < 1` and
each cyclic rule has the row `(τ/2, τ/2, 1 − τ)`. -/
theorem censusGrowth_pos : 0 < skeleton.censusGrowth P.output 0 := by
  rw [Skeleton.censusGrowth_eq, pressure_zero_eq hτ0 hτ1 P hA hB 0]
  refine EReal.coe_pos.2 ?_
  calc (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    _ = Real.log 2 + (0 : ℝ) * Real.log (τ / 2) := by ring
    _ ≤ max (Real.log 2 + (0 : ℝ) * Real.log (τ / 2))
        ((Real.log 2 + (0 : ℝ) * Real.log (τ / 2)) / 2) := le_max_left _ _

include hτ0 hτ1 hA hB in
/-- **The discovery exponent is the common root** `log 2 / log (2 / τ)` of the two rates. Here
`0 < τ < 1` and each cyclic rule has the row `(τ/2, τ/2, 1 − τ)`. -/
theorem discoveryExponent_eq :
    skeleton.discoveryExponent P.output 0 = Real.log 2 / Real.log (2 / τ) := by
  have : Nonempty ((R : Fin 4) × skeleton.Production R) := ⟨⟨0, toOne⟩⟩
  exact ((skeleton.discoveryExponent_root (isDrawnRows P)
    (censusGrowth_pos hτ0 hτ1 P hA hB) not_isAcyclicBelow_zero).2.2.2 _
      (root_pos hτ0 hτ1).le (realPressure_root hτ0 hτ1 P hA hB)).symm

include hτ0 hτ1 hA hB in
/-- **The left slope at the common root is the logarithm of a repetition's row.** Here `0 < τ < 1`
and each cyclic rule has the row `(τ/2, τ/2, 1 − τ)`. -/
theorem leftDeriv_eq :
    ConvexPressure.leftDeriv (skeleton.realPressure P.output 0)
        (Real.log 2 / Real.log (2 / τ)) = Real.log (τ / 2) := by
  have hderiv : HasDerivAt (fun β : ℝ => Real.log 2 + β * Real.log (τ / 2)) (Real.log (τ / 2))
      (Real.log 2 / Real.log (2 / τ)) := by
    simpa using ((hasDerivAt_id (Real.log 2 / Real.log (2 / τ))).mul_const
      (Real.log (τ / 2))).const_add (Real.log 2)
  have hcongr : Set.EqOn (skeleton.realPressure P.output 0)
      (fun β : ℝ => Real.log 2 + β * Real.log (τ / 2))
      (Set.Iio (Real.log 2 / Real.log (2 / τ))) := fun β hβ =>
    realPressure_le_root hτ0 hτ1 P hA hB β (Set.mem_Iio.1 hβ).le
  have hx : skeleton.realPressure P.output 0 (Real.log 2 / Real.log (2 / τ))
      = Real.log 2 + Real.log 2 / Real.log (2 / τ) * Real.log (τ / 2) :=
    realPressure_le_root hτ0 hτ1 P hA hB _ le_rfl
  exact (derivWithin_congr hcongr hx).trans
    (hderiv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _))

include hτ0 hτ1 hA hB in
/-- **The right slope at the common root is half the left one.** Here `0 < τ < 1` and each cyclic
rule has the row `(τ/2, τ/2, 1 − τ)`. -/
theorem rightDeriv_eq :
    ConvexPressure.rightDeriv (skeleton.realPressure P.output 0)
        (Real.log 2 / Real.log (2 / τ)) = Real.log (τ / 2) / 2 := by
  have hderiv : HasDerivAt (fun β : ℝ => (Real.log 2 + β * Real.log (τ / 2)) / 2)
      (Real.log (τ / 2) / 2) (Real.log 2 / Real.log (2 / τ)) := by
    refine HasDerivAt.div_const ?_ 2
    simpa using ((hasDerivAt_id (Real.log 2 / Real.log (2 / τ))).mul_const
      (Real.log (τ / 2))).const_add (Real.log 2)
  have hcongr : Set.EqOn (skeleton.realPressure P.output 0)
      (fun β : ℝ => (Real.log 2 + β * Real.log (τ / 2)) / 2)
      (Set.Ioi (Real.log 2 / Real.log (2 / τ))) := fun β hβ =>
    realPressure_ge_root hτ0 hτ1 P hA hB β (Set.mem_Ioi.1 hβ).le
  have hx : skeleton.realPressure P.output 0 (Real.log 2 / Real.log (2 / τ))
      = (Real.log 2 + Real.log 2 / Real.log (2 / τ) * Real.log (τ / 2)) / 2 := by
    rw [realPressure_root hτ0 hτ1 P hA hB, rate_root_eq_zero hτ0 hτ1 (τ := τ), zero_div]
  exact (derivWithin_congr hcongr hx).trans
    (hderiv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _))

include hτ0 hτ1 hA hB in
/-- **The curve is not differentiable at the discovery exponent**: its two one-sided slopes there
differ, being in the ratio two with a nonzero value. Here `0 < τ < 1` and each cyclic rule has the
row `(τ/2, τ/2, 1 − τ)`. -/
theorem not_differentiableAt :
    ¬ DifferentiableAt ℝ (skeleton.realPressure P.output 0)
      (Real.log 2 / Real.log (2 / τ)) := by
  intro h
  have hl : derivWithin (skeleton.realPressure P.output 0)
      (Set.Iio (Real.log 2 / Real.log (2 / τ))) (Real.log 2 / Real.log (2 / τ))
      = Real.log (τ / 2) := leftDeriv_eq hτ0 hτ1 P hA hB
  have hr : derivWithin (skeleton.realPressure P.output 0)
      (Set.Ioi (Real.log 2 / Real.log (2 / τ))) (Real.log 2 / Real.log (2 / τ))
      = Real.log (τ / 2) / 2 := rightDeriv_eq hτ0 hτ1 P hA hB
  rw [h.derivWithin (uniqueDiffWithinAt_Iio _)] at hl
  rw [h.derivWithin (uniqueDiffWithinAt_Ioi _), hl] at hr
  have hneg := log_half_neg hτ0 hτ1 (τ := τ)
  linarith

end Corner

/-! ### The witness, assembled -/

/-- **The corner witness.** For `0 < τ < 1`, at every strictly positive charge a priced grammar
exists whose two cyclic rules carry the row `(τ/2, τ/2, 1 − τ)`; each cyclic rule is a cyclic
component on its own; and at every such priced grammar the grammar is admissible at the start, its
law is subcritical, the first cyclic rule's component rate is `log 2 + β·log(τ/2)`, the second's is
exactly half it, the rate from the start is the greater of the two, they vanish together at
`log 2 / log(2/τ)`, which is the discovery exponent, and the curve has a corner there: the left
slope is `log(τ/2)`, the right slope half it, and the curve is not differentiable. -/
theorem corner_pressure_witness (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
      ∃ P : skeleton.PricedGrammar, P.charge = γ ∧
        (∀ p, P.output 1 p = if p.val ≤ 1 then τ / 2 else 1 - τ) ∧
        ∀ p, P.output 2 p = if p.val ≤ 1 then τ / 2 else 1 - τ) ∧
    (∃ C : skeleton.CycComponent, C.1 = {1}) ∧ (∃ C : skeleton.CycComponent, C.1 = {2}) ∧
    ∀ P : skeleton.PricedGrammar,
      (∀ p, P.output 1 p = if p.val ≤ 1 then τ / 2 else 1 - τ) →
      (∀ p, P.output 2 p = if p.val ≤ 1 then τ / 2 else 1 - τ) →
      skeleton.IsAdmissibleGrammar 0 P.charge ∧
      skeleton.IsSubcriticalLaw P.output ∧
      (∀ C : skeleton.CycComponent, C.1 = {1} → ∀ β : ℝ,
        skeleton.componentPressure P.output C β =
          ((Real.log 2 + β * Real.log (τ / 2) : ℝ) : EReal)) ∧
      (∀ C : skeleton.CycComponent, C.1 = {2} → ∀ β : ℝ,
        skeleton.componentPressure P.output C β =
          (((Real.log 2 + β * Real.log (τ / 2)) / 2 : ℝ) : EReal)) ∧
      (∀ β : ℝ, P.pressure 0 β =
        ((max (Real.log 2 + β * Real.log (τ / 2))
          ((Real.log 2 + β * Real.log (τ / 2)) / 2) : ℝ) : EReal)) ∧
      P.discoveryExponent 0 = Real.log 2 / Real.log (2 / τ) ∧
      P.realPressure 0 (Real.log 2 / Real.log (2 / τ)) = 0 ∧
      ConvexPressure.leftDeriv (P.realPressure 0) (Real.log 2 / Real.log (2 / τ)) =
        Real.log (τ / 2) ∧
      ConvexPressure.rightDeriv (P.realPressure 0) (Real.log 2 / Real.log (2 / τ)) =
        Real.log (τ / 2) / 2 ∧
      ¬ DifferentiableAt ℝ (P.realPressure 0) (Real.log 2 / Real.log (2 / τ)) := by
  refine ⟨fun γ hγ => exists_pricedGrammar hτ0 hτ1 γ hγ, cycComponent_one, cycComponent_two,
    fun P hA hB => ⟨isAdmissibleGrammar P.charge_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact isSubcriticalLaw_of_diag hτ1 (output_nonneg P)
      (meanMatrix_one_one P.output hA) (meanMatrix_two_two P.output hB)
  · exact fun C hC β => componentPressure_one_eq hτ0 hτ1 P hA C hC β
  · exact fun C hC β => componentPressure_two_eq hτ0 hτ1 P hB C hC β
  · exact fun β => pressure_zero_eq hτ0 hτ1 P hA hB β
  · exact discoveryExponent_eq hτ0 hτ1 P hA hB
  · exact realPressure_root hτ0 hτ1 P hA hB
  · exact leftDeriv_eq hτ0 hτ1 P hA hB
  · exact rightDeriv_eq hτ0 hτ1 P hA hB
  · exact not_differentiableAt hτ0 hτ1 P hA hB

end CornerPressureWitness

end PricedGrammars
