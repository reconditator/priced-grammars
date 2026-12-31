/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Census.DominantComponentPressure
public import PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.SelfLoopCensus
import PricedGrammars.DerivationLaw.Census.StratumRecursion
import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
import PricedGrammars.DerivationLaw.Entropy.SizeConditionedEquipartition
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# Equipartition fails at a corner of the pressure

A start rule `0` chooses between two rules `1` and `2`, each a cyclic component on its own (a
self-loop of the dependency graph): `0 → ⟨1⟩ | ⟨2⟩`, `1 → ⟨1⟩ | ⟨1⟩ | ε`, `2 → ⟨2⟩ | ⟨2⟩ | ε`.
Rule `1` repeats itself by one of two productions, at rows `2/5` and `1/5`, or stops at `2/5`;
rule `2` repeats by one of two productions at `3/10` each, or stops at `2/5`. Both cyclic
components repeat with total row `3/5` and stop with `2/5`, so a derivation of size `k + 2` from the
start has mass `(3/5)^k·(2/5)` through either cyclic component, times the start's row into that
component: conditioned on the size, the cyclic component entered is chosen by the start's row alone,
at every size. Inside each cyclic component the code length per node settles at the component's own
rate — `−(⅔ ln(2/5) + ⅓ ln(1/5))` in the first, `−ln(3/10)` in the second — and the two rates
differ. So the size-conditioned code length per node converges in distribution to a two-point law
and in probability to nothing. The two cyclic components' growth rates `ln((2/5)^β + (1/5)^β)` and
`ln(2·(3/10)^β)` tie at order one with different slopes, so the pressure from the start, their
maximum, has a corner there: differentiability at order one cannot be dropped from equipartition.

## Main definitions

* `EquipartitionCornerWitness.graft` — the derivation that applies a single-reference production
  at the root and continues with a given derivation.
* `EquipartitionCornerWitness.skeleton` — the three-rule skeleton.
* `EquipartitionCornerWitness.rows` — rows used only to show that priced grammars carrying the
  prescribed rows at the cyclic rules exist (through the chart).
* `EquipartitionCornerWitness.massOne`, `massTwo`, `massExit` — the repeating and terminating row
  masses at order `β`.

## Main results

The results below about a priced grammar take one on the witness skeleton with the prescribed rows
at rules `1` and `2`.

* `EquipartitionCornerWitness.derivationMeasure_image_graft` — grafting multiplies the derivation
  law by the row of the root production, at a single-reference production and proper subcritical
  rows (any skeleton).
* `EquipartitionCornerWitness.cond_zero_eq` — the size-conditioned law from the start is the
  mixture of the two cyclic components' size-conditioned laws, weighted by the start's row.
* `EquipartitionCornerWitness.pressure_zero_eq`, `leftDeriv_eq`, `rightDeriv_eq`,
  `not_differentiableAt` — the pressure and its corner at order one.
* `EquipartitionCornerWitness.isLowestDominantComponent_one`, `isLowestDominantComponent_two` — both
  cyclic components are lowest dominant at order one.
* `EquipartitionCornerWitness.tendsto_cond_near_one`, `tendsto_cond_near_two` — the two atoms.
* `EquipartitionCornerWitness.not_tendsto_cond_const` — no constant carries the conditioned mass
  along the occupied classes of either cyclic component.
* `EquipartitionCornerWitness.equipartition_corner_witness` — everything assembled.

## Modeling decisions

* **Pricing coordinates.** The priced grammar is produced by the chart from a strictly positive
  charge and a share vector; the prescribed rows at the cyclic rules are named by the pricing
  output. No probability row is written, edited, tilted or mixed; the start's row is left free, a
  pricing output, so both of its entries are positive and the mixture is non-degenerate.
* **Every priced grammar, not a chosen one.** The conclusions hold at every priced grammar whose
  cyclic rules carry the prescribed rows.
* **Each cyclic component's law of large numbers** is the general concentration theorem read from
  the component's own rule, where the pressure is smooth; the start's law is split into the two
  cyclic components by grafting.

## Scope

This module is a witness: a hand-built grammar showing that the size-conditioned code length per
node need not converge in probability to a constant when the pressure from the start is not
differentiable at order one; apart from the facts about grafting on an arbitrary skeleton, such as
`EquipartitionCornerWitness.derivationMeasure_image_graft`, nothing here is a result about every
admissible grammar.

1. **One skeleton.** Nothing here classifies the corners at which equipartition fails; this is one
   exhibited, with two cyclic components tied at order one.
2. **No general mixture limit.** Whether a mixture limit of the code length per node can be stated
   at a corner in general is not addressed. That it is not a function of the pressure is shown in
   `EquipartitionCornerSplitWitness`.

## Tags

equipartition, corner, pressure, mixture, witness, one-sided derivative
-/

@[expose] public section

open Filter MeasureTheory

open scoped ENNReal Topology

namespace PricedGrammars

namespace EquipartitionCornerWitness

open Skeleton

/-! ### Grafting a derivation under a single-reference production -/

section Graft

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {R S : V}
  {p : G.Production R}

/-- Under a production referencing the rule `S` once and nothing else, every reference of the
production is to `S`. -/
theorem fst_eq_of_mult (hp : ∀ T, G.mult R p T = if T = S then 1 else 0)
    (x : Σ U : V, Fin (G.mult R p U)) : S = x.1 := by
  by_contra h
  have hlt : (x.2 : ℕ) < G.mult R p x.1 := x.2.isLt
  have h0 : G.mult R p x.1 = 0 := by rw [hp, if_neg (Ne.symm h)]
  omega

/-- **Grafting**: the derivation from `R` that applies the single-reference production `p` at the
root and continues with the derivation `σ` from `S`. -/
def graft (hp : ∀ T, G.mult R p T = if T = S then 1 else 0) (σ : G.Derivation S) :
    G.Derivation R :=
  Derivation.node p fun T i => cast (congrArg G.Derivation (fst_eq_of_mult hp ⟨T, i⟩)) σ

/-- The one reference of a single-reference production. -/
def offspringRef (hp : ∀ T, G.mult R p T = if T = S then 1 else 0) :
    Σ U : V, Fin (G.mult R p U) :=
  ⟨S, ⟨0, by rw [hp, if_pos rfl]; exact Nat.one_pos⟩⟩

/-- The likelihood of a grafted derivation is the row of the production times the likelihood of
the continuation. -/
theorem prob_graft (hp : ∀ T, G.mult R p T = if T = S then 1 else 0) (Q : G.ProdFun)
    (σ : G.Derivation S) : (graft hp σ).prob Q = Q R p * σ.prob Q := by
  have := SelfLoopCensus.subsingleton_offspring hp
  rw [graft, Derivation.prob_node, Fintype.prod_subsingleton _ (offspringRef hp)]
  rfl

/-- The size of a grafted derivation is one more than the size of the continuation. -/
theorem nodeCount_graft (hp : ∀ T, G.mult R p T = if T = S then 1 else 0)
    (σ : G.Derivation S) :
    DerivationLaw.nodeCount (graft hp σ) = DerivationLaw.nodeCount σ + 1 := by
  have := SelfLoopCensus.subsingleton_offspring hp
  rw [graft, DerivationLaw.nodeCount_node, Fintype.sum_subsingleton _ (offspringRef hp),
    add_comm]
  rfl

/-- Grafting is injective. -/
theorem graft_injective (hp : ∀ T, G.mult R p T = if T = S then 1 else 0) :
    Function.Injective (graft hp) := by
  intro σ σ' h
  have h' := RootConditioning.node_injective p
    (a₁ := fun x => cast (congrArg G.Derivation (fst_eq_of_mult hp x)) σ)
    (a₂ := fun x => cast (congrArg G.Derivation (fst_eq_of_mult hp x)) σ') h
  exact (cast_inj _).1 (congrFun h' (offspringRef hp))

/-- The grafted derivations are exactly the derivations whose root applies `p`. -/
theorem range_graft (hp : ∀ T, G.mult R p T = if T = S then 1 else 0) :
    Set.range (graft hp) = {τ : G.Derivation R | ∃ ch, τ = Derivation.node p ch} := by
  have hsub := SelfLoopCensus.subsingleton_offspring hp
  rw [← RootConditioning.range_node_eq p]
  ext τ
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨fun x => cast (congrArg G.Derivation (fst_eq_of_mult hp x)) σ, rfl⟩
  · rintro ⟨c, rfl⟩
    refine ⟨cast (congrArg G.Derivation (fst_eq_of_mult hp (offspringRef hp)).symm)
      (c (offspringRef hp)), ?_⟩
    simp only [graft]
    congr 1
    funext T i
    have hx : (⟨T, i⟩ : Σ U : V, Fin (G.mult R p U)) = offspringRef hp := Subsingleton.elim _ _
    rw [show c ⟨T, i⟩ = cast (congrArg (fun x : (Σ U : V, Fin (G.mult R p U)) =>
        G.Derivation x.1) hx.symm) (c (offspringRef hp)) by
      rw [eq_comm, cast_eq_iff_heq]; congr 1; exact hx.symm]
    simp only [cast_cast]

/-- The code length of a grafted derivation is the code length of the continuation plus the code
length `−ln Q(p)` of the root production, at positive likelihoods. -/
theorem codeLength_graft (hp : ∀ T, G.mult R p T = if T = S then 1 else 0) {Q : G.ProdFun}
    (hQ : 0 < Q R p) {σ : G.Derivation S} (hσ : 0 < σ.prob Q) :
    (graft hp σ).codeLength Q = σ.codeLength Q - Real.log (Q R p) := by
  rw [Derivation.codeLength_eq, Derivation.codeLength_eq, prob_graft,
    Real.log_mul hQ.ne' hσ.ne']
  ring

/-- **The derivation law of grafted derivations**: under proper subcritical rows, the mass of the
grafted image of a set of derivations from `S` is the row of the production times its mass. -/
theorem derivationMeasure_image_graft (hp : ∀ T, G.mult R p T = if T = S then 1 else 0)
    {Q : G.ProdFun} (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (A : Set (G.Derivation S)) :
    G.derivationMeasure Q hQp R (graft hp '' A) =
      ENNReal.ofReal (Q R p) * G.derivationMeasure Q hQp S A := by
  rw [SizeEquipartition.derivationMeasure_eq_tsum hQp hsub,
    SizeEquipartition.derivationMeasure_eq_tsum hQp hsub,
    ← (graft_injective hp).tsum_eq
      ((Set.support_indicator_subset).trans (Set.image_subset_range _ _)),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun σ => ?_
  by_cases hσ : σ ∈ A
  · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hσ), Set.indicator_of_mem hσ, prob_graft,
      ENNReal.ofReal_mul (hQp.1 R p)]
  · rw [Set.indicator_of_notMem (fun h => hσ ((graft_injective hp).mem_set_image.1 h)),
      Set.indicator_of_notMem hσ, mul_zero]

end Graft

/-! ### The skeleton -/

/-- **The witness skeleton**, with three rules: the start `0` chooses between the rules `1` and `2`;
each repeats itself by either of two productions or stops by a third. -/
abbrev skeleton : Skeleton (Fin 3) where
  Production R := Fin (![2, 3, 3] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S :=
    if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) ∨
      (R = 1 ∧ p.val ≤ 1 ∧ S = 1) ∨ (R = 2 ∧ p.val ≤ 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The production of the start rule of the witness skeleton that enters rule `1`. -/
def toOne : skeleton.Production 0 := ⟨0, by decide⟩

/-- The production of the start rule of the witness skeleton that enters rule `2`. -/
def toTwo : skeleton.Production 0 := ⟨1, by decide⟩

/-- The first repeating production of rule `1` of the witness skeleton. -/
def stayOneA : skeleton.Production 1 := ⟨0, by decide⟩

/-- The second repeating production of rule `1` of the witness skeleton. -/
def stayOneB : skeleton.Production 1 := ⟨1, by decide⟩

/-- The terminating production of rule `1` of the witness skeleton. -/
def exitOne : skeleton.Production 1 := ⟨2, by decide⟩

/-- The first repeating production of rule `2` of the witness skeleton. -/
def stayTwoA : skeleton.Production 2 := ⟨0, by decide⟩

/-- The second repeating production of rule `2` of the witness skeleton. -/
def stayTwoB : skeleton.Production 2 := ⟨1, by decide⟩

/-- The terminating production of rule `2` of the witness skeleton. -/
def exitTwo : skeleton.Production 2 := ⟨2, by decide⟩

/-- Rule `1` of the witness skeleton derives a finite tree. -/
theorem productive_one : skeleton.IsProductive 1 :=
  Skeleton.IsProductive.step (G := skeleton) (R := 1) exitOne fun _ h => absurd rfl h

/-- Rule `2` of the witness skeleton derives a finite tree. -/
theorem productive_two : skeleton.IsProductive 2 :=
  Skeleton.IsProductive.step (G := skeleton) (R := 2) exitTwo fun _ h => absurd rfl h

/-- Every rule of the witness skeleton derives a finite tree. -/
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

/-! ### What each production references -/

/-- The first production of the start rule of the witness skeleton references rule `1` once and
nothing else. -/
theorem mult_toOne (T : Fin 3) : skeleton.mult 0 toOne T = if T = 1 then 1 else 0 := by
  by_cases h : T = 1 <;> simp [toOne, h]

/-- The second production of the start rule of the witness skeleton references rule `2` once and
nothing else. -/
theorem mult_toTwo (T : Fin 3) : skeleton.mult 0 toTwo T = if T = 2 then 1 else 0 := by
  by_cases h : T = 2 <;> simp [toTwo, h]

/-- A repeating production of rule `1` of the witness skeleton references it once and nothing else.
-/
theorem mult_stayOne {p : skeleton.Production 1} (hp : p.val ≤ 1) (T : Fin 3) :
    skeleton.mult 1 p T = if T = 1 then 1 else 0 := by
  by_cases h : T = 1 <;> simp [h, hp]

/-- A repeating production of rule `2` of the witness skeleton references it once and nothing else.
-/
theorem mult_stayTwo {p : skeleton.Production 2} (hp : p.val ≤ 1) (T : Fin 3) :
    skeleton.mult 2 p T = if T = 2 then 1 else 0 := by
  by_cases h : T = 2 <;> simp [h, hp]

/-- No production of the witness skeleton references its start rule. -/
theorem mult_zero {T : Fin 3} (p : skeleton.Production T) : skeleton.mult T p 0 = 0 := by
  simp

/-! ### The productions of each rule, listed -/

/-- In the witness skeleton the productions of rule `1` are its two repeating ones and its
terminating one. -/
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

/-- In the witness skeleton the productions of rule `2` are its two repeating ones and its
terminating one. -/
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

/-- The productions of the start rule of the witness skeleton are its two entries. -/
theorem cover_zero (p : skeleton.Production 0) : p = toOne ∨ p = toTwo := by
  have h : p.val < 2 := p.isLt
  rcases (by omega : p.val = 0 ∨ p.val = 1) with h0 | h0
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext h0)

/-- A sum over the productions of the start rule of the witness skeleton is the first term plus the
second. -/
theorem sum_production_zero {M : Type*} [AddCommMonoid M] (f : skeleton.Production 0 → M) :
    ∑ p, f p = f toOne + f toTwo :=
  Fin.sum_univ_two f

/-- A sum over the productions of rule `1` of the witness skeleton is its three terms. -/
theorem sum_production_one {M : Type*} [AddCommMonoid M] (f : skeleton.Production 1 → M) :
    ∑ p, f p = f stayOneA + f stayOneB + f exitOne := by
  rw [show (Finset.univ : Finset (skeleton.Production 1)) = {stayOneA, stayOneB, exitOne} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← add_assoc]

/-- A sum over the productions of rule `2` of the witness skeleton is its three terms. -/
theorem sum_production_two {M : Type*} [AddCommMonoid M] (f : skeleton.Production 2 → M) :
    ∑ p, f p = f stayTwoA + f stayTwoB + f exitTwo := by
  rw [show (Finset.univ : Finset (skeleton.Production 2)) = {stayTwoA, stayTwoB, exitTwo} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← add_assoc]

/-! ### Reach, the components, and admissibility -/

/-- Rule `1` is reachable from the start in the witness skeleton. -/
theorem reach_one : skeleton.Reach 0 1 :=
  CountFlow.UsedReaches.step CountFlow.UsedReaches.refl toOne trivial (by decide)

/-- Rule `2` is reachable from the start in the witness skeleton. -/
theorem reach_two : skeleton.Reach 0 2 :=
  CountFlow.UsedReaches.step CountFlow.UsedReaches.refl toTwo trivial (by decide)

/-- Every rule of the witness skeleton is reachable from the start. -/
theorem skeleton_preconditioned : skeleton.IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact reach_one
  · exact reach_two

/-- Rule `1` of the witness skeleton references exactly itself. -/
theorem refs_one_iff (S : Fin 3) : Condensation.Refs skeleton 1 S ↔ S = 1 := by
  constructor
  · rintro ⟨p, hp⟩
    by_contra h
    exact hp (by simp [h])
  · rintro rfl
    exact ⟨stayOneA, by decide⟩

/-- Rule `2` of the witness skeleton references exactly itself. -/
theorem refs_two_iff (S : Fin 3) : Condensation.Refs skeleton 2 S ↔ S = 2 := by
  constructor
  · rintro ⟨p, hp⟩
    by_contra h
    exact hp (by simp [h])
  · rintro rfl
    exact ⟨stayTwoA, by decide⟩

/-- The start of the witness skeleton references rule `1`. -/
theorem refs_zero_one : Condensation.Refs skeleton 0 1 := ⟨toOne, by decide⟩

/-- The start of the witness skeleton references rule `2`. -/
theorem refs_zero_two : Condensation.Refs skeleton 0 2 := ⟨toTwo, by decide⟩

/-- In the witness skeleton only rule `1` is reachable from rule `1`. -/
theorem reach_from_one {S : Fin 3} (h : Condensation.ReachByStep skeleton 1 S) : S = 1 := by
  induction h with
  | single hr => exact (refs_one_iff _).1 hr
  | tail _ hbc ih => exact (refs_one_iff _).1 (ih ▸ hbc)

/-- In the witness skeleton only rule `2` is reachable from rule `2`. -/
theorem reach_from_two {S : Fin 3} (h : Condensation.ReachByStep skeleton 2 S) : S = 2 := by
  induction h with
  | single hr => exact (refs_two_iff _).1 hr
  | tail _ hbc ih => exact (refs_two_iff _).1 (ih ▸ hbc)

/-- The component of rule `1` of the witness skeleton is `{1}`. -/
theorem component_one : Condensation.component skeleton 1 = {1} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨Condensation.mem_component_self _ _, fun S hS => ?_⟩
  rcases (Condensation.mem_component_iff _ _ _).1 hS with h | ⟨h1, _⟩
  · exact h
  · exact reach_from_one h1

/-- The component of rule `2` of the witness skeleton is `{2}`. -/
theorem component_two : Condensation.component skeleton 2 = {2} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨Condensation.mem_component_self _ _, fun S hS => ?_⟩
  rcases (Condensation.mem_component_iff _ _ _).1 hS with h | ⟨h1, _⟩
  · exact h
  · exact reach_from_two h1

/-- Nothing references the start rule of the witness skeleton. -/
theorem not_refs_zero (T : Fin 3) : ¬ Condensation.Refs skeleton T 0 := by
  rintro ⟨p, hp⟩
  exact hp (mult_zero p)

/-- The start rule of the witness skeleton is not reachable from anywhere. -/
theorem not_reach_zero {S : Fin 3} (h : Condensation.ReachByStep skeleton S 0) : False := by
  obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 h
  exact not_refs_zero b hb

/-- The component of the start rule of the witness skeleton is itself alone. -/
theorem component_zero : Condensation.component skeleton 0 = {0} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨Condensation.mem_component_self _ _, fun S hS => ?_⟩
  rcases (Condensation.mem_component_iff _ _ _).1 hS with h | ⟨_, h2⟩
  · exact h
  · exact absurd h2 fun hr => not_reach_zero hr

/-- The component of rule `1` of the witness skeleton is cyclic. -/
theorem not_isAcyclicComponent_one : ¬ Condensation.IsAcyclicComponent skeleton 1 :=
  fun h => h.2 ((refs_one_iff 1).2 rfl)

/-- The component of rule `2` of the witness skeleton is cyclic. -/
theorem not_isAcyclicComponent_two : ¬ Condensation.IsAcyclicComponent skeleton 2 :=
  fun h => h.2 ((refs_two_iff 2).2 rfl)

/-- **Rule `1` alone is a cyclic component of the witness skeleton.** -/
theorem cycComponent_one : ∃ C : skeleton.CycComponent, C.1 = {1} :=
  ⟨⟨{1}, (Condensation.mem_cycComponents _ _).2 ⟨1, not_isAcyclicComponent_one, component_one⟩⟩,
      rfl⟩

/-- **Rule `2` alone is a cyclic component of the witness skeleton.** -/
theorem cycComponent_two : ∃ C : skeleton.CycComponent, C.1 = {2} :=
  ⟨⟨{2}, (Condensation.mem_cycComponents _ _).2 ⟨2, not_isAcyclicComponent_two, component_two⟩⟩,
      rfl⟩

/-- A cyclic component is reachable from rule `1` of the witness skeleton: its own. -/
theorem not_isAcyclicBelow_one : ¬ Condensation.IsAcyclicBelow skeleton 1 := fun h =>
  not_isAcyclicComponent_one (h 1 ((Condensation.mem_downClosure _ _ _).2 (Or.inl rfl)))

/-- A cyclic component is reachable from rule `2` of the witness skeleton: its own. -/
theorem not_isAcyclicBelow_two : ¬ Condensation.IsAcyclicBelow skeleton 2 := fun h =>
  not_isAcyclicComponent_two (h 2 ((Condensation.mem_downClosure _ _ _).2 (Or.inl rfl)))

/-- **The witness skeleton is admissible at the start** at every strictly positive charge. -/
theorem isAdmissibleGrammar {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ) :
    skeleton.IsAdmissibleGrammar 0 γ :=
  ⟨skeleton_preconditioned, skeleton_productive, hγ.isActiveCharge 0⟩

/-! ### The prescribed rows, and their subcriticality -/

/-- **The prescribed rows** on the witness skeleton: the start splits evenly, rule `1` carries
`(2/5, 1/5, 2/5)` and rule `2` carries `(3/10, 3/10, 2/5)`. -/
noncomputable def rows : skeleton.ProdFun := fun R p =>
  if R = 0 then 1 / 2 else if R = 1 then (if p.val = 1 then 1 / 5 else 2 / 5)
  else (if p.val ≤ 1 then 3 / 10 else 2 / 5)

/-- The prescribed rows of the witness skeleton are strictly positive. -/
theorem rows_pos (R : Fin 3) (p : skeleton.Production R) : 0 < rows R p := by
  unfold rows
  split
  · norm_num
  · split
    · split <;> norm_num
    · split <;> norm_num

/-- The prescribed rows of the witness skeleton sum to one at the start. -/
theorem sum_rows_zero : ∑ p : skeleton.Production 0, rows 0 p = 1 := by
  rw [sum_production_zero]
  norm_num [rows]

/-- The prescribed rows of the witness skeleton sum to one at rule `1`. -/
theorem sum_rows_one : ∑ p : skeleton.Production 1, rows 1 p = 1 := by
  rw [sum_production_one]
  norm_num [rows, stayOneA, stayOneB, exitOne]

/-- The prescribed rows of the witness skeleton sum to one at rule `2`. -/
theorem sum_rows_two : ∑ p : skeleton.Production 2, rows 2 p = 1 := by
  have h2 : ∀ p : skeleton.Production 2, rows 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5 := fun p
      => by
    simp [rows]
  rw [sum_production_two, h2, h2, h2]
  norm_num [stayTwoA, stayTwoB, exitTwo]

/-- The prescribed rows of the witness skeleton are a probability row at every rule. -/
theorem isProperLaw_rows : skeleton.IsProperLaw rows := by
  refine ⟨fun R p => (rows_pos R p).le, fun R => ?_⟩
  fin_cases R
  · exact sum_rows_zero
  · exact sum_rows_one
  · exact sum_rows_two

/-- The start rule of the witness skeleton is referenced by no production, so its diagonal mean
entry vanishes. -/
theorem meanMatrix_zero_zero (Q : skeleton.ProdFun) : skeleton.meanMatrix Q 0 0 = 0 := by
  rw [Skeleton.meanMatrix_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [mult_zero p]
  norm_num

/-- **The diagonal mean entry of rule `1` of the witness skeleton is `3/5`** at rows that are the
prescribed ones at rule `1`. -/
theorem meanMatrix_one_one (Q : skeleton.ProdFun)
    (h : ∀ p, Q 1 p = if p.val = 1 then 1 / 5 else 2 / 5) :
    skeleton.meanMatrix Q 1 1 = 3 / 5 := by
  rw [Skeleton.meanMatrix_apply, sum_production_one, h stayOneA, h stayOneB, h exitOne,
    mult_stayOne (p := stayOneA) (by decide), mult_stayOne (p := stayOneB) (by decide),
    show skeleton.mult 1 exitOne 1 = 0 by simp [exitOne]]
  norm_num [stayOneA, stayOneB, exitOne]

/-- **The diagonal mean entry of rule `2` of the witness skeleton is `3/5`** at rows that are the
prescribed ones at rule `2`. -/
theorem meanMatrix_two_two (Q : skeleton.ProdFun)
    (h : ∀ p, Q 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5) :
    skeleton.meanMatrix Q 2 2 = 3 / 5 := by
  rw [Skeleton.meanMatrix_apply, sum_production_two, h stayTwoA, h stayTwoB, h exitTwo,
    mult_stayTwo (p := stayTwoA) (by decide), mult_stayTwo (p := stayTwoB) (by decide),
    show skeleton.mult 2 exitTwo 2 = 0 by simp [exitTwo]]
  norm_num [stayTwoA, stayTwoB, exitTwo]

/-- **The law is subcritical.** The mean matrix is block-triangular over the three singleton
components, whose diagonal entries are `0`, `3/5` and `3/5`. The row of the start is not read. Here
the law is given by nonnegative rows on the witness skeleton with the prescribed rows at rules `1`
and `2`. -/
theorem isSubcriticalLaw_of_rows {Q : skeleton.ProdFun}
    (hnn : ∀ (R : Fin 3) (p : skeleton.Production R), 0 ≤ Q R p)
    (hA : ∀ p, Q 1 p = if p.val = 1 then 1 / 5 else 2 / 5)
    (hB : ∀ p, Q 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5) :
    skeleton.IsSubcriticalLaw Q := by
  have hM : ∀ i j, 0 ≤ skeleton.meanMatrix Q i j := skeleton.meanMatrix_nonneg hnn
  refine skeleton.spectralRadius_meanMatrix_lt_one_of_forall_blockOn_component hnn fun x => ?_
  have hlt : ENNReal.ofReal (3 / 5) < 1 := ENNReal.ofReal_lt_one.2 (by norm_num)
  rcases Fin.fin3_cases x with rfl | rfl | rfl
  · rw [component_zero, Finset.coe_singleton, Matrix.spectralRadius_blockOn_singleton hM,
      meanMatrix_zero_zero, ENNReal.ofReal_zero]
    exact zero_lt_one
  · rw [component_one, Finset.coe_singleton, Matrix.spectralRadius_blockOn_singleton hM,
      meanMatrix_one_one Q hA]
    exact hlt
  · rw [component_two, Finset.coe_singleton, Matrix.spectralRadius_blockOn_singleton hM,
      meanMatrix_two_two Q hB]
    exact hlt

/-- **At every strictly positive charge a priced grammar on the witness skeleton carrying the
prescribed rows at rules `1` and `2` exists.** The shares are the chart's inverse of those rows at
that charge; no probability row is written. -/
theorem exists_pricedGrammar (γ : skeleton.ProdFun) (hγ : skeleton.IsPositiveCharge γ) :
    ∃ P : skeleton.PricedGrammar, P.charge = γ ∧
      (∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5) ∧
      ∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5 := by
  have h1 : ∀ p : skeleton.Production 1, rows 1 p = if p.val = 1 then 1 / 5 else 2 / 5 := fun p
      => by
    simp [rows]
  have h2 : ∀ p : skeleton.Production 2, rows 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5 := fun p
      => by
    simp [rows]
  obtain ⟨P, hcharge, hout⟩ := skeleton.exists_pricedGrammar_charge_output
    skeleton_productive hγ isProperLaw_rows rows_pos
    (isSubcriticalLaw_of_rows (fun R p => (rows_pos R p).le) h1 h2)
  refine ⟨P, hcharge, fun p => ?_, fun p => ?_⟩
  · rw [hout]; exact h1 p
  · rw [hout]; exact h2 p

/-! ### The census of each rule at the prescribed rows -/

/-- The repeating mass `(2/5)^β + (1/5)^β` of rule `1` at order `β`. -/
noncomputable def massOne (β : ℝ) : ℝ := (2 / 5 : ℝ) ^ β + (1 / 5 : ℝ) ^ β

/-- The repeating mass `2·(3/10)^β` of rule `2` at order `β`. -/
noncomputable def massTwo (β : ℝ) : ℝ := 2 * (3 / 10 : ℝ) ^ β

/-- The terminating mass `(2/5)^β` of either cyclic rule at order `β`. -/
noncomputable def massExit (β : ℝ) : ℝ := (2 / 5 : ℝ) ^ β

/-- The repeating mass of rule `1` is positive. -/
theorem massOne_pos (β : ℝ) : 0 < massOne β := by unfold massOne; positivity

/-- The repeating mass of rule `2` is positive. -/
theorem massTwo_pos (β : ℝ) : 0 < massTwo β := by unfold massTwo; positivity

/-- The terminating mass is positive. -/
theorem massExit_pos (β : ℝ) : 0 < massExit β := by unfold massExit; positivity

section Strata

variable (P : skeleton.PricedGrammar)
  (hA : ∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5)
  (hB : ∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5)

/-- The rows of a priced grammar on the witness skeleton are priced rows. -/
theorem isDrawnRows : Skeleton.IsDrawnRows skeleton P.output := Or.inl ⟨P, rfl⟩

/-- The rows of a priced grammar on the witness skeleton are nonnegative. -/
theorem output_nonneg : ∀ (R : Fin 3) (p : skeleton.Production R), 0 ≤ P.output R p :=
  P.output_isProperLaw.1

/-- The repetitions of rule `1` of the witness skeleton reference it once and nothing else. -/
theorem stays_one_spec : ∀ p ∈ ({stayOneA, stayOneB} : Finset (skeleton.Production 1)), ∀ T,
    skeleton.mult 1 p T = if T = 1 then 1 else 0 := by
  intro p hp T
  rcases Finset.mem_insert.1 hp with h | h
  · rw [h]; exact mult_stayOne (p := stayOneA) (by decide) T
  · rw [Finset.mem_singleton.1 h]; exact mult_stayOne (p := stayOneB) (by decide) T

/-- The terminating production of rule `1` of the witness skeleton references nothing. -/
theorem exit_one_spec : ∀ p ∈ ({exitOne} : Finset (skeleton.Production 1)), ∀ T,
    skeleton.mult 1 p T = 0 := by
  intro p hp T
  rw [Finset.mem_singleton.1 hp]
  simp [exitOne]

/-- The repetitions of rule `2` of the witness skeleton reference it once and nothing else. -/
theorem stays_two_spec : ∀ p ∈ ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2)), ∀ T,
    skeleton.mult 2 p T = if T = 2 then 1 else 0 := by
  intro p hp T
  rcases Finset.mem_insert.1 hp with h | h
  · rw [h]; exact mult_stayTwo (p := stayTwoA) (by decide) T
  · rw [Finset.mem_singleton.1 h]; exact mult_stayTwo (p := stayTwoB) (by decide) T

/-- The terminating production of rule `2` of the witness skeleton references nothing. -/
theorem exit_two_spec : ∀ p ∈ ({exitTwo} : Finset (skeleton.Production 2)), ∀ T,
    skeleton.mult 2 p T = 0 := by
  intro p hp T
  rw [Finset.mem_singleton.1 hp]
  simp [exitTwo]

include hA in
/-- The repeating row mass of rule `1` at order `β`. Here the priced grammar is on the witness
skeleton and has the prescribed rows at rule `1`. -/
theorem sum_stays_one (β : ℝ) :
    ∑ p ∈ ({stayOneA, stayOneB} : Finset (skeleton.Production 1)),
        ENNReal.ofReal (P.output 1 p) ^ β = ENNReal.ofReal (massOne β) := by
  rw [Finset.sum_pair (by decide : stayOneA ≠ stayOneB), hA stayOneA, hA stayOneB,
    if_neg (by decide : ¬ (stayOneA : skeleton.Production 1).val = 1),
    if_pos (by decide : (stayOneB : skeleton.Production 1).val = 1),
    ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), massOne]

include hA in
/-- The terminating row mass of rule `1` at order `β`. Here the priced grammar is on the witness
skeleton and has the prescribed rows at rule `1`. -/
theorem sum_exit_one (β : ℝ) :
    ∑ p ∈ ({exitOne} : Finset (skeleton.Production 1)),
        ENNReal.ofReal (P.output 1 p) ^ β = ENNReal.ofReal (massExit β) := by
  rw [Finset.sum_singleton, hA exitOne,
    if_neg (by decide : ¬ (exitOne : skeleton.Production 1).val = 1),
    ENNReal.ofReal_rpow_of_pos (by norm_num), massExit]

include hB in
/-- The repeating row mass of rule `2` at order `β`. Here the priced grammar is on the witness
skeleton and has the prescribed rows at rule `2`. -/
theorem sum_stays_two (β : ℝ) :
    ∑ p ∈ ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2)),
        ENNReal.ofReal (P.output 2 p) ^ β = ENNReal.ofReal (massTwo β) := by
  rw [Finset.sum_pair (by decide : stayTwoA ≠ stayTwoB), hB stayTwoA, hB stayTwoB,
    if_pos (by decide : (stayTwoA : skeleton.Production 2).val ≤ 1),
    if_pos (by decide : (stayTwoB : skeleton.Production 2).val ≤ 1),
    ENNReal.ofReal_rpow_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), massTwo, two_mul]

include hB in
/-- The terminating row mass of rule `2` at order `β`. Here the priced grammar is on the witness
skeleton and has the prescribed rows at rule `2`. -/
theorem sum_exit_two (β : ℝ) :
    ∑ p ∈ ({exitTwo} : Finset (skeleton.Production 2)),
        ENNReal.ofReal (P.output 2 p) ^ β = ENNReal.ofReal (massExit β) := by
  rw [Finset.sum_singleton, hB exitTwo,
    if_neg (by decide : ¬ (exitTwo : skeleton.Production 2).val ≤ 1),
    ENNReal.ofReal_rpow_of_pos (by norm_num), massExit]

include hA in
/-- **The census of rule `1`**: a run of repetitions and one stop. Here the priced grammar is on the
witness skeleton and has the prescribed rows at rule `1`. -/
theorem strataSum_one_eq (β : ℝ) (n : ℕ) :
    skeleton.strataSum P.output 1 (n + 1) β
      = ENNReal.ofReal (massOne β) ^ n * ENNReal.ofReal (massExit β) := by
  rw [SelfLoopCensus.strataSum_eq P.output (output_nonneg P) β
    ({stayOneA, stayOneB} : Finset (skeleton.Production 1)) ({exitOne} : Finset (skeleton.Production
        1))
    stays_one_spec exit_one_spec cover_one n, sum_stays_one P hA β, sum_exit_one P hA β]

include hB in
/-- **The census of rule `2`**: a run of repetitions and one stop. Here the priced grammar is on the
witness skeleton and has the prescribed rows at rule `2`. -/
theorem strataSum_two_eq (β : ℝ) (n : ℕ) :
    skeleton.strataSum P.output 2 (n + 1) β
      = ENNReal.ofReal (massTwo β) ^ n * ENNReal.ofReal (massExit β) := by
  rw [SelfLoopCensus.strataSum_eq P.output (output_nonneg P) β
    ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2)) ({exitTwo} : Finset (skeleton.Production
        2))
    stays_two_spec exit_two_spec cover_two n, sum_stays_two P hB β, sum_exit_two P hB β]

include hA in
/-- **The growth rate of rule `1`** is the logarithm of its repeating mass. Here the priced grammar
is on the witness skeleton and has the prescribed rows at rule `1`. -/
theorem pressure_one_eq (β : ℝ) :
    skeleton.pressure P.output 1 β = ((Real.log (massOne β) : ℝ) : EReal) := by
  have hs := sum_stays_one P hA β
  have he := sum_exit_one P hA β
  rw [SelfLoopCensus.pressure_eq_log P.output (output_nonneg P) β
      ({stayOneA, stayOneB} : Finset (skeleton.Production 1)) ({exitOne} : Finset
          (skeleton.Production 1))
      stays_one_spec exit_one_spec cover_one
      (by rw [hs]; exact ENNReal.ofReal_ne_zero_iff.2 (massOne_pos β))
      (by rw [hs]; exact ENNReal.ofReal_ne_top)
      (by rw [he]; exact ENNReal.ofReal_ne_zero_iff.2 (massExit_pos β))
      (by rw [he]; exact ENNReal.ofReal_ne_top),
    hs, ENNReal.log_ofReal_of_pos (massOne_pos β)]

include hB in
/-- **The growth rate of rule `2`** is the logarithm of its repeating mass. Here the priced grammar
is on the witness skeleton and has the prescribed rows at rule `2`. -/
theorem pressure_two_eq (β : ℝ) :
    skeleton.pressure P.output 2 β = ((Real.log (massTwo β) : ℝ) : EReal) := by
  have hs := sum_stays_two P hB β
  have he := sum_exit_two P hB β
  rw [SelfLoopCensus.pressure_eq_log P.output (output_nonneg P) β
      ({stayTwoA, stayTwoB} : Finset (skeleton.Production 2)) ({exitTwo} : Finset
          (skeleton.Production 2))
      stays_two_spec exit_two_spec cover_two
      (by rw [hs]; exact ENNReal.ofReal_ne_zero_iff.2 (massTwo_pos β))
      (by rw [hs]; exact ENNReal.ofReal_ne_top)
      (by rw [he]; exact ENNReal.ofReal_ne_zero_iff.2 (massExit_pos β))
      (by rw [he]; exact ENNReal.ofReal_ne_top),
    hs, ENNReal.log_ofReal_of_pos (massTwo_pos β)]

include hA in
/-- **The component rate of rule `1`.** Here the priced grammar is on the witness skeleton and has
the prescribed rows at rule `1`. -/
theorem componentPressure_one_eq (C : skeleton.CycComponent) (hC : C.1 = {1}) (β : ℝ) :
    skeleton.componentPressure P.output C β = ((Real.log (massOne β) : ℝ) : EReal) := by
  rw [Skeleton.componentPressure_eq, hC]
  simp only [Finset.mem_singleton, iSup_iSup_eq_left]
  exact pressure_one_eq P hA β

include hB in
/-- **The component rate of rule `2`.** Here the priced grammar is on the witness skeleton and has
the prescribed rows at rule `2`. -/
theorem componentPressure_two_eq (C : skeleton.CycComponent) (hC : C.1 = {2}) (β : ℝ) :
    skeleton.componentPressure P.output C β = ((Real.log (massTwo β) : ℝ) : EReal) := by
  rw [Skeleton.componentPressure_eq, hC]
  simp only [Finset.mem_singleton, iSup_iSup_eq_left]
  exact pressure_two_eq P hB β

include hA hB in
/-- **The census of the start rule** is the sum of the two cyclic components' censuses one size
down, each weighted by the `β`-th power of the row of the production that enters it. Here the priced
grammar is on the witness skeleton and has the prescribed rows at rules `1` and `2`. -/
theorem strataSum_zero_eq (β : ℝ) (n : ℕ) :
    skeleton.strataSum P.output 0 (n + 2) β
      = ENNReal.ofReal (massOne β) ^ n *
          (ENNReal.ofReal (P.output 0 toOne) ^ β * ENNReal.ofReal (massExit β))
        + ENNReal.ofReal (massTwo β) ^ n *
          (ENNReal.ofReal (P.output 0 toTwo) ^ β * ENNReal.ofReal (massExit β)) := by
  rw [SelfLoopCensus.strataSum_root_split P.output (output_nonneg P) β
      (by omega : 1 ≤ n + 2), sum_production_zero,
    SelfLoopCensus.tsum_offspring_single mult_toOne P.output β (n + 2 - 1),
    SelfLoopCensus.tsum_offspring_single mult_toTwo P.output β (n + 2 - 1),
    show n + 2 - 1 = n + 1 from rfl, strataSum_one_eq P hA β n, strataSum_two_eq P hB β n]
  ring

include hA hB in
/-- **The growth rate from the start is the greater of the two cyclic components' rates.** Here the
priced grammar is on the witness skeleton and has the prescribed rows at rules `1` and `2`. -/
theorem pressure_zero_eq (β : ℝ) :
    skeleton.pressure P.output 0 β
      = ((max (Real.log (massOne β)) (Real.log (massTwo β)) : ℝ) : EReal) := by
  have ha : 0 < P.output 0 toOne := P.output_pos 0 toOne
  have hb : 0 < P.output 0 toTwo := P.output_pos 0 toTwo
  have hne : ∀ x : ℝ, 0 < x → ENNReal.ofReal x ≠ 0 := fun x hx => ENNReal.ofReal_ne_zero_iff.2 hx
  rw [skeleton.pressure_eq P.output 0 β,
    SelfLoopCensus.expGrowthSup_of_two_geometric (hne _ (massOne_pos β)) ENNReal.ofReal_ne_top
      (mul_ne_zero (ENNReal.ofReal_rpow_pos ha β).ne' (hne _ (massExit_pos β)))
      (ENNReal.mul_ne_top (ENNReal.ofReal_rpow_ne_top ha β) ENNReal.ofReal_ne_top)
      (hne _ (massTwo_pos β)) ENNReal.ofReal_ne_top
      (mul_ne_zero (ENNReal.ofReal_rpow_pos hb β).ne' (hne _ (massExit_pos β)))
      (ENNReal.mul_ne_top (ENNReal.ofReal_rpow_ne_top hb β) ENNReal.ofReal_ne_top)
      (strataSum_zero_eq P hA hB β),
    ENNReal.log_ofReal_of_pos (massOne_pos β), ENNReal.log_ofReal_of_pos (massTwo_pos β),
    ← TiedBranchWitness.coe_max]

end Strata

/-! ### Which cyclic component wins at which order -/

/-- At order one the repeating mass of rule `1` is `3/5`. -/
theorem massOne_one : massOne 1 = 3 / 5 := by norm_num [massOne]

/-- At order one the repeating mass of rule `2` is `3/5`. -/
theorem massTwo_one : massTwo 1 = 3 / 5 := by norm_num [massTwo]

/-- **Between orders `0` and `1` rule `2` wins**: `(2/5)^β + (1/5)^β ≤ 2·(3/10)^β`
(concavity of `x ↦ x^β`). -/
theorem massOne_le_massTwo {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : massOne β ≤ massTwo β := by
  have h := (Real.concaveOn_rpow h0 h1).2 (show (2 / 5 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 / 5 : ℝ) ∈ Set.Ici 0 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * (2 / 5) + 1 / 2 * (1 / 5) = 3 / 10 by norm_num] at h
  unfold massOne massTwo
  linarith

/-- **Above order `1` rule `1` wins**: `2·(3/10)^β ≤ (2/5)^β + (1/5)^β` (convexity of
`x ↦ x^β`). -/
theorem massTwo_le_massOne {β : ℝ} (h1 : 1 ≤ β) : massTwo β ≤ massOne β := by
  have h := (convexOn_rpow h1).2 (show (2 / 5 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 / 5 : ℝ) ∈ Set.Ici 0 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * (2 / 5) + 1 / 2 * (1 / 5) = 3 / 10 by norm_num] at h
  unfold massOne massTwo
  linarith

/-- The slope of rule `1`'s rate: the derivative of `β ↦ ln((2/5)^β + (1/5)^β)`. -/
theorem hasDerivAt_log_massOne (β : ℝ) :
    HasDerivAt (fun β => Real.log (massOne β))
      (((2 / 5 : ℝ) ^ β * Real.log (2 / 5) + (1 / 5 : ℝ) ^ β * Real.log (1 / 5)) / massOne β)
      β := by
  have h1 := (Real.hasStrictDerivAt_const_rpow (show (0 : ℝ) < 2 / 5 by norm_num) β).hasDerivAt
  have h2 := (Real.hasStrictDerivAt_const_rpow (show (0 : ℝ) < 1 / 5 by norm_num) β).hasDerivAt
  exact (h1.add h2).log (massOne_pos β).ne'

/-- The slope of rule `2`'s rate: the derivative of `β ↦ ln(2·(3/10)^β)`. -/
theorem hasDerivAt_log_massTwo (β : ℝ) :
    HasDerivAt (fun β => Real.log (massTwo β)) (Real.log (3 / 10)) β := by
  have h1 := ((Real.hasStrictDerivAt_const_rpow (show (0 : ℝ) < 3 / 10 by norm_num)
    β).hasDerivAt.const_mul 2).log (massTwo_pos β).ne'
  have hp : (3 / 10 : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) β).ne'
  convert h1 using 1
  · rfl
  · field_simp

/-- The slope of rule `1`'s rate at order one is `⅔ ln(2/5) + ⅓ ln(1/5)`. -/
theorem hasDerivAt_log_massOne_one :
    HasDerivAt (fun β => Real.log (massOne β))
      (2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) 1 := by
  convert hasDerivAt_log_massOne 1 using 1
  rw [massOne_one, Real.rpow_one, Real.rpow_one]
  ring

/-- Rule `1`'s slope at order one, in the form `(2/5·ln(2/5) + 1/5·ln(1/5))/(3/5)`. -/
theorem slopeOne_eq : (2 / 5 * Real.log (2 / 5) + 1 / 5 * Real.log (1 / 5)) / (3 / 5 : ℝ) =
    2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5) := by ring

/-- **The two slopes differ at order one**: `ln(3/10) < ⅔ ln(2/5) + ⅓ ln(1/5)`, since
`(3/10)³ < (2/5)²·(1/5)`. -/
theorem log_lt_slopeOne :
    Real.log (3 / 10) < 2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5) := by
  have h : Real.log ((3 / 10 : ℝ) ^ 3) < Real.log ((2 / 5 : ℝ) ^ 2 * (1 / 5)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h
  push_cast at h
  linarith

section Corner

variable (P : skeleton.PricedGrammar)
  (hA : ∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5)
  (hB : ∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5)

include hA hB in
/-- The real pressure from the start is the greater of the two cyclic components' rates. Here the
priced grammar is on the witness skeleton and has the prescribed rows at rules `1` and `2`. -/
theorem realPressure_zero_eq (β : ℝ) :
    skeleton.realPressure P.output 0 β = max (Real.log (massOne β)) (Real.log (massTwo β)) := by
  rw [Skeleton.realPressure_apply, pressure_zero_eq P hA hB β, EReal.toReal_coe]

include hA in
/-- The real pressure from rule `1` is its rate. Here the priced grammar is on the witness skeleton
and has the prescribed rows at rule `1`. -/
theorem realPressure_one_eq (β : ℝ) :
    skeleton.realPressure P.output 1 β = Real.log (massOne β) := by
  rw [Skeleton.realPressure_apply, pressure_one_eq P hA β, EReal.toReal_coe]

include hB in
/-- The real pressure from rule `2` is its rate. Here the priced grammar is on the witness skeleton
and has the prescribed rows at rule `2`. -/
theorem realPressure_two_eq (β : ℝ) :
    skeleton.realPressure P.output 2 β = Real.log (massTwo β) := by
  rw [Skeleton.realPressure_apply, pressure_two_eq P hB β, EReal.toReal_coe]

include hA hB in
/-- **The left slope at order one is `ln(3/10)`**: just below one rule `2` wins. Here the priced
grammar is on the witness skeleton and has the prescribed rows at rules `1` and `2`. -/
theorem leftDeriv_eq :
    ConvexPressure.leftDeriv (skeleton.realPressure P.output 0) 1 = Real.log (3 / 10) := by
  have hev : skeleton.realPressure P.output 0 =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      fun β => Real.log (massTwo β) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with β hβ
    rw [realPressure_zero_eq P hA hB β, max_eq_right (Real.log_le_log (massOne_pos β)
      (massOne_le_massTwo hβ.1.le hβ.2.le))]
  have hx : skeleton.realPressure P.output 0 1 = Real.log (massTwo 1) := by
    rw [realPressure_zero_eq P hA hB 1, massOne_one, massTwo_one, max_self]
  rw [ConvexPressure.leftDeriv, hev.derivWithin_eq hx]
  exact (hasDerivAt_log_massTwo 1).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 1)

include hA hB in
/-- **The right slope at order one is `(2/5·ln(2/5) + 1/5·ln(1/5))/(3/5)`**: above one rule `1`
wins. Here the priced grammar is on the witness skeleton and has the prescribed rows at rules `1`
and `2`. -/
theorem rightDeriv_eq :
    ConvexPressure.rightDeriv (skeleton.realPressure P.output 0) 1 =
      (2 / 5 * Real.log (2 / 5) + 1 / 5 * Real.log (1 / 5)) / (3 / 5) := by
  have hev : skeleton.realPressure P.output 0 =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun β => Real.log (massOne β) := by
    filter_upwards [self_mem_nhdsWithin] with β hβ
    rw [realPressure_zero_eq P hA hB β, max_eq_left (Real.log_le_log (massTwo_pos β)
      (massTwo_le_massOne (Set.mem_Ioi.1 hβ).le))]
  have hx : skeleton.realPressure P.output 0 1 = Real.log (massOne 1) := by
    rw [realPressure_zero_eq P hA hB 1, massOne_one, massTwo_one, max_self]
  rw [ConvexPressure.rightDeriv, hev.derivWithin_eq hx, slopeOne_eq]
  exact hasDerivAt_log_massOne_one.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1)

include hA hB in
/-- **The pressure from the start is not differentiable at order one**: its one-sided slopes there
differ. Here the priced grammar is on the witness skeleton and has the prescribed rows at rules `1`
and `2`. -/
theorem not_differentiableAt : ¬ DifferentiableAt ℝ (skeleton.realPressure P.output 0) 1 := by
  intro h
  have hl := leftDeriv_eq P hA hB
  have hr := rightDeriv_eq P hA hB
  rw [ConvexPressure.leftDeriv, h.derivWithin (uniqueDiffWithinAt_Iio _)] at hl
  rw [ConvexPressure.rightDeriv, h.derivWithin (uniqueDiffWithinAt_Ioi _), hl, slopeOne_eq] at hr
  exact absurd hr log_lt_slopeOne.ne

end Corner

/-! ### Both cyclic components are lowest dominant at order one -/

/-- In the witness skeleton no cyclic component lies strictly below a cyclic component that is one
rule reaching only itself. -/
theorem not_cycBelow_of_self {C : skeleton.CycComponent} {R : Fin 3} (hC : C.1 = {R})
    (hreach : ∀ S, Condensation.ReachByStep skeleton R S → S = R) (D : skeleton.CycComponent) :
    ¬ skeleton.CycBelow D C := by
  rintro ⟨R', hR', S, _, hRS, hnot⟩
  rw [hC, Finset.mem_singleton] at hR'
  subst hR'
  rw [hreach S hRS] at hnot
  exact hnot (Condensation.mem_component_self _ _)

section Dominant

variable (P : skeleton.PricedGrammar)
  (hA : ∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5)
  (hB : ∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5)

include hA hB in
/-- **Rule `1` is lowest dominant at order one.** Here the priced grammar is on the witness skeleton
and has the prescribed rows at rules `1` and `2`. -/
theorem isLowestDominantComponent_one (C : skeleton.CycComponent) (hC : C.1 = {1}) :
    skeleton.IsLowestDominantComponent P.output 0 C 1 := by
  refine ⟨⟨⟨1, by rw [hC]; exact Finset.mem_singleton_self _,
    (Condensation.mem_downClosure _ _ _).2 (Or.inr (Relation.TransGen.single refs_zero_one))⟩, ?_⟩,
    fun D hD => absurd hD (not_cycBelow_of_self hC (fun S h => reach_from_one h) D)⟩
  rw [componentPressure_one_eq P hA C hC 1, pressure_zero_eq P hA hB 1, massOne_one, massTwo_one,
    max_self]

include hA hB in
/-- **Rule `2` is lowest dominant at order one.** Here the priced grammar is on the witness skeleton
and has the prescribed rows at rules `1` and `2`. -/
theorem isLowestDominantComponent_two (C : skeleton.CycComponent) (hC : C.1 = {2}) :
    skeleton.IsLowestDominantComponent P.output 0 C 1 := by
  refine ⟨⟨⟨2, by rw [hC]; exact Finset.mem_singleton_self _,
    (Condensation.mem_downClosure _ _ _).2 (Or.inr (Relation.TransGen.single refs_zero_two))⟩, ?_⟩,
    fun D hD => absurd hD (not_cycBelow_of_self hC (fun S h => reach_from_two h) D)⟩
  rw [componentPressure_two_eq P hB C hC 1, pressure_zero_eq P hA hB 1, massOne_one, massTwo_one,
    max_self]

end Dominant

/-! ### The derivations from the start, split by the cyclic component entered -/

/-- The derivation of the witness skeleton from the start that enters rule `1` and continues with
`σ`. -/
def graftOne : skeleton.Derivation 1 → skeleton.Derivation 0 := graft mult_toOne

/-- The derivation of the witness skeleton from the start that enters rule `2` and continues with
`σ`. -/
def graftTwo : skeleton.Derivation 2 → skeleton.Derivation 0 := graft mult_toTwo

/-- Every derivation of the witness skeleton from the start enters one of the two cyclic components.
-/
theorem mem_range_graftOne_or_graftTwo (τ : skeleton.Derivation 0) :
    τ ∈ Set.range graftOne ∨ τ ∈ Set.range graftTwo := by
  cases τ with
  | node p ch =>
      rcases cover_zero p with rfl | rfl
      · left; rw [graftOne, range_graft]; exact ⟨ch, rfl⟩
      · right; rw [graftTwo, range_graft]; exact ⟨ch, rfl⟩

/-- No derivation of the witness skeleton from the start enters both cyclic components. -/
theorem disjoint_range_graft : Disjoint (Set.range graftOne) (Set.range graftTwo) := by
  rw [graftOne, graftTwo, range_graft, range_graft, Set.disjoint_left]
  rintro τ ⟨ch, rfl⟩ ⟨ch', h⟩
  simp only [Derivation.node.injEq] at h
  exact absurd h.1 (by decide)

/-- **The derivation law from the start splits by the cyclic component entered.** Here `Q` is proper
and subcritical. -/
theorem derivationMeasure_zero_eq {Q : skeleton.ProdFun} (hQp : skeleton.IsProperLaw Q)
    (hsub : skeleton.IsSubcriticalLaw Q) (E : Set (skeleton.Derivation 0)) :
    skeleton.derivationMeasure Q hQp 0 E =
      ENNReal.ofReal (Q 0 toOne) * skeleton.derivationMeasure Q hQp 1 (graftOne ⁻¹' E) +
        ENNReal.ofReal (Q 0 toTwo) * skeleton.derivationMeasure Q hQp 2 (graftTwo ⁻¹' E) := by
  have hE : E = (E ∩ Set.range graftOne) ∪ (E ∩ Set.range graftTwo) := by
    ext τ
    constructor
    · intro h
      rcases mem_range_graftOne_or_graftTwo τ with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (h | h) <;> exact h.1
  conv_lhs => rw [hE]
  rw [measure_union (disjoint_range_graft.mono Set.inter_subset_right Set.inter_subset_right)
      (MeasurableSet.of_discrete), ← Set.image_preimage_eq_inter_range,
    ← Set.image_preimage_eq_inter_range, graftOne, graftTwo,
    derivationMeasure_image_graft mult_toOne hQp hsub,
    derivationMeasure_image_graft mult_toTwo hQp hsub]

/-! ### Each cyclic component on its own concentrates -/

/-- The terminating mass at order one is `2/5`. -/
theorem massExit_one : massExit 1 = 2 / 5 := by norm_num [massExit]

/-- A geometric census `(3/5)^k·(2/5)` at size `k + 1` grows at least at the rate `ln(3/5)`. -/
theorem eventually_exp_le_toReal {u : ℕ → ℝ≥0∞}
    (hu : ∀ k, u (k + 1) = ENNReal.ofReal (3 / 5) ^ k * ENNReal.ofReal (2 / 5)) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, Real.exp ((m : ℝ) * (Real.log (3 / 5) - η)) ≤ (u m).toReal := by
  have hlim : Tendsto (fun m : ℕ => Real.exp (-((m : ℝ) * η))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hη)
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 2 / 3 by norm_num)),
    eventually_ge_atTop 1] with m hm hm1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [hu k, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  have hsplit : Real.exp (((k + 1 : ℕ) : ℝ) * (Real.log (3 / 5) - η)) =
      (3 / 5 : ℝ) ^ k * (3 / 5) * Real.exp (-(((k + 1 : ℕ) : ℝ) * η)) := by
    rw [show ((k + 1 : ℕ) : ℝ) * (Real.log (3 / 5) - η) =
        (k + 1 : ℕ) * Real.log (3 / 5) + -(((k + 1 : ℕ) : ℝ) * η) by ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num), pow_succ]
  rw [hsplit]
  have hk : (0 : ℝ) < (3 / 5 : ℝ) ^ k := by positivity
  nlinarith

section Branches

variable (P : skeleton.PricedGrammar)
  (hA : ∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5)
  (hB : ∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5)

include hA in
/-- The pressure from rule `1` has slope `⅔ ln(2/5) + ⅓ ln(1/5)` at order one. Here the priced
grammar is on the witness skeleton and has the prescribed rows at rule `1`. -/
theorem hasDerivAt_realPressure_one :
    HasDerivAt (skeleton.realPressure P.output 1)
      (2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) 1 := by
  have h : skeleton.realPressure P.output 1 = fun β => Real.log (massOne β) :=
    funext (realPressure_one_eq P hA)
  rw [h]
  exact hasDerivAt_log_massOne_one

include hB in
/-- The pressure from rule `2` has slope `ln(3/10)` at order one. Here the priced grammar is on the
witness skeleton and has the prescribed rows at rule `2`. -/
theorem hasDerivAt_realPressure_two :
    HasDerivAt (skeleton.realPressure P.output 2) (Real.log (3 / 10)) 1 := by
  have h : skeleton.realPressure P.output 2 = fun β => Real.log (massTwo β) :=
    funext (realPressure_two_eq P hB)
  rw [h]
  exact hasDerivAt_log_massTwo 1

include hA in
/-- The census of rule `1` grows at least at the rate of its pressure at order one. Here the priced
grammar is on the witness skeleton and has the prescribed rows at rule `1`. -/
theorem lowerBound_one (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Real.exp ((n : ℝ) * (skeleton.realPressure P.output 1 1 - η)) ≤
      (skeleton.strataSum P.output 1 n 1).toReal := by
  rw [realPressure_one_eq P hA, massOne_one]
  exact eventually_exp_le_toReal (fun k => by
    rw [strataSum_one_eq P hA 1 k, massOne_one, massExit_one]) hη

include hB in
/-- The census of rule `2` grows at least at the rate of its pressure at order one. Here the priced
grammar is on the witness skeleton and has the prescribed rows at rule `2`. -/
theorem lowerBound_two (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, Real.exp ((n : ℝ) * (skeleton.realPressure P.output 2 1 - η)) ≤
      (skeleton.strataSum P.output 2 n 1).toReal := by
  rw [realPressure_two_eq P hB, massTwo_one]
  exact eventually_exp_le_toReal (fun k => by
    rw [strataSum_two_eq P hB 1 k, massTwo_one, massExit_one]) hη

end Branches

/-! ### The size-conditioned law from the start is a mixture of the two cyclic components -/

section Mixture

variable (P : skeleton.PricedGrammar)
  (hA : ∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5)
  (hB : ∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5)

include hA hB in
/-- **The size-conditioned law from the start is the mixture of the two cyclic components'
size-conditioned laws**, weighted by the start's row: a derivation of size `m + 2` enters a cyclic
component and continues with a derivation of size `m + 1` there, and the two cyclic components carry
the same mass at every size. The identity is stated on the events that the code length per node lies
within `ε` of `c`. Here the priced grammar is on the witness skeleton and has the prescribed rows at
rules `1` and `2`. -/
theorem cond_zero_eq (c ε : ℝ) (m : ℕ) :
    ProbabilityTheory.cond (P.derivationMeasure 0)
        {τ | DerivationLaw.nodeCount τ = m + 2}
        {τ | |τ.codeLength P.output / ((m + 2 : ℕ) : ℝ) - c| < ε} =
      ENNReal.ofReal (P.output 0 toOne) *
          ProbabilityTheory.cond (P.derivationMeasure 1)
            {σ | DerivationLaw.nodeCount σ = m + 1}
            {σ | |(σ.codeLength P.output - Real.log (P.output 0 toOne)) /
              (((m + 1 : ℕ) : ℝ) + 1) - c| < ε} +
        ENNReal.ofReal (P.output 0 toTwo) *
          ProbabilityTheory.cond (P.derivationMeasure 2)
            {σ | DerivationLaw.nodeCount σ = m + 1}
            {σ | |(σ.codeLength P.output - Real.log (P.output 0 toTwo)) /
              (((m + 1 : ℕ) : ℝ) + 1) - c| < ε} := by
  have hQp := P.output_isProperLaw
  have hsub : skeleton.IsSubcriticalLaw P.output :=
    isSubcriticalLaw_of_rows (output_nonneg P) hA hB
  have hpos : ∀ (S : Fin 3) (q : skeleton.Production S), 0 < P.output S q :=
    fun S q => P.output_pos S q
  have ha := hpos 0 toOne
  have hb := hpos 0 toTwo
  have hab : P.output 0 toOne + P.output 0 toTwo = 1 := by
    rw [← sum_production_zero (fun q => P.output 0 q)]
    exact hQp.2 0
  set w : ℝ≥0∞ := ENNReal.ofReal (3 / 5) ^ m * ENNReal.ofReal (2 / 5) with hw
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)
  have hwt : w ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top
  have hN1 : P.derivationMeasure 1 {σ | DerivationLaw.nodeCount σ = m + 1} = w := by
    rw [PricedGrammar.derivationMeasure_eq,
      SizeEquipartition.derivationMeasure_nodeCount_eq _ hsub, strataSum_one_eq P hA,
      massOne_one, massExit_one]
  have hN2 : P.derivationMeasure 2 {σ | DerivationLaw.nodeCount σ = m + 1} = w := by
    rw [PricedGrammar.derivationMeasure_eq,
      SizeEquipartition.derivationMeasure_nodeCount_eq _ hsub, strataSum_two_eq P hB,
      massTwo_one, massExit_one]
  have hpre1 : ∀ E : Set (skeleton.Derivation 0),
      graftOne ⁻¹' ({τ | DerivationLaw.nodeCount τ = m + 2} ∩ E) =
        {σ | DerivationLaw.nodeCount σ = m + 1} ∩ graftOne ⁻¹' E := by
    intro E
    ext σ
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, graftOne, nodeCount_graft]
    exact and_congr_left' (by omega)
  have hpre2 : ∀ E : Set (skeleton.Derivation 0),
      graftTwo ⁻¹' ({τ | DerivationLaw.nodeCount τ = m + 2} ∩ E) =
        {σ | DerivationLaw.nodeCount σ = m + 1} ∩ graftTwo ⁻¹' E := by
    intro E
    ext σ
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, graftTwo, nodeCount_graft]
    exact and_congr_left' (by omega)
  have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hW1 : graftOne ⁻¹' {τ | |τ.codeLength P.output / ((m + 2 : ℕ) : ℝ) - c| < ε} =
      {σ | |(σ.codeLength P.output - Real.log (P.output 0 toOne)) /
        (((m + 1 : ℕ) : ℝ) + 1) - c| < ε} := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, graftOne,
      codeLength_graft mult_toOne ha (RootConditioning.prob_pos hpos σ), hcast]
  have hW2 : graftTwo ⁻¹' {τ | |τ.codeLength P.output / ((m + 2 : ℕ) : ℝ) - c| < ε} =
      {σ | |(σ.codeLength P.output - Real.log (P.output 0 toTwo)) /
        (((m + 1 : ℕ) : ℝ) + 1) - c| < ε} := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, graftTwo,
      codeLength_graft mult_toTwo hb (RootConditioning.prob_pos hpos σ), hcast]
  have hN0 : P.derivationMeasure 0 {τ | DerivationLaw.nodeCount τ = m + 2} = w := by
    have e1 : graftOne ⁻¹' {τ | DerivationLaw.nodeCount τ = m + 2} =
        {σ | DerivationLaw.nodeCount σ = m + 1} := by
      simpa using hpre1 Set.univ
    have e2 : graftTwo ⁻¹' {τ | DerivationLaw.nodeCount τ = m + 2} =
        {σ | DerivationLaw.nodeCount σ = m + 1} := by
      simpa using hpre2 Set.univ
    rw [PricedGrammar.derivationMeasure_eq, derivationMeasure_zero_eq _ hsub, e1, e2,
      ← PricedGrammar.derivationMeasure_eq, ← PricedGrammar.derivationMeasure_eq, hN1, hN2,
      ← add_mul, ← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one, one_mul]
  rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete),
    ProbabilityTheory.cond_apply (MeasurableSet.of_discrete),
    ProbabilityTheory.cond_apply (MeasurableSet.of_discrete), hN0, hN1, hN2,
    PricedGrammar.derivationMeasure_eq, derivationMeasure_zero_eq _ hsub, hpre1, hpre2, hW1, hW2,
    ← PricedGrammar.derivationMeasure_eq, ← PricedGrammar.derivationMeasure_eq]
  ring

include hA hB in
/-- **The mass near rule `1`'s rate**: for every window narrower than the gap between the two
components' rates, the size-conditioned mass of `{|s_P/n − λ_A| < ε}`,
`λ_A = −(⅔ ln(2/5) + ⅓ ln(1/5))`, tends to the start's row into rule `1`. Here the priced grammar is
on the witness skeleton and has the prescribed rows at rules `1` and `2`, `s_P` is the code length
of a derivation under the pricing output and `n` its size. -/
theorem tendsto_cond_near_one {ε : ℝ} (hε : 0 < ε)
    (hεG : ε < |(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) - Real.log (3 / 10)|) :
    Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
        {τ | DerivationLaw.nodeCount τ = n}
        {τ | |τ.codeLength P.output / (n : ℝ) -
          -(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5))| < ε})
      atTop (𝓝 (ENNReal.ofReal (P.output 0 toOne))) := by
  set DA := 2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5) with hDA
  set DB := Real.log (3 / 10) with hDB
  rw [← tendsto_add_atTop_iff_nat 2]
  refine Tendsto.congr (fun m => (cond_zero_eq P hA hB _ _ m).symm) ?_
  have hX := (tendsto_add_atTop_iff_nat 1).2 (SizeEquipartition.tendsto_cond_near
    (isDrawnRows P) P.output_isProperLaw not_isAcyclicBelow_one (hasDerivAt_realPressure_one P hA)
    (lowerBound_one P hA) hε (Real.log (P.output 0 toOne)))
  have hfar := (tendsto_add_atTop_iff_nat 1).2 (SizeEquipartition.tendsto_cond_far
    (isDrawnRows P) P.output_isProperLaw not_isAcyclicBelow_two (hasDerivAt_realPressure_two P hB)
    (lowerBound_two P hB) (sub_pos.2 hεG) (Real.log (P.output 0 toTwo)))
  have hY : Tendsto (fun m : ℕ => ProbabilityTheory.cond (P.derivationMeasure 2)
      {σ | DerivationLaw.nodeCount σ = m + 1}
      {σ | |(σ.codeLength P.output - Real.log (P.output 0 toTwo)) /
        (((m + 1 : ℕ) : ℝ) + 1) - -DA| < ε}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfar
      (fun _ => zero_le) (fun m => measure_mono fun σ hσ => ?_)
    have hσ' : |(σ.codeLength P.output - Real.log (P.output 0 toTwo)) /
        (((m + 1 : ℕ) : ℝ) + 1) - -DA| < ε := hσ
    change |DA - DB| - ε ≤ |(σ.codeLength P.output - Real.log (P.output 0 toTwo)) /
        (((m + 1 : ℕ) : ℝ) + 1) - -DB|
    have := abs_sub ((σ.codeLength P.output - Real.log (P.output 0 toTwo)) /
        (((m + 1 : ℕ) : ℝ) + 1) - -DB) ((σ.codeLength P.output - Real.log (P.output 0 toTwo)) /
        (((m + 1 : ℕ) : ℝ) + 1) - -DA)
    have e : (σ.codeLength P.output - Real.log (P.output 0 toTwo)) / (((m + 1 : ℕ) : ℝ) + 1) -
        -DB - ((σ.codeLength P.output - Real.log (P.output 0 toTwo)) /
        (((m + 1 : ℕ) : ℝ) + 1) - -DA) = -(DA - DB) := by ring
    rw [e, abs_neg] at this
    linarith
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (P.output 0 toOne)) hX
    (Or.inr ENNReal.ofReal_ne_top)
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (P.output 0 toTwo)) hY
    (Or.inr ENNReal.ofReal_ne_top)
  have hlim := h1.add h2
  rw [mul_one, mul_zero, add_zero] at hlim
  exact hlim

include hA hB in
/-- **The mass near rule `2`'s rate**: for every window narrower than the gap between the two cyclic
components' rates, the size-conditioned mass of `{|s_P/n − λ_B| < ε}`, `λ_B = −ln(3/10)`, tends to
the start's row into rule `2`. Here the priced grammar is on the witness skeleton and has the
prescribed rows at rules `1` and `2`, `s_P` is the code length of a derivation under the pricing
output and `n` its size. -/
theorem tendsto_cond_near_two {ε : ℝ} (hε : 0 < ε)
    (hεG : ε < |(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) - Real.log (3 / 10)|) :
    Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
        {τ | DerivationLaw.nodeCount τ = n}
        {τ | |τ.codeLength P.output / (n : ℝ) - -Real.log (3 / 10)| < ε})
      atTop (𝓝 (ENNReal.ofReal (P.output 0 toTwo))) := by
  set DA := 2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5) with hDA
  set DB := Real.log (3 / 10) with hDB
  rw [← tendsto_add_atTop_iff_nat 2]
  refine Tendsto.congr (fun m => (cond_zero_eq P hA hB _ _ m).symm) ?_
  have hfar := (tendsto_add_atTop_iff_nat 1).2 (SizeEquipartition.tendsto_cond_far
    (isDrawnRows P) P.output_isProperLaw not_isAcyclicBelow_one (hasDerivAt_realPressure_one P hA)
    (lowerBound_one P hA) (sub_pos.2 hεG) (Real.log (P.output 0 toOne)))
  have hY := (tendsto_add_atTop_iff_nat 1).2 (SizeEquipartition.tendsto_cond_near
    (isDrawnRows P) P.output_isProperLaw not_isAcyclicBelow_two (hasDerivAt_realPressure_two P hB)
    (lowerBound_two P hB) hε (Real.log (P.output 0 toTwo)))
  have hX : Tendsto (fun m : ℕ => ProbabilityTheory.cond (P.derivationMeasure 1)
      {σ | DerivationLaw.nodeCount σ = m + 1}
      {σ | |(σ.codeLength P.output - Real.log (P.output 0 toOne)) /
        (((m + 1 : ℕ) : ℝ) + 1) - -DB| < ε}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfar
      (fun _ => zero_le) (fun m => measure_mono fun σ hσ => ?_)
    have hσ' : |(σ.codeLength P.output - Real.log (P.output 0 toOne)) /
        (((m + 1 : ℕ) : ℝ) + 1) - -DB| < ε := hσ
    change |DA - DB| - ε ≤ |(σ.codeLength P.output - Real.log (P.output 0 toOne)) /
        (((m + 1 : ℕ) : ℝ) + 1) - -DA|
    have := abs_sub ((σ.codeLength P.output - Real.log (P.output 0 toOne)) /
        (((m + 1 : ℕ) : ℝ) + 1) - -DB) ((σ.codeLength P.output - Real.log (P.output 0 toOne)) /
        (((m + 1 : ℕ) : ℝ) + 1) - -DA)
    have e : (σ.codeLength P.output - Real.log (P.output 0 toOne)) / (((m + 1 : ℕ) : ℝ) + 1) -
        -DB - ((σ.codeLength P.output - Real.log (P.output 0 toOne)) /
        (((m + 1 : ℕ) : ℝ) + 1) - -DA) = -(DA - DB) := by ring
    rw [e, abs_neg] at this
    linarith
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (P.output 0 toOne)) hX
    (Or.inr ENNReal.ofReal_ne_top)
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (P.output 0 toTwo)) hY
    (Or.inr ENNReal.ofReal_ne_top)
  have hlim := h1.add h2
  rw [mul_one, mul_zero, zero_add] at hlim
  exact hlim

/-- The sizes of the occupied residue classes of either cyclic component, from any threshold, are
unbounded: the filter of large sizes along them is not trivial. Here the skeleton is the witness
skeleton. -/
theorem neBot_occupiedClasses (C : skeleton.CycComponent) (hC : C.1 = {1} ∨ C.1 = {2}) {R : Fin 3}
    (hR : R ∈ C.1) (n₀ : ℕ) :
    (atTop ⊓ 𝓟 (skeleton.occupiedClasses C.1 0 R n₀)).NeBot := by
  obtain ⟨P, -, hA, hB⟩ := exists_pricedGrammar skeleton.unitCharge fun _ _ => one_pos
  have hLD : skeleton.IsLowestDominantComponent P.output 0 C 1 := by
    rcases hC with h | h
    · exact isLowestDominantComponent_one P hA hB C h
    · exact isLowestDominantComponent_two P hA hB C h
  have hp := pressure_zero_eq P hA hB 1
  obtain ⟨n₁, ⟨K, hK⟩, _⟩ := exists_hasBoundedGaps_strataConvergeAlong skeleton
    skeleton_productive P.output (isDrawnRows P) 0 (linearDominantReturnSumFloor skeleton
      skeleton_productive P.output (isDrawnRows P) 0) 1 zero_le_one
    (by rw [hp]; exact EReal.coe_ne_bot _) (by rw [hp]; exact EReal.coe_ne_top _) C hLD R hR
  refine Filter.inf_principal_neBot_iff.2 fun U hU => ?_
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 hU
  obtain ⟨a, ha, hle, -⟩ := hK (max N n₀)
  exact ⟨a, hN a (le_trans (le_max_left _ _) hle), le_trans (le_max_right _ _) hle, ha.2⟩

include hA hB in
/-- **The code length per node converges in probability to nothing** along the occupied classes of
either cyclic component: no constant carries the size-conditioned mass. Here the priced grammar is
on the witness skeleton and has the prescribed rows at rules `1` and `2`. -/
theorem not_tendsto_cond_const (C : skeleton.CycComponent) (hC : C.1 = {1} ∨ C.1 = {2}) (R : Fin 3)
    (hR : R ∈ C.1) (n₀ : ℕ) :
    ¬ ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
          {τ | DerivationLaw.nodeCount τ = n}
          {τ | ε < |τ.codeLength P.output / (n : ℝ) - c|})
        (atTop ⊓ 𝓟 (skeleton.occupiedClasses C.1 0 R n₀)) (𝓝 0) := by
  have hF := neBot_occupiedClasses C hC hR n₀
  rintro ⟨c, hc⟩
  set DA := 2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5) with hDA
  set DB := Real.log (3 / 10) with hDB
  have hG : |DA - DB| = DA - DB := abs_of_pos (sub_pos.2 log_lt_slopeOne)
  have hGpos : 0 < DA - DB := sub_pos.2 log_lt_slopeOne
  have hε : 0 < (DA - DB) / 4 := by positivity
  have hεG : (DA - DB) / 4 < |DA - DB| := by rw [hG]; linarith
  have hpos : ∀ (S : Fin 3) (q : skeleton.Production S), 0 < P.output S q :=
    fun S q => P.output_pos S q
  have hfar := hc ((DA - DB) / 4) hε
  have htri : (DA - DB) / 2 ≤ |c - -DA| ∨ (DA - DB) / 2 ≤ |c - -DB| := by
    by_contra h
    simp only [not_or, not_le] at h
    have := abs_sub (c - -DB) (c - -DA)
    rw [show c - -DB - (c - -DA) = -(DA - DB) by ring, abs_neg, hG] at this
    linarith [h.1, h.2]
  rcases htri with h | h
  · have hnear := (tendsto_cond_near_one P hA hB hε hεG).mono_left
      (inf_le_left : atTop ⊓ 𝓟 (skeleton.occupiedClasses C.1 0 R n₀) ≤ atTop)
    have hle := le_of_tendsto_of_tendsto' hnear hfar fun n => measure_mono fun τ hτ => by
      have hτ' : |τ.codeLength P.output / (n : ℝ) - -DA| < (DA - DB) / 4 := hτ
      change (DA - DB) / 4 < |τ.codeLength P.output / (n : ℝ) - c|
      have := abs_sub (τ.codeLength P.output / (n : ℝ) - -DA)
        (τ.codeLength P.output / (n : ℝ) - c)
      rw [show τ.codeLength P.output / (n : ℝ) - -DA - (τ.codeLength P.output / (n : ℝ) - c) =
        c - -DA by ring] at this
      linarith
    exact absurd (ENNReal.ofReal_eq_zero.1 (nonpos_iff_eq_zero.1 hle)) (not_le.2 (hpos 0 toOne))
  · have hnear := (tendsto_cond_near_two P hA hB hε hεG).mono_left
      (inf_le_left : atTop ⊓ 𝓟 (skeleton.occupiedClasses C.1 0 R n₀) ≤ atTop)
    have hle := le_of_tendsto_of_tendsto' hnear hfar fun n => measure_mono fun τ hτ => by
      have hτ' : |τ.codeLength P.output / (n : ℝ) - -DB| < (DA - DB) / 4 := hτ
      change (DA - DB) / 4 < |τ.codeLength P.output / (n : ℝ) - c|
      have := abs_sub (τ.codeLength P.output / (n : ℝ) - -DB)
        (τ.codeLength P.output / (n : ℝ) - c)
      rw [show τ.codeLength P.output / (n : ℝ) - -DB - (τ.codeLength P.output / (n : ℝ) - c) =
        c - -DB by ring] at this
      linarith
    exact absurd (ENNReal.ofReal_eq_zero.1 (nonpos_iff_eq_zero.1 hle)) (not_le.2 (hpos 0 toTwo))

end Mixture

/-! ### The witness, assembled -/

/-- **Equipartition fails at a corner of the pressure.** At every strictly positive charge a priced
grammar on the witness skeleton exists whose cyclic rules carry the rows `(2/5, 1/5, 2/5)` and
`(3/10, 3/10, 2/5)`; each of the rules `1`, `2` alone is a cyclic component; and at every such
priced grammar the grammar is admissible at the start, its law is subcritical, the components' rates
are `ln((2/5)^β + (1/5)^β)` and `ln(2·(3/10)^β)`, the rate from the start is the greater of the two,
both cyclic components are lowest dominant at order one, the curve has a corner there (left slope
`ln(3/10)`, right slope `(2/5·ln(2/5) + 1/5·ln(1/5))/(3/5)`, not differentiable), the
size-conditioned code length per node splits into two atoms at the two components' rates with the
masses of the start's two rows, and hence converges in probability to no constant along the occupied
classes of either cyclic component. -/
theorem equipartition_corner_witness :
    (∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
      ∃ P : skeleton.PricedGrammar, P.charge = γ ∧
        (∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5) ∧
        ∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5) ∧
    (∃ C : skeleton.CycComponent, C.1 = {1}) ∧ (∃ C : skeleton.CycComponent, C.1 = {2}) ∧
    ∀ P : skeleton.PricedGrammar,
      (∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5) →
      (∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5) →
      skeleton.IsAdmissibleGrammar 0 P.charge ∧
      skeleton.IsSubcriticalLaw P.output ∧
      (∀ C : skeleton.CycComponent, C.1 = {1} → ∀ β : ℝ,
        skeleton.componentPressure P.output C β =
          ((Real.log ((2 / 5 : ℝ) ^ β + (1 / 5 : ℝ) ^ β) : ℝ) : EReal)) ∧
      (∀ C : skeleton.CycComponent, C.1 = {2} → ∀ β : ℝ,
        skeleton.componentPressure P.output C β =
          ((Real.log (2 * (3 / 10 : ℝ) ^ β) : ℝ) : EReal)) ∧
      (∀ β : ℝ, P.pressure 0 β =
        ((max (Real.log ((2 / 5 : ℝ) ^ β + (1 / 5 : ℝ) ^ β))
          (Real.log (2 * (3 / 10 : ℝ) ^ β)) : ℝ) : EReal)) ∧
      (∀ C : skeleton.CycComponent, C.1 = {1} →
        skeleton.IsLowestDominantComponent P.output 0 C 1) ∧
      (∀ C : skeleton.CycComponent, C.1 = {2} →
        skeleton.IsLowestDominantComponent P.output 0 C 1) ∧
      ConvexPressure.leftDeriv (P.realPressure 0) 1 = Real.log (3 / 10) ∧
      ConvexPressure.rightDeriv (P.realPressure 0) 1 =
        (2 / 5 * Real.log (2 / 5) + 1 / 5 * Real.log (1 / 5)) / (3 / 5) ∧
      ¬ DifferentiableAt ℝ (P.realPressure 0) 1 ∧
      (∀ ε : ℝ, 0 < ε →
        ε < |(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) - Real.log (3 / 10)| →
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P.output / (n : ℝ) -
              -(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5))| < ε})
          atTop (𝓝 (ENNReal.ofReal (P.output 0 (0 : Fin 2))))) ∧
      (∀ ε : ℝ, 0 < ε →
        ε < |(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) - Real.log (3 / 10)| →
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P.output / (n : ℝ) - -Real.log (3 / 10)| < ε})
          atTop (𝓝 (ENNReal.ofReal (P.output 0 (1 : Fin 2))))) ∧
      ∀ C : skeleton.CycComponent, (C.1 = {1} ∨ C.1 = {2}) → ∀ R ∈ C.1, ∀ n₀ : ℕ,
        ¬ ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
              {τ | DerivationLaw.nodeCount τ = n}
              {τ | ε < |τ.codeLength P.output / (n : ℝ) - c|})
            (atTop ⊓ 𝓟 (skeleton.occupiedClasses C.1 0 R n₀)) (𝓝 0) := by
  refine ⟨exists_pricedGrammar, cycComponent_one, cycComponent_two, fun P hA hB =>
    ⟨isAdmissibleGrammar P.charge_pos, isSubcriticalLaw_of_rows (output_nonneg P) hA hB,
      componentPressure_one_eq P hA, componentPressure_two_eq P hB, pressure_zero_eq P hA hB,
      isLowestDominantComponent_one P hA hB, isLowestDominantComponent_two P hA hB, leftDeriv_eq P
          hA hB,
      rightDeriv_eq P hA hB, not_differentiableAt P hA hB,
      fun ε hε hεG => tendsto_cond_near_one P hA hB hε hεG,
      fun ε hε hεG => tendsto_cond_near_two P hA hB hε hεG,
      fun C hC R hR n₀ => not_tendsto_cond_const P hA hB C hC R hR n₀⟩⟩

end EquipartitionCornerWitness

end PricedGrammars
