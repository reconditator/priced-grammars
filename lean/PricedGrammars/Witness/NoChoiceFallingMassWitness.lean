/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedStaySegments
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass
import PricedGrammars.Sweep.Laps.ForcedStayRoundsAnyWidth
import PricedGrammars.Sweep.Laps.NoChoiceHeaviestMass

/-!
# A no-choice component on which the heaviest forced mass falls geometrically

The witness grammar has two rules: `A → ⟨A⟩⟨D⟩ | a` and `D → d₁ | d₂`
(`Laps.NoChoiceFallWitness.grammar`, rules `A = 0`, `D = 1`, productions numbered in the order
written). Its one cyclic component is `{A}`, and `A` has one stay with one child inside `{A}`, so
nothing is chosen inside the component and its forced-stay factor is one. Each forced stay
nevertheless brings a fresh child `D`, which is chosen between two productions: a derivation that
stays `m` times at `A` has made `m` such choices. At a proper law with `P(⟨A⟩⟨D⟩ | A) < 1` that
gives each production of `D` the probability `1/2`, no derivation from `A` keeps more than
`2 ^ (-m)` at minimum `m`.

So "no choice inside the component" does not by itself keep the heaviest mass from falling with the
minimum: the children of the stays outside the component count.

## Main definitions

* `Laps.NoChoiceFallWitness.grammar`, `Laps.NoChoiceFallWitness.first`,
  `Laps.NoChoiceFallWitness.second` — the grammar and its productions.
* `Laps.NoChoiceFallWitness.compA` — the cyclic component `{A}`.

## Main results

* `Laps.NoChoiceFallWitness.falling_mass_witness` — `{A}` is the one cyclic component, it leaves no
  choice, its forced-stay factor is one at every price of a side reference, and at a proper law with
  `P(⟨A⟩⟨D⟩ | A) < 1` and both productions of `D` of probability `1/2` every derivation from `A` has
  forced mass at most `2 ^ (-m)`, at every setting with minimum `m` on `{A}`.
* `Laps.NoChoiceFallWitness.forcedLaw_singleton_le_pow` — the bound `θ ^ m` when no production of
  `D` has probability above `θ`.
* `Laps.NoChoiceFallWitness.cycComponents_grammar`, `Laps.NoChoiceFallWitness.isNoChoice_grammar`,
  `Laps.NoChoiceFallWitness.productive_grammar`,
  `Laps.NoChoiceFallWitness.isSubcriticalLaw_grammar` — the standing facts.

## Modeling decisions

* The law of `A` is any proper row with `P(⟨A⟩⟨D⟩ | A) < 1`; the row of `D` enters through an upper
  bound on its probabilities. The width of `{A}` and the switch are arbitrary: the start `A` lies in
  a cyclic component, so its entry does not read the switch.

## Scope

One grammar, with derivations from `A`. The bound is an upper bound; the exact heaviest mass is not
computed.

## Tags

witness, forced law, forced stay, no-choice component, heaviest derivation
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Laps

namespace NoChoiceFallWitness

open Skeleton Condensation DecoratedSkeleton

/-- **The witness grammar** `A → ⟨A⟩⟨D⟩ | a`, `D → d₁ | d₂`, with `A = 0`, `D = 1`, the productions
numbered in the order written and every surcharge zero. -/
def grammar : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p _ := if R = 0 ∧ p.val = 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The first production of a rule: `A → ⟨A⟩⟨D⟩`, and `D → d₁`. -/
def first (R : Fin 2) : grammar.Production R := (0 : Fin 2)

/-- The second production of a rule: `A → a`, and `D → d₂`. -/
def second (R : Fin 2) : grammar.Production R := (1 : Fin 2)

theorem production_cases {R : Fin 2} (p : grammar.Production R) : p = first R ∨ p = second R := by
  change Fin 2 at p
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sum_production {M : Type*} [AddCommMonoid M] (R : Fin 2)
    (f : grammar.Production R → M) : ∑ p, f p = f (first R) + f (second R) :=
  Fin.sum_univ_two f

theorem mult_first (R T : Fin 2) : grammar.mult R (first R) T = if R = 0 then 1 else 0 := by
  change (if R = 0 ∧ (0 : Fin 2).val = 0 then 1 else 0) = _
  simp

theorem mult_second (R T : Fin 2) : grammar.mult R (second R) T = 0 := by
  change (if R = 0 ∧ (1 : Fin 2).val = 0 then 1 else 0) = _
  simp

theorem eq_zero_of_refs {R T : Fin 2} (h : Refs grammar R T) : R = 0 := by
  obtain ⟨p, hp⟩ := h
  by_contra hR
  rcases production_cases p with rfl | rfl
  · exact hp (by rw [mult_first, if_neg hR])
  · exact hp (mult_second R T)

theorem component_zero : component grammar 0 = {0} := by
  ext T
  rw [mem_component_iff, Finset.mem_singleton]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨-, h⟩)
  · exact h
  · induction h using Relation.TransGen.head_induction_on with
    | single h => exact eq_zero_of_refs h
    | head h _ _ => exact eq_zero_of_refs h

theorem isStay_iff (p : grammar.Production 0) : IsStay grammar 0 p ↔ p = first 0 := by
  constructor
  · rintro ⟨T, -, h⟩
    rcases production_cases p with hp | hp
    · exact hp
    · subst hp
      exact absurd (mult_second 0 T) h
  · rintro rfl
    exact ⟨0, mem_component_self _ _, by rw [mult_first]; decide⟩

theorem not_isAcyclicComponent_zero : ¬ IsAcyclicComponent grammar 0 := by
  rw [isAcyclicComponent_iff_not_isOnCycle, not_not]
  exact ⟨first 0, (isStay_iff _).2 rfl⟩

/-- **The one cyclic component** of the witness is `{A}`. -/
theorem cycComponents_grammar : cycComponents grammar = {{0}} := by
  ext C
  rw [mem_cycComponents, Finset.mem_singleton]
  constructor
  · rintro ⟨R, hR, rfl⟩
    obtain rfl : R = 0 := by
      rw [isAcyclicComponent_iff_not_isOnCycle, not_not] at hR
      obtain ⟨p, T, -, hT⟩ := hR
      exact eq_zero_of_refs ⟨p, hT⟩
    exact component_zero
  · rintro rfl
    exact ⟨0, not_isAcyclicComponent_zero, component_zero⟩

/-- The cyclic component `{A}` of the witness grammar. -/
def compA : grammar.CycComponent :=
  ⟨{0}, by rw [cycComponents_grammar]; exact Finset.mem_singleton_self _⟩

/-- Every rule of the witness is productive. -/
theorem productive_grammar : grammar.Productive := fun R =>
  .step (second R) fun T hT => absurd (mult_second R T) hT

/-- **The component `{A}` of the witness grammar leaves no choice**: `A` has one stay, with one
child inside `{A}`. -/
theorem isNoChoice_grammar : IsNoChoice grammar {0} := by
  intro R hR
  obtain rfl := Finset.mem_singleton.1 hR
  refine ⟨⟨first 0, (isStay_iff _).2 rfl, fun p hp => (isStay_iff p).1 hp⟩, fun p hp => ?_⟩
  obtain rfl := (isStay_iff p).1 hp
  unfold inComponentChildren
  rw [Finset.sum_singleton, mult_first]
  rfl

variable {P : grammar.ProdFun}

/-- On the witness grammar a proper law with `P(⟨A⟩⟨D⟩ | A) < 1` is subcritical. -/
theorem isSubcriticalLaw_grammar (hPp : grammar.IsProperLaw P) (h : P 0 (first 0) < 1) :
    grammar.IsSubcriticalLaw P := by
  have h1 : 0 < 1 - P 0 (first 0) := by linarith
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt hPp.1 (d := ![(1 - P 0 (first 0))⁻¹, 1])
    (fun R => by fin_cases R <;> simp [h1]) fun R => ?_
  rw [Skeleton.mulVec_meanMatrix_apply, sum_production]
  simp only [mult_first, mult_second, Nat.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    add_zero, Fin.sum_univ_two]
  fin_cases R
  · change P 0 (first 0) * (((1 : ℕ) : ℝ) * (1 - P 0 (first 0))⁻¹ + ((1 : ℕ) : ℝ) * 1) <
      (1 - P 0 (first 0))⁻¹
    rw [Nat.cast_one, one_mul, one_mul, ← sub_pos]
    have : (1 - P 0 (first 0))⁻¹ - P 0 (first 0) * ((1 - P 0 (first 0))⁻¹ + 1) =
        1 - P 0 (first 0) := by field_simp; ring
    rw [this]
    exact h1
  · change P 1 (first 1) * (((0 : ℕ) : ℝ) * _ + ((0 : ℕ) : ℝ) * _) < (1 : ℝ)
    simp

/-- **Every derivation loses `D`'s mass at every forced stay**: when no production of `D` has
probability above `θ`, at every setting with minimum `m` on `{A}` every derivation from `A` has
forced mass at most `θ ^ m`. Here `P` is a proper law on the witness grammar with
`P(⟨A⟩⟨D⟩ | A) < 1`. -/
theorem forcedLaw_singleton_le_pow (hPp : grammar.IsProperLaw P) (h : P 0 (first 0) < 1) {θ : ℝ}
    (hθ : ∀ p, P 1 p ≤ θ) (σ : DecoratedSkeleton grammar) (τ : grammar.Derivation 0) :
    σ.forcedLaw P hPp 0 {τ} ≤ ENNReal.ofReal (θ ^ σ.minimum compA) := by
  have hC := compA.2
  have hθ0 : 0 ≤ θ := (hPp.1 1 (first 1)).trans (hθ _)
  have hD : ∀ d : grammar.Derivation 1,
      ∑ w : σ.Label, σ.entryFactor 1 w * σ.decorationMass P d w ≤ θ := by
    intro d
    rw [sum_entryFactor_mul_of_not_mem hC (fun D hD => absurd (Subtype.ext
      (Finset.mem_singleton.1 ((Finset.ext_iff.1 cycComponents_grammar D.1).1 D.2))) hD)
      (by decide)]
    cases d with
    | node p ch =>
      have hac : IsAcyclicComponent grammar 1 := by
        rw [isAcyclicComponent_iff_not_isOnCycle]
        rintro ⟨q, T, -, hT⟩
        exact absurd (eq_zero_of_refs ⟨q, hT⟩) (by decide)
      have : IsEmpty (Σ T, Fin (grammar.mult 1 p T)) := ⟨fun o => by
        have := o.2.pos
        exact absurd (eq_zero_of_refs ⟨p, this.ne'⟩) (by decide)⟩
      rw [decorationMass_node_of_spent hPp (Or.inr ⟨hac, rfl⟩), Finset.univ_eq_empty,
        Finset.prod_empty, mul_one]
      exact hθ p
  have key : ∀ k : ℕ, ∀ v : σ.Label, (v.1 : ℕ) = k → ∀ τ : grammar.Derivation 0,
      σ.decorationMass P τ v ≤ θ ^ k := by
    intro k
    induction k with
    | zero => exact fun v _ τ => by rw [pow_zero]; exact decorationMass_le_one hPp τ v
    | succ k ih =>
      intro v hv τ
      rw [pow_succ']
      refine decorationMass_le_mul_of_isNoChoice hPp hC isNoChoice_grammar
        (Finset.mem_singleton_self (0 : Fin 2)) (q := first 0) (T := 0)
        (by rw [mult_first]; decide) (Finset.mem_singleton_self _) v (by omega) hθ0
        (pow_nonneg hθ0 k) (Or.inr ⟨1, by decide, by rw [mult_first]; decide, hD⟩)
        (fun d => ih _ ?_ d) τ
      change σ.target 0 v = k
      unfold target
      rw [if_pos ⟨second 0, fun h =>
        absurd ((isStay_iff _).1 h) (by change (1 : Fin 2) ≠ 0; decide)⟩]
      omega
  refine forcedLaw_singleton_le_of_entryAverage_le hPp (isSubcriticalLaw_grammar hPp h) hC
    (fun R hR τ' => ?_) τ ⟨.root τ, Finset.mem_singleton_self _⟩
  obtain rfl := Finset.mem_singleton.1 hR
  refine sum_mul_le_of_ne_zero _ _ (fun w => labelWindow_nonneg _ _ _ _)
    (sum_labelWindow _ (σ.entryWidth_pos _) (σ.entryMin_add_entryWidth_le _)) fun w hw => ?_
  obtain ⟨-, h2, -⟩ := (labelWindow_ne_zero_iff _ _ _ _).mp hw
  rw [entryMin_of_mem hC rfl (Finset.mem_singleton_self _)] at h2
  rcases le_total θ 1 with hθ1 | hθ1
  · exact (key _ w rfl τ').trans (pow_le_pow_of_le_one hθ0 hθ1 h2)
  · exact (decorationMass_le_one hPp τ' w).trans (one_le_pow₀ hθ1)

/-- **A no-choice component whose heaviest mass falls** (a witness). On `A → ⟨A⟩⟨D⟩ | a`,
`D → d₁ | d₂`, at every proper law with `P(⟨A⟩⟨D⟩ | A) < 1` and both productions of `D` of
probability `1/2`: the one cyclic component `{A}` leaves no choice and its forced-stay factor is
one, whatever the price of a side reference; and at every setting with minimum `m` on `{A}`, every
derivation from `A` has forced mass at most `2 ^ (-m)`. -/
theorem falling_mass_witness (hPp : grammar.IsProperLaw P) (h : P 0 (first 0) < 1)
    (hD : ∀ p, P 1 p = 1 / 2) :
    cycComponents grammar = {{0}} ∧ IsNoChoice grammar {0} ∧
      (∀ c, forcedStayFactor grammar {0} P c = 1) ∧
      ∀ (σ : DecoratedSkeleton grammar) (τ : grammar.Derivation 0),
        σ.forcedLaw P hPp 0 {τ} ≤ ENNReal.ofReal ((1 / 2) ^ σ.minimum compA) :=
  ⟨cycComponents_grammar, isNoChoice_grammar, fun c => forcedStayFactor_eq_one_of_isNoChoice
    productive_grammar hPp compA.2 isNoChoice_grammar c,
    forcedLaw_singleton_le_pow hPp h fun p => (hD p).le⟩

end NoChoiceFallWitness

end Laps

end PricedGrammars
