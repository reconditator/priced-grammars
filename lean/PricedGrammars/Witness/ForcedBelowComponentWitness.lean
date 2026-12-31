/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedStayRounds
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass
import PricedGrammars.Sweep.Laps.LapsAtomBound

/-!
# Forcing below a component can raise the mass of a derivation above the component's own bound

The witness grammar has three rules: `S → s⟨S⟩ | t⟨A⟩`, `A → a⟨B⟩ | x`, `B → b⟨A⟩ | y`
(`Laps.ForcedBelowWitness.grammar`, rules `S = 0`, `A = 1`, `B = 2`, productions numbered in the
order written). Its cyclic components are `{S}` and, below it, `{A, B}`. At the law that gives both
productions of `S` and of `A` the probability `1/2`, `B → b⟨A⟩` the probability `1/10` and `B → y`
the probability `9/10`, every derivation from `S` has probability at most `1/4`, so the largest
subtree mass of `{S}` is at most `1/4`. Forcing one stay at `A` makes `B → y` the likely end: the
derivation that stays `m` times at `S` and then applies `t⟨A⟩`, `a⟨B⟩`, `y` has, at minimum `m` and
width one on `{S}`, forced mass `9/20` when `{A, B}` has minimum one and width one, and `27/80` when
`{A, B}` has minimum `0` and width two. Both are above `1/4`, for every `m`.

So a bound on the forced masses of the derivations entering a component that reads the component's
largest subtree mass under the law fails when a component reachable from it is forced, by its
minimum or by its width alone.

## Main definitions

* `Laps.ForcedBelowWitness.grammar`, `Laps.ForcedBelowWitness.law` — the grammar and its law.
* `Laps.ForcedBelowWitness.only` — a node whose production refers to no rule other than a given one.
* `Laps.ForcedBelowWitness.climb` — the derivation with `m` stays at `S` described above.
* `Laps.ForcedBelowWitness.compS`, `Laps.ForcedBelowWitness.compAB` — the two cyclic components.

## Main results

* `Laps.ForcedBelowWitness.cycComponents_grammar`, `Laps.ForcedBelowWitness.productive_grammar`,
  `Laps.ForcedBelowWitness.isProperLaw_law`, `Laps.ForcedBelowWitness.isPositiveLaw_law`,
  `Laps.ForcedBelowWitness.isSubcriticalLaw_law` — the standing facts.
* `Laps.ForcedBelowWitness.largestSubtreeMass_le` — the largest subtree mass of `{S}` is at most
  `1/4`.
* `Laps.ForcedBelowWitness.forcedLaw_climb` — at minimum `m` and width one on `{S}`, the forced mass
  of `climb m` is half the entry average, at `A`, of the decoration sums of `a⟨B⟩, y`.
* `Laps.ForcedBelowWitness.forcedLaw_climb_of_minimum_one`,
  `Laps.ForcedBelowWitness.forcedLaw_climb_of_width_two` — the values `9/20` and `27/80`.
* `Laps.ForcedBelowWitness.lt_forcedLaw_of_forced_below` — for every `m`, at both settings, some
  derivation with a node in `C` has forced mass above `c_C · f_round ^ (m / g_C)` and
  `c_C · f_C ^ m`, for `C = {S}`, `c_C` its largest subtree mass, `g_C` its number of exit rules and
  `f_round`, `f_C` its round factor and forced-stay factor at `c_C`.
  `Laps.ForcedBelowWitness.exists_lt_forcedLaw_setting` states it at the named settings
  `Laps.ForcedBelowWitness.setting`.

## Modeling decisions

* The law is strictly positive, proper and subcritical; the surcharges of the skeleton are zero and
  play no part.
* `compS` and `compAB` are elements of `Skeleton.CycComponent`; a setting is given by its values at
  these two, and the switch is arbitrary (the start `S` is a rule of a cyclic component, so its
  entry does not read the switch).

## Scope

One grammar at one law. The masses of the derivations `climb m` are computed at the two settings
named; nothing is computed at other settings, for other derivations or other laws.

## Tags

witness, forced law, forced stay, largest subtree mass, component below
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix

namespace PricedGrammars

namespace Laps

namespace ForcedBelowWitness

open Skeleton Condensation ReplicatingDuplication DecoratedSkeleton

/-! ### The grammar and its components -/

/-- **The witness grammar** `S → s⟨S⟩ | t⟨A⟩`, `A → a⟨B⟩ | x`, `B → b⟨A⟩ | y`, with `S = 0`,
`A = 1`, `B = 2`, the productions numbered in the order written and every surcharge zero. -/
def grammar : Skeleton (Fin 3) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p T :=
    if (p.val = 0 ∧ T = ![0, 2, 1] R) ∨ (p.val = 1 ∧ R = 0 ∧ T = 1) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The first production of a rule of the witness grammar: the stay. -/
def stay (R : Fin 3) : grammar.Production R := (0 : Fin 2)

/-- The second production of a rule of the witness grammar: the exit. -/
def exit (R : Fin 3) : grammar.Production R := (1 : Fin 2)

/-- The rule the stay of a rule continues with, in the witness grammar. -/
def next (R : Fin 3) : Fin 3 := ![0, 2, 1] R

theorem production_cases {R : Fin 3} (p : grammar.Production R) : p = stay R ∨ p = exit R := by
  change Fin 2 at p
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sum_production {M : Type*} [AddCommMonoid M] (R : Fin 3)
    (f : grammar.Production R → M) : ∑ p, f p = f (stay R) + f (exit R) :=
  Fin.sum_univ_two f

theorem mult_stay (R T : Fin 3) : grammar.mult R (stay R) T = if T = next R then 1 else 0 := by
  change (if ((0 : Fin 2).val = 0 ∧ T = ![0, 2, 1] R) ∨ ((0 : Fin 2).val = 1 ∧ R = 0 ∧ T = 1)
    then 1 else 0) = _
  by_cases h : T = next R
  · rw [if_pos h, if_pos (Or.inl ⟨rfl, h⟩)]
  · rw [if_neg h, if_neg]
    rintro (h' | h')
    · exact h h'.2
    · exact absurd h'.1 (by decide)

theorem mult_exit (R T : Fin 3) :
    grammar.mult R (exit R) T = if R = 0 ∧ T = 1 then 1 else 0 := by
  change (if ((1 : Fin 2).val = 0 ∧ T = ![0, 2, 1] R) ∨ ((1 : Fin 2).val = 1 ∧ R = 0 ∧ T = 1)
    then 1 else 0) = _
  simp

theorem refs_iff (R T : Fin 3) : Refs grammar R T ↔ T = next R ∨ (R = 0 ∧ T = 1) := by
  constructor
  · rintro ⟨p, hp⟩
    rcases production_cases p with rfl | rfl
    · rw [mult_stay] at hp
      exact Or.inl (by by_contra h; exact hp (if_neg h))
    · rw [mult_exit] at hp
      exact Or.inr (by by_contra h; exact hp (if_neg h))
  · rintro (h | h)
    · exact ⟨stay R, by rw [mult_stay, if_pos h]; exact one_ne_zero⟩
    · exact ⟨exit R, by rw [mult_exit, if_pos h]; exact one_ne_zero⟩

/-- In the witness grammar, from `A` and `B` the rule `S` is not reachable. -/
theorem ne_zero_of_reach {R T : Fin 3} (h : ReachByStep grammar R T) (hR : R ≠ 0) : T ≠ 0 := by
  have hstep : ∀ {R T : Fin 3}, Refs grammar R T → R ≠ 0 → T ≠ 0 := by
    intro R T h hR
    rw [refs_iff] at h
    revert h hR
    revert R T
    decide
  induction h with
  | single h => exact hstep h hR
  | tail _ h ih => exact hstep h ih

theorem component_zero : component grammar 0 = {0} := by
  ext T
  rw [mem_component_iff, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact h
    · by_contra hT
      exact ne_zero_of_reach h hT rfl
  · exact fun h => Or.inl h

theorem component_of_ne_zero {R : Fin 3} (hR : R ≠ 0) : component grammar R = {1, 2} := by
  have h12 : ReachByStep grammar 1 2 :=
    Relation.TransGen.single ((refs_iff 1 2).2 (Or.inl (by decide)))
  have h21 : ReachByStep grammar 2 1 :=
    Relation.TransGen.single ((refs_iff 2 1).2 (Or.inl (by decide)))
  ext T
  rw [mem_component_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · subst h
      revert T
      decide
    · have hT := ne_zero_of_reach h hR
      clear h
      revert T
      decide
  · intro hT
    have hT' : T = 1 ∨ T = 2 := by simpa using hT
    have hR' : R = 1 ∨ R = 2 := by revert R; decide
    rcases hR' with rfl | rfl <;> rcases hT' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨h12, h21⟩
    · exact Or.inr ⟨h21, h12⟩
    · exact Or.inl rfl

theorem next_mem_component (R : Fin 3) : next R ∈ component grammar R := by
  by_cases hR : R = 0
  · subst hR
    rw [component_zero]
    decide
  · rw [component_of_ne_zero hR]
    revert R
    decide

theorem isStay_iff (R : Fin 3) (p : grammar.Production R) : IsStay grammar R p ↔ p = stay R := by
  constructor
  · rintro ⟨T, hT, h⟩
    rcases production_cases p with hp | hp
    · exact hp
    · subst hp
      rw [mult_exit] at h
      obtain ⟨rfl, rfl⟩ : R = 0 ∧ T = 1 := by
        by_contra h'
        exact h (if_neg h')
      rw [component_zero] at hT
      exact absurd hT (by decide)
  · rintro rfl
    exact ⟨next R, next_mem_component R, by rw [mult_stay, if_pos rfl]; exact one_ne_zero⟩

theorem stay_ne_exit (R : Fin 3) : stay R ≠ exit R := by
  change (0 : Fin 2) ≠ 1
  decide

theorem not_isAcyclicComponent (R : Fin 3) : ¬ IsAcyclicComponent grammar R := by
  rw [isAcyclicComponent_iff_not_isOnCycle, not_not]
  exact ⟨stay R, (isStay_iff R _).2 rfl⟩

theorem isCyclicExitRule (R : Fin 3) : IsCyclicExitRule grammar R :=
  ⟨not_isAcyclicComponent R, exit R, fun h => stay_ne_exit R ((isStay_iff R _).1 h).symm⟩

/-- **The cyclic components** of the witness grammar are `{S}` and `{A, B}`. -/
theorem cycComponents_grammar : cycComponents grammar = {{0}, {1, 2}} := by
  ext C
  rw [mem_cycComponents, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨R, -, rfl⟩
    by_cases hR : R = 0
    · subst hR
      exact Or.inl component_zero
    · exact Or.inr (component_of_ne_zero hR)
  · rintro (rfl | rfl)
    · exact ⟨0, not_isAcyclicComponent 0, component_zero⟩
    · exact ⟨1, not_isAcyclicComponent 1, component_of_ne_zero (by decide)⟩

/-- Every rule of the witness grammar is productive. -/
theorem productive_grammar : grammar.Productive := by
  have hterm : ∀ R : Fin 3, R ≠ 0 → grammar.IsProductive R := fun R hR =>
    .step (exit R) fun T hT => absurd (by rw [mult_exit, if_neg fun h => hR h.1]) hT
  intro R
  by_cases hR : R = 0
  · subst hR
    refine .step (exit 0) fun T hT => hterm T ?_
    rintro rfl
    exact hT (by rw [mult_exit]; decide)
  · exact hterm R hR

/-- The cyclic component `{S}` of the witness grammar. -/
def compS : grammar.CycComponent :=
  ⟨{0}, by rw [cycComponents_grammar]; exact Finset.mem_insert_self _ _⟩

/-- The cyclic component `{A, B}` of the witness grammar. -/
def compAB : grammar.CycComponent :=
  ⟨{1, 2}, by rw [cycComponents_grammar]; simp⟩

theorem compAB_ne_compS : compAB ≠ compS := fun h =>
  absurd (congrArg Subtype.val h) (by change ({1, 2} : Finset (Fin 3)) ≠ {0}; decide)

/-! ### The law -/

/-- **The law of the witness**: probability `1/2` for each production of `S` and of `A`, `1/10` for
`B → b⟨A⟩` and `9/10` for `B → y`. -/
def law : grammar.ProdFun := fun R (p : Fin 2) =>
  if R = 2 then ![1 / 10, 9 / 10] p else 1 / 2

theorem law_of_ne_two {R : Fin 3} (hR : R ≠ 2) (p : grammar.Production R) : law R p = 1 / 2 :=
  if_neg hR

theorem law_two_stay : law 2 (stay 2) = 1 / 10 := by
  change (if (2 : Fin 3) = 2 then ![1 / 10, 9 / 10] (0 : Fin 2) else 1 / 2 : ℝ) = 1 / 10
  simp

theorem law_two_exit : law 2 (exit 2) = 9 / 10 := by
  change (if (2 : Fin 3) = 2 then ![1 / 10, 9 / 10] (1 : Fin 2) else 1 / 2 : ℝ) = 9 / 10
  simp

/-- **The law of the witness is strictly positive** on the witness grammar. -/
theorem isPositiveLaw_law : grammar.IsPositiveLaw law := by
  intro R p
  by_cases hR : R = 2
  · subst hR
    rcases production_cases p with rfl | rfl
    · rw [law_two_stay]
      norm_num
    · rw [law_two_exit]
      norm_num
  · rw [law_of_ne_two hR]
    norm_num

/-- **The law of the witness is proper** on the witness grammar. -/
theorem isProperLaw_law : grammar.IsProperLaw law := by
  refine ⟨fun R p => (isPositiveLaw_law R p).le, fun R => ?_⟩
  rw [sum_production]
  by_cases hR : R = 2
  · subst hR
    rw [law_two_stay, law_two_exit]
    norm_num
  · rw [law_of_ne_two hR, law_of_ne_two hR]
    norm_num

/-- **The law of the witness is subcritical** on the witness grammar. -/
theorem isSubcriticalLaw_law : grammar.IsSubcriticalLaw law := by
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt isProperLaw_law.1 (d := ![2, 1, 1])
    (fun R => by fin_cases R <;> norm_num) fun R => ?_
  have hs : ∑ T, (grammar.mult R (stay R) T : ℝ) * (![2, 1, 1] : Fin 3 → ℝ) T =
      (![2, 1, 1] : Fin 3 → ℝ) (next R) := by simp [mult_stay]
  have he : ∑ T, (grammar.mult R (exit R) T : ℝ) * (![2, 1, 1] : Fin 3 → ℝ) T =
      if R = 0 then 1 else 0 := by
    by_cases hR : R = 0 <;> simp [mult_exit, hR]
  rw [Skeleton.mulVec_meanMatrix_apply, sum_production, hs, he]
  obtain rfl | rfl | rfl : R = 0 ∨ R = 1 ∨ R = 2 := by
    clear hs he
    revert R
    decide
  · rw [law_of_ne_two (by decide), law_of_ne_two (by decide), if_pos rfl]
    change (1 / 2 : ℝ) * 2 + 1 / 2 * 1 < 2
    norm_num
  · rw [law_of_ne_two (by decide), law_of_ne_two (by decide), if_neg (by decide)]
    change (1 / 2 : ℝ) * 1 + 1 / 2 * 0 < 1
    norm_num
  · rw [law_two_stay, if_neg (by decide), mul_zero]
    change (1 / 10 : ℝ) * 1 + 0 < 1
    norm_num

/-- A derivation from `S` has probability at most `1/4`, and one from `A` at most `1/2`, under the
law of the witness. -/
theorem prob_le {R : Fin 3} (τ : grammar.Derivation R) :
    (R = 0 → τ.prob law ≤ 1 / 4) ∧ (R = 1 → τ.prob law ≤ 1 / 2) := by
  induction τ with
  | @node R p ch ih =>
    have h0 : ∀ o : Σ T, Fin (grammar.mult R p T), 0 ≤ (ch o.1 o.2).prob law := fun o =>
      Derivation.prob_nonneg isProperLaw_law.1 _
    have h1 : ∀ o : Σ T, Fin (grammar.mult R p T), (ch o.1 o.2).prob law ≤ 1 := fun o =>
      EntropyLedger.prob_le_one isProperLaw_law _
    rw [Derivation.prob_node]
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [law_of_ne_two (by decide)]
      rcases production_cases p with rfl | rfl
      · have hm : 0 < grammar.mult 0 (stay 0) 0 := by rw [mult_stay]; decide
        have := (prod_le_apply_of_le_one _ h0 h1 ⟨0, ⟨0, hm⟩⟩).trans ((ih 0 ⟨0, hm⟩).1 rfl)
        linarith
      · have hm : 0 < grammar.mult 0 (exit 0) 1 := by rw [mult_exit]; decide
        have := (prod_le_apply_of_le_one _ h0 h1 ⟨1, ⟨0, hm⟩⟩).trans ((ih 1 ⟨0, hm⟩).2 rfl)
        linarith
    · rintro rfl
      rw [law_of_ne_two (by decide)]
      have : ∏ o : Σ T, Fin (grammar.mult 1 p T), (ch o.1 o.2).prob law ≤ 1 :=
        Finset.prod_le_one (fun o _ => h0 o) fun o _ => h1 o
      linarith

/-- **The largest subtree mass of `{S}` is at most `1/4`** under the law of the witness. -/
theorem largestSubtreeMass_le : largestSubtreeMass grammar law {0} ≤ 1 / 4 := by
  refine Real.iSup_le (fun R => Real.iSup_le (fun τ => (prob_le τ).1 ?_) (by norm_num))
    (by norm_num)
  exact Finset.mem_singleton.mp R.2

/-! ### Nodes with one child -/

section Only

variable {R T : Fin 3} {p : grammar.Production R}

/-- **A node of the witness grammar whose production refers to no rule other than `T`**, with the
derivation `d` at each child. -/
def only (hz : ∀ U, U ≠ T → grammar.mult R p U = 0) (d : grammar.Derivation T) :
    grammar.Derivation R :=
  .node p fun U k => if h : U = T then h ▸ d else (Fin.cast (hz U h) k).elim0

variable (hz : ∀ U, U ≠ T → grammar.mult R p U = 0) (h1 : grammar.mult R p T = 1)
  (d : grammar.Derivation T)

include hz h1 in
theorem eq_occurrence (o : Σ U, Fin (grammar.mult R p U)) :
    o = ⟨T, ⟨0, h1 ▸ one_pos⟩⟩ := by
  obtain ⟨U, k⟩ := o
  by_cases hU : U = T
  · subst hU
    congr 1
    have := k.isLt
    exact Fin.ext (by simp only; omega)
  · exact (Fin.cast (hz U hU) k).elim0

variable {σ : DecoratedSkeleton grammar} (v : σ.Label)

include h1 in
/-- At a copy with a positive count, the stay passes the decoration sum of its one child at the
count one lower. Here the node is the stay of the witness grammar, its one child lies in the
component of its rule, and the sums are under the law of the witness. -/
theorem decorationMass_only_of_count_ne_zero (hv : (v.1 : ℕ) ≠ 0) (hp : p = stay R)
    (hT : T ∈ component grammar R) :
    σ.decorationMass law (only hz d) v = σ.decorationMass law d (σ.targetLabel R v) := by
  classical
  set o₀ : Σ U, Fin (grammar.mult R p U) := ⟨T, ⟨0, h1 ▸ one_pos⟩⟩ with ho₀
  have huniv : (Finset.univ : Finset (Σ U, Fin (grammar.mult R p U))) = {o₀} := by
    ext o
    simp [eq_occurrence hz h1 o, ho₀]
  have hdes : σ.IsDesignable R v o₀ := Or.inr ⟨not_isAcyclicComponent R, hv, hT⟩
  have hdset : σ.designations R v p = {some o₀} := by
    unfold designations
    have hf : (Finset.univ.filter fun o => σ.IsDesignable (p := p) R v o) = {o₀} := by
      rw [huniv, Finset.filter_singleton, if_pos hdes]
    rw [hf, if_pos (Finset.singleton_nonempty _), Finset.image_singleton]
  have hkeep : keepRow (law R) (σ.keptSet R v) p = 1 := by
    rw [keepRow_keptSet_of_isCyclicExitRule (isCyclicExitRule R) hv]
    have hset : (Finset.univ.filter fun q => IsStay grammar R q) = {p} := by
      ext q
      rw [Finset.mem_filter, Finset.mem_singleton, isStay_iff, hp]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    unfold stayRow
    rw [hset]
    unfold keepRow
    rw [if_pos (Finset.mem_singleton_self _), Finset.sum_singleton,
      if_neg (isPositiveLaw_law R p).ne', div_self (isPositiveLaw_law R p).ne']
  unfold only
  rw [decorationMass_node_eq_keepRow_mul, hkeep, hdset, Finset.card_singleton,
    Finset.sum_singleton, huniv, Finset.prod_singleton]
  have hocc : ∀ w, σ.occFactor R v (some o₀) o₀ w = labelWindow false (σ.target R v) 1 w := by
    intro w
    unfold occFactor
    rw [if_neg (not_isAcyclicComponent R), if_pos hT, if_neg hv, if_pos rfl]
  simp_rw [hocc]
  rw [sum_labelWindow_one_mul (lt_of_le_of_lt (target_le R v) v.1.isLt)]
  simp only [ho₀, targetLabel, dite_true, Nat.cast_one, inv_one, one_mul]
  rfl

include h1 in
/-- At a spent copy, a node with one child inside the component multiplies the child's spent
decoration sum by the probability of the production. Here the node is in the witness grammar and the
sums are under the law of the witness. -/
theorem decorationMass_only_spent_of_mem (hT : T ∈ component grammar R) :
    σ.decorationMass law (only hz d) ((0 : Fin (σ.bound + 1)), false) =
      law R p * σ.decorationMass law d ((0 : Fin (σ.bound + 1)), false) := by
  classical
  have huniv : (Finset.univ : Finset (Σ U, Fin (grammar.mult R p U))) =
      {⟨T, ⟨0, h1 ▸ one_pos⟩⟩} := by
    ext o
    simp [eq_occurrence hz h1 o]
  unfold only
  rw [decorationMass_node_of_spent isProperLaw_law (Or.inl ⟨not_isAcyclicComponent R, rfl⟩),
    huniv, Finset.prod_singleton]
  simp [hT, not_isAcyclicComponent R]

include h1 in
/-- At a spent copy, a node with one child outside the component multiplies the entry average of the
child's decoration sums by the probability of the production. Here the node is in the witness
grammar and the sums are under the law of the witness. -/
theorem decorationMass_only_spent_of_not_mem (hT : T ∉ component grammar R) :
    σ.decorationMass law (only hz d) ((0 : Fin (σ.bound + 1)), false) =
      law R p * ∑ w : σ.Label, σ.entryFactor T w * σ.decorationMass law d w := by
  classical
  have huniv : (Finset.univ : Finset (Σ U, Fin (grammar.mult R p U))) =
      {⟨T, ⟨0, h1 ▸ one_pos⟩⟩} := by
    ext o
    simp [eq_occurrence hz h1 o]
  unfold only
  rw [decorationMass_node_of_spent isProperLaw_law (Or.inl ⟨not_isAcyclicComponent R, rfl⟩),
    huniv, Finset.prod_singleton]
  simp [hT]

end Only

/-! ### The derivations and their decoration sums -/

/-- The derivation `y` from `B` in the witness grammar. -/
def stopB : grammar.Derivation 2 :=
  .node (exit 2) fun U k => (Fin.cast (show grammar.mult 2 (exit 2) U = 0 by
    rw [mult_exit, if_neg fun h => absurd h.1 (by decide)]) k).elim0

/-- The derivation `a⟨B⟩, y` from `A` in the witness grammar. -/
def passA : grammar.Derivation 1 :=
  only (R := 1) (T := 2) (p := stay 1) (fun U hU => by rw [mult_stay]; exact if_neg hU) stopB

/-- **The derivation from `S` with `m` stays at `S`**, then `t⟨A⟩`, `a⟨B⟩`, `y`, in the witness
grammar. -/
def climb : ℕ → grammar.Derivation 0
  | 0 => only (R := 0) (T := 1) (p := exit 0)
      (fun U hU => by rw [mult_exit]; exact if_neg fun h => hU h.2) passA
  | m + 1 => only (R := 0) (T := 0) (p := stay 0)
      (fun U hU => by rw [mult_stay]; exact if_neg hU) (climb m)

variable {σ : DecoratedSkeleton grammar}

theorem decorationMass_stopB :
    σ.decorationMass law stopB ((0 : Fin (σ.bound + 1)), false) = 9 / 10 := by
  classical
  have hE : IsEmpty (Σ U, Fin (grammar.mult 2 (exit 2) U)) :=
    ⟨fun o => (Fin.cast (show grammar.mult 2 (exit 2) o.1 = 0 by
      rw [mult_exit, if_neg fun h => absurd h.1 (by decide)]) o.2).elim0⟩
  unfold stopB
  rw [decorationMass_node_of_spent isProperLaw_law (Or.inl ⟨not_isAcyclicComponent 2, rfl⟩),
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, law_two_exit]

theorem decorationMass_passA_spent :
    σ.decorationMass law passA ((0 : Fin (σ.bound + 1)), false) = 9 / 20 := by
  unfold passA
  rw [decorationMass_only_spent_of_mem _ (by rw [mult_stay]; decide) _
    (by rw [component_of_ne_zero (by decide)]; decide), decorationMass_stopB,
    law_of_ne_two (by decide)]
  norm_num

theorem decorationMass_passA_one {w : σ.Label} (hw : (w.1 : ℕ) = 1) :
    σ.decorationMass law passA w = 9 / 10 := by
  unfold passA
  rw [decorationMass_only_of_count_ne_zero _ (by rw [mult_stay]; decide) _ w (by omega) rfl
    (by rw [component_of_ne_zero (by decide)]; decide)]
  have ht : σ.targetLabel 1 w = ((0 : Fin (σ.bound + 1)), false) := by
    refine Prod.ext (Fin.ext ?_) rfl
    change σ.target 1 w = 0
    unfold target
    rw [if_pos (isCyclicExitRule 1).2, hw]
  rw [ht, decorationMass_stopB]

/-- The decoration sum of `climb m` at the count `m` is half the entry average, at `A`, of the
decoration sums of `a⟨B⟩, y`. Here the sums are under the law of the witness, in any setting on the
witness grammar, at a label with that count and second component `false`. -/
theorem decorationMass_climb (m : ℕ) {v : σ.Label} (hv : (v.1 : ℕ) = m) (hb : v.2 = false) :
    σ.decorationMass law (climb m) v =
      1 / 2 * ∑ w : σ.Label, σ.entryFactor 1 w * σ.decorationMass law passA w := by
  induction m generalizing v with
  | zero =>
    have hv' : v = ((0 : Fin (σ.bound + 1)), false) := Prod.ext (Fin.ext hv) hb
    rw [hv']
    unfold climb
    rw [decorationMass_only_spent_of_not_mem _ (by rw [mult_exit]; decide) _
      (by rw [component_zero]; decide), law_of_ne_two (by decide)]
  | succ m ih =>
    unfold climb
    rw [decorationMass_only_of_count_ne_zero _ (by rw [mult_stay]; decide) _ v (by omega) rfl
      (by rw [component_zero]; decide)]
    refine ih ?_ rfl
    change σ.target 0 v = m
    unfold target
    rw [if_pos (isCyclicExitRule 0).2, hv, Nat.add_sub_cancel]

/-- **The forced mass of `climb m`** at minimum `m` and width one on `{S}`: half the entry average,
at `A`, of the decoration sums of `a⟨B⟩, y`. Here the law is that of the witness. -/
theorem forcedLaw_climb {m : ℕ} (hmin : σ.minimum compS = m) (hwid : σ.width compS = 1) :
    σ.forcedLaw law isProperLaw_law 0 {climb m} = ENNReal.ofReal
      (1 / 2 * ∑ w : σ.Label, σ.entryFactor 1 w * σ.decorationMass law passA w) := by
  have hcomp : cycComponentOf grammar (not_isAcyclicComponent 0) = compS :=
    Subtype.ext component_zero
  have hs : ∀ v, σ.startLaw 0 v = labelWindow false m 1 v := by
    intro v
    unfold startLaw entryFactor entryMin entryWidth
    rw [if_neg (not_isAcyclicComponent 0), dif_neg (not_isAcyclicComponent 0),
      dif_neg (not_isAcyclicComponent 0), hcomp, hmin, hwid]
  have hm : m < σ.bound + 1 := by
    have := σ.minimum_add_width_le compS
    omega
  rw [forcedLaw_singleton_eq_decorationMass isProperLaw_law isSubcriticalLaw_law]
  simp_rw [← ENNReal.ofReal_mul (σ.startLaw_nonneg 0 _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (σ.startLaw_nonneg 0 v)
    (decorationMass_nonneg isProperLaw_law.1 _ v)]
  simp_rw [hs]
  rw [sum_labelWindow_one_mul hm, decorationMass_climb m rfl rfl]

theorem entryFactor_one (w : σ.Label) :
    σ.entryFactor 1 w = labelWindow false (σ.minimum compAB) (σ.width compAB) w := by
  have hcomp : cycComponentOf grammar (not_isAcyclicComponent 1) = compAB :=
    Subtype.ext (component_of_ne_zero (by decide))
  unfold entryFactor entryMin entryWidth
  rw [dif_neg (not_isAcyclicComponent 1), dif_neg (not_isAcyclicComponent 1), hcomp]

/-- **One forced stay below `{S}`**: with minimum one and width one on `{A, B}`, the forced mass of
`climb m` is `9/20`, for every minimum `m` on `{S}`, at width one there, under the law of the
witness. -/
theorem forcedLaw_climb_of_minimum_one {m : ℕ} (hmin : σ.minimum compS = m)
    (hwid : σ.width compS = 1) (hmin' : σ.minimum compAB = 1) (hwid' : σ.width compAB = 1) :
    σ.forcedLaw law isProperLaw_law 0 {climb m} = ENNReal.ofReal (9 / 20) := by
  have hb : 1 < σ.bound + 1 := by
    have := σ.minimum_add_width_le compAB
    omega
  rw [forcedLaw_climb hmin hwid]
  simp_rw [entryFactor_one, hmin', hwid']
  rw [sum_labelWindow_one_mul hb, decorationMass_passA_one rfl]
  norm_num

/-- **The width alone**: with minimum `0` and width two on `{A, B}`, the forced mass of `climb m` is
`27/80`, for every minimum `m` on `{S}`, at width one there, under the law of the witness. -/
theorem forcedLaw_climb_of_width_two {m : ℕ} (hmin : σ.minimum compS = m)
    (hwid : σ.width compS = 1) (hmin' : σ.minimum compAB = 0) (hwid' : σ.width compAB = 2) :
    σ.forcedLaw law isProperLaw_law 0 {climb m} = ENNReal.ofReal (27 / 80) := by
  have hb : 1 < σ.bound + 1 := by
    have := σ.minimum_add_width_le compAB
    omega
  have hsplit : ∀ w : σ.Label, labelWindow false 0 2 w =
      1 / 2 * labelWindow false 0 1 w + 1 / 2 * labelWindow false 1 1 w := by
    intro w
    unfold labelWindow
    by_cases hw : w.2 = false
    · rcases Nat.lt_or_ge (w.1 : ℕ) 2 with h | h
      · interval_cases h' : (w.1 : ℕ) <;> simp [hw]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        norm_num
    · simp [hw]
  rw [forcedLaw_climb hmin hwid]
  simp_rw [entryFactor_one, hmin', hwid', hsplit, add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_labelWindow_one_mul (Nat.succ_pos _), sum_labelWindow_one_mul hb,
    show σ.decorationMass law passA ((⟨1, hb⟩ : Fin (σ.bound + 1)), false) = 9 / 10 from
      decorationMass_passA_one rfl]
  have h0 : σ.decorationMass law passA ((⟨0, Nat.succ_pos _⟩ : Fin (σ.bound + 1)), false) =
      9 / 20 := decorationMass_passA_spent
  rw [h0]
  norm_num

/-- **Forcing below the component breaks the bound at its largest subtree mass.** On the witness
grammar under its law, at every minimum `m` and width one on `C = {S}`, with either one forced stay
(minimum one, width one) or a width of two at minimum `0` on `{A, B}`, some derivation with a node
in `C` has forced mass above `c_C · f_round ^ (m / g_C)` and above `c_C · f_C ^ m`, `c_C` the
largest subtree mass of `C`, `f_round` and `f_C` its round factor and its forced-stay factor at
`c_C`, and `g_C` the number of its exit rules. -/
theorem lt_forcedLaw_of_forced_below {m : ℕ} (hmin : σ.minimum compS = m)
    (hwid : σ.width compS = 1)
    (hbelow : (σ.minimum compAB = 1 ∧ σ.width compAB = 1) ∨
      (σ.minimum compAB = 0 ∧ σ.width compAB = 2)) :
    ∃ τ : grammar.Derivation 0, (∃ n : DerivationNodes.Node τ, n.rule ∈ compS.1) ∧
      ENNReal.ofReal (largestSubtreeMass grammar law compS.1 *
        roundFactor grammar compS.1 law (largestSubtreeMass grammar law compS.1) ^
          (m / exitRuleCount grammar compS.1)) < σ.forcedLaw law isProperLaw_law 0 {τ} ∧
      ENNReal.ofReal (largestSubtreeMass grammar law compS.1 *
        forcedStayFactor grammar compS.1 law (largestSubtreeMass grammar law compS.1) ^ m) <
          σ.forcedLaw law isProperLaw_law 0 {τ} := by
  have hc0 := largestSubtreeMass_nonneg isProperLaw_law.1 compS.1
  have hc1 := largestSubtreeMass_le_one isProperLaw_law compS.1
  have hc : largestSubtreeMass grammar law compS.1 ≤ 1 / 4 := largestSubtreeMass_le
  have hgt : ENNReal.ofReal (1 / 4) < σ.forcedLaw law isProperLaw_law 0 {climb m} := by
    rcases hbelow with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [forcedLaw_climb_of_minimum_one hmin hwid h1 h2]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    · rw [forcedLaw_climb_of_width_two hmin hwid h1 h2]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  refine ⟨climb m, ⟨.root _, ?_⟩, ?_, ?_⟩
  · exact Finset.mem_singleton_self _
  · refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hgt
    exact (mul_le_of_le_one_right hc0 (pow_le_one₀ (roundFactor_nonneg isProperLaw_law hc0 hc1)
      (roundFactor_le_one isProperLaw_law hc0 hc1))).trans hc
  · refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hgt
    exact (mul_le_of_le_one_right hc0 (pow_le_one₀ (forcedStayFactor_nonneg isProperLaw_law hc0 hc1)
      (forcedStayFactor_le_one isProperLaw_law hc0 hc1))).trans hc

/-- **The setting of the witness** with minimum `m` and width one on `{S}`, minimum `a` and width
`W` on `{A, B}`, and the switch off, for `0 < W`. -/
def setting (m a W : ℕ) (hW : 0 < W) : DecoratedSkeleton grammar where
  minimum D := if D = compS then m else a
  width D := if D = compS then 1 else W
  width_pos D := by
    split_ifs
    · exact Nat.one_pos
    · exact hW
  switch := false

/-- **Neither the minimum nor the width of a component below is harmless**: for every `m`, at the
settings with minimum `m`, width one on `C = {S}` and the switch off, and on `{A, B}` minimum one
and width one, or minimum `0` and width two, some derivation with a node in `C` has forced mass
above `c_C · f_round ^ (m / g_C)` and above `c_C · f_C ^ m`. Here the law is that of the witness,
`c_C` is the largest subtree mass of `C`, `f_round` and `f_C` its round factor and forced-stay
factor at `c_C`, and `g_C` the number of its exit rules. -/
theorem exists_lt_forcedLaw_setting (m : ℕ) {a W : ℕ} (hW : 0 < W)
    (haW : (a = 1 ∧ W = 1) ∨ (a = 0 ∧ W = 2)) :
    ∃ τ : grammar.Derivation 0, (∃ n : DerivationNodes.Node τ, n.rule ∈ compS.1) ∧
      ENNReal.ofReal (largestSubtreeMass grammar law compS.1 *
        roundFactor grammar compS.1 law (largestSubtreeMass grammar law compS.1) ^
          (m / exitRuleCount grammar compS.1)) <
          (setting m a W hW).forcedLaw law isProperLaw_law 0 {τ} ∧
      ENNReal.ofReal (largestSubtreeMass grammar law compS.1 *
        forcedStayFactor grammar compS.1 law (largestSubtreeMass grammar law compS.1) ^ m) <
          (setting m a W hW).forcedLaw law isProperLaw_law 0 {τ} := by
  have hm : (setting m a W hW).minimum compS = m := by simp [setting]
  have h1 : (setting m a W hW).width compS = 1 := by simp [setting]
  refine lt_forcedLaw_of_forced_below hm h1 ?_
  have ha : (setting m a W hW).minimum compAB = a := by
    simp [setting, compAB_ne_compS]
  have hw : (setting m a W hW).width compAB = W := by simp [setting, compAB_ne_compS]
  rwa [ha, hw]

end ForcedBelowWitness

end Laps

end PricedGrammars
