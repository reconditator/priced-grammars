/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.StructureChange.Duplication
public import PricedGrammars.StructureChange.SplitGrammar
import PricedGrammars.Diversity.DiversityAllExitMaximality
import PricedGrammars.Diversity.DiversityBaseInvariance
import PricedGrammars.Diversity.DiversityTicket
import PricedGrammars.StructureChange.ChargedSplit
import PricedGrammars.StructureChange.CutPreservingCoarsening

/-!
# A split that is not cut-preserving moves the Diversity pricing

On the two-rule grammar `s → ⟨A⟩ | b`, `A → ⟨A⟩ | a`, split `A` by the rule of the parent
occurrence: the occurrence in `s` goes to the copy `A_0`, the occurrence in `A`'s own production
to the copy `A_1`. The split grammar is `s → ⟨A_0⟩ | b`, `A_0 → ⟨A_1⟩ | a`, `A_1 → ⟨A_1⟩ | a`.
The copy `A_0` no longer lies on a cycle: its reference to `A_1` leaves its component while the
reference it copies stays in `A`'s component, so the split is not cut-preserving. The Diversity
field of `A_0` is `1 + x` with `x` the Diversity field of `A`, and the Diversity base row of `s`
moves from `(x/(1+x), 1/(1+x))` to `((1+x)/(2+x), 1/(2+x))`.

## Main definitions

* `ParentSplitWitness.grammar` — the two-rule witness: the grammar `s → ⟨A⟩ | b`, `A → ⟨A⟩ | a` on
  `Fin 2`.
* `ParentSplitWitness.parentFeat` — the occurrence feature naming the parent rule; the split of `A`
  by it is the parent split.
* `ParentSplitWitness.swapOut`, `ParentSplitWitness.swapSelf` — the assignment that makes two copies
  of `A` reference each other.

## Main results

* `ParentSplitWitness.split_not_isCutPreserving`,
  `ParentSplitWitness.split_isAcyclicComponent_zero`, `ParentSplitWitness.split_field_zero`,
  `ParentSplitWitness.grammar_rows`, `ParentSplitWitness.split_rows` — the split is not
  cut-preserving, the copy fed by the start is acyclic with Diversity field `1 + x`, and the
  Diversity base row of the start moves as stated.

* `ParentSplitWitness.swap_copies_exceed_occurrences` — on the same grammar the duplication of `A`
  into two copies that reference each other is no split, is cut-preserving, and delivers two copies
  where `A` has one occurrence inside its component.

## Modeling decisions

* **Pricing coordinates only.** The rows compared are the Diversity base rows, the output of the
  Diversity pricing of each grammar; nothing is edited.
* **Rows through the counts below.** At a rule all of whose productions leave its component, the
  Diversity base row is proportional to the count below each production and the Diversity field
  is their sum; both facts are the all-exit readings.

## Scope

One grammar and two duplications of its rule `A`. The split shows that cut preservation cannot be
dropped from the carrying of the Diversity pricing along a duplication; it says nothing about which
non-cut-preserving duplications move the pricing in general. The exchanged copies show that the
bound of the number of delivered copies by the occurrences of `A` inside its component is a fact
about splits.

## Tags

witness, split, cut-preserving, Diversity base, duplication
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace ParentSplitWitness

open GrammarCoarsening SplitGrammar

/-- **The two-rule witness**: the grammar `s → ⟨A⟩ | b`, `A → ⟨A⟩ | a`. Rule `0` is `s`, rule `1` is
`A`; in both rules production `0` is `⟨A⟩` and production `1` is the terminal. -/
def grammar : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p S := if p = 0 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The occurrence feature on the two-rule witness naming the parent rule of an occurrence. The
split of `A` by it is the **parent split** `s → ⟨A_0⟩ | b`, `A_0 → ⟨A_1⟩ | a`, `A_1 → ⟨A_1⟩ | a`. -/
def parentFeat (R : Fin 2) (_p : grammar.Production R)
    (_x : Σ S : Fin 2, Fin (grammar.mult R _p S)) : Fin 2 := R

/-- The rule alphabet of the parent split of the two-rule witness. -/
abbrev Rule : Type := SplitRule (Fin 2) 1 (Fin 2)

/-- The start of the parent split of the two-rule witness. -/
abbrev start : Rule := Sum.inl ⟨0, Fin.zero_ne_one⟩

/-- The multiplicities of the two-rule witness: production `0` of each rule references `A` once, and
there is no other reference. -/
theorem grammar_mult (R : Fin 2) (p : Fin 2) (S : Fin 2) :
    grammar.mult R p S = if p = 0 ∧ S = 1 then 1 else 0 := rfl

/-- **The multiplicities of the parent split** of the two-rule witness: production `0` of every rule
references the copy named by the rule's base, once; production `1` references nothing. -/
theorem split_mult (R' : Rule) (p : Fin 2) (T' : Rule) :
    (splitGraph grammar 1 parentFeat).mult R' p T' =
      if p = 0 ∧ T' = Sum.inr (splitBase 1 (Fin 2) R') then 1 else 0 := by
  fin_cases R' <;> fin_cases p <;> fin_cases T' <;> decide

/-- The two-rule witness is productive: both rules have a terminal production. -/
theorem grammar_productive : grammar.Productive := fun _ =>
  .step (1 : Fin 2) fun S h => absurd (by rw [grammar_mult]; simp) h

/-- Forgetting the annotation of the parent split of the two-rule witness is a row-bijective
coarsening. -/
theorem split_isRowBijective :
    (splitCoarsening grammar 1 parentFeat).IsRowBijective := fun _ => Function.bijective_id

/-- The parent split of the two-rule witness is productive. -/
theorem split_productive : (splitGraph grammar 1 parentFeat).Productive :=
  Condensation.productive_of_isRowBijective _ _ _ split_isRowBijective grammar_productive

/-- Every reference of the two-rule witness goes to rule `1`, the rule `A`. -/
theorem grammar_eq_one_of_mult_ne_zero {R : Fin 2} {p : Fin 2} {S : Fin 2}
    (h : grammar.mult R p S ≠ 0) : S = 1 := by
  rw [grammar_mult] at h
  by_contra hS
  exact h (if_neg fun h' => hS h'.2)

/-- In the parent split of the two-rule witness, a reference from a rule goes to the copy named by
the rule's base. -/
theorem split_eq_of_mult_ne_zero {R' : Rule} {p : Fin 2} {T' : Rule}
    (h : (splitGraph grammar 1 parentFeat).mult R' p T' ≠ 0) :
    T' = Sum.inr (splitBase 1 (Fin 2) R') := by
  rw [split_mult] at h
  by_contra hT
  exact h (if_neg fun h' => hT h'.2)

/-- The copy `A_1` references itself exactly as `A` does. -/
theorem split_mult_one_one (p : Fin 2) :
    (splitGraph grammar 1 parentFeat).mult (Sum.inr 1) p (Sum.inr 1) = grammar.mult 1 p 1 := by
  fin_cases p <;> decide

/-- In the two-rule witness, rule `1` reaches only itself. -/
theorem grammar_reach_one_iff (T : Fin 2) : grammar.Reach 1 T ↔ T = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ CountFlow.UsedReaches.refl⟩
  induction h with
  | refl => rfl
  | step _ _ _ hm _ => exact grammar_eq_one_of_mult_ne_zero hm

/-- In the parent split of the two-rule witness, the copy `A_1` reaches only itself. -/
theorem split_reach_one_iff (T' : Rule) :
    (splitGraph grammar 1 parentFeat).Reach (Sum.inr 1) T' ↔ T' = Sum.inr 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ CountFlow.UsedReaches.refl⟩
  induction h with
  | refl => rfl
  | @step T U _ q _ hm ih =>
    subst ih
    exact split_eq_of_mult_ne_zero hm

/-- In the parent split of the two-rule witness, a nonempty path from a copy ends at the copy `A_1`.
-/
theorem split_chargedReach_inr {j : Fin 2} {T' : Rule}
    (h : Condensation.ReachByStep (splitGraph grammar 1 parentFeat) (Sum.inr j) T') :
    T' = Sum.inr 1 := by
  induction h with
  | single h =>
    obtain ⟨p, hp⟩ := h
    exact split_eq_of_mult_ne_zero hp
  | tail _ h ih =>
    obtain ⟨p, hp⟩ := h
    subst ih
    exact split_eq_of_mult_ne_zero hp

/-- In the parent split of the two-rule witness, no nonempty path ends at the start. -/
theorem split_not_chargedReach_start (T' : Rule) :
    ¬ Condensation.ReachByStep (splitGraph grammar 1 parentFeat) T' start := by
  intro h
  obtain ⟨U, _, ⟨p, hp⟩⟩ := Relation.TransGen.tail'_iff.mp h
  exact absurd (split_eq_of_mult_ne_zero hp) (by simp)

/-- In the two-rule witness, no nonempty path ends at rule `0`. -/
theorem grammar_not_chargedReach_zero (T : Fin 2) : ¬ Condensation.ReachByStep grammar T 0 := by
  intro h
  obtain ⟨U, _, ⟨p, hp⟩⟩ := Relation.TransGen.tail'_iff.mp h
  exact absurd (grammar_eq_one_of_mult_ne_zero hp) (by decide)

/-- The component of rule `0` of the two-rule witness is `{0}`. -/
theorem grammar_component_zero : Condensation.component grammar 0 = {0} := by
  ext S
  rw [Condensation.mem_component_iff, Finset.mem_singleton]
  exact ⟨fun h => h.elim id fun h' => absurd h'.2 (grammar_not_chargedReach_zero S), Or.inl⟩

/-- In the parent split of the two-rule witness, the component of the start is the start alone. -/
theorem split_component_start : Condensation.component (splitGraph grammar 1 parentFeat) start
    = {start}
    := by
  ext S
  rw [Condensation.mem_component_iff, Finset.mem_singleton]
  exact ⟨fun h => h.elim id fun h' => absurd h'.2 (split_not_chargedReach_start S), Or.inl⟩

/-- In the parent split of the two-rule witness, the component of the copy `A_0` is `{A_0}`. -/
theorem split_component_zero :
    Condensation.component (splitGraph grammar 1 parentFeat) (Sum.inr 0) = {Sum.inr 0} := by
  ext S
  rw [Condensation.mem_component_iff, Finset.mem_singleton]
  refine ⟨fun h => h.elim id fun h' => ?_, Or.inl⟩
  have h1 := split_chargedReach_inr h'.1
  subst h1
  exact absurd (split_chargedReach_inr h'.2) (by simp)

/-- **The copy fed by the start is acyclic**: in the parent split of the two-rule witness, the
component of the copy `A_0` is acyclic. -/
theorem split_isAcyclicComponent_zero :
    Condensation.IsAcyclicComponent (splitGraph grammar 1 parentFeat) (Sum.inr 0) :=
  ⟨split_component_zero, fun ⟨_, hp⟩ => absurd (split_eq_of_mult_ne_zero hp) (by simp)⟩

/-- **The parent split of the two-rule witness is not cut-preserving**: the reference of `A_0` to
`A_1` leaves the component of `A_0`, while the reference of `A` to itself stays in `A`'s component.
-/
theorem split_not_isCutPreserving :
    ¬ (splitCoarsening grammar 1 parentFeat).IsCutPreserving := by
  intro h
  have hm : (splitGraph grammar 1 parentFeat).mult (Sum.inr 0) (0 : Fin 2) (Sum.inr 1) ≠ 0 := by
    rw [split_mult]
    simp
  have hin := (h.2 (Sum.inr 0) (0 : Fin 2) (Sum.inr 1) hm).mpr
    (Condensation.mem_component_self grammar 1)
  rw [split_component_zero, Finset.mem_singleton] at hin
  exact absurd hin (by simp)

/-- Rule `0` of the two-rule witness is an all-exit rule. -/
theorem grammar_isAllExit_zero : Condensation.IsAllExit grammar 0 := by
  rintro p ⟨S, hS, hm⟩
  rw [grammar_component_zero, Finset.mem_singleton] at hS
  exact absurd (grammar_eq_one_of_mult_ne_zero hm) (by rw [hS]; decide)

/-- The start of the parent split of the two-rule witness is an all-exit rule. -/
theorem split_isAllExit_start : Condensation.IsAllExit (splitGraph grammar 1 parentFeat) start := by
  rintro p ⟨S, hS, hm⟩
  rw [split_component_start, Finset.mem_singleton] at hS
  exact absurd (split_eq_of_mult_ne_zero hm) (by rw [hS]; simp)

/-- The copy `A_0` of the parent split of the two-rule witness is an all-exit rule. -/
theorem split_isAllExit_zero :
    Condensation.IsAllExit (splitGraph grammar 1 parentFeat) (Sum.inr 0) := by
  rintro p ⟨S, hS, hm⟩
  rw [split_component_zero, Finset.mem_singleton] at hS
  exact absurd (split_eq_of_mult_ne_zero hm) (by rw [hS]; simp)

/-- **The Diversity field at an all-exit rule is the sum of the counts below its productions.** Here
`G` is productive. -/
theorem diversityExportVector_eq_sum_below_of_isAllExit {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (hG : G.Productive) {R : V}
    (hR : Condensation.IsAllExit G R) :
    G.diversityExportVector R = ∑ p : G.Production R, Condensation.below G G.diversityExportVector R
        p := by
  have h := (G.exportMap_diversityExportVector_le_of_isAllExit hG G.equalShares
    G.isShareVector_equalShares R hR fun _ _ _ => rfl).2.mpr fun _ => rfl
  rw [← h]
  exact (congrFun (G.isDiversityExportVector_diversityExportVectorAt G.equalShares).2 R).symm

/-- The copy `A_1` of the parent split of the two-rule witness has the Diversity field that `A` has
in the witness: the two agree on everything they reach. -/
theorem split_field_one :
    (splitGraph grammar 1 parentFeat).diversityExportVector (Sum.inr 1)
        = grammar.diversityExportVector 1 := by
  let a : grammar.ReachAgreement (splitGraph grammar 1 parentFeat) 1 (Sum.inr 1) :=
    { ruleEquiv :=
        { toFun := fun _ => ⟨Sum.inr 1, CountFlow.UsedReaches.refl⟩
          invFun := fun _ => ⟨1, CountFlow.UsedReaches.refl⟩
          left_inv := fun S => Subtype.ext ((grammar_reach_one_iff S.1).mp S.2).symm
          right_inv := fun S => Subtype.ext ((split_reach_one_iff S.1).mp S.2).symm }
      ruleEquiv_root := rfl
      productionEquiv := fun _ => Equiv.refl (Fin 2)
      mult_eq := fun S p T => by
        obtain ⟨S, hS⟩ := S
        obtain ⟨T, hT⟩ := T
        obtain rfl := (grammar_reach_one_iff S).mp hS
        obtain rfl := (grammar_reach_one_iff T).mp hT
        exact split_mult_one_one p
      cost_eq := fun _ _ => rfl }
  exact (a.diversityBase_transport grammar_productive split_productive
    (grammar.reachRoot 1)).1

/-- The count below a production whose only reference is one occurrence of a rule `T₀` outside
the component of its rule is the field at `T₀`. -/
private theorem below_of_single {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (pool : V → ℝ) {R T₀ : V} (hT₀ : T₀ ∉ Condensation.component G R) (p : G.Production R)
    (hmult : ∀ T, G.mult R p T = if T = T₀ then 1 else 0) :
    Condensation.below G pool R p = pool T₀ := by
  rw [Condensation.below, Finset.prod_eq_single T₀]
  · rw [hmult, if_pos rfl, pow_one]
  · intro T _ hT
    rw [hmult, if_neg hT, pow_zero]
  · intro h
    simp [hT₀] at h

/-- The count below a production that references nothing is one. -/
private theorem below_of_none {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (pool : V → ℝ) {R : V} (p : G.Production R) (hmult : ∀ T, G.mult R p T = 0) :
    Condensation.below G pool R p = 1 := by
  rw [Condensation.below]
  exact Finset.prod_eq_one fun T _ => by rw [hmult, pow_zero]

/-- A sum over the productions of a rule with two productions, indexed by `Fin 2`. -/
private theorem sum_production_two {V : Type*} [Fintype V] (G : Skeleton V) {R : V}
    (e : G.Production R ≃ Fin 2) (f : G.Production R → ℝ) :
    ∑ p : G.Production R, f p = f (e.symm 0) + f (e.symm 1) := by
  rw [← Fintype.sum_equiv e.symm (fun i => f (e.symm i)) f fun _ => rfl, Fin.sum_univ_two]

/-- **The Diversity field of the copy fed by the start** of the parent split of the two-rule witness
is `1 + x`, where `x` is the Diversity field of `A` in the witness. -/
theorem split_field_zero :
    (splitGraph grammar 1 parentFeat).diversityExportVector (Sum.inr 0) =
      1 + grammar.diversityExportVector 1 := by
  set S := splitGraph grammar 1 parentFeat
  let e : S.Production (Sum.inr 0) ≃ Fin 2 := Equiv.refl (Fin 2)
  have h0 : Condensation.below S S.diversityExportVector (Sum.inr 0) (e.symm 0) =
      S.diversityExportVector (Sum.inr 1) :=
    below_of_single S _ (T₀ := Sum.inr 1) (by rw [split_component_zero]; simp) (e.symm 0)
      fun T => (split_mult (Sum.inr 0) 0 T).trans (by simp)
  have h1 : Condensation.below S S.diversityExportVector (Sum.inr 0) (e.symm 1) = 1 :=
    below_of_none S _ (e.symm 1) fun T => (split_mult (Sum.inr 0) 1 T).trans (by simp)
  rw [diversityExportVector_eq_sum_below_of_isAllExit S split_productive
    split_isAllExit_zero, sum_production_two S e, h0, h1, split_field_one, add_comm]

/-- **The Diversity base row of the start of the two-rule witness** is `(x/(1+x), 1/(1+x))`, where
`x` is the Diversity field of `A`. -/
theorem grammar_rows :
    grammar.diversityBase.rows 0 (0 : Fin 2) =
      grammar.diversityExportVector 1 / (1 + grammar.diversityExportVector 1) ∧
    grammar.diversityBase.rows 0 (1 : Fin 2) = 1 / (1 + grammar.diversityExportVector 1) := by
  let e : grammar.Production 0 ≃ Fin 2 := Equiv.refl (Fin 2)
  have hrow := fun p => grammar.diversityRows_eq_div_of_isAllExit grammar_productive
    grammar.diversityExportVector_pos grammar.isShareVector_equalShares
    grammar_isAllExit_zero p
  have h0 : Condensation.below grammar grammar.diversityExportVector 0 (e.symm 0) =
      grammar.diversityExportVector 1 :=
    below_of_single grammar _ (T₀ := 1) (by rw [grammar_component_zero]; decide) (e.symm 0)
      fun T => (grammar_mult 0 0 T).trans (by simp)
  have h1 : Condensation.below grammar grammar.diversityExportVector 0 (e.symm 1) = 1 :=
    below_of_none grammar _ (e.symm 1) fun T => (grammar_mult 0 1 T).trans (by simp)
  have hsum : ∑ q : grammar.Production 0, grammar.equalShares 0 q *
      Condensation.below grammar grammar.diversityExportVector 0 q = 1
          + grammar.diversityExportVector 1 := by
    rw [sum_production_two grammar e]
    simp only [equalShares, unitCharge, one_mul]
    rw [h0, h1, add_comm]
  refine ⟨?_, ?_⟩
  · rw [diversityBase_rows]
    refine (hrow (e.symm 0)).trans ?_
    rw [hsum]
    simp only [equalShares, unitCharge, one_mul]
    rw [h0]
  · rw [diversityBase_rows]
    refine (hrow (e.symm 1)).trans ?_
    rw [hsum]
    simp only [equalShares, unitCharge, one_mul]
    rw [h1]

/-- **The Diversity base row of the start of the parent split of the two-rule witness** is
`((1+x)/(2+x), 1/(2+x))`, where `x` is the Diversity field of `A` in the witness. -/
theorem split_rows :
    (splitGraph grammar 1 parentFeat).diversityBase.rows start (0 : Fin 2) =
      (1 + grammar.diversityExportVector 1) / (2 + grammar.diversityExportVector 1) ∧
    (splitGraph grammar 1 parentFeat).diversityBase.rows start (1 : Fin 2) =
      1 / (2 + grammar.diversityExportVector 1) := by
  set S := splitGraph grammar 1 parentFeat
  let e : S.Production start ≃ Fin 2 := Equiv.refl (Fin 2)
  have hrow := fun p => S.diversityRows_eq_div_of_isAllExit split_productive
    S.diversityExportVector_pos S.isShareVector_equalShares split_isAllExit_start p
  have h0 : Condensation.below S S.diversityExportVector start (e.symm 0) =
      1 + grammar.diversityExportVector 1 := by
    rw [below_of_single S _ (T₀ := Sum.inr 0) (by rw [split_component_start]; simp) (e.symm 0)
      fun T => (split_mult start 0 T).trans (by simp), split_field_zero]
  have h1 : Condensation.below S S.diversityExportVector start (e.symm 1) = 1 :=
    below_of_none S _ (e.symm 1) fun T => (split_mult start 1 T).trans (by simp)
  have hsum : ∑ q : S.Production start, S.equalShares start q *
      Condensation.below S S.diversityExportVector start q = 2 + grammar.diversityExportVector 1
          := by
    rw [sum_production_two S e]
    simp only [equalShares, unitCharge, one_mul]
    rw [h0, h1]
    ring
  refine ⟨?_, ?_⟩
  · rw [diversityBase_rows]
    refine (hrow (e.symm 0)).trans ?_
    rw [hsum]
    simp only [equalShares, unitCharge, one_mul]
    rw [h0]
  · rw [diversityBase_rows]
    refine (hrow (e.symm 1)).trans ?_
    rw [hsum]
    simp only [equalShares, unitCharge, one_mul]
    rw [h1]

/-! ### Two copies that reference each other -/

/-- The outside assignment of the duplication of the two-rule witness with exchanged copies: the
occurrence in `s` goes to the copy `A_0`. -/
abbrev swapOut (R : Fin 2) (p : grammar.Production R) (_ : Σ S : Fin 2, Fin (grammar.mult R p S)) :
    Fin 2 := 0
/-- The inside assignment of the duplication of the two-rule witness with exchanged copies: the
self-occurrence of `A`, read in the copy `A_j`, goes to the other copy. -/
abbrev swapSelf (p : grammar.Production 1) (_ : Σ S : Fin 2, Fin (grammar.mult 1 p S))
    (j : Fin 2) : Fin 2 := 1 - j

/-- The multiplicities of the duplication of the two-rule witness with exchanged copies: production
`0` references one copy, once (`A_0` from the start, the other copy from a copy), and production `1`
references nothing. -/
theorem swap_mult (R' : Rule) (p : Fin 2) (T' : Rule) :
    (grammar.duplicate 1 (Fin 2) swapOut swapSelf).mult R' p T' =
      if p = 0 ∧ T' = Sum.inr (Sum.elim (fun _ => 0) (fun j => 1 - j) R') then 1 else 0 := by
  fin_cases R' <;> fin_cases p <;> fin_cases T' <;> decide

/-- The references of the duplication of the two-rule witness with exchanged copies: the start
references exactly the copy `A_0`, and each copy references exactly the other. -/
theorem swap_refs (R' T' : Rule) :
    Condensation.Refs (grammar.duplicate 1 (Fin 2) swapOut swapSelf) R' T' ↔
      T' = Sum.inr (Sum.elim (fun _ => 0) (fun j => 1 - j) R') :=
  ⟨fun ⟨p, hp⟩ => by
      by_contra h
      exact hp ((swap_mult R' p T').trans (if_neg fun h' => h h'.2)),
    fun h => ⟨(0 : Fin 2), ((swap_mult R' 0 T').trans (if_pos ⟨rfl, h⟩)).trans_ne one_ne_zero⟩⟩

/-- In the duplication of the two-rule witness with exchanged copies, the two copies lie in one
component. -/
theorem swap_mem_component (j k : Fin 2) :
    (Sum.inr k : Rule) ∈
      Condensation.component (grammar.duplicate 1 (Fin 2) swapOut swapSelf) (Sum.inr j) := by
  have h : ∀ i : Fin 2, Condensation.ReachByStep
      (grammar.duplicate 1 (Fin 2) swapOut swapSelf) (Sum.inr i) (Sum.inr (1 - i)) := fun i =>
    .single ((swap_refs _ _).2 rfl)
  have h2 : ∀ i i' : Fin 2, Condensation.ReachByStep
      (grammar.duplicate 1 (Fin 2) swapOut swapSelf) (Sum.inr i) (Sum.inr i') := by
    intro i i'
    fin_cases i <;> fin_cases i'
    · exact (h 0).trans (h 1)
    · exact h 0
    · exact h 1
    · exact (h 1).trans (h 0)
  exact (Condensation.mem_component_iff _ _ _).2 (Or.inr ⟨h2 j k, h2 k j⟩)

/-- In the duplication of the two-rule witness with exchanged copies, no nonempty path ends at the
start. -/
theorem swap_not_reach_start (T' : Rule) : ¬ Condensation.ReachByStep
    (grammar.duplicate 1 (Fin 2) swapOut swapSelf) T' start := fun h => by
  obtain ⟨U, -, h⟩ := Relation.TransGen.tail'_iff.mp h
  exact absurd ((swap_refs _ _).1 h) (by simp)

/-- The duplication of the two-rule witness with exchanged copies is cut-preserving. -/
theorem swap_isCutPreserving :
    (grammar.duplicationMerge 1 (Fin 2) swapOut swapSelf
      (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)).IsCutPreserving := by
  refine Coarsening.isCutPreserving_of_component_iff _ fun R' S' => ?_
  have h0 : ∀ T : Fin 2, T ∈ Condensation.component grammar 0 ↔ T = 0 := fun T => by
    rw [grammar_component_zero, Finset.mem_singleton]
  have h1 : (0 : Fin 2) ∉ Condensation.component grammar 1 := fun h => by
    have := Condensation.component_eq_of_mem grammar h
    rw [grammar_component_zero] at this
    exact absurd (this ▸ Condensation.mem_component_self grammar 1) (by simp)
  rcases S' with ⟨S, hS⟩ | k <;> rcases R' with ⟨R, hR⟩ | j
  · have hR0 : R = 0 := by omega
    have hS0 : S = 0 := by omega
    subst hR0 hS0
    exact ⟨fun _ => Condensation.mem_component_self grammar 0,
      fun _ => Condensation.mem_component_self _ _⟩
  · have hS0 : S = 0 := by omega
    subst hS0
    exact ⟨fun h => ((Condensation.mem_component_iff _ _ _).1 h).elim
      (fun h => absurd h (by simp)) fun h => absurd h.1 (swap_not_reach_start _),
      fun h => absurd h h1⟩
  · have hR0 : R = 0 := by omega
    subst hR0
    exact ⟨fun h => ((Condensation.mem_component_iff _ _ _).1 h).elim
      (fun h => absurd h (by simp)) fun h => absurd h.2 (swap_not_reach_start _),
      fun h => absurd ((h0 1).1 h) (by decide)⟩
  · exact ⟨fun _ => Condensation.mem_component_self grammar 1, fun _ => swap_mem_component j k⟩

/-- In the duplication of the two-rule witness with exchanged copies, both copies are reached from
the start. -/
theorem swap_mem_reachSet (j : Fin 2) :
    (Sum.inr j : Rule) ∈ (grammar.duplicate 1 (Fin 2) swapOut swapSelf).reachSet
      (dupStart 1 (Fin 2) (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)) := by
  have h : ∀ R' : Rule, ∀ T', T' = Sum.inr (Sum.elim (fun _ => 0) (fun j => 1 - j) R') →
      (grammar.duplicate 1 (Fin 2) swapOut swapSelf).mult R' (0 : Fin 2) T' ≠ 0 := fun R' T' h => by
    rw [swap_mult, if_pos ⟨rfl, h⟩]; exact one_ne_zero
  have h0 : (grammar.duplicate 1 (Fin 2) swapOut swapSelf).Reach start (Sum.inr 0) :=
    CountFlow.UsedReaches.refl.step (0 : Fin 2) trivial (h _ _ rfl)
  refine (mem_reachSet _).2 ?_
  fin_cases j
  · exact h0
  · exact h0.step (0 : Fin 2) trivial (h _ _ rfl)

/-- **A cut-preserving duplication that is no split can deliver more copies than the component has
occurrences.** On the two-rule witness `s → ⟨A⟩ | b`, `A → ⟨A⟩ | a`, duplicate `A` into
`A_0 → ⟨A_1⟩ | a` and `A_1 → ⟨A_0⟩ | a`, the occurrence in `s` going to `A_0`. The assignment reads
the copy, so this is no split; `A` lies on a cycle; the duplication is cut-preserving; both copies
are reached from the start; and `A` has one occurrence inside its component. -/
theorem swap_copies_exceed_occurrences :
    ¬ grammar.IsSplit 1 swapSelf ∧ ¬ Condensation.IsAcyclicComponent grammar 1 ∧
    (grammar.duplicationMerge 1 (Fin 2) swapOut swapSelf
      (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)).IsCutPreserving ∧
    Nat.card {k : Fin 2 // (Sum.inr k : Rule) ∈
      (grammar.duplicate 1 (Fin 2) swapOut swapSelf).reachSet
        (dupStart 1 (Fin 2) (Fin.zero_ne_one : (0 : Fin 2) ≠ 1))} = 2 ∧
    ∑ R ∈ Condensation.component grammar 1, ∑ p : grammar.Production R, grammar.mult R p 1 = 1 := by
  have hm : grammar.mult 1 (0 : Fin 2) 1 = 1 := rfl
  have hc : Condensation.component grammar 1 = {1} := by
    ext T
    rw [Condensation.mem_component_iff, Finset.mem_singleton]
    refine ⟨fun h => h.elim id fun h => ?_, Or.inl⟩
    obtain ⟨U, -, ⟨p, hp⟩⟩ := Relation.TransGen.tail'_iff.mp h.1
    exact grammar_eq_one_of_mult_ne_zero hp
  refine ⟨fun h => ?_, fun h => h.2 ⟨(0 : Fin 2), by rw [hm]; exact one_ne_zero⟩,
    swap_isCutPreserving, ?_, ?_⟩
  · exact absurd (show (1 : Fin 2) = 0 from
      h (0 : Fin 2) ⟨1, ⟨0, by rw [hm]; exact one_pos⟩⟩ 0 1) (by decide)
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv swap_mem_reachSet), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · rw [hc, Finset.sum_singleton]
    rfl

end ParentSplitWitness

end Skeleton

end PricedGrammars
