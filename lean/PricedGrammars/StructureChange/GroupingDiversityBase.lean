/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.StructureChange.ProductionGrouping
import PricedGrammars.Charge.ComponentSupplied.DiversityExits
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Diversity.DiversityAllExitMaximality
import PricedGrammars.Diversity.DiversityComponentLedger
import PricedGrammars.Diversity.DiversityExitBalancing
import PricedGrammars.Diversity.DiversityFieldBounds
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.ChangeShares
import PricedGrammars.StructureChange.GroupingCarriedLaw

/-!
# Grouping the productions of an all-exit rule keeps the Diversity base

Grouping a set `K` of productions of a rule `R` under a fresh rule `X` (a `Grouping`) gives the
grouped skeleton on `Option V`. When `R` is *all-exit* (none of its productions references its
own component), the components of the grouped skeleton are the components of `G` at the old rules,
and the fresh rule and `R` are singleton components. The Diversity base of the grouped skeleton is
then the base of `G` carried along the tree map: every export of `G` is kept, the export of `X` is
the total count below the grouped productions, and the base rows are the carried law of the base
rows.

## Main results

* `Grouping.reach_graph_proj`, `Grouping.reach_graph_some_of_reach` — a path of the grouped skeleton
  is a path of `G`, reading the fresh rule as `R`, except the one step from `R` to the fresh rule; a
  path of `G` is a path of the grouped skeleton between the old rules.
* `Grouping.agreementOfNotReach` — a rule of `G` from which the grouped rule is not reachable
  agrees, below it, with its image in the grouped skeleton.
* `Grouping.mem_component_graph_some_iff`, `Grouping.not_mem_component_graph_none`,
  `Grouping.mem_component_graph_none_iff` — the components of the grouped skeleton, those of the
  fresh rule for an all-exit `R`.
* `Grouping.diversityRows_carriedField` — at a positive field of `G` extended by the count below the
  grouped productions, and at equal shares, the Diversity rows of the grouped skeleton are the
  carried rows, for a productive `G` and an all-exit `R`.
* `Grouping.diversityBase_rows_graph`, `Grouping.diversityExportVector_graph_some`,
  `Grouping.diversityExportVector_graph_none`, `Grouping.diversityCharge_graph_groupProduction`,
  `Grouping.below_graph_diversityExportVector_groupProduction` — for a productive `G` and an
  all-exit `R`, the base of the grouped skeleton is the carried base, every export is kept, the
  export of `X` is the count below the grouped productions, and `R → ⟨X⟩` is charged the reciprocal
  of that export, taking the grouped productions' count below.

## Modeling decisions

* **Glue and uniqueness.** The field of `G`, extended at the fresh rule by the count below the
  grouped productions, is shown to be a Diversity export vector of the grouped skeleton; the
  uniqueness of export vectors identifies it with the Diversity field.
* **Solved charges by their fixed point.** The cut solved charges of the grouped skeleton are
  identified by exhibiting a nonnegative fixed point: the cut solved charges of `G` at the old
  rules other than `R`, and the all-exit values at `R` and at the fresh rule.

## Scope

The Diversity base in the all-exit case only, on productive skeletons; for a grouped rule in a
cyclic component the export can move (`GroupingDiversityWitness.selfLoop_diversityExportVector_lt`,
`GroupingDiversityWitness.lt_groupedSelfLoop_diversityExportVector`).

## Tags

diversity, grouping, all-exit, export vector, carried law, cut solved charges
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace Grouping

variable {V : Type} [Fintype V] {G : Skeleton V} (g : G.Grouping)

/-! ### Sums over the productions of the grouped skeleton -/

/-- At a rule other than the grouped rule, a sum over the productions of the grouped skeleton is
a sum over the productions of `G`. -/
theorem sum_graph_production_some_of_ne {M : Type*} [AddCommMonoid M] {R : V} (hR : R ≠ g.rule)
    (F : g.graph.Production (some R) → M) :
    ∑ p, F p = ∑ q : G.Production R, F (g.keptProduction q fun h => hR (g.rule_eq_of_mem h)) := by
  let e : G.Production R ≃ g.graph.Production (some R) :=
    { toFun := fun q => g.keptProduction q fun h => hR (g.rule_eq_of_mem h)
      invFun := fun
        | .inl q => q.1
        | .inr u => absurd u.2 hR
      left_inv := fun q => rfl
      right_inv := fun
        | .inl q => rfl
        | .inr u => absurd u.2 hR }
  exact (Fintype.sum_equiv e _ _ fun q => rfl).symm

/-- At the grouped rule, a sum over the productions of the grouped skeleton, together with the
grouped productions, is the sum over the productions of `G` together with the grouping production
`R → ⟨X⟩`, for summands that agree on the kept productions. -/
theorem sum_graph_production_rule {M : Type*} [AddCommMonoid M] (f : G.Production g.rule → M)
    (F : g.graph.Production (some g.rule) → M) (hF : ∀ q h, F (g.keptProduction q h) = f q) :
    ∑ p, F p + ∑ k ∈ g.members, f k = ∑ q, f q + F g.groupProduction := by
  classical
  let eq : g.graph.Production (some g.rule) ≃
      ({q : G.Production g.rule // ¬ g.IsGrouped g.rule q} ⊕ {_u : Unit // g.rule = g.rule}) :=
    Equiv.refl _
  rw [Fintype.sum_equiv eq F (fun s => F (eq.symm s)) (fun _ => rfl), Fintype.sum_sum_type]
  have hu : ∑ u : {_u : Unit // g.rule = g.rule}, F (eq.symm (Sum.inr u)) = F g.groupProduction
      := by
    rw [Finset.sum_eq_single ⟨(), rfl⟩ (fun b _ hb => absurd (Subsingleton.elim b _) hb)
      (fun h => absurd (Finset.mem_univ _) h)]
    rfl
  have hk : ∑ q : {q : G.Production g.rule // ¬ g.IsGrouped g.rule q}, F (eq.symm (Sum.inl q)) =
      ∑ q ∈ Finset.univ.filter (fun q => ¬ g.IsGrouped g.rule q), f q :=
    (Finset.sum_congr rfl fun q _ => hF q.1 q.2).trans
      (Finset.sum_subtype (p := fun q => ¬ g.IsGrouped g.rule q) (F := inferInstance)
        (Finset.univ.filter fun q => ¬ g.IsGrouped g.rule q) (fun q => by simp) f).symm
  have hm : ∑ k ∈ g.members, f k =
      ∑ q ∈ Finset.univ.filter (fun q => g.IsGrouped g.rule q), f q := by
    congr 1
    ext q
    simp [g.isGrouped_rule_iff]
  rw [hu, hk, hm, add_right_comm, add_comm (∑ q ∈ Finset.univ.filter _, f q),
    Finset.sum_filter_add_sum_filter_not]

/-! ### The dependency graph of the grouped skeleton -/

/-- The **old rule behind a rule** of the grouped skeleton: an old rule is itself, the fresh rule
is read as the grouped rule. -/
def proj : Option V → V
  | none => g.rule
  | some S => S

/-- A reference of the grouped skeleton is a reference of `G` between the old rules behind, except
the reference of the grouping production `R → ⟨X⟩` to the fresh rule. -/
theorem refs_graph {x y : Option V} (h : Condensation.Refs g.graph x y) :
    Condensation.Refs G (g.proj x) (g.proj y) ∨ (x = some g.rule ∧ y = none) := by
  obtain ⟨p, hp⟩ := h
  cases x with
  | none =>
    cases y with
    | none => exact absurd (g.graph_mult_copy_none p) hp
    | some B =>
      obtain ⟨⟨r, q⟩, hq⟩ := p
      have hr : r = g.rule := g.rule_eq_of_mem hq
      subst hr
      exact Or.inl ⟨q, hp⟩
  | some A =>
    rcases p with q | u
    · cases y with
      | none => exact absurd rfl hp
      | some B => exact Or.inl ⟨q.1, hp⟩
    · cases y with
      | none => exact Or.inr ⟨by rw [u.2], rfl⟩
      | some B => exact absurd rfl hp

/-- **Reachability in the grouped skeleton gives reachability in `G`** between the old rules behind,
except for the one step from the grouped rule to the fresh rule. -/
theorem reach_graph_proj {x y : Option V} (h : Condensation.ReachByStep g.graph x y) :
    Condensation.ReachByStep G (g.proj x) (g.proj y) ∨ (x = some g.rule ∧ y = none) := by
  induction h with
  | single h =>
    rcases g.refs_graph h with h | h
    · exact Or.inl (Relation.TransGen.single h)
    · exact Or.inr h
  | @tail y z _ hyz ih =>
    rcases g.refs_graph hyz with h | ⟨rfl, rfl⟩
    · rcases ih with ih | ⟨rfl, rfl⟩
      · exact Or.inl (ih.tail h)
      · exact Or.inl (Relation.TransGen.single h)
    · rcases ih with ih | ⟨_, h⟩
      · exact Or.inl ih
      · exact absurd h (Option.some_ne_none _)

/-- A reference of `G` is a path of the grouped skeleton between the old rules. -/
theorem reach_graph_some_of_refs {A B : V} (h : Condensation.Refs G A B) :
    Condensation.ReachByStep g.graph (some A) (some B) := by
  obtain ⟨q, hq⟩ := h
  by_cases hg : g.IsGrouped A q
  · have hA : A = g.rule := g.rule_eq_of_mem hg
    subst hA
    have h1 : Condensation.Refs g.graph (some g.rule) none :=
      ⟨g.groupProduction, by
          rw [groupProduction, g.graph_mult_groupProductionOf_none]; exact one_ne_zero⟩
    have h2 : Condensation.Refs g.graph none (some B) := ⟨g.copyProduction q hg, hq⟩
    exact Relation.TransGen.tail (Relation.TransGen.single h1) h2
  · exact Relation.TransGen.single ⟨g.keptProduction q hg, hq⟩

/-- **Reachability in `G` lifts to the grouped skeleton** between the old rules. -/
theorem reach_graph_some_of_reach {A B : V} (h : Condensation.ReachByStep G A B) :
    Condensation.ReachByStep g.graph (some A) (some B) := by
  induction h with
  | single h => exact g.reach_graph_some_of_refs h
  | tail _ h ih => exact ih.trans (g.reach_graph_some_of_refs h)

variable [DecidableEq V]

/-- **An old rule is in the component of an old rule** of the grouped skeleton exactly when it is in
its component in `G`. -/
theorem mem_component_graph_some_iff (R S : V) :
    some S ∈ Condensation.component g.graph (some R) ↔ S ∈ Condensation.component G R := by
  rw [Condensation.mem_component_iff, Condensation.mem_component_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl (Option.some_injective _ h)
    · refine Or.inr ⟨?_, ?_⟩
      · rcases g.reach_graph_proj h1 with h | ⟨_, h⟩
        · exact h
        · exact absurd h (Option.some_ne_none _)
      · rcases g.reach_graph_proj h2 with h | ⟨_, h⟩
        · exact h
        · exact absurd h (Option.some_ne_none _)
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨g.reach_graph_some_of_reach h1, g.reach_graph_some_of_reach h2⟩

section AllExit

variable {g} (hR : Condensation.IsAllExit G g.rule)
include hR

/-- **An all-exit grouped rule lies on no cycle**: nothing it reaches reaches it back. -/
theorem not_reach_of_reach_of_isAllExit {T : V} (h : Condensation.ReachByStep G g.rule T) :
    ¬ Condensation.ReachByStep G T g.rule := by
  intro hT
  obtain ⟨U, ⟨p, hp⟩, hUT⟩ := Relation.TransGen.head'_iff.1 h
  have hU : Condensation.ReachByStep G U g.rule := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hUT with rfl | hUT
    · exact hT
    · exact hUT.trans hT
  have hmem : U ∈ Condensation.component G g.rule :=
    (Condensation.mem_component_iff G _ _).2 (Or.inr ⟨Relation.TransGen.single ⟨p, hp⟩, hU⟩)
  exact hR p ⟨U, hmem, hp⟩

/-- An all-exit grouped rule does not reach itself. -/
theorem not_reach_self_of_isAllExit : ¬ Condensation.ReachByStep G g.rule g.rule := fun h =>
  not_reach_of_reach_of_isAllExit hR h h

/-- The component of an all-exit grouped rule is the rule alone. -/
theorem eq_of_mem_component_rule {S : V} (h : S ∈ Condensation.component G g.rule) : S = g.rule
    := by
  rcases (Condensation.mem_component_iff G _ _).1 h with h | ⟨h1, h2⟩
  · exact h
  · exact absurd h2 (not_reach_of_reach_of_isAllExit hR h1)

/-- The grouped rule is in no other component. Here every production of `g.rule` is an exit. -/
theorem eq_of_rule_mem_component {S : V} (h : g.rule ∈ Condensation.component G S) : S = g.rule :=
  eq_of_mem_component_rule hR (Condensation.component_eq_of_mem G h ▸
      Condensation.mem_component_self G S)

/-- **The fresh rule is in the component of no old rule.** Here every production of `g.rule` is an
exit. -/
theorem not_mem_component_graph_none (S : V) : none ∉ Condensation.component g.graph (some S) := by
  rw [Condensation.mem_component_iff]
  rintro (h | ⟨h1, h2⟩)
  · exact (Option.some_ne_none S).symm h
  · rcases g.reach_graph_proj h2 with h2 | ⟨h, _⟩
    · change Condensation.ReachByStep G g.rule S at h2
      rcases g.reach_graph_proj h1 with h1 | ⟨h, _⟩
      · exact not_reach_of_reach_of_isAllExit hR h2 h1
      · obtain rfl := Option.some_injective _ h
        exact not_reach_self_of_isAllExit hR h2
    · exact (Option.some_ne_none _).symm h

/-- **The component of the fresh rule is the fresh rule alone.** Here every production of `g.rule`
is an exit. -/
theorem mem_component_graph_none_iff (x : Option V) :
    x ∈ Condensation.component g.graph none ↔ x = none := by
  constructor
  · intro h
    cases x with
    | none => rfl
    | some S =>
      exfalso
      have := Condensation.component_eq_of_mem g.graph h
      exact not_mem_component_graph_none hR S (this ▸ Condensation.mem_component_self g.graph none)
  · rintro rfl
    exact Condensation.mem_component_self g.graph none

/-- An all-exit grouped rule stays all-exit in the grouped skeleton. -/
theorem isAllExit_graph_rule : Condensation.IsAllExit g.graph (some g.rule) := by
  rintro p ⟨x, hx, hp⟩
  cases x with
  | none => exact not_mem_component_graph_none hR g.rule hx
  | some S =>
    rw [mem_component_graph_some_iff] at hx
    obtain rfl := eq_of_mem_component_rule hR hx
    rcases p with q | u
    · exact hR q.1 ⟨g.rule, Condensation.mem_component_self G _, hp⟩
    · exact hp rfl

/-- The fresh rule is all-exit in the grouped skeleton. Here every production of `g.rule` is an
exit. -/
theorem isAllExit_graph_none : Condensation.IsAllExit g.graph none := by
  rintro p ⟨x, hx, hp⟩
  rw [mem_component_graph_none_iff hR] at hx
  subst hx
  exact hp (g.graph_mult_copy_none p)

end AllExit

/-! ### Counts below and cut production charges -/

/-- The **field carried to the grouped skeleton**: a field of `G` at the old rules and a value
`x₀` at the fresh rule. -/
def carriedField (pool : V → ℝ) (x₀ : ℝ) : Option V → ℝ
  | none => x₀
  | some S => pool S

omit [Fintype V] [DecidableEq V] in
/-- The carried field is positive when the field and `x₀` are. -/
theorem carriedField_pos {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∀ x, 0 < carriedField pool x₀ x
  | none => hx₀
  | some S => hpool S

/-- The **count below the grouped productions** at a field: `Σ_{x ∈ K} below(x)` over the set `K` of
the grouped productions. -/
noncomputable def groupedBelow (pool : V → ℝ) : ℝ :=
  ∑ k ∈ g.members, Condensation.below G pool g.rule k

/-- The count below the grouped productions is positive at a positive field. -/
theorem groupedBelow_pos {pool : V → ℝ} (hpool : ∀ S, 0 < pool S) : 0 < g.groupedBelow pool :=
  Finset.sum_pos (fun k _ => Condensation.below_pos G pool hpool _ k)
    (Finset.card_pos.1 (lt_of_lt_of_le two_pos g.two_le_card))

/-- A kept production has the count below it has in `G`, at the carried field. -/
theorem below_graph_kept (pool : V → ℝ) (x₀ : ℝ) {R : V} (q : G.Production R)
    (h : ¬ g.IsGrouped R q) :
    Condensation.below g.graph (carriedField pool x₀) (some R) (g.keptProduction q h) =
      Condensation.below G pool R q := by
  unfold Condensation.below
  rw [Finset.prod_filter, Finset.prod_filter, Fintype.prod_option]
  have h0 : (if none ∉ Condensation.component g.graph (some R) then
      carriedField pool x₀ none ^ g.graph.mult (some R) (g.keptProduction q h) none else 1) = 1
          := by
    rw [g.graph_mult_kept_none, pow_zero, ite_self]
  rw [h0, one_mul]
  refine Finset.prod_congr rfl fun S _ => ?_
  by_cases hS : S ∈ Condensation.component G R
  · have hS' := (g.mem_component_graph_some_iff R S).2 hS
    rw [if_neg (not_not_intro hS'), if_neg (not_not_intro hS)]
  · have hS' : some S ∉ Condensation.component g.graph (some R) := fun h =>
      hS ((g.mem_component_graph_some_iff R S).1 h)
    rw [if_pos hS', if_pos hS]
    rfl

section AllExit

variable {g} (hR : Condensation.IsAllExit G g.rule)
include hR

/-- **The count below the grouping production `R → ⟨X⟩`** at the carried field is the value at the
fresh rule. Here every production of `g.rule` is an exit. -/
theorem below_graph_groupProduction (pool : V → ℝ) (x₀ : ℝ) :
    Condensation.below g.graph (carriedField pool x₀) (some g.rule) g.groupProduction = x₀ := by
  unfold Condensation.below
  rw [Finset.prod_filter, Fintype.prod_option, if_pos (not_mem_component_graph_none hR g.rule)]
  have h1 : g.graph.mult (some g.rule) g.groupProduction none = 1
      := g.graph_mult_groupProductionOf_none rfl
  rw [h1, pow_one]
  have h2 : ∀ S : V, (if some S ∉ Condensation.component g.graph (some g.rule) then
      carriedField pool x₀ (some S) ^ g.graph.mult (some g.rule) g.groupProduction (some S) else 1)
          =
        1 := fun S => by
    rw [show g.graph.mult (some g.rule) g.groupProduction (some S) = 0 from rfl, pow_zero, ite_self]
  simp only [h2, Finset.prod_const_one, mul_one]
  rfl

/-- **The count below a copy** at the carried field is the count below its member in `G`. Here every
production of `g.rule` is an exit. -/
theorem below_graph_copy (pool : V → ℝ) (x₀ : ℝ) (e : g.graph.Production none) :
    Condensation.below g.graph (carriedField pool x₀) none e =
      Condensation.below G pool e.1.1 e.1.2 := by
  have hex : ∀ (r : V) (q : G.Production r), r = g.rule → Condensation.IsExit G r q := by
    rintro r q rfl
    exact hR q
  rw [Skeleton.below_eq_prod_of_isExit _ _ (isAllExit_graph_none hR e),
    Skeleton.below_eq_prod_of_isExit _ _ (hex _ _ (g.rule_eq_of_mem e.2)),
    Fintype.prod_option, g.graph_mult_copy_none, pow_zero, one_mul]
  rfl

/-- At the carried field, the counts below the productions of the fresh rule add up to the counts
below the grouped productions in `G`. Here every production of `g.rule` is an exit. -/
theorem sum_below_graph_none (pool : V → ℝ) (x₀ : ℝ) :
    ∑ e : g.graph.Production none, Condensation.below g.graph (carriedField pool x₀) none e =
      ∑ k ∈ g.members, Condensation.below G pool g.rule k := by
  simp only [below_graph_copy hR]
  exact g.sum_graph_production_none fun e => Condensation.below G pool e.1 e.2

/-- At the grouped rule, at the field carried with the count below the grouped productions at the
fresh rule, the counts below the productions add up to those of `G`. Here every production of
`g.rule` is an exit. -/
theorem sum_below_graph_rule (pool : V → ℝ) :
    ∑ p : g.graph.Production (some g.rule), Condensation.below g.graph
        (carriedField pool (g.groupedBelow pool)) (some g.rule) p =
      ∑ q : G.Production g.rule, Condensation.below G pool g.rule q := by
  have h := g.sum_graph_production_rule (fun q => Condensation.below G pool g.rule q)
    (fun p => Condensation.below g.graph
      (carriedField pool (g.groupedBelow pool)) (some g.rule) p)
    (fun q h => g.below_graph_kept _ _ q h)
  rw [below_graph_groupProduction hR] at h
  exact add_right_cancel h

end AllExit

/-- **The cut production charge of a kept production** of an old rule `R` at the carried field is
its cut production charge in `G`, at states agreeing on the component of `R`. Here the production is
not a grouped one, and the charge of a production is the reciprocal of the count below it. -/
theorem prodCharge_cutGraph_kept (pool : V → ℝ) (x₀ : ℝ) (x : V → ℝ) (x' : Option V → ℝ) {R : V}
    (q : G.Production R) (h : ¬ g.IsGrouped R q)
    (hx : ∀ S ∈ Condensation.component G R, x' (some S) = x S) :
    (Condensation.cutGraph g.graph).prodCharge (Condensation.charge g.graph (carriedField pool x₀))
        x' (show (Condensation.cutGraph g.graph).Production (some R) from g.keptProduction q h) =
      (Condensation.cutGraph G).prodCharge (Condensation.charge G pool) x
        (show (Condensation.cutGraph G).Production R from q) := by
  unfold prodCharge
  rw [Fintype.sum_option]
  have h0 : ((Condensation.cutGraph g.graph).mult (some R) (g.keptProduction q h) none : ℝ) = 0
      := by
    by_cases hm : none ∈ Condensation.component g.graph (some R)
    · rw [Condensation.cutGraph_mult_of_mem _ _ hm, g.graph_mult_kept_none, Nat.cast_zero]
    · rw [Condensation.cutGraph_mult_of_not_mem _ _ hm, Nat.cast_zero]
  rw [h0, zero_mul, zero_add]
  unfold Condensation.charge
  rw [g.below_graph_kept]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ∈ Condensation.component G R
  · rw [Condensation.cutGraph_mult_of_mem _ _ ((g.mem_component_graph_some_iff R S).2 hS),
      Condensation.cutGraph_mult_of_mem _ _ hS, hx S hS]
    rfl
  · rw [Condensation.cutGraph_mult_of_not_mem _ _
      (fun h => hS ((g.mem_component_graph_some_iff R S).1 h)),
      Condensation.cutGraph_mult_of_not_mem _ _ hS, Nat.cast_zero, zero_mul, zero_mul]

/-- **The harmonic-mean operator at an all-exit rule** of the cut skeleton reads only the counts
below: `Φ(x)(R) = n_R / Σ_p m_p · below(p)`, with `n_R` the number of productions `p` of the rule
`R` and `m` the shares. Here the charge of a production is the reciprocal of the count below it. -/
theorem chargedPhiAtShares_cutGraph_of_isAllExit {W : Type} [Fintype W] [DecidableEq W]
    (H : Skeleton W) (pool : W → ℝ) (m : H.ProdFun) (x : W → ℝ) {R : W}
    (hR : Condensation.IsAllExit H R) :
    (Condensation.cutGraph H).chargedPhiAtShares (Condensation.charge H pool) m x R =
      (H.n R : ℝ) / ∑ p : H.Production R, m R p * Condensation.below H pool R p := by
  unfold chargedPhiAtShares
  have hn' : (Condensation.cutGraph H).n R = H.n R := rfl
  rw [hn']
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hc : (Condensation.cutGraph H).prodCharge (Condensation.charge H pool) x p =
      Condensation.charge H pool R p := by
    unfold prodCharge
    have : ∀ S, ((Condensation.cutGraph H).mult R p S : ℝ) * x S = 0 := fun S => by
      by_cases hS : S ∈ Condensation.component H R
      · have h0 : H.mult R p S = 0 := by
          by_contra h
          exact hR p ⟨S, hS, h⟩
        change ((if S ∈ Condensation.component H R then H.mult R p S else 0 : ℕ) : ℝ) * x S = 0
        rw [if_pos hS, h0, Nat.cast_zero, zero_mul]
      · change ((if S ∈ Condensation.component H R then H.mult R p S else 0 : ℕ) : ℝ) * x S = 0
        rw [if_neg hS, Nat.cast_zero, zero_mul]
    simp only [this, Finset.sum_const_zero, add_zero]
  rw [hc]
  unfold Condensation.charge
  rw [inv_inv]

/-! ### The cut solved charges and the rows at the carried field -/

/-- The **carried values** of a field on the grouped skeleton: at the old rules other than the
grouped rule, the Diversity from-zero solve of `G` at the field and equal shares, and the all-exit
values `n / Σ below` at the grouped rule and at the fresh rule, read at the field carried with the
count below the grouped productions at the fresh rule. JUNK VALUE: `0` at the grouped or fresh rule
where `Σ below = 0`. -/
noncomputable def carriedValue (pool : V → ℝ) : Option V → ℝ
  | none => (g.graph.n none : ℝ) / ∑ e : g.graph.Production none,
      Condensation.below g.graph (carriedField pool (g.groupedBelow pool)) none e
  | some S => if S = g.rule then (g.graph.n (some g.rule) : ℝ) /
      ∑ p : g.graph.Production (some g.rule),
        Condensation.below g.graph (carriedField pool (g.groupedBelow pool)) (some g.rule) p
    else G.diversityChargedLfp pool G.equalShares S

section AllExit

variable {g} (hG : G.Productive) (hR : Condensation.IsAllExit G g.rule)
  {pool : V → ℝ} (hpool : ∀ S, 0 < pool S)
include hG hR hpool

/-- **The cut solved charges of the grouped skeleton** at the carried field and equal shares are the
carried values. Here `G` is productive, every production of `g.rule` is an exit and `pool` is
strictly positive. -/
theorem diversityChargedLfp_carriedField :
    g.graph.diversityChargedLfp (carriedField pool (g.groupedBelow pool)) g.graph.equalShares =
      g.carriedValue pool := by
  set pool' := carriedField pool (g.groupedBelow pool) with hpool'
  have hpos' : ∀ x, 0 < pool' x := carriedField_pos hpool (g.groupedBelow_pos hpool)
  obtain ⟨hW, hWpos⟩ := G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool
    G.isShareVector_equalShares.1
  have hbpos : ∀ (x : Option V) (p : g.graph.Production x), 0 < Condensation.below g.graph pool' x p
      :=
    fun x p => Condensation.below_pos g.graph pool' hpos' x p
  have hsum_pos : ∀ x : Option V,
      0 < ∑ p : g.graph.Production x, Condensation.below g.graph pool' x p := fun x =>
    Finset.sum_pos (fun p _ => hbpos x p) (by
      rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]
      exact g.graph.n_pos x)
  rw [diversityChargedLfp_eq]
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
    (G := Condensation.cutGraph g.graph) (m := g.graph.equalShares)
    (Condensation.charge_pos g.graph pool' hpos') (fun _ _ => one_pos) ⟨fun x => ?_, fun x => ?_⟩
  · rcases x with _ | S
    · exact div_nonneg (Nat.cast_nonneg _) (hsum_pos none).le
    · change 0 ≤ ite _ _ _
      split_ifs
      · exact div_nonneg (Nat.cast_nonneg _)
          (hsum_pos (some g.rule)).le
      · exact (hWpos S).le
  · rcases x with _ | S
    · rw [chargedPhiAtShares_cutGraph_of_isAllExit g.graph pool' _ _ (isAllExit_graph_none hR)]
      simp only [equalShares, unitCharge, one_mul]
      rfl
    · by_cases hS : S = g.rule
      · subst hS
        rw [chargedPhiAtShares_cutGraph_of_isAllExit g.graph pool' _ _ (isAllExit_graph_rule hR)]
        simp only [equalShares, unitCharge, one_mul]
        change _ = ite _ _ _
        rw [if_pos rfl]
      · have hfix := hW.2 S
        change _ = ite _ _ _
        rw [if_neg hS, ← hfix]
        unfold chargedPhiAtShares
        have hn : (Condensation.cutGraph g.graph).n (some S) = (Condensation.cutGraph G).n S :=
          g.graph_n_some_of_ne hS
        rw [hn]
        congr 1
        refine (g.sum_graph_production_some_of_ne hS (fun p => g.graph.equalShares (some S) p *
          ((Condensation.cutGraph g.graph).prodCharge (Condensation.charge g.graph pool')
            (g.carriedValue pool)
            (show (Condensation.cutGraph g.graph).Production (some S) from p))⁻¹)).trans
          (Finset.sum_congr rfl fun q _ => ?_)
        have hc := g.prodCharge_cutGraph_kept pool (g.groupedBelow pool)
          (G.diversityChargedLfp pool G.equalShares) (g.carriedValue pool) q
          (fun h => hS (g.rule_eq_of_mem h)) (fun T hT => by
            have hT' : T ≠ g.rule := fun h => hS (eq_of_rule_mem_component hR (h ▸ hT))
            change ite _ _ _ = _
            rw [if_neg hT'])
        change (1 : ℝ) * _ = 1 * _
        rw [← hc]

/-- **The Diversity rows of the grouped skeleton** at the carried field and equal shares are the
carried rows of the Diversity rows of `G`. Here `G` is productive, the grouped rule is all-exit and
the field `pool` is strictly positive. -/
theorem diversityRows_carriedField :
    g.graph.diversityRows (carriedField pool (g.groupedBelow pool)) g.graph.equalShares =
      g.carriedLaw (G.diversityRows pool G.equalShares) := by
  set pool' := carriedField pool (g.groupedBelow pool) with hpool'
  have hpos' : ∀ x, 0 < pool' x := carriedField_pos hpool (g.groupedBelow_pos hpool)
  have hG' := g.graph_productive hG
  have hm' := g.graph.isShareVector_equalShares
  have hbG : ∀ q : G.Production g.rule, 0 < Condensation.below G pool g.rule q :=
    Condensation.below_pos G pool hpool g.rule
  have hsumG : 0 < ∑ q : G.Production g.rule, Condensation.below G pool g.rule q :=
    Finset.sum_pos (fun q _ => hbG q) (by
      rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]
      exact Nat.pos_of_ne_zero (G.n_ne_zero g.rule))
  have hK := g.groupedBelow_pos hpool
  -- the rows of `G` at the grouped rule
  have hrowG : ∀ (r : V) (q : G.Production r), r = g.rule → G.diversityRows pool G.equalShares r q =
      Condensation.below G pool r q / ∑ q' : G.Production r, Condensation.below G pool r q' := by
    rintro r q rfl
    rw [G.diversityRows_eq_div_of_isAllExit hG hpool G.isShareVector_equalShares hR q]
    simp only [equalShares, unitCharge, one_mul]
  have hmass : g.groupedMass (G.diversityRows pool G.equalShares) =
      g.groupedBelow pool / ∑ q : G.Production g.rule, Condensation.below G pool g.rule q := by
    rw [groupedMass, groupedBelow, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => hrowG _ k rfl
  have he : ∀ x (p : g.graph.Production x), g.graph.equalShares x p = 1 := fun _ _ => rfl
  funext x p
  rcases x with _ | S
  · obtain ⟨⟨r, q⟩, hq⟩ := p
    have hr : r = g.rule := g.rule_eq_of_mem hq
    subst hr
    change g.graph.diversityRows pool' g.graph.equalShares none (g.copyProduction q hq) =
      g.carriedLaw _ none (g.copyProduction q hq)
    rw [g.graph.diversityRows_eq_div_of_isAllExit hG' hpos' hm' (isAllExit_graph_none hR)]
    simp only [he, one_mul]
    rw [sum_below_graph_none hR, below_graph_copy hR, carriedLaw_copy, hmass]
    change Condensation.below G pool g.rule q / g.groupedBelow pool =
      G.diversityRows pool G.equalShares g.rule q / _
    rw [hrowG _ _ rfl]
    field_simp
  · by_cases hS : S = g.rule
    · subst hS
      rw [g.graph.diversityRows_eq_div_of_isAllExit hG' hpos' hm'
        (isAllExit_graph_rule hR) p]
      simp only [he, one_mul]
      rw [sum_below_graph_rule hR]
      rcases p with q | ⟨⟨⟩, hu⟩
      · change _ = g.carriedLaw _ (some g.rule) (g.keptProduction q.1 q.2)
        rw [carriedLaw_kept, hrowG _ _ rfl]
        change Condensation.below g.graph pool' (some g.rule) (g.keptProduction q.1 q.2) / _ = _
        rw [g.below_graph_kept]
      · change Condensation.below g.graph pool' (some g.rule) g.groupProduction / _ =
          g.carriedLaw _ (some g.rule) g.groupProduction
        rw [below_graph_groupProduction hR, groupProduction, carriedLaw_groupProductionOf, hmass]
    · rcases p with q | u
      · change g.graph.diversityRows pool' g.graph.equalShares (some S) (g.keptProduction q.1 q.2) =
          g.carriedLaw _ (some S) (g.keptProduction q.1 q.2)
        rw [carriedLaw_kept, diversityRows_apply, diversityRows_apply,
          diversityChargedLfp_carriedField hG hR hpool, diversityProdCharge_eq,
          diversityProdCharge_eq, diversityChargedLfp_carriedField hG hR hpool,
          g.graph_n_some_of_ne hS]
        change 1 * ite _ _ _ / (_ * (Condensation.cutGraph g.graph).prodCharge _ _
          (show (Condensation.cutGraph g.graph).Production (some S) from g.keptProduction q.1 q.2))
              =
          1 * _ / (_ * (Condensation.cutGraph G).prodCharge _ _
            (show (Condensation.cutGraph G).Production S from q.1))
        rw [if_neg hS, g.prodCharge_cutGraph_kept pool (g.groupedBelow pool)
          (G.diversityChargedLfp pool G.equalShares) (g.carriedValue pool) q.1 q.2
              (fun T hT => by
            have hT' : T ≠ g.rule := fun h => hS (eq_of_rule_mem_component hR (h ▸ hT))
            change ite _ _ _ = _
            rw [if_neg hT'])]
      · exact absurd u.2 hS

end AllExit

/-! ### The export vector -/

omit [DecidableEq V] in
/-- **The carried law keeps the derivation entropy** at every old rule, when the grouped mass is
nonzero: the tree map is a bijection keeping every likelihood. -/
theorem derivationEntropy_carriedLaw (Q : G.ProdFun) (hQ : g.groupedMass Q ≠ 0) (R : V) :
    g.graph.derivationEntropy (g.carriedLaw Q) (some R) = G.derivationEntropy Q R := by
  rw [derivationEntropy_eq, derivationEntropy_eq,
    ← (Equiv.ofBijective _ (g.embed_bijective R)).tsum_eq]
  congr 1
  funext τ
  change Real.negMulLog ((g.embed τ).prob (g.carriedLaw Q)) = _
  rw [g.prob_embed_carriedLaw Q hQ τ]

section AllExit

variable {g} (hG : G.Productive) (hR : Condensation.IsAllExit G g.rule)
include hG hR

/-- **The carried field is a Diversity export vector** of the grouped skeleton at equal shares: the
Diversity field of `G` at the old rules, and the count below the grouped productions at the fresh
rule. Here `G` is productive and every production of `g.rule` is an exit. -/
theorem isDiversityExportVector_carriedField :
    g.graph.IsDiversityExportVector g.graph.equalShares
      (carriedField G.diversityExportVector (g.groupedBelow G.diversityExportVector)) := by
  have hpool : ∀ S, 0 < G.diversityExportVector S := G.diversityExportVector_pos
  set pool' := carriedField G.diversityExportVector (g.groupedBelow G.diversityExportVector) with
      hpool'
  have hpos' : ∀ x, 0 < pool' x := carriedField_pos hpool (g.groupedBelow_pos hpool)
  have hG' := g.graph_productive hG
  have hm' := g.graph.isShareVector_equalShares
  have hrows := diversityRows_carriedField hG hR hpool
  have hQpos := (G.diversityRows_isProperLaw_and_summable hG hpool
    G.isShareVector_equalShares).2.1
  have hsome : ∀ R : V, g.graph.exportMap g.graph.equalShares pool' (some R) = pool' (some R) := by
    intro R
    rw [exportMap_apply, hrows, derivationDiversity_eq,
      g.derivationEntropy_carriedLaw _ (g.groupedMass_pos hQpos).ne', ← derivationDiversity_eq,
      ← exportMap_apply]
    exact congrFun (G.isDiversityExportVector_diversityExportVectorAt G.equalShares).2 R
  refine ⟨hpos', funext fun x => ?_⟩
  rcases x with _ | R
  · have hsplit := g.graph.log_exportMap_eq_split hG' hpos' hm' none
    have hwalk := g.graph.walkCount_diversityChargedLfp_eq_sum_mul_below hG' hpos'
        hm'
      (isAllExit_graph_none hR)
    have he : ∀ x (p : g.graph.Production x), g.graph.equalShares x p = 1 := fun _ _ => rfl
    simp only [he, one_mul] at hwalk
    rw [sum_below_graph_none hR] at hwalk
    have h2 : ∑ p : g.graph.Production none, g.graph.diversityRows pool' g.graph.equalShares none p
        *
        g.graph.stayGain pool' g.graph.equalShares none p = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [stayGain_apply, diversityProdCharge_eq_charge_of_isExit _ _ _
        (isAllExit_graph_none hR p), div_self (Condensation.charge_pos _ _ hpos' _ p).ne',
        Real.log_one, mul_zero]
    have h3 : ∑ p : g.graph.Production none, g.graph.diversityRows pool' g.graph.equalShares none p
        *
        Real.log (g.graph.equalShares none p) = 0 := by
      simp only [he, Real.log_one, mul_zero, Finset.sum_const_zero]
    have h4 : ∑ S ∈ (Condensation.component g.graph none)ᶜ,
        g.graph.diversityMean pool' g.graph.equalShares none S *
          (Real.log (g.graph.exportMap g.graph.equalShares pool' S) - Real.log (pool' S)) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      rcases S with _ | T
      · exact absurd (Condensation.mem_component_self g.graph none) (Finset.mem_compl.1 hS)
      · rw [hsome T, sub_self, mul_zero]
    have h5 : ∑ S ∈ Condensation.component g.graph none,
        g.graph.diversityMean pool' g.graph.equalShares none S *
          Real.log (g.graph.exportMap g.graph.equalShares pool' S) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      rw [(mem_component_graph_none_iff hR S).1 hS, diversityMean_apply]
      simp only [g.graph_mult_copy_none, Nat.cast_zero, mul_zero, Finset.sum_const_zero,
        zero_mul]
    rw [h2, h3, h4, h5, hwalk] at hsplit
    simp only [add_zero, sub_zero] at hsplit
    exact Real.log_injOn_pos (g.graph.exportMap_pos _ _ none) (g.groupedBelow_pos hpool) hsplit
  · exact hsome R

/-- **The Diversity field of the grouped skeleton** is the carried field: the Diversity field of `G`
at the old rules, and the count below the grouped productions at the fresh rule. Here `G` is
productive and every production of `g.rule` is an exit. -/
theorem diversityExportVector_graph :
    g.graph.diversityExportVector = carriedField G.diversityExportVector (g.groupedBelow
        G.diversityExportVector) := by
  obtain ⟨huniq, hfield, -⟩ := g.graph.diversityExportVectorAt_ticket (g.graph_productive hG)
    g.graph.equalShares g.graph.isShareVector_equalShares
  exact huniq.unique hfield (isDiversityExportVector_carriedField hG hR)

/-- **Grouping the productions of an all-exit rule keeps the Diversity base rows**: the base rows of
the grouped skeleton are the carried base rows of `G`. Here `G` is productive. -/
theorem diversityBase_rows_graph :
    g.graph.diversityBase.rows = g.carriedLaw G.diversityBase.rows := by
  change g.graph.diversityRows g.graph.diversityExportVector g.graph.equalShares =
    g.carriedLaw (G.diversityRows G.diversityExportVector G.equalShares)
  rw [diversityExportVector_graph hG hR]
  exact diversityRows_carriedField hG hR G.diversityExportVector_pos

/-- **Grouping the productions of an all-exit rule keeps every export of `G`.** Here `G` is
productive. -/
theorem diversityExportVector_graph_some (R : V) :
    g.graph.diversityExportVector (some R) = G.diversityExportVector R := by
  rw [diversityExportVector_graph hG hR]
  rfl

/-- **The export of the fresh rule is the total count below the grouped productions.** Here `G` is
productive and every production of `g.rule` is an exit. -/
theorem diversityExportVector_graph_none :
    g.graph.diversityExportVector none =
      ∑ x ∈ g.members, Condensation.below G G.diversityExportVector g.rule x := by
  rw [diversityExportVector_graph hG hR]
  rfl

/-- **The count below `R → ⟨X⟩` is the total count below the grouped productions.** Here `G` is
productive and every production of `g.rule` is an exit. -/
theorem below_graph_diversityExportVector_groupProduction :
    Condensation.below g.graph g.graph.diversityExportVector (some g.rule) g.groupProduction =
      ∑ x ∈ g.members, Condensation.below G G.diversityExportVector g.rule x := by
  rw [diversityExportVector_graph hG hR, below_graph_groupProduction hR]
  rfl

/-- **`R → ⟨X⟩` is charged the reciprocal of the export of the fresh rule** by the Diversity family.
Here `G` is productive and every production of `g.rule` is an exit. -/
theorem diversityCharge_graph_groupProduction :
    g.graph.diversityCharge (some g.rule) g.groupProduction = 1 / g.graph.diversityExportVector none
        := by
  rw [diversityCharge_eq]
  unfold Condensation.charge
  rw [below_graph_diversityExportVector_groupProduction hG hR, one_div,
    diversityExportVector_graph hG hR]
  rfl

/-- **Away from the grouped rule the grouped skeleton agrees with `G`**: from a rule that does
not reach the grouped rule, the rules reachable in `G` and their copies in the grouped skeleton
correspond, every production kept, with the same multiplicities and surcharges. -/
noncomputable def agreementOfNotReach {V : Type} [Fintype V]
    {G : PricedGrammars.Skeleton V} (g : G.Grouping) (R : V)
    (hR : ¬G.Reach R g.rule) :
    G.ReachAgreement g.graph R (Option.some R) where
  ruleEquiv := Equiv.ofBijective (fun T => ⟨some T.1, g.reach_graph_some T.2⟩)
    ⟨fun T T' h => Subtype.ext (Option.some_injective _ (congrArg Subtype.val h)), fun X => by
      obtain ⟨X, hX⟩ := X
      rcases (g.graph.reach_iff_eq_or_reach).1 hX with h | h
      · exact ⟨⟨R, CountFlow.UsedReaches.refl⟩, Subtype.ext h.symm⟩
      · rcases g.reach_graph_proj h with h' | ⟨h1, -⟩
        · cases X with
          | none => exact absurd ((G.reach_iff_eq_or_reach).2 (Or.inr h')) hR
          | some T => exact ⟨⟨T, (G.reach_iff_eq_or_reach).2 (Or.inr h')⟩, rfl⟩
        · exact absurd (Option.some_injective _ h1 ▸ CountFlow.UsedReaches.refl) hR⟩
  ruleEquiv_root := rfl
  productionEquiv T := g.keptEquiv T.1 fun h => hR (h ▸ T.2)
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

end AllExit

end Grouping

end Skeleton

end PricedGrammars
