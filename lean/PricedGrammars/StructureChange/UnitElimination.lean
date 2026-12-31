/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Multiset.DershowitzManna
public import PricedGrammars.DerivationLaw.Entropy.ResidualLedger
public import PricedGrammars.StructureChange.ReferenceInliningWitnesses
import PricedGrammars.Charge.DerivationChargeLinearity
import PricedGrammars.Classical.Order.RelationBypass
import PricedGrammars.DerivationLaw.BranchingProcess.LawRestriction
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.InlineCarriedLaw
import PricedGrammars.StructureChange.ReferenceInliningTheory
import PricedGrammars.StructureChange.StructureChangeAdmissibility

/-!
# Unit-production elimination: marks, the unit relation, states and steps; termination, the end
  skeleton, the carried law, unit cycles

Unit-production elimination inlines, one at a time and in any order, productions the caller has
*marked*. A production with exactly one reference carries no visible token in the skeleton, which
forgets tokens, so the skeleton cannot tell a unit production `R → ⟨X⟩` from `R → b⟨X⟩`: the
caller marks a set `U` of productions to say which ones to eliminate.

An inlining (`Skeleton.InlineSite`) at a marked production `p`, at its reference, replaces `p` by
one lifted production `p[1 := x]` per production `x` of the inlined rule. The marks are carried
along: the lifted `p[1 := x]` is marked exactly when `x` is, and every other production keeps its
mark. The *unit relation* `R ▷ X` holds when a marked production of `R` holds `X`. A *state* of the
procedure started at a grammar `G` with start `s` is the current skeleton, its marks and the
composite tree map from the derivations of `G` from `s`; a *step* is an inlining at a currently
marked production, composing the tree map with the inlining's contraction; `u(τ)` counts the nodes
of a derivation applying a marked production.

When every marked production is *one-reference* (`Σ_S c_p(S) = 1`): if the unit relation has no
cycle, every run is finite and stops exactly when no mark is left; if moreover `G` is productive,
the end skeleton, preconditioned at the start, is admissible at the charge of every family holding
the skeleton tickets; the composite tree map is a bijection that removes one node per node applying
a marked production, keeps the accumulated surcharge and lowers the accumulated step charge by the
same count; and the law of a pricing of `G` is carried to rows of the end skeleton that are the
chart of exactly one share vector at every positive charge. When the skeleton is preconditioned at
the start and the unit relation has a cycle, no finite run removes every mark at a rule the start
reaches.

The grammar `R → ⟨R⟩ | a` with its stay marked (`SelfInlineWitness.chain_unitElimStep`) inhabits the
cyclic case of `Skeleton.unitElim_cycle_survives`: one step marks the lifted stay again.

## Main definitions

* `Skeleton.inlineMarks` — the marks after one inlining.
* `Skeleton.UnitRel` — the unit relation `R ▷ X` of a marked set.
* `Skeleton.UnitElimState` — a state: skeleton, marks, composite tree map.
* `Skeleton.UnitElimStep` — one step: an inlining at a marked production.
* `Skeleton.markHeights` — the multiset of the heights of the rules the marks hold.
* `Skeleton.markIndicator` — the nonnegative function in place of the charge that is `1` on marked
  productions and `0` elsewhere.

## Main results

### The objects

* `Skeleton.mem_inlineMarks_baseProduction` — a kept production is marked after the inlining
  exactly when it was marked before.
* `Skeleton.mem_inlineMarks_liftedProduction` — the lifted `p[1 := x]` is marked exactly when
  `x`
  is marked.
* `Skeleton.unitElimStep_of_mem` — an inlining at a marked production is a step.
* `Skeleton.exists_inlineSite_of_sum_eq_one` — on a skeleton, every one-reference
  production is the production of some inlining site.

### What the procedure does

* `Skeleton.acc_unitElimStep` — on a skeleton with one-reference marks and an acyclic
  unit relation, every sequence of steps from the start state is finite.
* `Skeleton.unitElim_stops_iff` — on a skeleton with one-reference marks (no
  acyclicity needed), a reached state admits no step exactly when it has no mark.
* `Skeleton.unitElim_end_derivations` — productive, one-reference marks, acyclic unit
  relation: at a reached state without marks, the preconditioned skeleton is
  preconditioned, productive and admissible at the charge of every family holding the skeleton
  tickets; the tree map is a bijection; the node count falls by the marked count `u(τ)`.
* `Skeleton.unitElim_end_carried` — the same hypotheses and a positive charge `γ`: the tree
  map keeps the accumulated surcharge, lowers the accumulated step charge by `u(τ)`, and for every
  share vector `m` the law `G.chart γ m` is carried to rows of the preconditioned end skeleton
  that are, at every positive charge of it, the chart of exactly one share vector.
* `Skeleton.unitElim_cycle_survives` — preconditioned skeleton, one-reference marks, a cycle of
  the unit relation: every reached state keeps a mark at a rule the start reaches.
* `SelfInlineWitness.chain_unitElimStep` — on `R → ⟨R⟩ | a` with the stay marked, one step gives
  `R → ⟨R⟩ | a | a` with the lifted stay marked again.
* Steps: `Skeleton.InlineSite.markHeights_inlineMarks_lt` (with one-reference marks and a height
  that falls along the unit relation, the mark heights fall in the Dershowitz–Manna order),
  `Skeleton.InlineSite.derivCharge_markIndicator_contract` (when the inlined rule is not the
  inlining rule, one marked node fewer per lifted node),
  `Skeleton.InlineSite.exists_reach_unitCycle` (with one-reference marks, a reached unit cycle
  survives one step), `Skeleton.unitElim_run_invariant`, `Skeleton.unitElim_run_carriedLaw`.

## Modeling decisions

* **Marks are sets of named productions** `Set (Σ R, H.Production R)`. The marked set is an argument
  supplied by the caller; the objects do not require its productions to have one reference. The
  one-reference condition (`Σ_S c_p(S) = 1`) is a hypothesis of the statements about the procedure,
  not a field.
* **A state keeps the rules of `G`.** An inlining keeps every rule (`InlineSite.graph` is on `V`),
  so every skeleton of a run is a `Skeleton V` and the tree map sends derivations of `G` from
  `s` to derivations of the current skeleton from the same `s`. Pruning of rules the start no
  longer reaches is left to preconditioning, where admissibility and the law are read; a rule the
  start does not reach keeps its productions and its marks. "The end skeleton" is any reached
  state with no mark, preconditioned at `s`.
* **A step is a relation, not a function.** `UnitElimStep` holds when SOME inlining site of the
  current skeleton stands at a marked production; its reference is the site's `ref` (for a
  one-reference production it is the only one). Any order of steps is admitted; "every sequence is
  finite" is `Acc` of the start state for the reversed step relation.
* **The tree map is composed, not recomputed.** The state stores the composite of the
  contractions (`InlineSite.contract`) made so far, applied after the earlier ones.
* **Hypotheses are the charge-free clauses actually used.** Termination and the stopping rule read
  no charge-free clause; the end skeleton reads `Productive`; the carried law of a pricing reads
  `Productive`, a positive charge `γ` of `G` and a share vector; the unit-cycle result reads
  `IsPreconditioned s`. An admissible grammar supplies all of them but the share vector.
* **Termination measure.** The height of a rule is the number of rules below it in the transitive
  closure of the unit relation of `G`; every reached unit relation stays inside that closure. The
  mark of a one-reference production is weighed by `Σ_S c_p(S)·h(S)`, the height of the rule it
  holds. Paths around one replaced edge are `Relation.reflTransGen_or_of_bypass` and
  `Relation.transGen_or_of_bypass` (in `PricedGrammars.Classical.Order.RelationBypass`).
* **Counting through charges.** `u(τ)`, the number of nodes of `τ` applying a marked production, is
  the sum of `ResidualLedger.prodCount` over the marked productions (membership decided
  classically); it is read as the accumulated `markIndicator` (`derivCharge_markIndicator`).
* **The carried law** is the iterated `InlineSite.carriedRows` of `G.chart γ m`, read on the
  preconditioned end skeleton through `restrictProdFun`; it names a target law, and the pricing of
  the end skeleton that produces it is the share vector the chart bijection returns.

## Scope

* No bound on the number of steps is proved, and nothing says two orders of steps give the same
  skeleton.
* The results on the procedure need one-reference marks, with one exception: the carried law along
  any run (`unitElim_run_carriedLaw`) is stated for every marked set and every skeleton, from a
  strictly positive proper subcritical law. Without one-reference marks only that, the marked count
  across one inlining (`Skeleton.InlineSite.derivCharge_markIndicator_contract`), the unit
  references through kept marks (`Skeleton.InlineSite.unitRel_inlineMarks_of_ne`) and the
  definitional lemmas apply.
* The per-production charge of the end skeleton under a data-charge family (a chain of marked
  productions charged on its summed data and its last production's references) is not proved here;
  only the derivation-level accumulated charges are.
* `unitElim_cycle_survives` says some mark survives at a reached rule; it does not count the
  derivations or describe the skeletons a cyclic run produces. The witness states one step only;
  the formula after `k` steps is not stated.
* The carried law and the uniqueness of its share vector hold at every positive charge; the
  accumulated step charge is the step charge `1 + cost` specifically.

## Tags

witness, unit production, inlining, marks, unit relation, termination, Dershowitz–Manna, tree map,
carried law
-/

@[expose] public section
section UnitElimObjects

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Marks carried by one inlining -/

/-- **The marks carried by one inlining**: after the inlining `ι` (at the production `ι.prod` of
`ι.rule`), the lifted production `p[1 := x]` (`ι.liftedProduction x`) is marked exactly when `x` is
marked, and every other production (`ι.baseProduction q`) keeps the mark of `q`. -/
def inlineMarks {H : Skeleton V} (ι : H.InlineSite) (U : Set (Σ R : V, H.Production R)) :
    Set (Σ R : V, ι.graph.Production R) :=
  {e | (∃ (R : V) (q : H.Production R) (hq : (⟨R, q⟩ : Σ R', H.Production R') ≠ ⟨ι.rule, ι.prod⟩),
      (⟨R, q⟩ : Σ R', H.Production R') ∈ U ∧ e = ⟨R, ι.baseProduction q hq⟩) ∨
    ∃ x : H.Production ι.target,
      (⟨ι.target, x⟩ : Σ R', H.Production R') ∈ U ∧ e = ⟨ι.rule, ι.liftedProduction x⟩}

/-- A kept production is marked after the inlining exactly when it was marked before. -/
theorem mem_inlineMarks_baseProduction {H : Skeleton V} (ι : H.InlineSite)
    (U : Set (Σ R : V, H.Production R)) {R : V} (q : H.Production R)
    (hq : (⟨R, q⟩ : Σ R', H.Production R') ≠ ⟨ι.rule, ι.prod⟩) :
    (⟨R, ι.baseProduction q hq⟩ : Σ R', ι.graph.Production R') ∈ inlineMarks ι U ↔
      (⟨R, q⟩ : Σ R', H.Production R') ∈ U := by
  constructor
  · rintro (⟨R', q', hq', hmem, he⟩ | ⟨x, -, he⟩)
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 he
      rwa [ι.baseProduction_injective hq hq' (eq_of_heq h)]
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 he
      exact absurd (eq_of_heq h) (ι.baseProduction_ne_liftedProduction hq x)
  · exact fun h => Or.inl ⟨R, q, hq, h, rfl⟩

/-- The lifted production `p[1 := x]`, for `p` the inlined production and `x` a production of the
inlined rule, is marked after the inlining exactly when `x` is marked. -/
theorem mem_inlineMarks_liftedProduction {H : Skeleton V} (ι : H.InlineSite)
    (U : Set (Σ R : V, H.Production R)) (x : H.Production ι.target) :
    (⟨ι.rule, ι.liftedProduction x⟩ : Σ R', ι.graph.Production R') ∈ inlineMarks ι U ↔
      (⟨ι.target, x⟩ : Σ R', H.Production R') ∈ U := by
  constructor
  · rintro (⟨R', q', hq', -, he⟩ | ⟨y, hmem, he⟩)
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 he
      exact absurd (eq_of_heq h).symm (ι.baseProduction_ne_liftedProduction hq' x)
    · obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 he
      rwa [ι.liftedProduction_injective (eq_of_heq h)]
  · exact fun h => Or.inr ⟨x, h, rfl⟩

/-! ### The unit relation -/

/-- **The unit relation** of a marked set: `R ▷ X` when a marked production of `R` holds `X`. -/
def UnitRel (H : Skeleton V) (U : Set (Σ R : V, H.Production R)) (R X : V) : Prop :=
  ∃ p : H.Production R, (⟨R, p⟩ : Σ R', H.Production R') ∈ U ∧ H.mult R p X ≠ 0

/-! ### States and steps -/

/-- **A state of unit-production elimination from `G` at `s`**: the current skeleton (on the rules
of `G`), its marked productions, and the composite tree map from the derivations of `G` from `s`
to those of the current skeleton from `s`. -/
abbrev UnitElimState (G : Skeleton V) (s : V) : Type 1 :=
  Σ H : Skeleton V, Set (Σ R : V, H.Production R) × (G.Derivation s → H.Derivation s)

/-- **One step of unit-production elimination**: an inlining `ι` of the current skeleton at a
marked production (at the site's reference), giving the inlined skeleton `ι.graph`, the carried
marks `inlineMarks`, and the tree map followed by the contraction `ι.contract`. -/
def UnitElimStep (G : Skeleton V) (s : V) (x y : UnitElimState G s) : Prop :=
  ∃ ι : x.1.InlineSite, (⟨ι.rule, ι.prod⟩ : Σ R, x.1.Production R) ∈ x.2.1 ∧
    y = ⟨ι.graph, inlineMarks ι x.2.1, fun τ => ι.contract (x.2.2 τ)⟩

/-- An inlining at a marked production of the current skeleton is a step. -/
theorem unitElimStep_of_mem {G : Skeleton V} {s : V} (x : UnitElimState G s)
    (ι : x.1.InlineSite) (h : (⟨ι.rule, ι.prod⟩ : Σ R, x.1.Production R) ∈ x.2.1) :
    UnitElimStep G s x ⟨ι.graph, inlineMarks ι x.2.1, fun τ => ι.contract (x.2.2 τ)⟩ :=
  ⟨ι, h, rfl⟩

/-! ### One-reference productions -/

omit [DecidableEq V] in
/-- **A one-reference production of a skeleton is an inlining site**, at its one reference. -/
theorem exists_inlineSite_of_sum_eq_one {H : Skeleton V} {R : V}
    {p : H.Production R} (h1 : ∑ S, H.mult R p S = 1) :
    ∃ ι : H.InlineSite, (⟨ι.rule, ι.prod⟩ : Σ R', H.Production R') = ⟨R, p⟩ := by
  classical
  obtain ⟨Y, hY⟩ := exists_mult_eq_ite_of_sum_eq_one h1
  have hpos : 0 < H.mult R p Y := by rw [hY, if_pos rfl]; exact Nat.one_pos
  exact ⟨⟨R, p, Y, ⟨0, hpos⟩⟩, rfl⟩

end Skeleton

end PricedGrammars

end UnitElimObjects

section UnitElimTheory

open scoped BigOperators

/-! ### Bypassing one removed edge -/

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### One-reference productions -/

/-! ### The heights of the marks -/

open scoped Classical in
/-- **The heights of the marks**: the multiset of the values `Σ_S c_e(S)·h(S)` over the marked
productions `e`; for a one-reference production this is the height `h` of the rule it holds. -/
noncomputable def markHeights (H : Skeleton V) (Ub : Set (Σ R : V, H.Production R)) (h : V
    → ℕ) :
    Multiset ℕ :=
  ∑ e : Σ R : V, H.Production R, if e ∈ Ub then {∑ S, H.mult e.1 e.2 S * h S} else 0

/-! ### Marks across one inlining at a marked one-reference production -/

namespace InlineSite

section Step

variable {H : Skeleton V} (ι : H.InlineSite) {Ub : Set (Σ R : V, H.Production R)}

/-- After an inlining at a marked production, every carried mark is one-reference when every mark
is. -/
theorem sum_mult_of_mem_inlineMarks (hU : ∀ e ∈ Ub, ∑ S, H.mult e.1 e.2 S = 1)
    (hp : (⟨ι.rule, ι.prod⟩ : Σ R, H.Production R) ∈ Ub) :
    ∀ e ∈ inlineMarks ι Ub, ∑ S, ι.graph.mult e.1 e.2 S = 1 := by
  intro e he
  unfold inlineMarks at he
  rw [Set.mem_ofPred_eq] at he
  rcases he with ⟨R, q, hq, hmem, rfl⟩ | ⟨x, hmem, rfl⟩
  · exact hU _ hmem
  · have h := ι.sum_graph_mult_liftedProduction x
    rw [hU _ hp, hU _ hmem] at h
    exact Nat.add_right_cancel h

/-- **The unit relation after an inlining** at a one-reference production: a new unit reference is
an old one, or it starts at the inlining rule and is an old unit reference of the inlined rule. -/
theorem unitRel_inlineMarks (hp1 : ∑ S, H.mult ι.rule ι.prod S = 1) {R S : V}
    (h : UnitRel ι.graph (inlineMarks ι Ub) R S) :
    UnitRel H Ub R S ∨ (R = ι.rule ∧ UnitRel H Ub ι.target S) := by
  obtain ⟨e, he, hm⟩ := h
  unfold inlineMarks at he
  rw [Set.mem_ofPred_eq] at he
  rcases he with ⟨R', q, hq, hmem, he⟩ | ⟨x, hmem, he⟩
  · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 he
    obtain rfl := eq_of_heq h'
    exact Or.inl ⟨q, hmem, hm⟩
  · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 he
    obtain rfl := eq_of_heq h'
    rw [ι.graph_mult_liftedProduction_of_sum_eq_one hp1] at hm
    exact Or.inr ⟨rfl, x, hmem, hm⟩

/-- An old unit reference through a kept mark stays a unit reference. -/
theorem unitRel_inlineMarks_of_ne {R S : V} {q : H.Production R} (hq : (⟨R, q⟩ : Σ R', H.Production
    R') ∈ Ub)
    (hne : (⟨R, q⟩ : Σ R', H.Production R') ≠ ⟨ι.rule, ι.prod⟩) (hm : H.mult R q S ≠ 0) :
    UnitRel ι.graph (inlineMarks ι Ub) R S :=
  ⟨ι.baseProduction q hne, (mem_inlineMarks_baseProduction ι Ub q hne).2 hq, hm⟩

/-- After an inlining at a one-reference production, a unit reference of the inlined rule becomes
one of the inlining rule. -/
theorem unitRel_inlineMarks_rule (hp1 : ∑ S, H.mult ι.rule ι.prod S = 1) {S : V}
    (h : UnitRel H Ub ι.target S) : UnitRel ι.graph (inlineMarks ι Ub) ι.rule S := by
  obtain ⟨x, hx, hm⟩ := h
  exact ⟨ι.liftedProduction x, (mem_inlineMarks_liftedProduction ι Ub x).2 hx,
    by rwa [ι.graph_mult_liftedProduction_of_sum_eq_one hp1]⟩

/-- **The unit relation stays inside a transitive closure** at an inlining of a marked one-reference
production: when every old unit reference lies in the transitive closure of a relation `r`, so does
every new one. -/
theorem unitRel_inlineMarks_transGen (hp1 : ∑ S, H.mult ι.rule ι.prod S = 1)
    (hp : (⟨ι.rule, ι.prod⟩ : Σ R, H.Production R) ∈ Ub) {r : V → V → Prop}
    (hr : ∀ R S, UnitRel H Ub R S → Relation.TransGen r R S) {R S : V}
    (h : UnitRel ι.graph (inlineMarks ι Ub) R S) : Relation.TransGen r R S := by
  rcases ι.unitRel_inlineMarks hp1 h with h' | ⟨rfl, h'⟩
  · exact hr _ _ h'
  · exact (hr _ _ ⟨ι.prod, hp, (Fin.pos ι.ref).ne'⟩).trans (hr _ _ h')

/-- **The heights of the marks fall at every step** in the Dershowitz–Manna order, when every mark
is one-reference and the height `h` falls along the unit relation: the inlined mark (height `h(X)`,
for `X` the inlined rule) is replaced by the carried marks of the inlined rule, each strictly lower.
-/
theorem markHeights_inlineMarks_lt (hU : ∀ e ∈ Ub, ∑ S, H.mult e.1 e.2 S = 1)
    (hp : (⟨ι.rule, ι.prod⟩ : Σ R, H.Production R) ∈ Ub) (h : V → ℕ)
    (hh : ∀ R S, UnitRel H Ub R S → h S < h R) :
    Multiset.IsDershowitzMannaLT (markHeights ι.graph (inlineMarks ι Ub) h)
      (markHeights H Ub h) := by
  classical
  have hp1 : ∑ S, H.mult ι.rule ι.prod S = 1 := hU _ hp
  set F : ∀ R : V, H.Production R → Multiset ℕ := fun R e =>
    if (⟨R, e⟩ : Σ R', H.Production R') ∈ Ub then {∑ S, H.mult R e S * h S} else 0 with hF
  set F' : ∀ R : V, ι.graph.Production R → Multiset ℕ := fun R e =>
    if (⟨R, e⟩ : Σ R', ι.graph.Production R') ∈ inlineMarks ι Ub then
      {∑ S, ι.graph.mult R e S * h S} else 0 with hF'
  have hbase : ∀ {R : V} (q : H.Production R) (hq : (⟨R, q⟩ : Σ R', H.Production R') ≠ ⟨ι.rule,
      ι.prod⟩),
      F' R (ι.baseProduction q hq) = F R q := by
    intro R q hq
    simp only [hF, hF', mem_inlineMarks_baseProduction, graph_mult_baseProduction]
  set Y : Multiset ℕ := ∑ x : H.Production ι.target, F' ι.rule (ι.liftedProduction x) with hY
  set A : Multiset ℕ := ∑ q : {q : H.Production ι.rule // q ≠ ι.prod}, F ι.rule q.1 with hA
  have hnew_rule : ∑ e, F' ι.rule e = A + Y := by
    rw [ι.sum_graph_production_rule]
    congr 1
    exact Finset.sum_congr rfl fun q _ => hbase _ _
  have hp_val : F ι.rule ι.prod = {h ι.target} := by
    simp only [hF, if_pos hp, ι.mult_prod_of_sum_eq_one hp1, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hold_rule : ∑ e, F ι.rule e = A + {h ι.target} := by
    rw [← ι.sum_ne_prod_add, hp_val]
  have hrest : ∀ R ∈ Finset.univ.erase ι.rule, ∑ e, F' R e = ∑ e, F R e := by
    intro R hR
    rw [ι.sum_graph_production_of_ne (Finset.ne_of_mem_erase hR)]
    exact Finset.sum_congr rfl fun q _ => hbase _ _
  have hnew : markHeights ι.graph (inlineMarks ι Ub) h =
      (A + ∑ R ∈ Finset.univ.erase ι.rule, ∑ e, F R e) + Y := by
    unfold markHeights
    rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ ι.rule)]
    change ∑ e, F' ι.rule e + ∑ R ∈ Finset.univ.erase ι.rule, ∑ e, F' R e = _
    rw [hnew_rule, Finset.sum_congr rfl hrest]
    abel
  have hold : markHeights H Ub h =
      (A + ∑ R ∈ Finset.univ.erase ι.rule, ∑ e, F R e) + {h ι.target} := by
    unfold markHeights
    rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ ι.rule)]
    change ∑ e, F ι.rule e + ∑ R ∈ Finset.univ.erase ι.rule, ∑ e, F R e = _
    rw [hold_rule]
    abel
  refine ⟨_, Y, {h ι.target}, Multiset.singleton_ne_zero _, hnew, hold, fun y hy => ?_⟩
  refine ⟨h ι.target, Multiset.mem_singleton_self _, ?_⟩
  obtain ⟨x, -, hx⟩ := Multiset.mem_sum.1 hy
  simp only [hF'] at hx
  split_ifs at hx with hxm
  · rw [Multiset.mem_singleton] at hx
    subst hx
    have hxU := (mem_inlineMarks_liftedProduction ι Ub x).1 hxm
    obtain ⟨Z, hZ⟩ := exists_mult_eq_ite_of_sum_eq_one (hU _ hxU)
    simp only [ι.graph_mult_liftedProduction_of_sum_eq_one hp1, hZ, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact hh _ _ ⟨x, hxU, by rw [hZ, if_pos rfl]; exact one_ne_zero⟩
  · exact absurd hx (Multiset.notMem_zero _)

end Step

end InlineSite

/-! ### Termination -/

/-- **One step keeps the standing invariants**: every mark one-reference, and every unit reference
inside the transitive closure of a relation `r`. -/
theorem unitElimStep_invariant {G : Skeleton V} {s : V} {x y : UnitElimState G s}
    (hxy : UnitElimStep G s x y) {r : V → V → Prop}
    (hx : (∀ e ∈ x.2.1, ∑ S, x.1.mult e.1 e.2 S = 1) ∧
      ∀ R S, UnitRel x.1 x.2.1 R S → Relation.TransGen r R S) :
    (∀ e ∈ y.2.1, ∑ S, y.1.mult e.1 e.2 S = 1) ∧
      ∀ R S, UnitRel y.1 y.2.1 R S → Relation.TransGen r R S := by
  obtain ⟨ι, hp, rfl⟩ := hxy
  obtain ⟨hU, hr⟩ := hx
  exact ⟨ι.sum_mult_of_mem_inlineMarks hU hp,
    fun R S h => ι.unitRel_inlineMarks_transGen (hU _ hp) hp hr h⟩

/-- **A state with marks admits a step**, when every mark is
one-reference; a state without marks admits none. -/
theorem not_exists_unitElimStep_iff {G : Skeleton V} {s : V} (y : UnitElimState G s)
    (hU : ∀ e ∈ y.2.1, ∑ S, y.1.mult e.1 e.2 S = 1) :
    (¬ ∃ z, UnitElimStep G s y z) ↔ y.2.1 = ∅ := by
  constructor
  · intro hno
    refine Set.eq_empty_iff_forall_notMem.2 fun e he => hno ?_
    obtain ⟨ι, hι⟩ := exists_inlineSite_of_sum_eq_one (hU e he)
    exact ⟨_, unitElimStep_of_mem y ι (hι ▸ he)⟩
  · rintro h ⟨z, ι, hmem, -⟩
    rw [h] at hmem
    exact hmem

/-- **Unit-production elimination terminates under an acyclic unit relation**: from a
skeleton whose marks are one-reference productions and whose unit relation has no cycle, every
sequence of steps is finite (the start state is accessible for the reversed step relation). -/
theorem acc_unitElimStep (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1)
    (hacyc : ∀ R : V, ¬ Relation.TransGen (UnitRel G U) R R) :
    Acc (flip (UnitElimStep G s)) ⟨G, U, id⟩ := by
  classical
  set T := Relation.TransGen (UnitRel G U) with hT
  let h : V → ℕ := fun R => (Finset.univ.filter fun X => T R X).card
  have hh : ∀ R S, T R S → h S < h R := by
    intro R S hRS
    refine Finset.card_lt_card ⟨fun X hX => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hX ⊢
      exact ⟨Finset.mem_univ _, hRS.trans hX.2⟩
    · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ S, hRS⟩)
      exact hacyc S (Finset.mem_filter.1 this).2
  have key : ∀ M : Multiset ℕ, ∀ y : UnitElimState G s, markHeights y.1 y.2.1 h = M →
      ((∀ e ∈ y.2.1, ∑ S, y.1.mult e.1 e.2 S = 1) ∧
        ∀ R S, UnitRel y.1 y.2.1 R S → T R S) →
      Acc (flip (UnitElimStep G s)) y := by
    intro M
    induction M using (Multiset.wellFounded_isDershowitzMannaLT (α := ℕ)).induction with
    | _ M ih =>
      intro y hM hy
      refine Acc.intro y fun z hzy => ?_
      have hz := unitElimStep_invariant hzy hy
      refine ih _ ?_ z rfl hz
      obtain ⟨ι, hp, rfl⟩ := hzy
      rw [← hM]
      exact ι.markHeights_inlineMarks_lt hy.1 hp h fun R S hRS => hh R S (hy.2 R S hRS)
  exact key _ _ rfl ⟨hU, fun R S h => Relation.TransGen.single h⟩

/-- **Unit-production elimination stops exactly at no marks**: at every state reached from a
skeleton with one-reference marks, no step exists exactly when no production is marked. -/
theorem unitElim_stops_iff (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1) :
    ∀ y : UnitElimState G s, Relation.ReflTransGen (UnitElimStep G s) ⟨G, U, id⟩ y →
      ((¬ ∃ z, UnitElimStep G s y z) ↔ y.2.1 = ∅) := by
  intro y hy
  have hinv : (∀ e ∈ y.2.1, ∑ S, y.1.mult e.1 e.2 S = 1) ∧
      ∀ R S, UnitRel y.1 y.2.1 R S → Relation.TransGen (UnitRel G U) R S := by
    induction hy with
    | refl => exact ⟨hU, fun R S h => Relation.TransGen.single h⟩
    | tail _ hst ih => exact unitElimStep_invariant hst ih
  exact not_exists_unitElimStep_iff y hinv.1

/-! ### The marked indicator -/

open scoped Classical in
/-- **The marked indicator**: the nonnegative function in place of the charge that is `1` on a
marked production and `0` on every other. -/
noncomputable def markIndicator (H : Skeleton V) (Ub : Set (Σ R : V, H.Production R)) :
    H.ProdFun :=
  fun R e => if (⟨R, e⟩ : Σ R', H.Production R') ∈ Ub then 1 else 0

open scoped Classical in
omit [DecidableEq V] in
/-- The accumulated marked indicator of a derivation counts its nodes applying a marked
production. -/
theorem derivCharge_markIndicator (H : Skeleton V) (Ub : Set (Σ R : V, H.Production R)) {R :
    V}
    (τ : H.Derivation R) :
    BlockLift.derivCharge (markIndicator H Ub) τ =
      ∑ e : Σ R : V, H.Production R, if e ∈ Ub then (ResidualLedger.prodCount H e.2 τ : ℝ) else 0
          := by
  rw [derivCharge_eq_pathStat, pathStat_eq_sum_useCount]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨T, q⟩ := e
  rw [VisitationNeumann.useCount_eq]
  unfold markIndicator
  split_ifs <;> simp

namespace InlineSite

variable {H : Skeleton V} (ι : H.InlineSite) {Ub : Set (Σ R : V, H.Production R)}

/-- **The marked count across one inlining at a marked production**, when the inlined rule is not
the inlining rule: the image of a derivation has one marked node fewer per lifted node. -/
theorem derivCharge_markIndicator_contract (hne : ι.target ≠ ι.rule)
    (hp : (⟨ι.rule, ι.prod⟩ : Σ R, H.Production R) ∈ Ub) {R : V} (τ : H.Derivation R) :
    BlockLift.derivCharge (markIndicator ι.graph (inlineMarks ι Ub)) (ι.contract τ) +
        ι.liftedUses (ι.contract τ) = BlockLift.derivCharge (markIndicator H Ub) τ := by
  classical
  rw [← ι.derivCharge_contract (markIndicator H Ub) τ,
    ι.liftedUses_eq_derivCharge_inlinedCharge hne, ← BlockLift.derivCharge_add]
  congr 1
  funext T e
  rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
  · rw [inlinedCharge_baseProduction, inlinedCharge_baseProduction]
    unfold markIndicator prodIndicator
    rw [if_neg hq, add_zero]
    simp only [mem_inlineMarks_baseProduction]
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
    obtain rfl := eq_of_heq h
    rw [inlinedCharge_liftedProduction, inlinedCharge_liftedProduction]
    unfold markIndicator prodIndicator
    rw [if_pos hp, if_pos rfl, if_neg fun h => hne (Sigma.mk.inj_iff.1 h).1, add_zero]
    simp only [mem_inlineMarks_liftedProduction]
    ring

end InlineSite

/-! ### The run under an acyclic unit relation -/

/-- **What every state of an acyclic run carries**: from a productive skeleton with
one-reference marks and an acyclic unit relation, every reached state is productive, its
marks are one-reference with unit references inside the transitive closure of the original unit
relation, its tree map is a bijection keeping the accumulated surcharge, and its accumulated step
charge plus the marked count in `G` is the original step charge plus the current marked count. -/
theorem unitElim_run_invariant (G : Skeleton V) (s : V)
    (hprod : G.Productive) (U : Set (Σ R : V, G.Production R))
    (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1)
    (hacyc : ∀ R : V, ¬ Relation.TransGen (UnitRel G U) R R) :
    ∀ y : UnitElimState G s, Relation.ReflTransGen (UnitElimStep G s) ⟨G, U, id⟩ y →
      ((∀ e ∈ y.2.1, ∑ S, y.1.mult e.1 e.2 S = 1) ∧
        ∀ R S, UnitRel y.1 y.2.1 R S → Relation.TransGen (UnitRel G U) R S) ∧
      y.1.Productive ∧ Function.Bijective y.2.2 ∧
      (∀ τ : G.Derivation s,
        BlockLift.derivCharge y.1.cost (y.2.2 τ) = BlockLift.derivCharge G.cost τ) ∧
      ∀ τ : G.Derivation s,
        BlockLift.derivCharge y.1.stepCharge (y.2.2 τ) +
            BlockLift.derivCharge (markIndicator G U) τ =
          BlockLift.derivCharge G.stepCharge τ +
            BlockLift.derivCharge (markIndicator y.1 y.2.1) (y.2.2 τ) := by
  intro y hy
  induction hy with
  | refl =>
    exact ⟨⟨hU, fun R S h => Relation.TransGen.single h⟩, hprod, Function.bijective_id,
      fun τ => rfl, fun τ => rfl⟩
  | @tail x z _ hst ih =>
    obtain ⟨hinv, hpr, hbij, hcost, hstep⟩ := ih
    have hinv' := unitElimStep_invariant hst hinv
    obtain ⟨ι, hp, rfl⟩ := hst
    have hne : ι.target ≠ ι.rule := by
      intro h
      have h1 := hinv.2 _ _ ⟨ι.prod, hp, (Fin.pos ι.ref).ne'⟩
      rw [h] at h1
      exact hacyc _ h1
    refine ⟨hinv', ι.graph_productive hpr, ι.contract_bijective.comp hbij,
      fun τ => ?_, fun τ => ?_⟩
    · exact (ι.derivCharge_cost_contract _).trans (hcost τ)
    · have h1 := ι.derivCharge_stepCharge_contract (x.2.2 τ)
      have h2 := ι.derivCharge_markIndicator_contract hne hp (x.2.2 τ)
      have h3 := hstep τ
      dsimp only
      linarith

/-- **The law is carried along any run**: for every marked set, every proper, strictly positive,
subcritical law `P` of `G` is carried, step by step through the carried rows, to a proper, strictly
positive, subcritical law of the current skeleton that gives the image of every derivation from the
start the probability `P` gives the derivation. -/
theorem unitElim_run_carriedLaw (G : Skeleton V) (s : V) (U : Set (Σ R : V, G.Production R))
    (P : G.ProdFun) (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P) :
    ∀ y : UnitElimState G s, Relation.ReflTransGen (UnitElimStep G s) ⟨G, U, id⟩ y →
      ∃ Q : y.1.ProdFun, (y.1.IsProperLaw Q ∧ y.1.IsPositiveLaw Q ∧ y.1.IsSubcriticalLaw Q) ∧
        ∀ τ : G.Derivation s, (y.2.2 τ).prob Q = τ.prob P := by
  intro y hy
  induction hy with
  | refl => exact ⟨P, hP, fun τ => rfl⟩
  | tail _ hst ih =>
    obtain ⟨Q, hQ, hprob⟩ := ih
    obtain ⟨ι, -, rfl⟩ := hst
    exact ⟨ι.carriedRows Q, ⟨ι.isProperLaw_carriedRows hQ.1, ι.isPositiveLaw_carriedRows hQ.2.1,
      ι.isSubcriticalLaw_carriedRows hQ.1 hQ.2.2⟩, fun τ => (ι.prob_contract Q _).trans (hprob τ)⟩

/-! ### A unit cycle survives -/

namespace InlineSite

variable {H : Skeleton V} (ι : H.InlineSite) {Ub : Set (Σ R : V, H.Production R)}

/-- The unit relation of an inlining at a one-reference production bypasses the inlined reference:
every other unit reference stays one, and every unit reference of the inlined rule becomes one of
the inlining rule. -/
theorem unitRel_bypass (hp1 : ∑ S, H.mult ι.rule ι.prod S = 1) :
    (∀ u w, UnitRel H Ub u w →
      UnitRel ι.graph (inlineMarks ι Ub) u w ∨ (u = ι.rule ∧ w = ι.target)) ∧
    ∀ w, UnitRel H Ub ι.target w → UnitRel ι.graph (inlineMarks ι Ub) ι.rule w := by
  refine ⟨fun u w ⟨q, hq, hm⟩ => ?_, fun w h => ι.unitRel_inlineMarks_rule hp1 h⟩
  by_cases he : (⟨u, q⟩ : Σ R', H.Production R') = ⟨ι.rule, ι.prod⟩
  · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 he
    obtain rfl := eq_of_heq h'
    rw [ι.mult_prod_of_sum_eq_one hp1] at hm
    exact Or.inr ⟨rfl, (by_contra fun h => hm (if_neg (Ne.symm h)))⟩
  · exact Or.inl (ι.unitRel_inlineMarks_of_ne hq he hm)

/-- The reference relation of an inlining at a one-reference production bypasses the inlined
reference. -/
theorem refs_bypass (hp1 : ∑ S, H.mult ι.rule ι.prod S = 1) :
    (∀ u w, Condensation.Refs H u w →
      Condensation.Refs ι.graph u w ∨ (u = ι.rule ∧ w = ι.target)) ∧
    ∀ w, Condensation.Refs H ι.target w → Condensation.Refs ι.graph ι.rule w := by
  refine ⟨fun u w ⟨q, hm⟩ => ?_, fun w ⟨x, hm⟩ => ⟨ι.liftedProduction x, ?_⟩⟩
  · by_cases he : (⟨u, q⟩ : Σ R', H.Production R') = ⟨ι.rule, ι.prod⟩
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 he
      obtain rfl := eq_of_heq h'
      rw [ι.mult_prod_of_sum_eq_one hp1] at hm
      exact Or.inr ⟨rfl, (by_contra fun h => hm (if_neg (Ne.symm h)))⟩
    · exact Or.inl ⟨ι.baseProduction q he, hm⟩
  · rwa [ι.graph_mult_liftedProduction_of_sum_eq_one hp1]

/-- **A reachable unit cycle survives one inlining at a marked production**, when every mark is
one-reference: if a rule reached from `s` lies on a cycle of the unit relation, then after the
inlining some rule reached from `s` lies on a cycle of the carried unit relation. -/
theorem exists_reach_unitCycle (hU : ∀ e ∈ Ub, ∑ S, H.mult e.1 e.2 S = 1)
    (hp : (⟨ι.rule, ι.prod⟩ : Σ R, H.Production R) ∈ Ub) {s R : V} (hR : H.Reach s R)
    (hcyc : Relation.TransGen (UnitRel H Ub) R R) :
    ∃ R', ι.graph.Reach s R' ∧ Relation.TransGen (UnitRel ι.graph (inlineMarks ι Ub)) R' R' := by
  have hp1 : ∑ S, H.mult ι.rule ι.prod S = 1 := hU _ hp
  obtain ⟨hu1, hu2⟩ := ι.unitRel_bypass (Ub := Ub) hp1
  obtain ⟨hf1, hf2⟩ := ι.refs_bypass hp1
  have hAX : UnitRel H Ub ι.rule ι.target := ⟨ι.prod, hp, (Fin.pos ι.ref).ne'⟩
  have hsub : ∀ {u w}, Relation.ReflTransGen (UnitRel ι.graph (inlineMarks ι Ub)) u w →
      Relation.ReflTransGen (UnitRel H Ub) u w := fun h => by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
      exact ih.trans (ι.unitRel_inlineMarks_transGen hp1 hp
        (fun _ _ h => Relation.TransGen.single h) h).to_reflTransGen
  have hrefs : ∀ {u w}, Relation.ReflTransGen (UnitRel ι.graph (inlineMarks ι Ub)) u w →
      Relation.ReflTransGen (Condensation.Refs ι.graph) u w := fun h =>
    Relation.ReflTransGen.mono (fun _ _ ⟨e, _, hm⟩ => ⟨e, hm⟩) _ _ h
  have hrefsOld : ∀ {u w}, Relation.ReflTransGen (UnitRel H Ub) u w →
      Relation.ReflTransGen (Condensation.Refs H) u w := fun h =>
    Relation.ReflTransGen.mono (fun _ _ ⟨e, _, hm⟩ => ⟨e, hm⟩) _ _ h
  have toReach : ∀ {G' : Skeleton V} {u}, Relation.ReflTransGen (Condensation.Refs G') s u →
      G'.Reach s u := fun {G'} {u} h => by
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h | h
    · exact (G'.reach_iff_eq_or_reach).2 (Or.inl h)
    · exact (G'.reach_iff_eq_or_reach).2 (Or.inr h)
  have hsR := Skeleton.reach_iff_reflTransGen_refs.1 hR
  have hsA_of : Relation.ReflTransGen (Condensation.Refs H) s ι.rule →
      Relation.ReflTransGen (Condensation.Refs ι.graph) s ι.rule := fun h => by
    rcases Relation.reflTransGen_or_of_bypass hf1 hf2 h with h | ⟨h, -⟩ <;> exact h
  by_cases hRA : Relation.ReflTransGen (UnitRel H Ub) R ι.rule
  · have hsA := hsA_of (hsR.trans (hrefsOld hRA))
    by_cases hAR : Relation.ReflTransGen (UnitRel H Ub) ι.rule R
    · -- the inlining rule lies on the cycle
      have hAA : Relation.TransGen (UnitRel H Ub) ι.rule ι.rule :=
        (Relation.TransGen.trans_right hAR hcyc).trans_left hRA
      refine ⟨ι.rule, toReach hsA, ?_⟩
      rcases Relation.transGen_or_of_bypass hu1 hu2 hAA with h | ⟨-, hAeq⟩
      · exact h
      · obtain ⟨Y, hAY, hYA⟩ := Relation.TransGen.head'_iff.1 hAA
        rw [hAeq] at hAY
        refine Relation.TransGen.head' (hu2 Y hAY) ?_
        rcases Relation.reflTransGen_or_of_bypass hu1 hu2 hYA with h | ⟨h, -⟩ <;> exact h
    · refine ⟨R, ?_, ?_⟩
      · rcases Relation.reflTransGen_or_of_bypass hf1 hf2 hsR with h | ⟨-, rfl⟩
        · exact toReach h
        · exact absurd (Relation.ReflTransGen.single hAX) hAR
      · rcases Relation.transGen_or_of_bypass hu1 hu2 hcyc with h | ⟨-, rfl⟩
        · exact h
        · exact absurd (Relation.ReflTransGen.single hAX) hAR
  · have hcyc' : Relation.TransGen (UnitRel ι.graph (inlineMarks ι Ub)) R R := by
      rcases Relation.transGen_or_of_bypass hu1 hu2 hcyc with h | ⟨h, -⟩
      · exact h
      · exact absurd (hsub h) hRA
    refine ⟨R, ?_, hcyc'⟩
    rcases Relation.reflTransGen_or_of_bypass hf1 hf2 hsR with h | ⟨hsA, rfl⟩
    · exact toReach h
    · obtain ⟨Y, hXY, hYX⟩ := Relation.TransGen.head'_iff.1 hcyc
      have hYX' : Relation.ReflTransGen (UnitRel ι.graph (inlineMarks ι Ub)) Y ι.target := by
        rcases Relation.reflTransGen_or_of_bypass hu1 hu2 hYX with h | ⟨h, -⟩
        · exact h
        · exact absurd (Relation.ReflTransGen.head hXY (hsub h)) hRA
      exact toReach ((hsA.tail (hf2 Y ⟨_, (hXY.choose_spec.2)⟩)).trans (hrefs hYX'))

end InlineSite

/-- **A unit cycle is never eliminated.** From a skeleton preconditioned at `s` whose marks are
one-reference productions and whose unit relation has a cycle, at every state reached by finitely
many steps some marked production stands at a rule the start reaches. -/
theorem unitElim_cycle_survives (G : Skeleton V) (s : V) (hpre : G.IsPreconditioned s)
    (U : Set (Σ R : V, G.Production R)) (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1)
    (hcyc : ∃ R : V, Relation.TransGen (UnitRel G U) R R) :
    ∀ y : UnitElimState G s, Relation.ReflTransGen (UnitElimStep G s) ⟨G, U, id⟩ y →
      ∃ e ∈ y.2.1, y.1.Reach s e.1 := by
  intro y hy
  have hinv : (∀ e ∈ y.2.1, ∑ S, y.1.mult e.1 e.2 S = 1) ∧
      ∃ R, y.1.Reach s R ∧ Relation.TransGen (UnitRel y.1 y.2.1) R R := by
    induction hy with
    | refl =>
      obtain ⟨R, hR⟩ := hcyc
      exact ⟨hU, R, hpre R, hR⟩
    | tail _ hst ih =>
      obtain ⟨hU', R, hR, hc⟩ := ih
      obtain ⟨ι, hp, rfl⟩ := hst
      exact ⟨ι.sum_mult_of_mem_inlineMarks hU' hp, ι.exists_reach_unitCycle hU' hp hR hc⟩
  obtain ⟨-, R, hR, hc⟩ := hinv
  obtain ⟨-, ⟨p, hp, -⟩, -⟩ := Relation.TransGen.head'_iff.1 hc
  exact ⟨⟨R, p⟩, hp, hR⟩

/-! ### The end skeleton -/

open scoped Classical in
/-- **The end skeleton of an acyclic run: admissibility and the derivation set.** From a
productive skeleton with one-reference marks and an acyclic unit relation, at every reached
state without marks the preconditioned skeleton is preconditioned and productive and
is admissible at the charge of every family holding the skeleton tickets; the composite tree map is
a bijection; and a derivation of `G` has the nodes of its image plus one per node applying a
marked production. -/
theorem unitElim_end_derivations (G : Skeleton V) (s : V)
    (hprod : G.Productive) (U : Set (Σ R : V, G.Production R))
    (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1)
    (hacyc : ∀ R : V, ¬ Relation.TransGen (UnitRel G U) R R) :
    ∀ y : UnitElimState G s, Relation.ReflTransGen (UnitElimStep G s) ⟨G, U, id⟩ y →
      y.2.1 = ∅ →
      ((y.1.precondition s).IsPreconditioned (y.1.reachStart s) ∧
        (y.1.precondition s).Productive) ∧
      (∀ 𝓕 : UniformCostFamily.{0}, 𝓕.HasSkeletonTickets →
        (y.1.precondition s).IsAdmissibleGrammar (y.1.reachStart s)
          ((𝓕.family _).charge (y.1.precondition s))) ∧
      Function.Bijective y.2.2 ∧
      ∀ τ : G.Derivation s,
        DerivationLaw.nodeCount (y.2.2 τ) +
            ∑ e : Σ R : V, G.Production R, (if e ∈ U then ResidualLedger.prodCount G e.2 τ else 0) =
          DerivationLaw.nodeCount τ := by
  intro y hy hend
  obtain ⟨hinv, hpr, hbij, hcost, hstep⟩ := unitElim_run_invariant G s hprod U hU hacyc y hy
  obtain ⟨hpre, hpro⟩ := precondition_isPreconditioned_productive s hpr
  refine ⟨⟨hpre, hpro⟩,
    fun 𝓕 h𝓕 => h𝓕.precondition_isAdmissibleGrammar s hpr, hbij, fun τ => ?_⟩
  have h := hstep τ
  rw [derivCharge_markIndicator y.1, hend, BlockLift.derivCharge_stepCharge,
    BlockLift.derivCharge_stepCharge, hcost τ, derivCharge_markIndicator] at h
  simp only [Set.mem_empty_iff_false, if_false, Finset.sum_const_zero, add_zero] at h
  have h' : (DerivationLaw.nodeCount (y.2.2 τ) : ℝ) +
      ∑ e : Σ R : V, G.Production R, (if e ∈ U then (ResidualLedger.prodCount G e.2 τ : ℝ) else 0) =
      DerivationLaw.nodeCount τ := by linarith
  exact_mod_cast h'

open scoped Classical in
/-- **The end skeleton of an acyclic run: charges and the carried law.** From a productive skeleton
`G` with one-reference marks and an acyclic unit relation, and at a positive charge `γ` of `G`, at
every reached state without marks the tree map keeps the accumulated surcharge of every derivation,
lowers its accumulated step charge by its number of nodes applying a marked production, and for
every share vector `m` the law `G.chart γ m` is carried to rows of the preconditioned end skeleton
that give every derivation the probability of its preimage and are, at every positive charge of that
skeleton, the chart of exactly one share vector. -/
theorem unitElim_end_carried (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hprod : G.Productive) (hγ : G.IsPositiveCharge γ) (U : Set (Σ R : V, G.Production R))
    (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1)
    (hacyc : ∀ R : V, ¬ Relation.TransGen (UnitRel G U) R R) :
    ∀ y : UnitElimState G s, Relation.ReflTransGen (UnitElimStep G s) ⟨G, U, id⟩ y →
      y.2.1 = ∅ →
      (∀ τ : G.Derivation s,
        BlockLift.derivCharge y.1.cost (y.2.2 τ) = BlockLift.derivCharge G.cost τ) ∧
      (∀ τ : G.Derivation s,
        BlockLift.derivCharge y.1.stepCharge (y.2.2 τ) +
            ∑ e : Σ R : V, G.Production R, (if e ∈ U then (ResidualLedger.prodCount G e.2 τ : ℝ)
                else 0) =
          BlockLift.derivCharge G.stepCharge τ) ∧
      ∀ m : G.ProdFun, G.IsShareVector m →
        ∃ Q : (y.1.precondition s).ProdFun,
          (∀ (τ' : (y.1.precondition s).Derivation (y.1.reachStart s)) (τ : G.Derivation s),
            (y.1.preconditionCoarsening s).forget (y.1.reachStart s) τ' = y.2.2 τ →
              τ'.prob Q = τ.prob (G.chart γ m)) ∧
          ∀ γ' : (y.1.precondition s).ProdFun, (y.1.precondition s).IsPositiveCharge γ' →
            ∃! m' : (y.1.precondition s).ProdFun, (y.1.precondition s).IsShareVector m' ∧
              (y.1.precondition s).chart γ' m' = Q := by
  intro y hy hend
  obtain ⟨hinv, hpr, -, hcost, hstep⟩ := unitElim_run_invariant G s hprod U hU hacyc y hy
  refine ⟨hcost, fun τ => ?_, fun m hm => ?_⟩
  · have h := hstep τ
    rw [derivCharge_markIndicator y.1, hend, derivCharge_markIndicator] at h
    simp only [Set.mem_empty_iff_false, if_false, Finset.sum_const_zero, add_zero] at h
    exact h
  · obtain ⟨Q, hQ, hprob⟩ := unitElim_run_carriedLaw G s U (G.chart γ m)
      (ChargedChartBijection.chart_mem hprod hγ hm) y hy
    obtain ⟨-, hpr'⟩ := precondition_isPreconditioned_productive s hpr
    refine ⟨y.1.restrictProdFun s Q, fun τ' τ hτ => ?_, fun γ' hγ' => ?_⟩
    · rw [← prob_preconditionCoarsening_forget, hτ]
      exact hprob τ
    · exact existsUnique_chart_eq_of_isSubcriticalLaw hpr'
        (hQ.1.restrictProdFun _) (isPositiveLaw_restrictProdFun _ _ hQ.2.1)
        (isSubcriticalLaw_restrictProdFun _ _ hQ.1.1 hQ.2.2) hγ'

end Skeleton

namespace SelfInlineWitness

open Skeleton

/-- **One step on the self-reference grammar** `R → ⟨R⟩ | a` with the stay `p` marked: inlining `R`
at it gives `R → ⟨R⟩ | a | a`, the lifted stay `p[1 := p]` (one reference, twice the surcharge of
`p`), the lifted `p[1 := a]` (no reference, the surcharges of `p` and `a` summed) and the kept `a`
(no reference); the carried marks are exactly the lifted stay; and this is a step of unit-production
elimination. -/
theorem chain_unitElimStep :
    chainSite.graph.n () = 3 ∧
    chainSite.graph.mult () (chainSite.liftedProduction 0) () = 1 ∧
    chainSite.graph.mult () (chainSite.liftedProduction 1) () = 0 ∧
    chainSite.graph.mult () keptLeaf () = 0 ∧
    chainSite.graph.cost () (chainSite.liftedProduction 0) =
      chainGraph.cost () 0 + chainGraph.cost () 0 ∧
    chainSite.graph.cost () (chainSite.liftedProduction 1) =
      chainGraph.cost () 0 + chainGraph.cost () 1 ∧
    inlineMarks chainSite {⟨(), 0⟩} = {⟨(), chainSite.liftedProduction 0⟩} ∧
    UnitElimStep chainGraph ()
      ⟨chainGraph, {⟨(), 0⟩}, id⟩
      ⟨chainSite.graph, {⟨(), chainSite.liftedProduction 0⟩}, chainSite.contract⟩ := by
  have hn := chainSite.graph_n_rule
  have hmarks : inlineMarks chainSite {(⟨(), 0⟩ : Σ R : Unit, chainGraph.Production R)} =
      {⟨(), chainSite.liftedProduction 0⟩} := by
    ext ⟨R, e⟩
    cases R
    rcases chainSite.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
    · rw [mem_inlineMarks_baseProduction, Set.mem_singleton_iff, Set.mem_singleton_iff]
      constructor
      · intro h
        exact absurd h hq
      · intro h
        exact absurd (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
            (chainSite.baseProduction_ne_liftedProduction hq 0)
    · rw [hx, mem_inlineMarks_liftedProduction, Set.mem_singleton_iff, Set.mem_singleton_iff]
      constructor
      · intro h
        rw [eq_of_heq (Sigma.mk.inj_iff.1 h).2]
      · intro h
        rw [chainSite.liftedProduction_injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)]
  refine ⟨?_, mult_liftedProduction, ?_, ?_, chainSite.graph_cost_liftedProduction 0,
    chainSite.graph_cost_liftedProduction 1, hmarks, ?_⟩
  · have h2 : chainGraph.n () = 2 := by simp [Skeleton.n]
    change chainSite.graph.n () + 1 = chainGraph.n () + chainGraph.n () at hn
    rw [h2] at hn
    omega
  · have h := chainSite.sum_graph_mult_liftedProduction 1
    simpa [chainSite] using h
  · rfl
  · have h := unitElimStep_of_mem (G := chainGraph) (s := ())
      ⟨chainGraph, ({⟨(), 0⟩} : Set (Σ R : Unit, chainGraph.Production R)), id⟩ chainSite
      (Set.mem_singleton _)
    rw [hmarks] at h
    exact h

end SelfInlineWitness

end PricedGrammars

end UnitElimTheory
