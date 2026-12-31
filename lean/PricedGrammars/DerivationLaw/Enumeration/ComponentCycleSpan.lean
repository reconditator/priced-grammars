/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.DerivationLaw.Census.DominantComponentPressure
public import PricedGrammars.Skeleton.ReturnGraftClosure
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# A cyclic component: its in-component cycles, its one span, and the occupied sizes of its rules

A cyclic component of the dependency graph is strongly connected and every one of its rules lies on
a cycle of it. This file turns those two facts into the shape the return machinery consumes — a
chain of references *staying inside* the component — and reads off the consequences.

Three consequences. First, the span of the completed returns is positive, at every rule of the
component and rule-free: a cycle inside the component gives a return that applies at least one
production, and a greatest common divisor is not spoiled by the degenerate return of size zero.
Second, the span is the same at every rule: a return at one rule splices into a return at another,
because strong connectivity supplies a run each way, so each rule's span divides every return size
of every rule, and the rule-free span is that common value. Third, every rule a start reaches
carries a node of some complete derivation from the start, so its occupied sizes are nonempty and,
the span being positive, the sizes above any threshold whose residue is occupied have bounded gaps.

## Main definitions

None. Every object is defined in an imported module.

## Main results

* `Skeleton.transGen_stepsWithin_of_reach`, `Skeleton.transGen_stepsWithin`,
  `Skeleton.transGen_stepsWithin_self` — a reachable pair of rules of a cyclic component is
  joined by a chain of references staying inside the component; any ordered pair of its rules is;
  and every rule of it lies on such a cycle.
* `Skeleton.returnSpan_pos`, `Skeleton.componentReturnSpan_pos` — the span at a rule of
  a
  cyclic component, and the rule-free span, are positive.
* `Skeleton.returnSpan_dvd_of_mem_returnSizes`,
  `Skeleton.returnSpan_eq_componentReturnSpan` — the span read at one rule divides every
  return
  size at every rule, hence is the same at all of them and equals the rule-free span.
* `Skeleton.exists_node_rule_eq_of_reflTransGen`,
  `Skeleton.occupiedSizes_nonempty` — a rule a start reaches carries a node of a complete
  derivation from the start, so its occupied sizes are nonempty.
* `Skeleton.hasBoundedGaps_occupiedClasses_of_mem_cycComponents` — at a rule of a cyclic
  component reachable from the start, the sizes above any threshold whose residue modulo the span is
  occupied have bounded gaps.
* `Skeleton.mem_downClosure_of_reach`, `Skeleton.mem_downClosure_of_mem_cycComponents` —
  what a reached rule reaches the start reaches, so a cyclic component one of whose rules the start
  reaches is reached at every one of its rules.
* `Skeleton.occupiedSizes_nonempty_of_reach` — at a cyclic component one of whose rules the start
  reaches, every rule of the component is occupied.
* `Skeleton.nonempty_completedRun_univ_of_reach` — a rule a rule reaches is the target of a
  completed run from it, on a productive grammar.
* `Skeleton.componentReturnSpan_pos_of_isLowestDominantComponent`,
  `Skeleton.returnSpan_eq_componentReturnSpan_of_productive`,
  `Skeleton.occupiedSizes_nonempty_of_isLowestDominantComponent` — the return spans of a
  lowest dominant component and its occupied sizes.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms, reweights or normalises a law: every object is read
  off the skeleton, its components and its derivations. No charge, expected charge, share or
  probability is read, save through the rows under which a component is lowest dominant, and no row
  is touched. The one hypothesis on the skeleton is that every rule has a complete derivation.
* **Branching components are not excluded.** A production of a rule of the component may keep any
  number of occurrences inside it; the returns whose sizes are compared count the completed branches
  hanging off the path as well as the nodes on it, and nothing here reads the period of the
  in-component dependency graph, which ignores those branches. No production is assumed to carry at
  most one reference.
* **The chain relation is the one the return machinery consumes.** The run and return
  constructions are stated through "one rule references another and both lie in the set of rules";
  this file supplies the bridge from the library's reachability and component predicates to that
  relation, which is what a cyclic component makes available.
* **Positivity, not nonemptiness.** A bare hole is a return of size zero at every
  rule of the set, so existence of a return says nothing; the statements here conclude a positive
  span, obtained from a return that applies a production.
* **The occupied sizes are read through the nodes of a derivation.** "Some size from the start
  occupies a rule" is a complete derivation from the start carrying a node at that rule, which is
  the reading; it is built by following one reference path from the start and completing
  every other branch with a complete derivation.

## Scope

Not proved here: anything about the strata, their growth rate, or convergence of their normalised
logarithms along the occupied residues — no weight of a fragment, no multiplicativity of a
derivation's likelihood under substitution, no injectivity of grafting, and so no
supermultiplicative family and no Fekete limit; that the growth rate of a component strictly below a
dominant one is strictly smaller; that the sizes realised by the returns at a rule are exactly the
multiples of the span above some threshold (the additive closure results of the
size-semigroup and Frobenius modules take the closure from here, and are not invoked); that the
occupied sizes are exactly the sizes at which a stratum is positive. No witness grammar is built.

## Tags

cyclic component, strong connectivity, completed return, span, occupied sizes, bounded gaps
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### From reachability to a chain of references inside a component -/

/-- **A reachable pair inside a cyclic component is joined by a chain of references staying inside
the component.** Every rule on a reference path between two rules of a component is itself a rule of
that component, so the path is a chain of the in-component step relation. -/
theorem transGen_stepsWithin_of_reach {C : Finset V} (hC : C ∈ cycComponents G) {R : V} (hR : R ∈ C)
    :
    ∀ {T : V}, Condensation.ReachByStep G R T → T ∈ C →
      Relation.TransGen (G.StepsWithin C) R T := by
  have hcomp : component G R = C := CensusShape.component_eq_of_mem_cycComponents hC hR
  intro T h
  induction h with
  | @single b hrb =>
      intro hb
      obtain ⟨p, hp⟩ := hrb
      exact Relation.TransGen.single ⟨hR, hb, p, Nat.pos_of_ne_zero hp⟩
  | @tail b c hab hbc ih =>
      intro hc
      obtain ⟨p, hp⟩ := hbc
      have hb : b ∈ C := by
        rw [← hcomp]
        exact mem_component_of_reach_of_reach G (mem_component_self G R) (hcomp ▸ hc) hab
          (Relation.TransGen.single ⟨p, hp⟩)
      exact (ih hb).tail ⟨hb, hc, p, Nat.pos_of_ne_zero hp⟩

/-- **Any ordered pair of rules of a cyclic component is joined by a chain of references staying
inside the component.** -/
theorem transGen_stepsWithin {C : Finset V} (hC : C ∈ cycComponents G) {R T : V} (hR : R ∈ C)
    (hT : T ∈ C) : Relation.TransGen (G.StepsWithin C) R T :=
  transGen_stepsWithin_of_reach hC hR (PoweredComponent.reach_of_mem_cycComponents hC hR hT) hT

/-- **Every rule of a cyclic component lies on a cycle staying inside the component.** -/
theorem transGen_stepsWithin_self {C : Finset V} (hC : C ∈ cycComponents G) {R : V} (hR : R ∈ C) :
    Relation.TransGen (G.StepsWithin C) R R :=
  transGen_stepsWithin hC hR hR

/-! ### The span at a rule of a cyclic component is positive -/

/-- **The span of the completed returns at a rule of a cyclic component is positive**, once every
rule has a complete derivation to complete the hanging branches with. -/
theorem returnSpan_pos (w : ∀ S : V, G.Derivation S) {C : Finset V} (hC : C ∈ cycComponents G)
    {R : V} (hR : R ∈ C) : 0 < G.returnSpan C R :=
  returnSpan_pos_of_transGen w (transGen_stepsWithin_self hC hR)

/-- **The rule-free span of a cyclic component is positive**, once every rule has a complete
derivation. -/
theorem componentReturnSpan_pos (w : ∀ S : V, G.Derivation S) {C : Finset V} (hC : C ∈ cycComponents
    G)
    {R : V} (hR : R ∈ C) : 0 < G.componentReturnSpan C :=
  componentReturnSpan_pos_of_transGen w (transGen_stepsWithin_self hC hR)

/-! ### The span is the same at every rule of a cyclic component -/

/-- **The span read at one rule of a cyclic component divides every return size at every rule**,
once every rule has a complete derivation. A run from the first rule to the second and a run back
give a return of the sum of their sizes, and splicing the given return between them gives a return
longer by its size; the span divides both, hence their difference. -/
theorem returnSpan_dvd_of_mem_returnSizes (w : ∀ S : V, G.Derivation S) {C : Finset V}
    (hC : C ∈ cycComponents G) {R T : V} (hR : R ∈ C) (hT : T ∈ C) {n : ℕ}
    (hn : n ∈ G.returnSizes C T) : G.returnSpan C R ∣ n := by
  classical
  obtain ⟨σ, hσ⟩ := mem_returnSizes.mp hn
  obtain ⟨l, -⟩ := exists_completedRun_of_transGen w (transGen_stepsWithin hC hR hT)
  obtain ⟨m, -⟩ := exists_completedRun_of_transGen w (transGen_stepsWithin hC hT hR)
  have h1 : G.returnSpan C R ∣ l.size + m.size :=
    (CompletedRun.size_comp l m) ▸ returnSpan_dvd (l.comp m).toCompletedReturn
  have h2 : G.returnSpan C R ∣ l.size + (σ.size + m.size) := by
    have e : (l.comp (σ.toCompletedRun.comp m)).size = l.size + (σ.size + m.size) := by
      rw [CompletedRun.size_comp, CompletedRun.size_comp,
        CompletedReturn.size_toCompletedRun]
    exact e ▸ returnSpan_dvd (l.comp (σ.toCompletedRun.comp m)).toCompletedReturn
  have hsub : n = l.size + (σ.size + m.size) - (l.size + m.size) := by omega
  exact hsub ▸ Nat.dvd_sub h2 h1

/-- **The span read at any rule of a cyclic component is the rule-free span**, once every rule has a
complete derivation. -/
theorem returnSpan_eq_componentReturnSpan (w : ∀ S : V, G.Derivation S) {C : Finset V}
    (hC : C ∈ cycComponents G) {R : V} (hR : R ∈ C) : G.returnSpan C R = G.componentReturnSpan C
        := by
  refine Nat.dvd_antisymm ?_ (componentReturnSpan_dvd_returnSpan hR)
  rw [componentReturnSpan_eq]
  refine Nat.dvd_setGcd_iff.mpr fun n hn => ?_
  obtain ⟨T, hT, hnT⟩ := Set.mem_iUnion₂.mp hn
  exact returnSpan_dvd_of_mem_returnSizes w hC hR hT hnT

/-! ### A rule a start reaches is occupied -/

omit [DecidableEq V] in
/-- A node of a derivation and a node of the same derivation named through an equation of
derivations carry the same rule. -/
theorem rule_eq_of_derivation_eq {R : V} {τ υ : G.Derivation R} (h : τ = υ)
    (x : DerivationNodes.Node τ) : (h ▸ x : DerivationNodes.Node υ).rule = x.rule := by
  cases h
  rfl

omit [DecidableEq V] in
/-- **A rule a start reaches carries a node of a complete derivation from the start**, once every
rule has a complete derivation. The derivation follows one reference path from the start down to the
rule and completes every other branch with a complete derivation. -/
theorem exists_node_rule_eq_of_reflTransGen (w : ∀ S : V, G.Derivation S) {R : V} :
    ∀ {s : V}, Relation.ReflTransGen (Refs G) s R →
      ∃ τ : G.Derivation s, ∃ x : DerivationNodes.Node τ, x.rule = R := by
  intro s h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨w R, DerivationNodes.Node.root _, rfl⟩
  | @head a c hac _ ih =>
      classical
      obtain ⟨τ, x, hx⟩ := ih
      obtain ⟨p, hp⟩ := hac
      set ch : ∀ S : V, Fin (G.mult a p S) → G.Derivation S :=
        fun S _ => if h : c = S then h ▸ τ else w S with hch
      have hci : ch c ⟨0, Nat.pos_of_ne_zero hp⟩ = τ := dif_pos rfl
      refine ⟨Derivation.node p ch,
        DerivationNodes.Node.child c ⟨0, Nat.pos_of_ne_zero hp⟩ (hci.symm ▸ x), ?_⟩
      exact (rule_eq_of_derivation_eq hci.symm x).trans hx

/-- **The occupied sizes of a rule a start reaches are nonempty**, once every rule has a complete
derivation: the start itself counts, and a reached rule is carried by a node of a complete
derivation from the start. -/
theorem occupiedSizes_nonempty (w : ∀ S : V, G.Derivation S) {s R : V}
    (hR : R ∈ Condensation.downClosure G s) : (G.occupiedSizes s R).Nonempty := by
  have hreach : Relation.ReflTransGen (Refs G) s R := by
    rcases (mem_downClosure G s R).mp hR with rfl | h
    · exact Relation.ReflTransGen.refl
    · exact h.to_reflTransGen
  obtain ⟨τ, x, hx⟩ := exists_node_rule_eq_of_reflTransGen w hreach
  exact ⟨DerivationLaw.nodeCount τ, τ, rfl, x, hx⟩

/-! ### The occupied residues of a rule of a reachable cyclic component -/

/-- **At a rule of a cyclic component that the start reaches, at a skeleton where every rule has a
complete derivation, the sizes above any threshold whose residue modulo the span is occupied have
bounded gaps.** -/
theorem hasBoundedGaps_occupiedClasses_of_mem_cycComponents (w : ∀ S : V, G.Derivation S)
    {C : Finset V} (hC : C ∈ cycComponents G) {s R : V} (hR : R ∈ C)
    (hRs : R ∈ Condensation.downClosure G s) (n₀ : ℕ) : HasBoundedGaps (G.occupiedClasses C s R n₀)
        :=
  hasBoundedGaps_occupiedClasses n₀ (returnSpan_pos w hC hR) (occupiedSizes_nonempty w hRs)

/-! ### A component one of whose rules the start reaches is reached at every rule -/

/-- **What a reached rule reaches, the start reaches.** -/
theorem mem_downClosure_of_reach {s T R : V} (hT : T ∈ Condensation.downClosure G s)
    (h : Condensation.ReachByStep G T R) : R ∈ Condensation.downClosure G s := by
  rw [mem_downClosure]
  rcases (mem_downClosure G s T).mp hT with rfl | hsT
  · exact Or.inr h
  · exact Or.inr (hsT.trans h)

/-- **A cyclic component one of whose rules the start reaches is reached at every one of its
rules.** The rules of a cyclic component are mutually reachable. -/
theorem mem_downClosure_of_mem_cycComponents {C : Finset V} (hC : C ∈ cycComponents G) {s T R : V}
    (hT : T ∈ C) (hTs : T ∈ Condensation.downClosure G s) (hR : R ∈ C) : R ∈
        Condensation.downClosure G s :=
  mem_downClosure_of_reach hTs (PoweredComponent.reach_of_mem_cycComponents hC hT hR)

/-! ### The four facts together -/

/-- **Every rule of a cyclic component the start reaches is occupied.** At a skeleton where every
rule has a complete derivation, at a cyclic component `C` one of whose rules lies in the
down-closure of the start, some size from the start occupies every rule of `C`. -/
theorem occupiedSizes_nonempty_of_reach (w : ∀ S : V, G.Derivation S) {C : Finset V}
    (hC : C ∈ cycComponents G) {s : V} (hreach : ∃ T ∈ C, T ∈ Condensation.downClosure G s) {R : V}
    (hR : R ∈ C) : (G.occupiedSizes s R).Nonempty := by
  obtain ⟨T, hT, hTs⟩ := hreach
  exact occupiedSizes_nonempty w (mem_downClosure_of_mem_cycComponents hC hT hTs hR)

open PricedGrammars.BlockLift PricedGrammars.DerivationLaw in
/-- **A rule a rule reaches is the target of a completed run from it**, inside all rules, once every
rule is productive (the bare hole when the two rules coincide). -/
theorem nonempty_completedRun_univ_of_reach {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {R T : V} (h : G.Reach R T) :
    Nonempty (G.CompletedRun Finset.univ R T) := by
  rcases (reach_iff_eq_or_reach G).1 h with rfl | h'
  · exact ⟨(CompletedReturn.bare (G := G) (Finset.mem_univ _)).toCompletedRun⟩
  · obtain ⟨l, -⟩ := exists_completedRun_of_transGen
      (fun S => (G.nonempty_derivation_of_isProductive (hG S)).some)
      (transGen_stepsWithin_univ h')
    exact ⟨l⟩

open Filter Topology MeasureTheory PricedGrammars.BatchCollision in
open scoped BigOperators ENNReal in
/-- On a productive skeleton a lowest dominant component has a positive return span. -/
theorem componentReturnSpan_pos_of_isLowestDominantComponent {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hprod : G.Productive) {Q : G.ProdFun} {s : V}
    {β : ℝ} {C : G.CycComponent} (hC : G.IsLowestDominantComponent Q s C β) : (0 : ℕ) <
    G.componentReturnSpan (↑C : Finset V) :=
  have ⟨_, hT, _⟩ := hC.1.1
  componentReturnSpan_pos (fun U => ((G.absorbing_iff_productive.mpr hprod) U).some) C.2 hT

open Filter Topology MeasureTheory PricedGrammars.BatchCollision in
open scoped BigOperators ENNReal in
/-- On a productive skeleton every rule of a cyclic component has the component's return span. -/
theorem returnSpan_eq_componentReturnSpan_of_productive {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hprod : G.Productive) (C : G.CycComponent)
    {R : V} (hR : R ∈ (↑C : Finset V)) : G.returnSpan (↑C : Finset V) R = G.componentReturnSpan (↑C
    : Finset V) :=
  returnSpan_eq_componentReturnSpan (fun U => ((G.absorbing_iff_productive.mpr hprod) U).some)
    C.2 hR

open Filter Topology MeasureTheory PricedGrammars.BatchCollision in
open scoped BigOperators ENNReal in
/-- On a productive skeleton every rule of a lowest dominant component is occupied from the
start. -/
theorem occupiedSizes_nonempty_of_isLowestDominantComponent {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hprod : G.Productive) {Q : G.ProdFun} {s : V}
    {β : ℝ} {C : G.CycComponent} (hC : G.IsLowestDominantComponent Q s C β) {R : V}
    (hR : R ∈ (↑C : Finset V)) : (G.occupiedSizes s R).Nonempty :=
  occupiedSizes_nonempty_of_reach (fun U => ((G.absorbing_iff_productive.mpr hprod) U).some)
    C.2 hC.1.1 hR

end Skeleton

end PricedGrammars
