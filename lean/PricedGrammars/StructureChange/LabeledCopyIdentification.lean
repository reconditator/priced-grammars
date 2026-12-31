/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.AutomatonDrawTables
public import PricedGrammars.StructureChange.LabeledCopy
public import PricedGrammars.StructureChange.RecordedChange
public import PricedGrammars.StructureChange.SynchronizedState
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.LabeledCopyEntry
import PricedGrammars.StructureChange.LabeledCopyTotals
import PricedGrammars.StructureChange.MaskOrphanRecord
import PricedGrammars.StructureChange.NamedLawInstancesConditional

/-!
# The rooted labelled copy of an automaton's conditional table is the constrained grammar

Let `𝒜` be a tree automaton on a grammar `G` with states `Q`. The rooted labelled copy of `G` with
the states as values (`LabeledCopy.rootedCopy` at `Φ ≡ Q`) is, by definition, the skeleton of
the state synchroniser of `G` by `Q` under a fresh root. This file identifies the live part of the
automaton's conditional table, completed at the root by the start law at a positive factor `g`,
with the constrained grammar `G_𝒜`, the restriction of the product skeleton with a fresh start
along the transitions (formed under the proof that the automaton is not refused), by an isomorphism
of skeletons with starts; under it the named law of the table on the live part is the conditional
rows with the start row of `g`. At the pricing output of an
admissible grammar and the factor `1`, the conditional share vector of `G_𝒜` read through the
isomorphism is a share vector of the live part pricing to the named law of the table.

## Main definitions

* `Skeleton.TreeAutomaton.supportCopySkeletonIso` — the live part of the completed conditional
  table in the rooted labelled copy, isomorphic to `G_𝒜`: the identity on the copies and on the
  root.

## Main results

* `LabeledCopy.rootedCopy_eq_stateSynchronizer_addStart` — the rooted labelled copy with the
  states as values is the state synchroniser's skeleton with the fresh root of the start values;
  any `G`.
* `Skeleton.TreeAutomaton.isMaskProductive_supportMask_rootTable` — for `P`
  proper, strictly positive and subcritical, the automaton not refused at `s` and `g > 0`: the
  root derives within the productions of positive weight of the completed conditional table, so
  its live part is formed.
* `Skeleton.TreeAutomaton.liveRows_conditionalTable_eq` — for `P`
  proper, strictly positive and subcritical, the automaton not refused at `s` and `g > 0`: the
  named law of the completed table on its live part is the conditional rows with the start row of
  `g` on `G_𝒜`, read through `supportCopySkeletonIso`.
* `Skeleton.TreeAutomaton.conditional_liveRows_skeletonIso` — for `G` admissible with start
  `s` at the charge `γ`, `m` a share vector, `𝒜` not refused at `s`: an isomorphism of skeletons
  with starts from the live part of the completed table at the factor `1` onto `G_𝒜`, carrying the
  named law of the table to the conditional rows, and at every positive charge `γ′` of `G_𝒜` the
  chart's read-off of the conditional rows, read through it, is a share vector of the live part
  whose pricing at the read charge is the named law of the table.

## Modeling decisions

* The live part (`LabeledCopy.livePart`) is the restriction along the support of the table at
  the root, formed under the proof that the root derives within the support
  (`isMaskProductive_supportMask_rootTable`); `G_𝒜` is `𝒜.constrainedGrammar s hs` with start
  `𝒜.constrainedStart s hs`, formed under the proof `hs` that the fresh start derives (read off
  the automaton not being refused). Both have rules in subtypes of `Option (Σ _ : V, Q)`, and
  `supportCopySkeletonIso` is the identity on the underlying rules: a rule is reached from the
  root through productions of positive weight whose every child can finish exactly when it is
  reached from the fresh start through productions whose children derive.
  Its production maps are subtype rewrappings: a root production is a start value of positive
  start mass on the one side and an accepting state with a productive start copy on the other; a
  production at a copy is a replicated production of positive conditional weight on the one side
  and a replicated production of the transition kept set with productive children on the other.
* A production function of `G_𝒜` (a charge, a share vector, the conditional rows) is read on the
  live part by `Skeleton.SkeletonIso.pullProdFun`, with which the chart commutes
  (`Skeleton.SkeletonIso.chart_pullProdFun`).
* The supports of the conditional table and of the start law, and the productive kept set of the
  constrained grammar read on the product skeleton, are those of
  `PricedGrammars.StructureChange.AutomatonDrawTables`
  (`Skeleton.TreeAutomaton.conditionalTable_pos_iff`,
  `Skeleton.TreeAutomaton.startLaw_pos_iff`,
  `Skeleton.TreeAutomaton.mem_keptProductiveMask_productStart_some_iff`).
* The law `P` enters through its properness, strict positivity and subcriticality; at the pricing
  output these are read off admissibility. `[Nonempty Q]` (an automaton has a state) forms the
  product skeleton with a fresh start and the rooted labelled copy with the states as values.
* The named law of the table is computed, not installed: its tree totals are one at every rule of
  the live part, so it is the table itself there.

## Scope

The identification of the named law needs `P` proper, strictly positive and subcritical, the
automaton not refused at the start, and a factor positive at every state. The share-vector clause is
stated at the pricing output of an admissible grammar and the factor `1` only; at another factor it
is the work of the counter skeleton's module (`Skeleton.stage_liveRows_skeletonIso`, for the node
counter). Nothing is said about a refused automaton.

## Tags

rooted labelled copy, state synchroniser, tree automaton, conditional table, live part,
skeleton isomorphism, door share vector
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace LabeledCopy

/-- **The copies are one copy**: the rooted labelled copy with the states `Q` as values is the
skeleton of the state synchroniser of `G` by `Q` under the fresh root whose productions are the
start values, each referencing the copy `⟨s, a⟩` once. -/
theorem rootedCopy_eq_stateSynchronizer_addStart {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    rootedCopy G (fun _ => Q) s =
      (G.stateSynchronizer Q).graph.addStart (startTarget (fun _ => Q) s) :=
  rfl

end LabeledCopy

namespace Skeleton

section Restriction

variable {W : Type} [Fintype W]

/-- Two skeletons on the same rules whose productions satisfying `u₁`, resp. `u₂`, map to each
other, both ways, with the same multiplicities: a rule is reached from `r` along the productions
satisfying `u₁` in the first exactly when it is reached from `r` along those satisfying `u₂` in
the second. -/
private theorem usedReaches_iff_of_prodMaps {H₁ H₂ : Skeleton W}
    (u₁ : ∀ T, H₁.Production T → Prop) (u₂ : ∀ T, H₂.Production T → Prop)
    (f : ∀ T, {p : H₁.Production T // u₁ T p} → {q : H₂.Production T // u₂ T q})
    (hf : ∀ T p S, H₂.mult T (f T p).1 S = H₁.mult T p.1 S)
    (g : ∀ T, {q : H₂.Production T // u₂ T q} → {p : H₁.Production T // u₁ T p})
    (hg : ∀ T q S, H₁.mult T (g T q).1 S = H₂.mult T q.1 S) (r R : W) :
    CountFlow.UsedReaches H₁ u₁ r R ↔ CountFlow.UsedReaches H₂ u₂ r R := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | step _ q hq hm ih => exact ih.step (f _ ⟨q, hq⟩).1 (f _ ⟨q, hq⟩).2 (by rwa [hf])
  · intro h
    induction h with
    | refl => exact .refl
    | step _ q hq hm ih => exact ih.step (g _ ⟨q, hq⟩).1 (g _ ⟨q, hq⟩).2 (by rwa [hg])

end Restriction

namespace TreeAutomaton

open ReplicatingDuplication LabeledCopy

variable {V : Type} [Fintype V] [DecidableEq V] {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

section Automaton

variable {G : Skeleton V} (𝒜 : G.TreeAutomaton Q)

section Law

variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
  (hpos : G.IsPositiveLaw P)

variable {s : V} (hrefuse : ¬ 𝒜.IsConstrainRefused s) {g : Q → ℝ} (hg : ∀ q, 0 < g q)

include hP hsub hpos in
/-- **Deriving within the support of the completed table at a copy is deriving within the
transitions**: at a copy `x`, the rooted labelled copy derives within the productions of positive
weight of the completed conditional table exactly when the replicating duplication derives within
the transitions. Here `P` is proper, strictly positive and subcritical. -/
private theorem isMaskProductive_rootTable_some_iff (π : Q → ℝ) (x : Σ _ : V, Q) :
    (rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((rootedCopy G (fun _ => Q) s).supportMask
          (rootTable G (fun _ => Q) s π (𝒜.conditionalTable P))) (some x) ↔
      (replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask x := by
  constructor
  · suffices h : ∀ y, (rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((rootedCopy G (fun _ => Q) s).supportMask
          (rootTable G (fun _ => Q) s π (𝒜.conditionalTable P))) y → ∀ x, y = some x →
        (replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask x from
      fun hx => h _ hx x rfl
    intro y hy
    induction hy with
    | step e he _ _ =>
      intro x hx
      subst hx
      obtain ⟨hstep, hchild⟩ := (𝒜.conditionalTable_pos_iff hP hsub hpos x e).1
        (((rootedCopy G (fun _ => Q) s).mem_supportMask _ _).1 he)
      exact .step e ((𝒜.mem_transitionMask _ _ _ _).2 hstep) fun S hS => by
        obtain ⟨o, rfl⟩ := (replicateGraph_mult_ne_zero_iff x e S).1 hS
        exact hchild o
  · intro h
    induction h with
    | step e he hch ih =>
      refine .step e (((rootedCopy G (fun _ => Q) s).mem_supportMask _ _).2
        ((𝒜.conditionalTable_pos_iff hP hsub hpos _ e).2
          ⟨(𝒜.mem_transitionMask _ _ _ _).1 he, fun o =>
            hch _ ((replicateGraph_mult_ne_zero_iff _ e _).2 ⟨o, rfl⟩)⟩)) fun S hS => ?_
      cases S with
      | none => exact absurd rfl hS
      | some y => exact ih y hS

include hP hsub hpos hrefuse hg in
/-- **The root of the completed conditional table derives within its support**: when the automaton
is not refused at `s`, the completed conditional table at a positive factor has a production of
positive weight at the root of the rooted labelled copy all of whose children can finish, so that
its live part is formed. Here `P` is proper, strictly positive and subcritical. -/
theorem isMaskProductive_supportMask_rootTable :
    (rootedCopy G (fun _ => Q) s).IsMaskProductive
      ((rootedCopy G (fun _ => Q) s).supportMask
        (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P))) none := by
  have hN := 𝒜.sum_evalProb_mul_accepting_pos hP hsub hpos hrefuse fun q _ => hg q
  obtain ⟨-, -, hr, -⟩ := 𝒜.liveConditions_startLaw_conditionalTable hP hsub s hg hN
  exact hr

include hP hsub hpos hrefuse hg in
/-- A production at the root is kept in the live part of the conditional table of `𝒜` at `P`,
completed by the start law at `g`, exactly when its start value is accepting and its start copy
derives within the transitions. Here the law `P` of the conditional table is proper, strictly
positive and subcritical, the automaton `𝒜` is not refused at the start `s`, and the factor `g` is
strictly positive. -/
theorem mem_keptProductiveMask_rootTable_none_iff (a : Q) :
    a ∈ (rootedCopy G (fun _ => Q) s).keptProductiveMask
        ((rootedCopy G (fun _ => Q) s).supportMask
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P))) none ↔
      a ∈ 𝒜.accepting ∧
        (replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask ⟨s, a⟩ := by
  refine ((rootedCopy G (fun _ => Q) s).mem_keptProductiveMask _).trans ?_
  refine (and_congr ((rootedCopy G (fun _ => Q) s).mem_supportMask _ _) Iff.rfl).trans ?_
  constructor
  · rintro ⟨h, -⟩
    exact (𝒜.startLaw_pos_iff hP hsub hpos hrefuse hg a).1 h
  · intro h
    refine ⟨(𝒜.startLaw_pos_iff hP hsub hpos hrefuse hg a).2 h, fun S hS => ?_⟩
    change (if S = some (startTarget (fun _ => Q) s a) then 1 else 0) ≠ 0 at hS
    split_ifs at hS with h'
    · subst h'
      exact (isMaskProductive_rootTable_some_iff 𝒜 hP hsub hpos _ _).2 h.2
    · exact absurd rfl hS

include hP hsub hpos in
/-- A production at a copy is kept in the rooted labelled copy, along the support of the conditional
table of `𝒜` at `P` completed by any root row, exactly when it is kept in the product skeleton with
a fresh start, along the transitions of `𝒜`. Here the law `P` of the conditional table is proper,
strictly positive and subcritical. -/
theorem mem_keptProductiveMask_rootTable_some_iff (π : Q → ℝ) (x : Σ _ : V, Q)
    (e : (replicateGraph G fun _ => Q).Production x) :
    e ∈ (rootedCopy G (fun _ => Q) s).keptProductiveMask
        ((rootedCopy G (fun _ => Q) s).supportMask
          (rootTable G (fun _ => Q) s π (𝒜.conditionalTable P))) (some x) ↔
      e ∈ (productStart G Q s).keptProductiveMask (𝒜.constraintKept s) (some x) := by
  refine ((rootedCopy G (fun _ => Q) s).mem_keptProductiveMask _).trans ?_
  refine (and_congr ((rootedCopy G (fun _ => Q) s).mem_supportMask _ _) Iff.rfl).trans ?_
  refine Iff.trans ?_ (𝒜.mem_keptProductiveMask_productStart_some_iff s x e).symm
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨hstep, hchild⟩ := (𝒜.conditionalTable_pos_iff hP hsub hpos x e).1 h
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hstep⟩, hchild⟩
  · rintro ⟨hT, hchild⟩
    refine ⟨(𝒜.conditionalTable_pos_iff hP hsub hpos x e).2
      ⟨(Finset.mem_filter.1 hT).2, hchild⟩, fun S hS => ?_⟩
    cases S with
    | none => exact absurd rfl hS
    | some y =>
      obtain ⟨o, rfl⟩ := (replicateGraph_mult_ne_zero_iff x e y).1 hS
      exact (isMaskProductive_rootTable_some_iff 𝒜 hP hsub hpos π _).2 (hchild o)

include hP hsub hpos hrefuse hg in
/-- The rules of the live part of the conditional table of `𝒜` at `P`, completed by the start law at
`g`, are those of the constrained grammar: a kept production of the support of the table is a kept
production of the product skeleton with a fresh start, and back, the identity on the copies and on
the root. Here the law `P` of the conditional table is proper, strictly positive and subcritical,
the automaton `𝒜` is not refused at the start `s`, and the factor `g` is strictly positive. -/
private theorem mem_keptReachSet_rootTable_iff (R : Option (Σ _ : V, Q)) :
    R ∈ (rootedCopy G (fun _ => Q) s).keptReachSet
        ((rootedCopy G (fun _ => Q) s).supportMask
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P))) none
        (𝒜.isMaskProductive_supportMask_rootTable hP hsub hpos hrefuse hg) ↔
      R ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
        (𝒜.isMaskProductive_of_not_isConstrainRefused hrefuse) := by
  rw [mem_keptReachSet, mem_keptReachSet]
  refine usedReaches_iff_of_prodMaps _ _
    (fun T => match T with
      | none => fun a =>
          ⟨a.1, (𝒜.mem_keptProductiveMask_productStart_none_iff s a.1).2
              ((𝒜.mem_keptProductiveMask_rootTable_none_iff hP hsub hpos hrefuse hg
                a.1).1 a.2)⟩
      | some x => fun e =>
          ⟨e.1, (𝒜.mem_keptProductiveMask_rootTable_some_iff hP hsub hpos _ x e.1).1 e.2⟩)
    (fun T p S => by cases T <;> cases S <;> rfl)
    (fun T => match T with
      | none => fun q =>
          ⟨q.1, (𝒜.mem_keptProductiveMask_rootTable_none_iff hP hsub hpos hrefuse hg
            q.1).2 ((𝒜.mem_keptProductiveMask_productStart_none_iff s _).1 q.2)⟩
      | some x => fun e =>
          ⟨e.1, (𝒜.mem_keptProductiveMask_rootTable_some_iff hP hsub hpos _ x e.1).2 e.2⟩)
    (fun T q S => by cases T <;> cases S <;> rfl) none R

include hP hsub hpos hrefuse hg in
/-- **The live part of the completed conditional table is the constrained grammar**, rule for rule:
an isomorphism of skeletons with starts from the live part of the conditional table of `𝒜` at `P`,
completed at the root by the start law at `g`, onto `G_𝒜` (formed when the automaton `𝒜` is not
refused at `s`), the identity on the copies and on the root, sending a start value of positive start
mass to its accepting state and a production of positive conditional weight to the same production
of the product skeleton. Here the law `P` of the conditional table is proper, strictly positive and
subcritical, and the factor `g` is strictly positive. -/
noncomputable def supportCopySkeletonIso :
    (livePart G (fun _ => Q) s
      (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P))
      (𝒜.isMaskProductive_supportMask_rootTable hP hsub hpos hrefuse hg)).SkeletonIso
      (𝒜.constrainedGrammar s hrefuse)
      (liveStart G (fun _ => Q) s
        (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P))
        (𝒜.isMaskProductive_supportMask_rootTable hP hsub hpos hrefuse hg))
      (𝒜.constrainedStart s hrefuse) where
  ruleEquiv := Equiv.subtypeEquivRight fun R => by
    exact mem_keptReachSet_rootTable_iff 𝒜 hP hsub hpos hrefuse hg R
  ruleEquiv_start := rfl
  productionEquiv
    | ⟨none, _⟩ => Equiv.subtypeEquivRight fun a =>
      (𝒜.mem_keptProductiveMask_rootTable_none_iff hP hsub hpos hrefuse hg a).trans
        (𝒜.mem_keptProductiveMask_productStart_none_iff s a).symm
    | ⟨some x, _⟩ => Equiv.subtypeEquivRight fun e =>
      𝒜.mem_keptProductiveMask_rootTable_some_iff hP hsub hpos _ x e
  mult_eq R p S := by
    obtain ⟨_ | _, _⟩ := R <;> obtain ⟨_ | _, _⟩ := S <;> rfl
  cost_eq R p := by
    obtain ⟨_ | _, _⟩ := R <;> rfl

include hP hsub hpos hrefuse hg in
/-- **The named law of the completed conditional table is the conditional rows with the start row of
the factor**: the named law of the conditional table of `𝒜` at `P`, completed at the root by the
start law at `g`, on its live part is the read, through `supportCopySkeletonIso`, of the rows of
`G_𝒜` whose start row is `q ↦ P_𝒜(s, q)·g(q) / Σ_{q′ accepting} P_𝒜(s, q′)·g(q′)` and whose rows
below the start are the conditional rows. Here the law `P` is proper, strictly positive and
subcritical, `P_𝒜` are its evaluation probabilities, the automaton `𝒜` is not refused at the start
`s`, and the factor `g` is strictly positive. -/
theorem liveRows_conditionalTable_eq :
    liveRows G (fun _ => Q) s
        (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P))
        (𝒜.isMaskProductive_supportMask_rootTable hP hsub hpos hrefuse hg) =
      (𝒜.supportCopySkeletonIso hP hsub hpos hrefuse hg).pullProdFun
        (𝒜.startRowRows s hrefuse P
          (𝒜.rootStateStartRow s P g)) := by
  set π := 𝒜.startLaw s P g with hπdef
  set ω := rootTable G (fun _ => Q) s π (𝒜.conditionalTable P) with hω
  have hC := 𝒜.conditionalTable_nonneg hP
  have hωnn : ∀ x p, 0 ≤ ω x p := rootTable_nonneg G (fun _ => Q) s π
    (𝒜.startLaw_nonneg (P := P) s fun q => (hg q).le) hC
  have hN := 𝒜.sum_evalProb_mul_accepting_pos hP hsub hpos hrefuse fun q _ => hg q
  obtain ⟨hsum, -, -⟩ := 𝒜.liveConditions_startLaw_conditionalTable hP hsub s hg hN
  have hr := 𝒜.isMaskProductive_supportMask_rootTable hP hsub hpos hrefuse hg
  have hsome : ∀ x : Σ _ : V, Q, 0 < 𝒜.evalProb P x.1 x.2 → NamedLaw.treeTotal ω (some x) = 1 :=
    fun x hx => by
      rw [hω, treeTotal_rootTable_some G (fun _ => Q) s π hC x]
      exact 𝒜.treeTotal_conditionalTable hP hsub hx
  have hroot : NamedLaw.treeTotal ω none = 1 := by
    rw [treeTotal_root G (fun _ => Q) s π
      (isWeightTableOn_rootTable G (fun _ => Q) s π hC
        (𝒜.startLaw_nonneg (P := P) s fun q => (hg q).le))]
    have hπ0 := 𝒜.startLaw_nonneg (P := P) s fun q => (hg q).le
    rw [← ENNReal.ofReal_one, ← hsum, ENNReal.ofReal_sum_of_nonneg fun a _ => hπ0 a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases (hπ0 a).lt_or_eq with h | h
    · rw [← hω, hsome _ (𝒜.evalProb_pos_of_startLaw_pos s h).2, mul_one]
    · rw [show π a = 0 from h.symm, ← h, ENNReal.ofReal_zero, zero_mul]
  have hreach : ∀ S : {x // x ∈ (rootedCopy G (fun _ => Q) s).keptReachSet
      ((rootedCopy G (fun _ => Q) s).supportMask ω) none hr},
      NamedLaw.treeTotal ω S.1 = 1 := by
    rintro ⟨_ | x, hx⟩
    · exact hroot
    · refine hsome x (𝒜.evalProb_pos_of_mem_keptReachSet hP hsub hrefuse hpos ?_)
      exact (mem_keptReachSet_rootTable_iff 𝒜 hP hsub hpos hrefuse hg _).1 hx
  have hZ : ∀ S, NamedLaw.treeTotal (liveTable G (fun _ => Q) s ω hr) S = 1 := fun S =>
    (treeTotal_supportTable ω hr S).trans
      (hreach S)
  funext R p
  change (livePart G (fun _ => Q) s ω hr).namedRows (liveTable G (fun _ => Q) s ω hr) R p = _
  rw [NamedLaw.namedRows_apply_treeTotal _
    fun T q => (liveTable_pos G (fun _ => Q) s ω hr T q).le]
  simp only [hZ, one_pow, Finset.prod_const_one, ENNReal.toReal_one, mul_one, div_one]
  obtain ⟨R, hR⟩ := R
  cases R with
  | none =>
    obtain ⟨a, ha⟩ := p
    have hacc := ((𝒜.mem_keptProductiveMask_rootTable_none_iff hP hsub hpos hrefuse hg
      a).1 ha).1
    change 𝒜.startLaw s P g a = 𝒜.rootStateStartRow s P g a
    exact if_pos hacc
  | some x =>
    obtain ⟨e, he⟩ := p
    change 𝒜.conditionalTable P x e = P x.1 e.1 *
      (∏ y : Σ S, Fin (G.mult x.1 e.1 S), 𝒜.evalProb P y.1 (e.2 y)) / 𝒜.evalProb P x.1 x.2
    unfold conditionalTable
    rw [if_pos ((𝒜.conditionalTable_pos_iff hP hsub hpos x e).1
      (((rootedCopy G (fun _ => Q) s).mem_supportMask _ _).1
        (((rootedCopy G (fun _ => Q) s).mem_keptProductiveMask _).1 he).1)).1]

end Law

end Automaton

/-- **The live part of the conditional table at the factor `1` is `G_𝒜`, and its door share vector
is the conditional share vector read on it.** Let `G` be admissible with start `s` at the charge
`γ`, `m` a share vector, and `𝒜` an automaton not refused at `s`. An isomorphism of skeletons with
starts carries the live part of the conditional table at `G.chart γ m`, completed at the root by the
start law at the factor `1`, onto `G_𝒜` (the constrained grammar, formed as `𝒜` is not refused);
through it the named law of the table is the conditional rows; and at every positive charge `γ′` of
`G_𝒜`, the chart's read-off at `γ′` of the conditional rows, read on the live part, is a share
vector whose pricing at the read charge is the named law of the table. -/
theorem conditional_liveRows_skeletonIso (G : Skeleton V) (s : V)
    (𝒜 : G.TreeAutomaton Q) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    ∃ hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((rootedCopy G (fun _ => Q) s).supportMask
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m)))) none,
    ∃ e : (livePart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m))) hr).SkeletonIso
          (𝒜.constrainedGrammar s hrefuse)
        (liveStart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m))) hr)
        (𝒜.constrainedStart s hrefuse),
      liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m))) hr =
        e.pullProdFun (𝒜.conditionalRows s hrefuse
          (G.chart γ m)) ∧
      ∀ γ' : (𝒜.constrainedGrammar s hrefuse).ProdFun,
        (𝒜.constrainedGrammar s
            hrefuse).IsPositiveCharge γ' →
        (livePart G (fun _ => Q) s
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
              (𝒜.conditionalTable (G.chart γ m))) hr).IsShareVector
          (e.pullProdFun ((𝒜.constrainedGrammar s
            hrefuse).chartInv γ'
            (𝒜.conditionalRows s hrefuse
              (G.chart γ m)))) ∧
        (livePart G (fun _ => Q) s
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
              (𝒜.conditionalTable (G.chart γ m))) hr).chart (e.pullProdFun γ')
          (e.pullProdFun ((𝒜.constrainedGrammar s
            hrefuse).chartInv γ'
            (𝒜.conditionalRows s hrefuse
              (G.chart γ m)))) =
        liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m))) hr := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have hrows := 𝒜.liveRows_conditionalTable_eq hP hsub hpos hrefuse (g := fun _ => 1)
    fun _ => one_pos
  rw [startRowRows_rootStateStartRow_one] at hrows
  refine ⟨𝒜.isMaskProductive_supportMask_rootTable hP hsub hpos hrefuse
    (g := fun _ => 1) fun _ => one_pos, _, hrows, fun γ' hγ' => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hshares⟩ := 𝒜.conditional_law_theory s γ m hadm hm hrefuse
  obtain ⟨hsv, hchart, -⟩ := hshares γ' hγ'
  refine ⟨SkeletonIso.isShareVector_comp _ hsv, ?_⟩
  exact (SkeletonIso.chart_pullProdFun _ _ _).trans ((congrArg _ hchart).trans hrows.symm)

end TreeAutomaton

end Skeleton

end PricedGrammars
