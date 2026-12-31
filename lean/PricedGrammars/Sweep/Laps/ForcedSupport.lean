/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# The support of the forced law

Fix a grammar `G`, a setting of the decorated skeleton (`Laps.DecoratedSkeleton`: a minimum
`L_C` and a positive width per cyclic component `C`, and a switch) and a start `s`. This file names,
from the structure of a derivation of `G` alone, the set of derivations the forced law
(`Laps.DecoratedSkeleton.forcedLaw`) can produce, and proves that for a proper, strictly positive,
subcritical law `P` the forced law is positive exactly there.

Read on a plain derivation, a *forced stay* is a node of an exit rule (`Laps.IsCyclicExitRule`: a
rule of a cyclic component that offers an exit) at which the derivation stays in the component — the
kind of step the forced law forces while a count is owed. The largest number of forced stays along a
path that stays in the component of its first node is `Laps.maxForcedStays`. The *support*
`Laps.DecoratedSkeleton.forcedSupport σ s` is the set of derivations from `s` in which

* every entry into a cyclic component `C` — the start when `s` is cyclic, and every child occurrence
  whose rule is cyclic and lies outside its parent's component — has an in-component path from it
  with at least `L_C` forced stays; and
* when the switch is on, `s` is acyclic and some cyclic component is reachable from `s`, some node
  applies a production of a rule of a cyclic component (the derivation enters some cyclic
  component).

## Main definitions

* `Laps.maxForcedStays` — the largest number of forced stays along an in-component path from the
  root of a derivation.
* `Laps.VisitsCyclic` — some node of the derivation lies in a cyclic component.
* `Laps.DecoratedSkeleton.EntriesMeet` — every entry below the root meets its component's minimum.
* `Laps.DecoratedSkeleton.Admits` — the derivation meets the conditions a root label imposes.
* `Laps.DecoratedSkeleton.entryLabel` — the bottom label of a rule's entry window.
* `Laps.DecoratedSkeleton.forcedSupport` — the support of the forced law, defined structurally.

## Main results

* `Laps.DecoratedSkeleton.mem_forcedSupport_iff` — membership in the support, unfolded.
* `Laps.DecoratedSkeleton.admits_node_of_allowed`,
  `Laps.DecoratedSkeleton.exists_allowed_of_admits_node` — at a node, the derivation admits a root
  label exactly when some child labels make the production allowed and every child admits its
  label.
* `Laps.DecoratedSkeleton.decorationMass_pos_iff` — for a strictly positive `P`, the decoration
  sum of a derivation at a root label is positive exactly when the derivation admits the label.
* `Laps.DecoratedSkeleton.forcedLaw_singleton_pos_iff` — for a proper, strictly positive,
  subcritical `P`, the forced law gives a derivation positive mass exactly when it lies in the
  support; `Laps.DecoratedSkeleton.forcedLaw_singleton_eq_zero_iff` — and zero mass exactly off it.
* `Laps.DecoratedSkeleton.forcedLaw_singleton_ne_zero` — at the pricing output of an admissible
  grammar at a share vector and a setting `σ`: for every statistic `φ ≥ 0` vanishing off the
  forced support, the forced law charges every `τ` with `φ(τ)·P{τ} ≠ 0` (the domination hypothesis
  of the importance identity).
* `Laps.DecoratedSkeleton.entriesMeet_of_isAcyclicBelow` — from a rule with nothing cyclic in
  its down-closure, every derivation meets every entry minimum (all entries are vacuous).
* `Laps.exists_isStay_of_not_isAcyclicComponent`,
  `Laps.not_isAcyclicComponent_of_mem_component`, `Laps.isAcyclicBelow_of_mult_ne_zero`,
  `Laps.not_isAcyclicBelow_of_visitsCyclic` — component facts the characterisation reads.

## Modeling decisions

* **The support is read off the derivation, not off the law.** `forcedSupport` names counts of
  forced stays along in-component paths and compares them with the minima; it never mentions `P` or
  the forced law, so `forcedLaw_singleton_pos_iff` is a theorem, not a definition.
* **Forced stays along a path.** A path from an entry follows child occurrences in the entry's
  component; each node on it whose rule is an exit rule and has its successor on the path (so
  applies a stay) counts one forced stay. The labelled generator gives the entry a count `ℓ ≥ L_C`,
  lowers it by one at each forced stay of the continuation and passes it unchanged at an exit-free
  rule, and a node with a positive count at an exit rule must stay; so a decoration exists from the
  entry exactly when some in-component path carries at least `L_C` forced stays (taking `ℓ = L_C`;
  the least count of the window works once any count in it does, and every other in-component child
  may draw `0`).
* **Entries.** A child occurrence is an entry when its rule is cyclic and lies outside its
  parent's component; its condition reads the minimum of its own component
  (`DecoratedSkeleton.entryMin`). The
  width of the window plays no role in the support: the bottom of the window is always
  admissible when any count is.
* **Derivations that enter no cyclic component.** With the switch on and an acyclic start from which
  a cyclic component is reachable, the reach bit must be handed down to a cyclic node; this happens
  exactly when some node of the derivation lies in a cyclic component (`VisitsCyclic`). With the
  switch off, at a cyclic start, or when no cyclic component is reachable from the start, the clause
  is vacuous.
* **Root labels.** `Admits τ v` is the per-label condition: at a cyclic root the count `v.1` is
  at most `maxForcedStays τ`; at an acyclic root carrying the bit, with a cyclic component
  reachable, the derivation visits a cyclic component; and in all cases every entry below meets its
  minimum. The inert component of a label (the bit at a cyclic rule, the count at an acyclic one) is
  ignored, as the rows ignore it.

## Scope

The positivity statements need `P` strictly positive (for the characterisation of the decoration
sums) and proper and subcritical (for the identification of the forced point mass with the
decoration sums). Nothing here computes or bounds the forced mass on the support, and only
`Laps.DecoratedSkeleton.forcedLaw_singleton_ne_zero` reads a charge and a share vector. The support
is stated for a fixed setting; how a sequence of settings is chosen is not treated.

## Tags

forced law, support, forced stay, entry, cyclic component, decorated skeleton
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Component facts -/

/-- A rule of a cyclic component has a stay. -/
theorem exists_isStay_of_not_isAcyclicComponent {R : V} (hR : ¬ IsAcyclicComponent G R) :
    ∃ p : G.Production R, IsStay G R p := by
  by_cases hself : Refs G R R
  · obtain ⟨p, hp⟩ := hself
    exact ⟨p, R, mem_component_self G R, hp⟩
  · obtain ⟨S, hS, hSR⟩ : ∃ S ∈ component G R, S ≠ R := by
      by_contra hcon
      push Not at hcon
      exact hR ⟨Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self G R, hcon⟩, hself⟩
    obtain ⟨hRS, hSR'⟩ := ((mem_component_iff G R S).1 hS).resolve_left hSR
    obtain ⟨T, ⟨p, hp⟩, hTS⟩ := Relation.TransGen.head'_iff.1 hRS
    exact ⟨p, T, (mem_component_iff G R T).2
      (Or.inr ⟨Relation.TransGen.single ⟨p, hp⟩, Relation.TransGen.trans_right hTS hSR'⟩), hp⟩

/-- A member of a cyclic component is cyclic. -/
theorem not_isAcyclicComponent_of_mem_component {R S : V} (hR : ¬ IsAcyclicComponent G R)
    (hS : S ∈ component G R) : ¬ IsAcyclicComponent G S := by
  intro hS'
  have h := component_eq_of_mem G hS
  rw [hS'.1] at h
  have hRS : R = S := Finset.mem_singleton.1 (h ▸ mem_component_self G R)
  exact hR (hRS ▸ hS')

/-- Below a rule that is acyclic below, every child is acyclic below. -/
theorem isAcyclicBelow_of_mult_ne_zero {R S : V} {p : G.Production R} (hR : IsAcyclicBelow G R)
    (h : G.mult R p S ≠ 0) : IsAcyclicBelow G S := fun T hT =>
  hR T (downClosure_subset_of_mem G ((mem_downClosure G R S).2
    (Or.inr (reach_of_mult_ne_zero G p h))) hT)

/-! ### Forced stays and visits, read on a derivation -/

open Classical in
/-- **The largest number of forced stays along an in-component path** from the root of a derivation:
over the paths that follow child occurrences in the root's component, the number of nodes of a rule
with an exit that have their successor on the path. `0` when the root has no in-component child. -/
noncomputable def maxForcedStays : ∀ {R : V}, G.Derivation R → ℕ
  | R, .node p ch => Finset.univ.sup fun o : (Σ S, Fin (G.mult R p S)) =>
      if o.1 ∈ component G R then maxForcedStays (ch o.1 o.2) + (if HasExit G R then 1 else 0) else
          0

open Classical in
/-- The largest number of forced stays at a node is at least that of each of its in-component
children, plus one when the node's rule has an exit. -/
theorem le_maxForcedStays_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) {o : Σ S, Fin (G.mult R p S)}
    (ho : o.1 ∈ component G R) :
    maxForcedStays (ch o.1 o.2) + (if HasExit G R then 1 else 0) ≤
      maxForcedStays (Derivation.node p ch) := by
  have h := Finset.le_sup (f := fun o : (Σ S, Fin (G.mult R p S)) =>
    if o.1 ∈ component G R then maxForcedStays (ch o.1 o.2) + (if HasExit G R then 1 else 0) else 0)
    (Finset.mem_univ o)
  simp only [if_pos ho] at h
  exact h

open Classical in
/-- When the largest number of forced stays at a node is at least `k > 0`, some in-component child's
largest number, plus one if the node's rule has an exit, is at least `k`. -/
theorem exists_of_le_maxForcedStays_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) {k : ℕ} (hk : 0 < k)
    (h : k ≤ maxForcedStays (Derivation.node p ch)) :
    ∃ o : Σ S, Fin (G.mult R p S), o.1 ∈ component G R ∧
      k ≤ maxForcedStays (ch o.1 o.2) + (if HasExit G R then 1 else 0) := by
  simp only [maxForcedStays] at h
  obtain ⟨o, -, ho⟩ := (Finset.le_sup_iff hk).mp h
  by_cases hin : o.1 ∈ component G R
  · rw [if_pos hin] at ho
    exact ⟨o, hin, ho⟩
  · rw [if_neg hin] at ho
    omega

/-- **A derivation visits a cyclic component** when some node of it lies in a cyclic component. -/
def VisitsCyclic : ∀ {R : V}, G.Derivation R → Prop
  | R, .node p ch => ¬ IsAcyclicComponent G R ∨
      ∃ o : (Σ S, Fin (G.mult R p S)), VisitsCyclic (ch o.1 o.2)

theorem visitsCyclic_of_not_isAcyclicComponent {R : V} (τ : G.Derivation R)
    (hR : ¬ IsAcyclicComponent G R) : VisitsCyclic τ := by
  cases τ with
  | node p ch => exact Or.inl hR

/-- A derivation that visits a cyclic component starts from a rule that reaches one. -/
theorem not_isAcyclicBelow_of_visitsCyclic :
    ∀ {R : V} (τ : G.Derivation R), VisitsCyclic τ → ¬ IsAcyclicBelow G R
  | R, .node p ch, h, hb => by
      rcases h with h | ⟨o, ho⟩
      · exact h (hb R ((mem_downClosure G R R).2 (Or.inl rfl)))
      · exact not_isAcyclicBelow_of_visitsCyclic (ch o.1 o.2) ho
          (isAcyclicBelow_of_mult_ne_zero hb (Fin.pos o.2).ne')

namespace DecoratedSkeleton

variable (σ : DecoratedSkeleton G)

/-! ### The support -/

/-- **Every entry below the root meets its minimum**: at every node, every child occurrence
whose rule is cyclic and outside the node's component has an in-component path with at least the
minimum of its component in forced stays. -/
def EntriesMeet : ∀ {R : V}, G.Derivation R → Prop
  | R, .node p ch => ∀ o : (Σ S, Fin (G.mult R p S)),
      (o.1 ∉ component G R → ¬ IsAcyclicComponent G o.1 → σ.entryMin o.1 ≤ maxForcedStays (ch o.1
          o.2))
          ∧
        EntriesMeet (ch o.1 o.2)

/-- **A derivation admits a root label** `v`: every entry below meets its minimum; at a cyclic
root the count of `v` is at most the largest number of forced stays along an in-component path; at
an acyclic root carrying the reach bit, from which a cyclic component is reachable, the derivation
visits a cyclic component. -/
def Admits {R : V} (τ : G.Derivation R) (v : σ.Label) : Prop :=
  σ.EntriesMeet τ ∧ (¬ IsAcyclicComponent G R → (v.1 : ℕ) ≤ maxForcedStays τ) ∧
    (IsAcyclicComponent G R → v.2 = true → ¬ IsAcyclicBelow G R → VisitsCyclic τ)

/-- **The support of the forced law** at a start `s`: the derivations from `s` in which every entry
into a cyclic component `C` (the start included, when it is cyclic) has an in-component path with at
least `L_C` forced stays, `L_C` the minimum of `C`, and which, when the switch is on, the start is
acyclic and a cyclic component is reachable from it, visit a cyclic component. -/
def forcedSupport (s : V) : Set (G.Derivation s) :=
  {τ | σ.EntriesMeet τ ∧ (¬ IsAcyclicComponent G s → σ.entryMin s ≤ maxForcedStays τ) ∧
    (σ.switch = true → IsAcyclicComponent G s → ¬ IsAcyclicBelow G s → VisitsCyclic τ)}

/-- **Membership in the support of the forced law, unfolded**: a derivation `τ` from `s` lies in
`forcedSupport σ s` exactly when every entry below the root meets its minimum; when `s` is cyclic,
`τ` has an in-component path from the root with at least as many forced stays as the minimum of the
component of `s`; and, when the switch is on, `s` is acyclic and a cyclic component is reachable
from `s`, `τ` visits a cyclic component. -/
theorem mem_forcedSupport_iff {s : V} (τ : G.Derivation s) :
    τ ∈ σ.forcedSupport s ↔ σ.EntriesMeet τ ∧
      (¬ IsAcyclicComponent G s → σ.entryMin s ≤ maxForcedStays τ) ∧
      (σ.switch = true → IsAcyclicComponent G s → ¬ IsAcyclicBelow G s → VisitsCyclic τ) :=
  Iff.rfl

/-- **The bottom label of the entry window of a rule `S`**: the window's least count `σ.entryMin S`,
with the bit off. -/
noncomputable def entryLabel (S : V) : σ.Label :=
  (⟨σ.entryMin S, by
    have := σ.entryMin_add_entryWidth_le S
    have := σ.entryWidth_pos S
    omega⟩, false)

theorem entryFactor_entryLabel_ne_zero (S : V) : σ.entryFactor S (σ.entryLabel S) ≠ 0 := by
  rw [entryFactor, labelWindow_ne_zero_iff]
  have := σ.entryWidth_pos S
  refine ⟨rfl, le_rfl, ?_⟩
  simp only [entryLabel]
  omega

/-! ### The kept set and the designations -/

variable {σ}

theorem mem_keptSet_of_mem {R : V} {j : σ.Label} {p : G.Production R}
    (h : p ∈ σ.keptCandidates R j) : p ∈ σ.keptSet R j := by
  rw [keptSet_eq_ite_keptCandidates]
  rw [if_pos ⟨p, h⟩]
  exact h

theorem mem_keptSet_of_not_nonempty {R : V} {j : σ.Label}
    (h : ¬ (σ.keptCandidates R j).Nonempty) (p : G.Production R) : p ∈ σ.keptSet R j := by
  rw [keptSet_eq_ite_keptCandidates]
  rw [if_neg h]
  exact Finset.mem_univ p

theorem none_mem_designations_of {R : V} {j : σ.Label} {p : G.Production R}
    (h : ∀ o : Σ S, Fin (G.mult R p S), ¬ σ.IsDesignable R j o) :
    none ∈ σ.designations R j p := by
  classical
  unfold designations
  rw [if_neg]
  · exact Finset.mem_singleton_self _
  · rintro ⟨o, ho⟩
    exact h o (Finset.mem_filter.1 ho).2

/-! ### Admitting a label, node by node -/

/-- **From a decoration to the conditions**: if some child labels make the production allowed at
the root label and every child admits its label, the node admits the root label. -/
theorem admits_node_of_allowed {R : V} {v : σ.Label} {p : G.Production R}
    {ch : ∀ S, Fin (G.mult R p S) → G.Derivation S} {c : ValueTuple G (fun _ => σ.Label) p}
    (hc : σ.Allowed ⟨R, v⟩ ⟨p, c⟩)
    (hch : ∀ o : Σ S, Fin (G.mult R p S), σ.Admits (ch o.1 o.2) (c o)) :
    σ.Admits (Derivation.node p ch) v := by
  classical
  obtain ⟨hk, d, hd, hne⟩ := hc
  refine ⟨fun o => ⟨fun hout hcyc => ?_, (hch o).1⟩, fun hR => ?_, fun hR hb hbelow => ?_⟩
  · have h := hne o
    have hwin : σ.entryFactor o.1 (c o) ≠ 0 := by
      unfold occFactor at h
      by_cases hR : IsAcyclicComponent G R
      · rwa [if_pos hR, if_neg (fun h' => hcyc h'.2)] at h
      · rwa [if_neg hR, if_neg hout] at h
    rw [entryFactor, labelWindow_ne_zero_iff] at hwin
    exact hwin.2.1.trans ((hch o).2.1 hcyc)
  · by_cases hj : (v.1 : ℕ) = 0
    · rw [hj]
      exact Nat.zero_le _
    have hstay : IsStay G R p := by
      by_cases hex : HasExit G R
      · by_cases hne' : (σ.keptCandidates R v).Nonempty
        · have hp : p ∈ σ.keptCandidates R v := by
            rw [keptSet_eq_ite_keptCandidates] at hk
            rwa [if_pos hne'] at hk
          unfold keptCandidates at hp
          rw [if_pos ⟨hR, hj, hex⟩] at hp
          exact (Finset.mem_filter.1 hp).2
        · exfalso
          obtain ⟨q, hq⟩ := exists_isStay_of_not_isAcyclicComponent hR
          refine hne' ⟨q, ?_⟩
          unfold keptCandidates
          rw [if_pos ⟨hR, hj, hex⟩]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩
      · by_contra hp
        exact hex ⟨p, hp⟩
    obtain ⟨S, hS, hm⟩ := hstay
    obtain ⟨o, ho, hco⟩ := exists_continuation_of_allowed (σ := σ) (e := ⟨p, c⟩)
      ⟨hk, d, hd, hne⟩ hR hj (o₀ := ⟨S, ⟨0, Nat.pos_of_ne_zero hm⟩⟩) hS
    have h1 := (hch o).2.1 (not_isAcyclicComponent_of_mem_component hR ho)
    have h2 := le_maxForcedStays_node p ch ho
    dsimp only at hco
    rw [hco] at h1
    unfold target at h1
    split_ifs at h1 h2 <;> omega
  · right
    rcases d with _ | o
    · exfalso
      have hnd := σ.none_mem_designations hd
      have hcand : (σ.keptCandidates R v).Nonempty := by
        obtain ⟨q, S, hm, hS⟩ := Laps.exists_child_not_isAcyclicBelow _ hbelow
        refine ⟨q, ?_⟩
        unfold keptCandidates
        rw [if_neg (fun h => h.1 hR), if_pos ⟨hR, hb⟩]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ q, S, hm, hS⟩
      have hp : p ∈ σ.keptCandidates R v := by
        rw [keptSet_eq_ite_keptCandidates] at hk
        rwa [if_pos hcand] at hk
      unfold keptCandidates at hp
      rw [if_neg (fun h => h.1 hR), if_pos ⟨hR, hb⟩] at hp
      obtain ⟨S, hm, hS⟩ := (Finset.mem_filter.1 hp).2
      exact hnd ⟨S, ⟨0, Nat.pos_of_ne_zero hm⟩⟩ (Or.inl ⟨hR, hb, hS⟩)
    · have hob : ¬ IsAcyclicBelow G o.1 := by
        rcases σ.mem_designations_some.1 hd with h | h
        · exact h.2.2
        · exact absurd hR h.1
      refine ⟨o, ?_⟩
      by_cases hoa : IsAcyclicComponent G o.1
      · have h := hne o
        unfold occFactor at h
        rw [if_pos hR, if_pos ⟨rfl, hoa⟩, labelWindow_ne_zero_iff] at h
        exact (hch o).2.2 hoa h.1 hob
      · exact visitsCyclic_of_not_isAcyclicComponent _ hoa

/-- **From the conditions to a decoration**: if a node admits a root label, some child labels
make its production allowed at that label with every child admitting its label. -/
theorem exists_allowed_of_admits_node {R : V} {v : σ.Label} {p : G.Production R}
    {ch : ∀ S, Fin (G.mult R p S) → G.Derivation S}
    (h : σ.Admits (Derivation.node p ch) v) :
    ∃ c : ValueTuple G (fun _ => σ.Label) p, σ.Allowed ⟨R, v⟩ ⟨p, c⟩ ∧
      ∀ o : Σ S, Fin (G.mult R p S), σ.Admits (ch o.1 o.2) (c o) := by
  classical
  obtain ⟨hE, hcnt, hbit⟩ := h
  have hadmE : ∀ o : Σ S, Fin (G.mult R p S), (o.1 ∈ component G R → IsAcyclicComponent G o.1) →
      σ.Admits (ch o.1 o.2) (σ.entryLabel o.1) := fun o ho =>
    ⟨(hE o).2, fun hc => (hE o).1 (fun hin => hc (ho hin)) hc,
      fun _ hb => by simp [entryLabel] at hb⟩
  have hadm0 : ∀ o : Σ S, Fin (G.mult R p S),
      σ.Admits (ch o.1 o.2) ((0 : Fin (σ.bound + 1)), false) := fun o =>
    ⟨(hE o).2, fun _ => by simp, fun _ hb => by simp at hb⟩
  by_cases hR : IsAcyclicComponent G R
  · have hacyc : ∀ o : Σ S, Fin (G.mult R p S), o.1 ∈ component G R → IsAcyclicComponent G o.1 :=
      fun o hin => by
        have : o.1 = R := by rw [hR.1] at hin; exact Finset.mem_singleton.1 hin
        rw [this]
        exact hR
    by_cases hb : v.2 = true ∧ ¬ IsAcyclicBelow G R
    · obtain ⟨o', ho'⟩ := (hbit hR hb.1 hb.2).resolve_left (not_not.2 hR)
      have hob := not_isAcyclicBelow_of_visitsCyclic _ ho'
      refine ⟨fun o => if o = o' ∧ IsAcyclicComponent G o.1 then ((0 : Fin (σ.bound + 1)), true)
        else σ.entryLabel o.1, ⟨?_, some o', ?_, fun o => ?_⟩, fun o => ?_⟩
      · apply mem_keptSet_of_mem
        unfold keptCandidates
        rw [if_neg (fun h => h.1 hR), if_pos ⟨hR, hb.1⟩]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, o'.1, (Fin.pos o'.2).ne', hob⟩
      · exact σ.mem_designations_some.2 (Or.inl ⟨hR, hb.1, hob⟩)
      · unfold occFactor
        dsimp only
        rw [if_pos hR]
        by_cases ho : o = o' ∧ IsAcyclicComponent G o.1
        · rw [if_pos ⟨by rw [ho.1], ho.2⟩, if_pos ho, labelWindow_ne_zero_iff]
          simp
        · rw [if_neg (fun h => ho ⟨(Option.some_inj.1 h.1).symm, h.2⟩), if_neg ho]
          exact σ.entryFactor_entryLabel_ne_zero _
      · by_cases ho : o = o' ∧ IsAcyclicComponent G o.1
        · simp only [if_pos ho]
          obtain ⟨rfl, hoa⟩ := ho
          exact ⟨(hE o).2, fun h => absurd hoa h, fun _ _ _ => ho'⟩
        · simp only [if_neg ho]
          exact hadmE o (hacyc o)
    · have hk : p ∈ σ.keptSet R v := by
        by_cases hv : v.2 = true
        · have hab : IsAcyclicBelow G R := by
            by_contra h'
            exact hb ⟨hv, h'⟩
          refine mem_keptSet_of_not_nonempty (fun ⟨q, hq⟩ => ?_) p
          unfold keptCandidates at hq
          rw [if_neg (fun h => h.1 hR), if_pos ⟨hR, hv⟩] at hq
          obtain ⟨S, hm, hS⟩ := (Finset.mem_filter.1 hq).2
          exact hS (isAcyclicBelow_of_mult_ne_zero hab hm)
        · apply mem_keptSet_of_mem
          unfold keptCandidates
          rw [if_neg (fun h => h.1 hR), if_neg (fun h => hv h.2)]
          exact Finset.mem_univ p
      refine ⟨fun o => σ.entryLabel o.1, ⟨hk, none, ?_, fun o => ?_⟩, fun o => hadmE o (hacyc o)⟩
      · refine none_mem_designations_of fun o => ?_
        rintro (⟨-, hv, hS⟩ | ⟨h, -⟩)
        · exact hb ⟨hv, fun hRb => hS (isAcyclicBelow_of_mult_ne_zero hRb (Fin.pos o.2).ne')⟩
        · exact h hR
      · unfold occFactor
        dsimp only
        rw [if_pos hR, if_neg (fun h => by simp at h)]
        exact σ.entryFactor_entryLabel_ne_zero _
  · have hnot : ∀ o : Σ S, Fin (G.mult R p S), o.1 ∉ component G R →
        o.1 ∈ component G R → IsAcyclicComponent G o.1 := fun _ h h' => absurd h' h
    by_cases hj : (v.1 : ℕ) = 0
    · refine ⟨fun o => if o.1 ∈ component G R then ((0 : Fin (σ.bound + 1)), false)
        else σ.entryLabel o.1, ⟨?_, none, ?_, fun o => ?_⟩, fun o => ?_⟩
      · apply mem_keptSet_of_mem
        unfold keptCandidates
        rw [if_neg (fun h => h.2.1 hj), if_neg (fun h => hR h.1)]
        exact Finset.mem_univ p
      · refine none_mem_designations_of fun o => ?_
        rintro (⟨h, -⟩ | ⟨-, h, -⟩)
        · exact hR h
        · exact h hj
      · unfold occFactor
        dsimp only
        rw [if_neg hR]
        by_cases ho : o.1 ∈ component G R
        · rw [if_pos ho, if_pos hj]
          simp only [if_pos ho]
          rw [labelWindow_ne_zero_iff]
          simp
        · rw [if_neg ho]
          simp only [if_neg ho]
          exact σ.entryFactor_entryLabel_ne_zero _
      · by_cases ho : o.1 ∈ component G R
        · simp only [if_pos ho]
          exact hadm0 o
        · simp only [if_neg ho]
          exact hadmE o (hnot o ho)
    · obtain ⟨o', ho', hle⟩ :=
        exists_of_le_maxForcedStays_node p ch (Nat.pos_of_ne_zero hj) (hcnt hR)
      refine ⟨fun o => if o = o' then σ.targetLabel R v
        else if o.1 ∈ component G R then ((0 : Fin (σ.bound + 1)), false) else σ.entryLabel o.1,
        ⟨?_, some o', ?_, fun o => ?_⟩, fun o => ?_⟩
      · apply mem_keptSet_of_mem
        unfold keptCandidates
        split_ifs with h1 h2
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ p, o'.1, ho', (Fin.pos o'.2).ne'⟩
        · exact absurd h2.1 hR
        · exact Finset.mem_univ p
      · exact σ.mem_designations_some.2 (Or.inr ⟨hR, hj, ho'⟩)
      · unfold occFactor
        dsimp only
        rw [if_neg hR]
        by_cases hoo : o = o'
        · have ho : o.1 ∈ component G R := hoo ▸ ho'
          rw [if_pos ho, if_neg hj, if_pos (by rw [hoo])]
          simp only [if_pos hoo]
          rw [labelWindow_ne_zero_iff]
          simp [targetLabel]
        · have hsome : ¬ (some o' = some o) := fun h => hoo (Option.some_inj.1 h).symm
          simp only [if_neg hoo]
          by_cases ho : o.1 ∈ component G R
          · rw [if_pos ho, if_neg hj, if_neg hsome, labelWindow_ne_zero_iff]
            simp only [if_pos ho]
            simp only [Fin.val_zero, le_refl, true_and]
            omega
          · rw [if_neg ho]
            simp only [if_neg ho]
            exact σ.entryFactor_entryLabel_ne_zero _
      · by_cases hoo : o = o'
        · subst hoo
          simp only [if_true]
          refine ⟨(hE o).2, fun _ => ?_, fun h => absurd h (not_isAcyclicComponent_of_mem_component
              hR ho')⟩
          simp only [targetLabel, target]
          split_ifs at hle ⊢ <;> omega
        · simp only [if_neg hoo]
          by_cases ho : o.1 ∈ component G R
          · simp only [if_pos ho]
            exact hadm0 o
          · simp only [if_neg ho]
            exact hadmE o (hnot o ho)

/-! ### Positivity of the decoration sums and of the forced law -/

variable {P : G.ProdFun}

/-- **A decoration sum is positive exactly when the derivation admits the root label**, for a
strictly positive law `P`. -/
theorem decorationMass_pos_iff (hP : G.IsPositiveLaw P) {R : V} (τ : G.Derivation R)
    (v : σ.Label) : 0 < σ.decorationMass P τ v ↔ σ.Admits τ v := by
  have hP0 : ∀ R p, 0 ≤ P R p := fun R p => (hP R p).le
  induction τ generalizing v with
  | node p ch ih =>
    simp only [decorationMass]
    refine (Finset.sum_pos_iff_of_nonneg fun c _ => mul_nonneg (rows_nonneg hP0 _ _)
      (Finset.prod_nonneg fun o _ => decorationMass_nonneg hP0 _ _)).trans ?_
    constructor
    · rintro ⟨c, -, hc⟩
      have hprod := pos_of_mul_pos_right hc (rows_nonneg hP0 _ _)
      have hr := pos_of_mul_pos_left hc (Finset.prod_nonneg fun o _ =>
        decorationMass_nonneg hP0 _ _)
      refine admits_node_of_allowed ((rows_pos_iff hP _ _).1 hr) fun o => (ih o.1 o.2 (c o)).1 ?_
      exact lt_of_le_of_ne (decorationMass_nonneg hP0 _ _)
        (Finset.prod_ne_zero_iff.1 hprod.ne' o (Finset.mem_univ o)).symm
    · intro h
      obtain ⟨c, hc, hch⟩ := exists_allowed_of_admits_node h
      exact ⟨c, Finset.mem_univ _, mul_pos ((rows_pos_iff hP _ _).2 hc)
        (Finset.prod_pos fun o _ => (ih o.1 o.2 (c o)).2 (hch o))⟩

/-- **The forced law is positive exactly on its support**: for a proper, strictly positive,
subcritical law `P`, a derivation from `s` has positive forced mass exactly when it lies in
`forcedSupport σ s`. -/
theorem forcedLaw_singleton_pos_iff (hPp : G.IsProperLaw P) (hP : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} (τ : G.Derivation s) :
    0 < σ.forcedLaw P hPp s {τ} ↔ τ ∈ σ.forcedSupport s := by
  rw [forcedLaw_singleton_eq_decorationMass hPp hPsub, Finset.sum_pos_iff]
  simp only [Finset.mem_univ, true_and, ENNReal.mul_pos_iff, ENNReal.ofReal_pos,
    σ.decorationMass_pos_iff hP]
  constructor
  · rintro ⟨v, hw, hE, hc, hb⟩
    refine ⟨hE, fun hs => ?_, fun hsw hs hbelow => hb hs ?_ hbelow⟩
    · have hne : σ.entryFactor s v ≠ 0 := by
        unfold startLaw at hw
        rw [if_neg hs] at hw
        exact hw.ne'
      rw [entryFactor, labelWindow_ne_zero_iff] at hne
      exact hne.2.1.trans (hc hs)
    · unfold startLaw at hw
      rw [if_pos hs] at hw
      rw [(labelWindow_ne_zero_iff _ _ _ _).1 hw.ne' |>.1, hsw]
  · rintro ⟨hE, hc, hb⟩
    by_cases hs : IsAcyclicComponent G s
    · refine ⟨((0 : Fin (σ.bound + 1)), σ.switch), ?_, hE, fun h => absurd hs h,
        fun _ hsw hbelow => hb hsw hs hbelow⟩
      unfold startLaw
      rw [if_pos hs]
      refine lt_of_le_of_ne (labelWindow_nonneg _ _ _ _) (Ne.symm ?_)
      rw [labelWindow_ne_zero_iff]
      simp
    · refine ⟨σ.entryLabel s, ?_, hE, fun _ => hc hs, fun h => absurd h hs⟩
      unfold startLaw
      rw [if_neg hs]
      exact lt_of_le_of_ne (labelWindow_nonneg _ _ _ _)
        (σ.entryFactor_entryLabel_ne_zero s).symm

/-- **The forced law vanishes exactly off its support**: for a proper, strictly positive,
subcritical law `P`. -/
theorem forcedLaw_singleton_eq_zero_iff (hPp : G.IsProperLaw P) (hP : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} (τ : G.Derivation s) :
    σ.forcedLaw P hPp s {τ} = 0 ↔ τ ∉ σ.forcedSupport s := by
  rw [← σ.forcedLaw_singleton_pos_iff hPp hP hPsub τ, not_lt, nonpos_iff_eq_zero]

/-- **Nothing cyclic below, nothing to meet**: from a rule acyclic below, every derivation meets
the minimum of every entry, since no rule it reaches is cyclic. -/
theorem entriesMeet_of_isAcyclicBelow (σ : DecoratedSkeleton G) :
    ∀ {R : V}, IsAcyclicBelow G R → ∀ τ : G.Derivation R, σ.EntriesMeet τ
  | R, hR, .node p ch => fun o => by
      have hS : IsAcyclicBelow G o.1 :=
        isAcyclicBelow_of_mult_ne_zero hR (Fin.pos o.2).ne'
      exact ⟨fun _ h => absurd (hS o.1 ((mem_downClosure G _ _).2 (Or.inl rfl))) h,
        entriesMeet_of_isAcyclicBelow σ hS (ch o.1 o.2)⟩

/-- **The forced law charges its support where the pricing output charges.** Let `G` be
admissible with start `s` and `P = G.chart γ m` its pricing output at a share vector `m`. At a
setting `σ`, for every statistic `φ ≥ 0` vanishing off the forced support, the forced law charges
every `τ` with `φ(τ)·P{τ} ≠ 0`. -/
theorem forcedLaw_singleton_ne_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (σ : DecoratedSkeleton G) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      ∀ φ : G.Derivation s → ℝ≥0∞, (∀ τ, φ τ ≠ 0 → τ ∈ σ.forcedSupport s) →
        ∀ τ, φ τ * G.derivationMeasure (G.chart γ m) hP s {τ} ≠ 0 →
          σ.forcedLaw (G.chart γ m) hP s {τ} ≠ 0 := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  exact ⟨hP, fun φ hφ τ h =>
    ((forcedLaw_singleton_pos_iff hP hpos hsub τ).2 (hφ τ (left_ne_zero_of_mul h))).ne'⟩

end DecoratedSkeleton

end Laps

end PricedGrammars
