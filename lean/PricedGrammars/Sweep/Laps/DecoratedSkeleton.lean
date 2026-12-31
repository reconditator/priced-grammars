/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Skeleton.Masks
public import PricedGrammars.StructureChange.ReplicatingDuplication
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.ComponentShape

/-!
# The decorated skeleton

Fix for every cyclic component `C` of a grammar `G` a *minimum* `L_C` and a *width* `W_C ≥ 1`, and a
*switch*. A derivation is drawn top-down carrying a label on every node: inside a cyclic component a
*remaining count* `ℓ`, and on a node of an acyclic component a *reach bit*. The label transitions
are:

* **entry** — a child in a cyclic component `C` whose parent lies outside `C` draws its count
  uniformly from `{L_C, …, L_C + W_C − 1}`;
* **forced stay** — at a node with `ℓ > 0` whose rule is an *exit rule* (a rule of a cyclic
  component that offers an exit), only stays are chosen; one in-component child occurrence, the
  *continuation*, receives `ℓ − 1`, every other in-component child draws its count uniformly from
  `{0, …, ℓ − 1}`;
* **nothing to force** — at a node with `ℓ > 0` whose rule is *exit-free* (a cyclic rule all of
  whose productions are stays), the continuation receives `ℓ`, the others draw below `ℓ`;
* **spent** — at `ℓ = 0` every in-component child receives `0`;
* **reach a component** — a node of an acyclic component carrying the bit chooses a production with
  a child from which a cyclic component is reachable, and hands the bit to one such child (an entry,
  if that child is cyclic, consumes it).

The count of a node inside a cyclic component is the number of laps still owed there, a *lap*
being one forced stay and the walk from its continuation to the component's next exit rule: every
entry draws the number of laps the component is made to run.

This file builds the grammar of these labelled nodes and transitions as the replicating
duplication of `G` by the labels, masked to the *allowed* productions, together with the
per-occurrence label factors whose products are the label part of the law built on it in
`PricedGrammars.Sweep.Laps.DecoratedLaw`.

## Main definitions

* `Laps.IsCyclicExitRule`, `Laps.IsExitFree` — the two kinds of rule of a cyclic component: an exit
  rule (one that offers an exit) and an exit-free rule.
* `Laps.DecoratedSkeleton G` — a minimum and a positive width per cyclic component, and a switch.
* `Laps.DecoratedSkeleton.bound` — `K = max_C (L_C + W_C − 1)`, the largest count.
* `Laps.DecoratedSkeleton.Label` — the label of a node: a count in `Fin (K + 1)` and a bit.
* `Laps.labelWindow` — the uniform law on a window of counts, with a fixed bit.
* `Laps.DecoratedSkeleton.entryFactor`, `Laps.DecoratedSkeleton.occFactor` — the law of the label
  of one child occurrence, given the parent's label and the designated child.
* `Laps.DecoratedSkeleton.designations` — the child occurrences that may be designated (the
  continuation, or the child that receives the reach bit), or `{none}` when there is none.
* `Laps.DecoratedSkeleton.labelFactor` — the label part of a production's mass: the average over
  the designations of the product of the occurrence factors.
* `Laps.DecoratedSkeleton.keptCandidates`, `Laps.DecoratedSkeleton.keptSet` — the productions a
  labelled node is asked to choose among, read off the label, and the productions it may choose
  (the stays at a forced stay, the productions reaching a cyclic component at a node with the bit
  whose rule reaches one, everything otherwise).
* `Laps.DecoratedSkeleton.Allowed`, `Laps.DecoratedSkeleton.allowedSet`,
  `Laps.DecoratedSkeleton.allowedKept` — the allowed productions, and the allowed set as a kept set
  of the replicate.
* `Laps.DecoratedSkeleton.replicate`, `Laps.DecoratedSkeleton.skeleton` — the replicating
  duplication by the labels, and the *decorated skeleton*, its masking to the allowed kept set.
* `Laps.DecoratedSkeleton.liftedCharge` — a charge of `G` read on the skeleton.
* `Laps.DecoratedSkeleton.targetLabel` — the label a continuation receives: the count
  `Laps.DecoratedSkeleton.target` with the bit off.

## Main results

* `Laps.sum_labelWindow` — a window of positive width inside `{0, …, K}` has values summing to one.
* `Laps.DecoratedSkeleton.entryMin_add_entryWidth_le` — every entry window fits under the bound.
* `Laps.DecoratedSkeleton.sum_occFactor`, `Laps.DecoratedSkeleton.sum_labelFactor` — every
  occurrence factor, and the label factor of every production, sums to one.
* `Laps.DecoratedSkeleton.count_le_of_allowed`,
  `Laps.DecoratedSkeleton.count_lt_of_allowed_of_isCyclicExitRule`,
  `Laps.DecoratedSkeleton.count_eq_zero_of_allowed_of_spent` — on an allowed production every
  in-component child's count is at most the parent's, strictly below it at an exit rule with
  `ℓ > 0`, and `0` at a spent node.
* `Laps.DecoratedSkeleton.exists_continuation_of_allowed` — an allowed production of a node with
  `ℓ > 0` having an in-component child has a continuation, carrying `ℓ − 1` at an exit rule and `ℓ`
  at an exit-free rule.
* `Laps.exists_child_not_isAcyclicBelow` — a rule that reaches a cyclic component has a production
  with a child that reaches one.
* `Laps.DecoratedSkeleton.keptSet_nonempty`,
  `Laps.DecoratedSkeleton.keptSet_eq_ite_keptCandidates` — every node of a rule keeps a
  production; the kept set is the candidate set wherever that is nonempty, and every production
  elsewhere.
* `Laps.DecoratedSkeleton.allowedSet_nonempty`,
  `Laps.DecoratedSkeleton.isKeptSet_allowedSet` — every copy of a
  rule keeps an allowed production, for every setting.
* `Laps.DecoratedSkeleton.isPositiveCharge_liftedCharge` — the lifted charge is positive when the
  charge is.
* `Laps.DecoratedSkeleton.target_le` — the count a continuation receives is at most the parent's.
* `Laps.DecoratedSkeleton.entryWidth_eq_one` — with width one on every cyclic component, every entry
  window has width one; `Laps.DecoratedSkeleton.entryMin_of_not_mem` — with minimum `0` on every
  cyclic component but `C`, a rule outside `C` enters with count `0`.
* `Laps.DecoratedSkeleton.labelWindow_false_zero_one`,
  `Laps.DecoratedSkeleton.sum_labelWindow_one_mul` — a window of width one with the bit off is the
  point mass at its count with the bit off.
* `Laps.DecoratedSkeleton.sum_entryFactor_mul_le` — the entry average of a nonnegative function of
  the label is at most `1 / W` times its sum over the counts with the bit off, `W` the entry width.

## Modeling decisions

* **The ranges are indexed by the cyclic components** (`Skeleton.CycComponent`); a rule reads
  the range of its own component (`entryMin`, `entryWidth`). The width is a natural number with a
  positivity field, so no width is ever `0`.
* **One label type for every rule.** A label is a pair (count, bit) with the count in
  `Fin (K + 1)`. A node of a cyclic component reads only its count, a node of an acyclic component
  only its bit: the unread component is inert (the rows and the allowed set do not depend on it),
  and every allowed production gives a cyclic child bit `false` and an acyclic child count `0`, so
  the copies with a nonzero inert component are never reached from a canonical label (a reading of
  the definitions of `occFactor` and `entryFactor`, not stated as a theorem here). This keeps the
  skeleton a literal instance of `ReplicatingDuplication.replicateGraph`.
* **The designated child is summed, not recorded.** A production of the skeleton is a base
  production with a label on every child occurrence (`ReplicatingDuplication.ValueTuple`); the
  choice of the continuation (or of the child receiving the bit) is not part of it.
  `labelFactor` is the average over the possible designations of the product of the occurrence
  factors, i.e. the total mass of the designations producing the same child labels. Several
  designations can produce the same labels (at a forced stay another child can draw `ℓ − 1`), and
  merging them changes no image law under forgetting the labels: the designation is a further
  decoration of the same labelled derivation.
* **The kept set reads the rule.** The bit case applies only at a rule that reaches a cyclic
  component, where a production with a child that reaches one exists
  (`exists_child_not_isAcyclicBelow`); the forced case applies only at an exit rule of a cyclic
  component, which has a stay (`Condensation.isAcyclicComponent_iff_not_isOnCycle`). A node of an
  acyclic component with the bit whose rule reaches no cyclic component keeps every production and
  behaves as an unlabelled node. So the kept set is nonempty at every rule by the rule's
  own property, and the allowed set is a kept set of the replicate for every setting
  (`isKeptSet_allowedSet`). A designation set with no candidate is `{none}`.
* **The allowed set** is read off the factors, not off a law: the kept-set condition and a
  designation under which every occurrence factor is nonzero. The law built on the skeleton is
  strictly positive exactly there when the base law is strictly positive.

## Scope

This file defines the skeleton and its label factors and proves the normalisation and count facts
listed above. It proves nothing about derivations of the skeleton, about the law on it, about the
image under forgetting the labels, about subcriticality or about expected sizes. Ranges are per
cyclic component; nothing here requires every rule to be reachable from a start.

## Tags

grammar, labels, forced stay, exit rule, lap, remaining count, replicating duplication, mask
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Exit rules, exit-free rules, settings -/

/-- An **exit rule**: a rule of a cyclic component with at least one exit. -/
def IsCyclicExitRule (G : Skeleton V) (R : V) : Prop := ¬ IsAcyclicComponent G R ∧ HasExit G R

/-- An **exit-free** rule: a rule of a cyclic component all of whose productions are stays. -/
def IsExitFree (G : Skeleton V) (R : V) : Prop := ¬ IsAcyclicComponent G R ∧ ¬ HasExit G R

/-- The cyclic component of a rule whose component is not acyclic, as an element of
`Skeleton.CycComponent`. -/
noncomputable def cycComponentOf (G : Skeleton V) {R : V} (h : ¬ IsAcyclicComponent G R) :
    G.CycComponent :=
  ⟨component G R, (mem_cycComponents G _).2 ⟨R, h, rfl⟩⟩

/-- **A rule that reaches a cyclic component has a production with a child that reaches one.** -/
theorem exists_child_not_isAcyclicBelow (G : Skeleton V) {R : V} (h : ¬ IsAcyclicBelow G R) :
    ∃ p : G.Production R, ∃ S, G.mult R p S ≠ 0 ∧ ¬ IsAcyclicBelow G S := by
  obtain ⟨S, hS, hSc⟩ : ∃ S ∈ downClosure G R, ¬ IsAcyclicComponent G S := by
    simpa [IsAcyclicBelow] using h
  have hRS : Condensation.ReachByStep G R S := by
    rcases (mem_downClosure G R S).1 hS with rfl | hRS
    · exact reach_self_of_not_isAcyclicComponent G hSc
    · exact hRS
  obtain ⟨T, ⟨p, hp⟩, hTS⟩ := Relation.TransGen.head'_iff.mp hRS
  refine ⟨p, T, hp, fun hT => hSc (hT S ((mem_downClosure G T S).2 ?_))⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hTS with rfl | h'
  · exact Or.inl rfl
  · exact Or.inr h'

/-- A **setting**: for every cyclic component a minimum and a positive width, and a switch for the
reach bit at the start. -/
structure DecoratedSkeleton (G : Skeleton V) where
  /-- The minimum `L_C` of a cyclic component. -/
  minimum : G.CycComponent → ℕ
  /-- The width `W_C` of a cyclic component. -/
  width : G.CycComponent → ℕ
  /-- Every width is positive. -/
  width_pos : ∀ C, 0 < width C
  /-- The switch: whether the start, when acyclic, carries the reach bit. -/
  switch : Bool

/-- **The uniform law on a window of counts with a fixed bit**: for the window of `w` counts from
`a` and the bit `b`, on labels `(m, b')` with counts in `Fin (N + 1)`, the value `1 / w` when
`b' = b` and `a ≤ m < a + w`, and `0` otherwise. It is a probability vector when `0 < w` and
`a + w ≤ N + 1` (`sum_labelWindow`). -/
noncomputable def labelWindow {N : ℕ} (b : Bool) (a w : ℕ) (v : Fin (N + 1) × Bool) : ℝ :=
  if v.2 = b ∧ a ≤ (v.1 : ℕ) ∧ (v.1 : ℕ) < a + w then (w : ℝ)⁻¹ else 0

theorem labelWindow_nonneg {N : ℕ} (b : Bool) (a w : ℕ) (v : Fin (N + 1) × Bool) :
    0 ≤ labelWindow b a w v := by
  unfold labelWindow
  split_ifs
  · positivity
  · exact le_rfl

theorem labelWindow_ne_zero_iff {N : ℕ} (b : Bool) (a w : ℕ) (v : Fin (N + 1) × Bool) :
    labelWindow b a w v ≠ 0 ↔ v.2 = b ∧ a ≤ (v.1 : ℕ) ∧ (v.1 : ℕ) < a + w := by
  unfold labelWindow
  split_ifs with h
  · refine ⟨fun _ => h, fun _ => ?_⟩
    have hw : (w : ℝ) ≠ 0 := by
      have : 0 < w := by omega
      positivity
    exact inv_ne_zero hw
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

/-- **The values of a window sum to one**, when it has positive width and lies inside the counts
`{0, …, N}`. -/
theorem sum_labelWindow {N : ℕ} (b : Bool) {a w : ℕ} (hw : 0 < w) (haw : a + w ≤ N + 1) :
    ∑ v : Fin (N + 1) × Bool, labelWindow b a w v = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ m : Fin (N + 1), ∑ b' : Bool, labelWindow b a w (m, b') =
      if a ≤ (m : ℕ) ∧ (m : ℕ) < a + w then (w : ℝ)⁻¹ else 0 := by
    intro m
    cases b <;> simp [labelWindow]
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun m => if a ≤ m ∧ m < a + w then (w : ℝ)⁻¹ else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilter : (Finset.range (N + 1)).filter (fun m => a ≤ m ∧ m < a + w) =
      Finset.Ico a (a + w) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilter, Nat.card_Ico, Nat.add_sub_cancel_left]
  have : (w : ℝ) ≠ 0 := by positivity
  exact mul_inv_cancel₀ this

namespace DecoratedSkeleton

variable {G : Skeleton V} (σ : DecoratedSkeleton G)

/-- **The largest count** `K = max_C (L_C + W_C − 1)` over the cyclic components `C`, `L_C` the
minimum and `W_C` the width of `C` (`0` when there is none). -/
noncomputable def bound : ℕ := Finset.univ.sup fun C : G.CycComponent => σ.minimum C + σ.width C - 1

theorem minimum_add_width_le (C : G.CycComponent) : σ.minimum C + σ.width C ≤ σ.bound + 1 := by
  have h : σ.minimum C + σ.width C - 1 ≤ σ.bound :=
    Finset.le_sup (f := fun C : G.CycComponent => σ.minimum C + σ.width C - 1) (Finset.mem_univ C)
  have := σ.width_pos C
  omega

/-- **The label of a node**: a count in `{0, …, K}`, `K` the largest count of the setting, and a
bit. A node of a cyclic component reads the count, a node of an acyclic component the bit. -/
abbrev Label : Type := Fin (σ.bound + 1) × Bool

/-- The count of every label is at most the largest count of the setting. -/
theorem count_le_bound (v : σ.Label) : (v.1 : ℕ) ≤ σ.bound := Nat.lt_succ_iff.mp v.1.isLt

open Classical in
/-- The minimum of the component of a rule; JUNK VALUE `0` at a rule of an acyclic component. -/
noncomputable def entryMin (S : V) : ℕ :=
  if h : IsAcyclicComponent G S then 0 else σ.minimum (cycComponentOf G h)

open Classical in
/-- The width of the component of a rule; JUNK VALUE `1` at a rule of an acyclic component (so that
the entry window there is the single label `(0, false)`). -/
noncomputable def entryWidth (S : V) : ℕ :=
  if h : IsAcyclicComponent G S then 1 else σ.width (cycComponentOf G h)

theorem entryWidth_pos (S : V) : 0 < σ.entryWidth S := by
  unfold entryWidth
  split_ifs
  · exact Nat.one_pos
  · exact σ.width_pos _

/-- **Every entry window fits under the largest count**: the minimum and the width of the component
of a rule add up to at most the largest count plus one. At a rule of an acyclic component they are
read as `0` and `1`. -/
theorem entryMin_add_entryWidth_le (S : V) : σ.entryMin S + σ.entryWidth S ≤ σ.bound + 1 := by
  unfold entryMin entryWidth
  split_ifs
  · omega
  · exact σ.minimum_add_width_le _

/-- **The entry factor** of a child of rule `S` entering from outside its component: uniform over
`{L_C, …, L_C + W_C − 1}` with bit `false` when `S` lies in a cyclic component `C` of minimum `L_C`
and width `W_C`, the single label `(0, false)` when `S` is acyclic. -/
noncomputable def entryFactor (S : V) (v : σ.Label) : ℝ :=
  labelWindow false (σ.entryMin S) (σ.entryWidth S) v

open Classical in
/-- The count a continuation receives below a node of rule `R` with label `j` of count `ℓ`: `ℓ − 1`
at an exit rule (a rule with an exit; `0` when `ℓ = 0`), `ℓ` otherwise. -/
noncomputable def target (R : V) (j : σ.Label) : ℕ :=
  if HasExit G R then (j.1 : ℕ) - 1 else (j.1 : ℕ)

open Classical in
/-- **The law of the label of one child occurrence** `o` of a production `p` of a node `⟨R, j⟩` of
count `ℓ`, given the designated child `d`:
* at a node of an acyclic component: the designated child, when acyclic, receives `(0, true)` (the
  reach bit); every other child is an entry (`entryFactor`);
* at a node of a cyclic component: an in-component child receives `0` at a spent node (`ℓ = 0`); at
  `ℓ > 0` the designated child receives `target`, every other in-component child a uniform count
  below `ℓ`; a child outside the component is an entry. -/
noncomputable def occFactor (R : V) (j : σ.Label) {p : G.Production R}
    (d : Option (Σ S, Fin (G.mult R p S)))
    (o : Σ S, Fin (G.mult R p S)) (v : σ.Label) : ℝ :=
  if IsAcyclicComponent G R then
    if d = some o ∧ IsAcyclicComponent G o.1 then labelWindow true 0 1 v else σ.entryFactor o.1 v
  else if o.1 ∈ component G R then
    if (j.1 : ℕ) = 0 then labelWindow false 0 1 v
    else if d = some o then labelWindow false (σ.target R j) 1 v
    else labelWindow false 0 (j.1 : ℕ) v
  else σ.entryFactor o.1 v

/-- A child occurrence that **may be designated**: at a node of an acyclic component with the bit, a
child from which a cyclic component is reachable; at a node of a cyclic component with count
`ℓ > 0`, an in-component child. -/
def IsDesignable (R : V) (j : σ.Label) {p : G.Production R} (o : Σ S, Fin (G.mult R p S)) : Prop :=
  (IsAcyclicComponent G R ∧ j.2 = true ∧ ¬ IsAcyclicBelow G o.1) ∨
    (¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) ≠ 0 ∧ o.1 ∈ component G R)

open Classical in
/-- **The designations** of a production at a node: the designable child occurrences, or `{none}`
when there is none. -/
noncomputable def designations (R : V) (j : σ.Label) (p : G.Production R) :
    Finset (Option (Σ S, Fin (G.mult R p S))) :=
  if (Finset.univ.filter fun o : Σ S, Fin (G.mult R p S) => σ.IsDesignable R j o).Nonempty then
    (Finset.univ.filter fun o : Σ S, Fin (G.mult R p S) => σ.IsDesignable R j o).image some
  else {none}

theorem designations_nonempty (R : V) (j : σ.Label) (p : G.Production R) :
    (σ.designations R j p).Nonempty := by
  unfold designations
  split_ifs with h
  · exact h.image _
  · exact Finset.singleton_nonempty _

theorem mem_designations_some {R : V} {j : σ.Label} {p : G.Production R}
    {o : Σ S, Fin (G.mult R p S)} :
    some o ∈ σ.designations R j p ↔ σ.IsDesignable R j o := by
  classical
  unfold designations
  split_ifs with h
  · simp
  · simp only [Finset.mem_singleton, reduceCtorEq, false_iff]
    intro ho
    exact h ⟨o, by simpa using ho⟩

theorem none_mem_designations {R : V} {j : σ.Label} {p : G.Production R}
    (h : none ∈ σ.designations R j p) (o : Σ S, Fin (G.mult R p S)) :
    ¬ σ.IsDesignable R j o := by
  classical
  unfold designations at h
  split_ifs at h with hne
  · simp at h
  · intro ho
    exact hne ⟨o, by simpa using ho⟩

/-- **Every occurrence factor sums to one** over the labels. -/
theorem sum_occFactor (R : V) (j : σ.Label) {p : G.Production R}
    (d : Option (Σ S, Fin (G.mult R p S)))
    (o : Σ S, Fin (G.mult R p S)) : ∑ v : σ.Label, σ.occFactor R j d o v = 1 := by
  have hent : ∑ v : σ.Label, σ.entryFactor o.1 v = 1 :=
    sum_labelWindow _ (σ.entryWidth_pos _) (σ.entryMin_add_entryWidth_le _)
  have h01 : ∀ b : Bool, ∑ v : σ.Label, labelWindow b 0 1 v = 1 :=
    fun b => sum_labelWindow b Nat.one_pos (by omega)
  unfold occFactor
  split_ifs with hR h1 hin hz h2
  · exact h01 true
  · exact hent
  · exact h01 false
  · refine sum_labelWindow _ Nat.one_pos ?_
    have := σ.count_le_bound j
    unfold target
    split_ifs <;> omega
  · refine sum_labelWindow _ (Nat.pos_of_ne_zero hz) ?_
    have := σ.count_le_bound j
    omega
  · exact hent

theorem occFactor_nonneg (R : V) (j : σ.Label) {p : G.Production R}
    (d : Option (Σ S, Fin (G.mult R p S))) (o : Σ S, Fin (G.mult R p S)) (v : σ.Label) :
    0 ≤ σ.occFactor R j d o v := by
  unfold occFactor entryFactor
  split_ifs <;> exact labelWindow_nonneg _ _ _ _

/-- **The label factor** of a production `p` with child labels `c` at a node `⟨R, j⟩`: the
average, over the designations, of the product over the child occurrences of the occurrence
factors — the total mass the label transitions give to the child labels `c`. -/
noncomputable def labelFactor (R : V) (j : σ.Label) (p : G.Production R)
    (c : ValueTuple G (fun _ => σ.Label) p) : ℝ :=
  ((σ.designations R j p).card : ℝ)⁻¹ *
    ∑ d ∈ σ.designations R j p, ∏ o, σ.occFactor R j d o (c o)

theorem labelFactor_nonneg (R : V) (j : σ.Label) (p : G.Production R)
    (c : ValueTuple G (fun _ => σ.Label) p) : 0 ≤ σ.labelFactor R j p c := by
  unfold labelFactor
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ => ?_)
  exact Finset.prod_nonneg fun o _ => σ.occFactor_nonneg R j d o _

/-- **The label factors of a production sum to one** over its child labels. -/
theorem sum_labelFactor (R : V) (j : σ.Label) (p : G.Production R) :
    ∑ c : ValueTuple G (fun _ => σ.Label) p, σ.labelFactor R j p c = 1 := by
  unfold labelFactor
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hd : ∀ d ∈ σ.designations R j p,
      ∑ c : ValueTuple G (fun _ => σ.Label) p, ∏ o, σ.occFactor R j d o (c o) = 1 := by
    intro d hd
    rw [← Fintype.prod_sum (fun o v => σ.occFactor R j d o v)]
    exact Finset.prod_eq_one fun o _ => σ.sum_occFactor R j d o
  rw [Finset.sum_congr rfl hd, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((σ.designations R j p).card : ℝ) ≠ 0 := by
    have := (σ.designations_nonempty R j p).card_pos
    positivity
  exact inv_mul_cancel₀ this

/-- For every designation there are child labels to which every occurrence factor gives a
nonzero value. -/
theorem exists_labels_ne_zero (R : V) (j : σ.Label) (p : G.Production R)
    (d : Option (Σ S, Fin (G.mult R p S))) :
    ∃ c : ValueTuple G (fun _ => σ.Label) p, ∀ o, σ.occFactor R j d o (c o) ≠ 0 := by
  have h : ∀ o : Σ S, Fin (G.mult R p S), ∃ v : σ.Label, σ.occFactor R j d o v ≠ 0 := by
    intro o
    by_contra hall
    simp only [not_exists, not_not] at hall
    have := σ.sum_occFactor R j d o
    simp [hall] at this
  choose c hc using h
  exact ⟨c, hc⟩

open Classical in
/-- The productions a node `⟨R, j⟩` is asked to choose among, read off the label alone: the stays at
a node of an exit rule with count `ℓ > 0` (the forced stay), the productions with a child from which
a cyclic component is reachable at a node of an acyclic component with the bit, and every production
otherwise. At a node with the bit whose rule reaches no cyclic component this set is empty; the kept
set `keptSet` reads the rule there and keeps every production (`keptSet_eq_ite_keptCandidates`). -/
noncomputable def keptCandidates (R : V) (j : σ.Label) : Finset (G.Production R) :=
  if ¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) ≠ 0 ∧ HasExit G R then
    Finset.univ.filter fun p => IsStay G R p
  else if IsAcyclicComponent G R ∧ j.2 = true then
    Finset.univ.filter fun p => ∃ S, G.mult R p S ≠ 0 ∧ ¬ IsAcyclicBelow G S
  else Finset.univ

open Classical in
/-- **The kept set** of a node `⟨R, j⟩`: the stays at a node of an exit rule with count `ℓ > 0` (the
forced stay); the productions with a child from which a cyclic component is reachable at a node of
an acyclic component with the bit whose rule reaches a cyclic component; every production otherwise
(a node with the bit whose rule reaches no cyclic component behaves as an unlabelled node). -/
noncomputable def keptSet (R : V) (j : σ.Label) : Finset (G.Production R) :=
  if ¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) ≠ 0 ∧ HasExit G R then
    Finset.univ.filter fun p => IsStay G R p
  else if IsAcyclicComponent G R ∧ j.2 = true ∧ ¬ IsAcyclicBelow G R then
    Finset.univ.filter fun p => ∃ S, G.mult R p S ≠ 0 ∧ ¬ IsAcyclicBelow G S
  else Finset.univ

/-- **The kept set is the candidate set wherever that is nonempty, and every production
elsewhere.** -/
theorem keptSet_eq_ite_keptCandidates (R : V) (j : σ.Label) :
    σ.keptSet R j =
      if (σ.keptCandidates R j).Nonempty then σ.keptCandidates R j else Finset.univ := by
  classical
  by_cases h1 : ¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) ≠ 0 ∧ HasExit G R
  · have hk : σ.keptSet R j = Finset.univ.filter fun p => IsStay G R p := by
      unfold keptSet; rw [if_pos h1]
    have hc : σ.keptCandidates R j = Finset.univ.filter fun p => IsStay G R p := by
      unfold keptCandidates; rw [if_pos h1]
    obtain ⟨p, hp⟩ : IsOnCycle G R :=
      not_not.1 fun h => h1.1 ((isAcyclicComponent_iff_not_isOnCycle G R).2 h)
    rw [hk, hc, if_pos ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩]
  · by_cases h2 : IsAcyclicComponent G R ∧ j.2 = true
    · have hc : σ.keptCandidates R j =
          Finset.univ.filter fun p => ∃ S, G.mult R p S ≠ 0 ∧ ¬ IsAcyclicBelow G S := by
        unfold keptCandidates; rw [if_neg h1, if_pos h2]
      by_cases h3 : IsAcyclicBelow G R
      · have hk : σ.keptSet R j = Finset.univ := by
          unfold keptSet; rw [if_neg h1, if_neg fun h => h.2.2 h3]
        have hne : ¬ (σ.keptCandidates R j).Nonempty := by
          rintro ⟨p, hp⟩
          obtain ⟨S, hS, hSb⟩ := (Finset.mem_filter.1 (hc ▸ hp)).2
          refine hSb fun T hT => h3 T ((mem_downClosure G R T).2 (Or.inr ?_))
          rcases (mem_downClosure G S T).1 hT with rfl | hST
          · exact Relation.TransGen.single ⟨p, hS⟩
          · exact Relation.TransGen.head ⟨p, hS⟩ hST
        rw [hk, if_neg hne]
      · have hk : σ.keptSet R j =
            Finset.univ.filter fun p => ∃ S, G.mult R p S ≠ 0 ∧ ¬ IsAcyclicBelow G S := by
          unfold keptSet; rw [if_neg h1, if_pos ⟨h2.1, h2.2, h3⟩]
        obtain ⟨p, hp⟩ := exists_child_not_isAcyclicBelow G h3
        rw [hk, hc, if_pos ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩]
    · have hk : σ.keptSet R j = Finset.univ := by
        unfold keptSet; rw [if_neg h1, if_neg fun h => h2 ⟨h.1, h.2.1⟩]
      have hc : σ.keptCandidates R j = Finset.univ := by
        unfold keptCandidates; rw [if_neg h1, if_neg h2]
      rw [hk, hc, ite_self]

/-- **Every node of a rule keeps a production**: a rule of a cyclic component has a stay,
and a rule that reaches a cyclic component has a production with a child that reaches one. -/
theorem keptSet_nonempty {R : V} (j : σ.Label) :
    (σ.keptSet R j).Nonempty := by
  classical
  unfold keptSet
  split_ifs with h1 h2
  · obtain ⟨p, hp⟩ : IsOnCycle G R :=
      not_not.1 fun h => h1.1 ((isAcyclicComponent_iff_not_isOnCycle G R).2 h)
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
  · obtain ⟨p, hp⟩ := exists_child_not_isAcyclicBelow G h2.2.2
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
  · refine Finset.univ_nonempty_iff.mpr ?_
    by_contra hE
    exact (G.n_ne_zero R) (Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hE))

/-- The replicating duplication of `G` by the labels: one copy `⟨R, j⟩` of every rule per label,
every production replicated once per labelling of its child occurrences. -/
noncomputable abbrev replicate : Skeleton (Σ _ : V, σ.Label) :=
  replicateGraph G fun _ => σ.Label

/-- **An allowed production** `⟨p, c⟩` of a copy `⟨R, j⟩`: `p` is in the kept set, and some
designation gives every child occurrence a label of nonzero factor. -/
def Allowed (x : Σ _ : V, σ.Label) (e : σ.replicate.Production x) : Prop :=
  e.1 ∈ σ.keptSet x.1 x.2 ∧
    ∃ d ∈ σ.designations x.1 x.2 e.1, ∀ o, σ.occFactor x.1 x.2 d o (e.2 o) ≠ 0

open Classical in
/-- The allowed productions of a copy, as a finset. -/
noncomputable def allowedSet (x : Σ _ : V, σ.Label) : Finset (σ.replicate.Production x) :=
  Finset.univ.filter (σ.Allowed x)

theorem mem_allowedSet {x : Σ _ : V, σ.Label} {e : σ.replicate.Production x} :
    e ∈ σ.allowedSet x ↔ σ.Allowed x e := by
  classical
  simp [allowedSet]

/-- **Every copy of a rule keeps an allowed production.** -/
theorem allowedSet_nonempty {x : Σ _ : V, σ.Label} :
    (σ.allowedSet x).Nonempty := by
  obtain ⟨p, hp⟩ := σ.keptSet_nonempty x.2
  obtain ⟨d, hd⟩ := σ.designations_nonempty x.1 x.2 p
  obtain ⟨c, hc⟩ := σ.exists_labels_ne_zero x.1 x.2 p d
  exact ⟨⟨p, c⟩, σ.mem_allowedSet.mpr ⟨hp, d, hd, hc⟩⟩

/-- **The allowed set is a kept set of the replicate**, for every setting. -/
theorem isKeptSet_allowedSet : σ.replicate.IsKeptSet σ.allowedSet :=
  fun _ => σ.allowedSet_nonempty

/-- The allowed set as a kept set of the replicate. -/
noncomputable def allowedKept : σ.replicate.KeptSet :=
  ⟨σ.allowedSet, σ.isKeptSet_allowedSet⟩

/-- **The decorated skeleton**: the replicating duplication of `G` by the labels, masked to
the allowed productions. Its rules are the pairs (rule, label); its productions are the base
productions with child labels the label transitions allow. -/
noncomputable def skeleton : Skeleton (Σ _ : V, σ.Label) :=
  σ.replicate.maskSub σ.allowedKept

/-- **The lifted charge**: a charge of `G` read on the skeleton, every production carrying the
charge of its base production. -/
noncomputable def liftedCharge (γ : ∀ R, G.Production R → ℝ) : ∀ x, σ.skeleton.Production x → ℝ :=
  fun x e => γ x.1 e.1.1

/-- **The lifted charge of a positive charge is positive** on the decorated skeleton. -/
theorem isPositiveCharge_liftedCharge {γ : ∀ R, G.Production R → ℝ} (hγ : G.IsPositiveCharge γ) :
    σ.skeleton.IsPositiveCharge (σ.liftedCharge γ) :=
  fun x e => hγ x.1 e.1.1


/-! ### Counts along an allowed production -/

variable {σ}

/-- **On an allowed production no count rises**: at a node of a cyclic component, every in-component
child has a count at most the node's, and the bit off. -/
theorem count_le_of_allowed {R : V} {j : σ.Label} {e : σ.replicate.Production ⟨R, j⟩}
    (he : σ.Allowed ⟨R, j⟩ e) (hR : ¬ IsAcyclicComponent G R) {o : Σ S, Fin (G.mult R e.1 S)}
    (ho : o.1 ∈ component G R) : ((e.2 o).1 : ℕ) ≤ j.1 ∧ (e.2 o).2 = false := by
  obtain ⟨-, d, -, hd⟩ := he
  have h := hd o
  dsimp only at h
  unfold occFactor at h
  rw [if_neg hR, if_pos ho] at h
  split_ifs at h with hz hdo
  · rw [labelWindow_ne_zero_iff] at h
    exact ⟨by omega, h.1⟩
  · rw [labelWindow_ne_zero_iff] at h
    refine ⟨?_, h.1⟩
    unfold target at h
    split_ifs at h <;> omega
  · rw [labelWindow_ne_zero_iff] at h
    exact ⟨by omega, h.1⟩

/-- **At a forced stay the counts fall**: on an allowed production of a node of an exit rule with
count `ℓ > 0`, every in-component child's count is below `ℓ`. -/
theorem count_lt_of_allowed_of_isCyclicExitRule {R : V} {j : σ.Label} {e : σ.replicate.Production
    ⟨R, j⟩}
    (he : σ.Allowed ⟨R, j⟩ e) (hR : IsCyclicExitRule G R) (hj : (j.1 : ℕ) ≠ 0)
    {o : Σ S, Fin (G.mult R e.1 S)} (ho : o.1 ∈ component G R) : ((e.2 o).1 : ℕ) < j.1 := by
  obtain ⟨-, d, -, hd⟩ := he
  have h := hd o
  dsimp only at h
  unfold occFactor at h
  rw [if_neg hR.1, if_pos ho, if_neg hj] at h
  split_ifs at h with hdo
  · rw [labelWindow_ne_zero_iff] at h
    unfold target at h
    rw [if_pos hR.2] at h
    omega
  · rw [labelWindow_ne_zero_iff] at h
    omega

/-- **A spent node passes `0`**: on an allowed production of a node of a cyclic component with count
`ℓ = 0`, every in-component child's count is `0`. -/
theorem count_eq_zero_of_allowed_of_spent {R : V} {j : σ.Label} {e : σ.replicate.Production ⟨R, j⟩}
    (he : σ.Allowed ⟨R, j⟩ e) (hR : ¬ IsAcyclicComponent G R) (hj : (j.1 : ℕ) = 0)
    {o : Σ S, Fin (G.mult R e.1 S)} (ho : o.1 ∈ component G R) : ((e.2 o).1 : ℕ) = 0 := by
  have := (count_le_of_allowed he hR ho).1
  omega

/-- **The continuation**: an allowed production of a node of a cyclic component with count `ℓ > 0`
that has an in-component child occurrence has an in-component child whose count is `ℓ − 1` at an
exit rule and `ℓ` at an exit-free rule. -/
theorem exists_continuation_of_allowed {R : V} {j : σ.Label} {e : σ.replicate.Production ⟨R, j⟩}
    (he : σ.Allowed ⟨R, j⟩ e) (hR : ¬ IsAcyclicComponent G R) (hj : (j.1 : ℕ) ≠ 0)
    {o₀ : Σ S, Fin (G.mult R e.1 S)} (ho₀ : o₀.1 ∈ component G R) :
    ∃ o : Σ S, Fin (G.mult R e.1 S), o.1 ∈ component G R ∧ ((e.2 o).1 : ℕ) = σ.target R j := by
  obtain ⟨-, d, hdm, hd⟩ := he
  have hdes₀ : σ.IsDesignable R j o₀ := Or.inr ⟨hR, hj, ho₀⟩
  rcases d with _ | o
  · exact absurd hdes₀ (σ.none_mem_designations hdm o₀)
  · have hdes := σ.mem_designations_some.mp hdm
    have hin : o.1 ∈ component G R := by
      rcases hdes with h | h
      · exact absurd h.1 hR
      · exact h.2.2
    have h := hd o
    dsimp only at h
    unfold occFactor at h
    rw [if_neg hR, if_pos hin, if_neg hj, if_pos rfl, labelWindow_ne_zero_iff] at h
    exact ⟨o, hin, by omega⟩

open MeasureTheory in
open scoped ENNReal in
/-- The window of width one at count `0` with the bit off is the point mass at `(0, false)`. -/
theorem labelWindow_false_zero_one {N : ℕ} (v : Fin (N + (1 : ℕ)) × Bool) :
    PricedGrammars.Laps.labelWindow Bool.false (0 : ℕ) (1 : ℕ) v = if v = ((0 :
    Fin (N + (1 : ℕ))), Bool.false) then (1 : ℝ) else (0 : ℝ) := by
  unfold labelWindow
  by_cases hv : v = ((0 : Fin (N + 1)), false)
  · subst hv
    simp
  · rw [if_neg hv, if_neg]
    rintro ⟨h1, -, h3⟩
    exact hv (Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) h1)

open MeasureTheory in
open scoped ENNReal in
/-- With width one on every cyclic component, every entry window has width one. -/
theorem entryWidth_eq_one {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G}
    (hwid : ∀ (D : G.CycComponent), σ.width D = (1 : ℕ)) (U : V) : σ.entryWidth U = (1 : ℕ) := by
  unfold entryWidth
  split_ifs
  · rfl
  · exact hwid _

open MeasureTheory in
open scoped ENNReal in
/-- The count a continuation receives is at most the parent's. -/
theorem target_le {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G} (S : V) (v : σ.Label) : σ.target S v ≤
    (↑v.1 : ℕ) := by
  unfold target
  split_ifs <;> omega

section

open MeasureTheory
open scoped ENNReal
variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- A window of width one with the bit off, at a count at most the largest count of the setting, is
the point mass at that count with the bit off. -/
theorem sum_labelWindow_one_mul {a : ℕ} (ha : a < σ.bound + 1) (g : σ.Label → ℝ) :
    ∑ w : σ.Label, labelWindow false a 1 w * g w = g (⟨a, ha⟩, false) := by
  rw [Fintype.sum_eq_single ((⟨a, ha⟩ : Fin (σ.bound + 1)), false)]
  · rw [labelWindow, if_pos ⟨rfl, le_rfl, by simp⟩, Nat.cast_one, inv_one, one_mul]
  · intro w hw
    rw [labelWindow, if_neg, zero_mul]
    rintro ⟨h1, h2, h3⟩
    exact hw (Prod.ext (Fin.ext (by simp only; omega)) h1)

/-- The label a continuation receives below a node `⟨S, v⟩` in the setting `σ`: the count
`σ.target S v` with the bit off. -/
noncomputable def targetLabel (σ : DecoratedSkeleton G) (S : V) (v : σ.Label) : σ.Label :=
  (⟨σ.target S v, lt_of_le_of_lt (target_le S v) v.1.isLt⟩, false)

/-- With minimum `0` on every cyclic component but `C`, a rule outside `C` enters with count `0`. -/
theorem entryMin_of_not_mem {C : Finset V} (hC : C ∈ cycComponents G)
    (hother : ∀ D, D ≠ ⟨C, hC⟩ → σ.minimum D = 0) {U : V} (hU : U ∉ C) : σ.entryMin U = 0 := by
  unfold entryMin
  split_ifs with h
  · rfl
  · refine hother _ fun heq => hU ?_
    have hc : component G U = C := congrArg Subtype.val heq
    exact hc ▸ mem_component_self G U

/-- **The entry window splits off `1 / W`**: the average of a nonnegative function of the label
against the entry window of a rule is at most the inverse of the window's width `W` times the sum of
the function over the counts with the bit off. -/
theorem sum_entryFactor_mul_le {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G} (S : V) {g : σ.Label → ℝ}
    (hg : ∀ (w : σ.Label), (0 : ℝ) ≤ g w) : ∑ w, σ.entryFactor S w * g w ≤ (↑(σ.entryWidth S) : ℝ)⁻¹
    * ∑ m, g (m, Bool.false) := by
  have hle : ∀ w : σ.Label, σ.entryFactor S w * g w ≤
      ((σ.entryWidth S : ℕ) : ℝ)⁻¹ * (if w.2 = false then g w else 0) := by
    intro w
    unfold entryFactor labelWindow
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · rw [zero_mul]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hg w)
    · rw [zero_mul, mul_zero]
  refine (Finset.sum_le_sum fun w _ => hle w).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

end

end DecoratedSkeleton

end Laps

end PricedGrammars
