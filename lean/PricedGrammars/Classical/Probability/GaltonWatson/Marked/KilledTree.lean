/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.FirstEntrance
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.InfiniteLines
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ZeroOne
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# The tree killed at a set of types, and survival with finitely many visits

For the marked branching process of
`PricedGrammars/Classical/Probability/GaltonWatson/Marked/Process.lean`: the tree killed at a set
`A` of types (every child of a type in `A` cut), the addresses entering `A` at their last slot, and
the probabilistic facts that relate three events from a root `R₀`. The first is survival with
finitely many nodes of a type in `A`. The second is that the killed tree is infinite while finitely
many nodes enter `A`. The third is meeting `A` at all. A positive mean puts a fixed node at positive
probability. Survival with finitely many visits passes from the type of such a node up to the root,
when every type can die. It is unchanged when finitely many types, each meeting `A` with positive
probability, join `A` (Lévy's zero-one law). Sample by sample, an infinite tree from a type of `A`
with finitely many `A`-nodes has an `A`-node below which the killed tree is infinite with finitely
many entrances. Conversely, when every type can die, an infinite killed tree with finitely many
entrances at positive probability gives survival with finitely many visits with positive
probability, by the branching property at the line of entrances.

## Main definitions

* `MarkedGaltonWatson.killedChildren` — the children counts with every child of a type in `A`
  cut.
* `MarkedGaltonWatson.EntersAt` — an address whose last slot, and no earlier slot, is of a type
  in `A`.

## Main results

Countably many types, measurable children counts and probability mark laws where a probability
is read.

* `MarkedGaltonWatson.isNode_killedChildren_iff` — the killed tree is the part of the tree with no
  slot in `A`.
* `MarkedGaltonWatson.entranceLine_eq_setOf_entersAt`,
  `MarkedGaltonWatson.encard_entersAt_singleton` — the entrance line is the set of nodes entering
  `A`; the number of first `o`-nodes below the root is the sum over the nodes of the tree killed at
  `{o}` of their numbers of `o`-children.
* `MarkedGaltonWatson.exists_measure_isNode_pos_of_lintegral_generationVector_ne_zero` — a
  positive mean number of type-`T` nodes in generation `k` gives an address of type `T` that is a
  node with positive probability;
  `MarkedGaltonWatson.measure_avoidsFrom_zero_lt_one_of_measure_isNode_pos` — then `A ∋ T` is met
  with positive probability.
* `MarkedGaltonWatson.measure_locallyExtinct_diff_extinct_pos_of_isNode` — if a fixed node is
  reached with positive probability, the tree from its type survives with finitely many `A`-nodes
  with positive probability, and every type dies with positive probability, then the same holds
  from the root.
* `MarkedGaltonWatson.ae_mem_locallyExtinct_union_of_avoid_lt_one`,
  `MarkedGaltonWatson.measure_locallyExtinct_union_diff_extinct` — for a finite `F` whose types
  meet `A` with positive probability: almost surely local extinction at `A` gives local extinction
  at `A ∪ F`, and the two events "survives with finitely many visits" have one probability.
* `MarkedGaltonWatson.exists_notMem_extinct_killedChildren_of_mem_locallyExtinct_diff_extinct`,
  `MarkedGaltonWatson.exists_measure_finite_diff_extinct_killedChildren_ne_zero` — from a type of
  `A`, survival with finitely many `A`-nodes (with positive probability) gives a type `T` of `A`
  from which the killed tree is infinite with finitely many nodes having a child in `A` (with
  positive probability).
* `MarkedGaltonWatson.measure_locallyExtinct_diff_extinct_pos_of_finite_entersAt` — conversely,
  an infinite killed tree with finitely many entrances at positive probability, when every type
  dies with positive probability, gives survival with finitely many `A`-nodes at positive
  probability.

## Modeling decisions

* "Finitely many generations meet `A`" is `MarkedGaltonWatson.LocallyExtinct`; with finite
  bodies it is "finitely many `A`-nodes" (`mem_locallyExtinct_iff_finite`).
* The killed tree is read on the same sample as the tree; its nodes are the nodes of the tree with
  no slot in `A`. The leaves of the killed tree in `A` are counted through the nodes entering `A`
  (`EntersAt`), or through the killed nodes with a child of a type in `A`; the two finiteness
  statements are equivalent (`finite_coreLeaves_of_finite_entersAt`,
  `finite_entersAt_of_finite_coreLeaves`).
* The branching property at the line of entrances is used through the finite stopping line equal
  to the entrance set where that set is finite and empty elsewhere; the events of the killed tree
  are decided by the marks at the addresses with no slot in `A`, which lie outside the subtrees at
  the entrances.

## Scope

* Every probabilistic statement asks countably many types, except
  `MarkedGaltonWatson.measure_avoidsFrom_zero_lt_one_of_measure_isNode_pos`.
* Only positivity of probabilities is transferred between roots; no equality of probabilities
  between different roots is claimed.
* Nothing is said about the law of the killed tree or of the number of its leaves.

## Tags

branching process, killed process, local survival, zero-one law, stopping line
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} {c : ∀ R, P R → V →₀ ℕ}

open Classical in
/-- The **children counts killed at a set `A` of types**: every child of a type in `A` is cut.
The tree of these counts from `R` is the part of the tree from `R` reached without passing
through a node of a type in `A` below the root (the process killed on entering `A`). -/
def killedChildren (A : Set V) (c : ∀ R, P R → V →₀ ℕ) : ∀ R, P R → V →₀ ℕ :=
  fun R x => (c R x).filter (· ∉ A)

open Classical in
theorem killedChildren_apply (A : Set V) (c : ∀ R, P R → V →₀ ℕ) (R : V) (x : P R) (S : V) :
    killedChildren A c R x S = if S ∈ A then 0 else c R x S := by
  by_cases hS : S ∈ A
  · rw [if_pos hS]
    exact Finsupp.filter_apply_neg _ _ (not_not.mpr hS)
  · rw [if_neg hS]
    exact Finsupp.filter_apply_pos _ _ hS

/-- **The killed tree is the part of the tree with no slot in `A`**: an address is a node of
the killed tree iff it is a node of the tree and none of its slots is of a type in `A`. -/
theorem isNode_killedChildren_iff (A : Set V) {R : V} {ω : Sample P} {u : Address V} :
    IsNode (killedChildren A c) R ω u ↔ IsNode c R ω u ∧ ∀ s ∈ u, s.1 ∉ A := by
  classical
  induction u generalizing R ω with
  | nil => simp
  | cons s u ih =>
    obtain ⟨S, i⟩ := s
    rw [isNode_cons, isNode_cons, ih, killedChildren_apply]
    simp only [List.mem_cons, forall_eq_or_imp]
    by_cases hS : S ∈ A
    · simp [hS]
    · simp only [hS, if_false, not_false_eq_true, true_and]
      tauto

variable [∀ R, MeasurableSpace (P R)] in
/-- The killed children counts are measurable when the children counts are. -/
theorem MeasurableChildren.killedChildren (hc : MeasurableChildren c) (A : Set V) :
    MeasurableChildren (killedChildren A c) := by
  classical
  intro R S
  simp_rw [killedChildren_apply]
  by_cases hS : S ∈ A
  · simp only [hS, if_true]
    exact measurable_const
  · simp only [hS, if_false]
    exact hc R S

variable (A : Set V) in
/-- An address **enters `A` at its last slot**: its last slot is of a type in `A` and no earlier
slot is. In the tree from any root, such a node is a first node of a type in `A` strictly below
the root. -/
def EntersAt (u : Address V) : Prop :=
  ∃ v s, u = v ++ [s] ∧ s.1 ∈ A ∧ ∀ s' ∈ v, s'.1 ∉ A

/-- Every address either has no slot in `A` or splits as an address entering `A` at its last
slot followed by a remainder. -/
theorem forall_notMem_or_exists_entersAt (A : Set V) :
    ∀ w : Address V, (∀ s ∈ w, s.1 ∉ A) ∨ ∃ u r, EntersAt A u ∧ w = u ++ r
  | [] => Or.inl (by simp)
  | s :: w => by
    by_cases hs : s.1 ∈ A
    · exact Or.inr ⟨[s], w, ⟨[], s, rfl, hs, by simp⟩, rfl⟩
    · rcases forall_notMem_or_exists_entersAt A w with h | ⟨u, r, ⟨v, s', rfl, hs', hv⟩, rfl⟩
      · exact Or.inl (by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hs, h⟩)
      · refine Or.inr ⟨s :: (v ++ [s']), r, ⟨s :: v, s', rfl, hs', ?_⟩, rfl⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨hs, hv⟩

/-- The addresses entering `A` at their last slot are prefix-free. -/
theorem EntersAt.eq_of_prefix {A : Set V} {u u' : Address V} (hu : EntersAt A u)
    (hu' : EntersAt A u') (h : u <+: u') : u = u' := by
  obtain ⟨v, s, rfl, hs, -⟩ := hu
  obtain ⟨v', s', rfl, -, hv'⟩ := hu'
  rcases List.prefix_concat_iff.1 h with h | h
  · exact h
  · exact absurd hs (hv' s (h.subset (List.mem_append_right _ (List.mem_singleton_self _))))

/-- An address entering `A` has a slot in `A`, so no address without slots in `A` lies below it. -/
theorem EntersAt.not_prefix {A : Set V} {u w : Address V} (hu : EntersAt A u)
    (hw : ∀ s ∈ w, s.1 ∉ A) : ¬ u <+: w := by
  obtain ⟨v, s, rfl, hs, -⟩ := hu
  exact fun h => hw s (h.subset (List.mem_append_right _ (List.mem_singleton_self _))) hs

/-! ### Sample by sample -/

/-- **A line that leaves `A` for good is a line of the killed tree**: an infinite line of the tree
that meets no type of `A` after depth `m` is, below its depth-`m` node, an infinite line of the
tree killed at `A`. -/
theorem IsInfiniteLine.killedChildren_drop {A : Set V} {R₀ : V} {ω : Sample P}
    {l : ℕ → Address V} (hl : IsInfiniteLine c R₀ ω l) (m : ℕ)
    (hm : ∀ n, m < n → typeAt R₀ (l n) ∉ A) :
    IsInfiniteLine (killedChildren A c) (typeAt R₀ (l m)) (shift (l m) ω)
      fun k => (l (m + k)).drop m := by
  intro k
  have hlen := (hl (m + k)).1
  have hx : l (m + k) = l m ++ (l (m + k)).drop m := by
    conv_lhs => rw [← List.take_append_drop m (l (m + k))]
    rw [← hl.eq_take (by omega)]
  refine ⟨by rw [List.length_drop, hlen]; omega, (isNode_killedChildren_iff A).2 ⟨?_, ?_⟩, ?_⟩
  · have h := (hl (m + k)).2.1
    rw [hx] at h
    exact ((isNode_append R₀ ω _ _).1 h).2
  · intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
    rw [List.length_drop, hlen] at hj
    rw [List.getElem_drop, ← typeAt_take_succ R₀ (by omega), ← hl.eq_take (by omega)]
    exact hm _ (by omega)
  · obtain ⟨t, ht⟩ := (hl (m + k)).2.2
    refine ⟨t, ?_⟩
    change (l (m + k)).drop m ++ t = (l (m + k + 1)).drop m
    rw [← ht, List.drop_append_of_le_length (by omega)]

/-- The type of an address entering `A` is in `A`. -/
theorem EntersAt.typeAt_mem {A : Set V} {u : Address V} (hu : EntersAt A u) (R₀ : V) :
    typeAt R₀ u ∈ A := by
  obtain ⟨v, s, rfl, hs, -⟩ := hu
  rw [typeAt_eq_getLast R₀ (by simp)]
  simpa using hs

open Classical in
/-- **Finitely many entrances give finitely many leaves**: if the tree from `T` has finitely many
nodes entering `A`, the killed tree has finitely many nodes with a child of a type in `A`. -/
theorem finite_coreLeaves_of_finite_entersAt {A : Set V} {T : V} {ω : Sample P}
    (h : {u | EntersAt A u ∧ IsNode c T ω u}.Finite) :
    {v | IsNode (killedChildren A c) T ω v ∧
      ((c (typeAt T v) (markAt T ω v)).filter (· ∈ A)).degree ≠ 0}.Finite := by
  refine (h.image List.dropLast).subset ?_
  rintro v ⟨hv, hd⟩
  rw [Ne, Finsupp.degree_eq_zero_iff] at hd
  obtain ⟨S, hS⟩ := Finsupp.ne_iff.1 hd
  rw [Finsupp.filter_apply] at hS
  split_ifs at hS with hSA
  · obtain ⟨hn, hA⟩ := (isNode_killedChildren_iff A).1 hv
    refine ⟨v ++ [(S, 0)], ⟨⟨v, (S, 0), rfl, hSA, hA⟩, ?_⟩, List.dropLast_concat⟩
    rw [isNode_append]
    refine ⟨hn, ?_⟩
    simp only [isNode_cons, isNode_nil, and_true, shift_apply, List.append_nil]
    exact Nat.pos_of_ne_zero hS
  · exact absurd rfl hS

open Classical in
/-- **Finitely many leaves give finitely many entrances**: the converse of
`finite_coreLeaves_of_finite_entersAt`. -/
theorem finite_entersAt_of_finite_coreLeaves {A : Set V} {T : V} {ω : Sample P}
    (h : {v | IsNode (killedChildren A c) T ω v ∧
      ((c (typeAt T v) (markAt T ω v)).filter (· ∈ A)).degree ≠ 0}.Finite) :
    {u | EntersAt A u ∧ IsNode c T ω u}.Finite := by
  refine (h.biUnion fun v _ =>
    ((slots (c (typeAt T v) (markAt T ω v))).finite_toSet.image fun s => v ++ [s])).subset ?_
  rintro u ⟨⟨v, s, rfl, hs, hv⟩, hn⟩
  rw [isNode_append] at hn
  have hlt : s.2 < c (typeAt T v) (markAt T ω v) s.1 := by
    have h2 := hn.2
    obtain ⟨S, i⟩ := s
    simp only [isNode_cons, isNode_nil, and_true, shift_apply, List.append_nil] at h2
    exact h2
  refine Set.mem_biUnion (x := v) ⟨(isNode_killedChildren_iff A).2 ⟨hn.1, hv⟩, ?_⟩
    ⟨s, mem_slots.2 hlt, rfl⟩
  rw [Ne, Finsupp.degree_eq_zero_iff]
  intro h0
  have := DFunLike.congr_fun h0 s.1
  rw [Finsupp.filter_apply, if_pos hs, Finsupp.coe_zero, Pi.zero_apply] at this
  omega

/-- **Survival with finitely many visits, sample by sample**: if the killed tree from `R₀` is
infinite, the tree has finitely many nodes entering `A`, and the subtree at each of them is finite,
then the tree is infinite and has finitely many nodes of a type in `A`. -/
theorem mem_locallyExtinct_diff_extinct_of_forall_entersAt {A : Set V} {R₀ : V} {ω : Sample P}
    (hω : ω ∉ Extinct (killedChildren A c) R₀)
    (hL : {u | EntersAt A u ∧ IsNode c R₀ ω u}.Finite)
    (hsub : ∀ u, EntersAt A u → IsNode c R₀ ω u → shift u ω ∈ Extinct c (typeAt R₀ u)) :
    ω ∈ LocallyExtinct c A R₀ \ Extinct c R₀ := by
  constructor
  · rw [mem_locallyExtinct_iff_finite]
    refine ((Set.finite_singleton []).union (hL.biUnion fun u hu =>
      (mem_extinct_iff_finite.1 (hsub u hu.1 hu.2)).image (u ++ ·))).subset ?_
    rintro w ⟨hw, hA⟩
    rcases forall_notMem_or_exists_entersAt A w with h | ⟨u, r, hu, rfl⟩
    · refine Or.inl (Set.mem_singleton_iff.2 ?_)
      by_contra hne
      rw [typeAt_eq_getLast R₀ hne] at hA
      exact h _ (List.getLast_mem hne) hA
    · rw [isNode_append] at hw
      exact Or.inr (Set.mem_biUnion (x := u) ⟨hu, hw.1⟩ ⟨r, hw.2, rfl⟩)
  · intro hext
    apply hω
    rw [mem_extinct_iff_finite] at hext ⊢
    exact hext.subset fun u hu => ((isNode_killedChildren_iff A).1 hu).1

/-- **An infinite killed subtree with finitely many entrances, sample by sample**: if the tree
from a type `R₀` of `A` is infinite and has finitely many nodes of a type in `A`, then some node of
a type in `A` has an infinite killed subtree with finitely many nodes entering `A`. -/
theorem exists_notMem_extinct_killedChildren_of_mem_locallyExtinct_diff_extinct {A : Set V}
    {R₀ : V} {ω : Sample P} (hR₀ : R₀ ∈ A) (hω : ω ∈ LocallyExtinct c A R₀ \ Extinct c R₀) :
    ∃ w, IsNode c R₀ ω w ∧ typeAt R₀ w ∈ A ∧
      shift w ω ∉ Extinct (killedChildren A c) (typeAt R₀ w) ∧
      {u | EntersAt A u ∧ IsNode c (typeAt R₀ w) (shift w ω) u}.Finite := by
  classical
  obtain ⟨l, hl⟩ := exists_isInfiniteLine_iff_notMem_extinct.2 hω.2
  have hfin := mem_locallyExtinct_iff_finite.1 hω.1
  have hinj : Function.Injective l := fun a b h => by
    rw [← (hl a).1, ← (hl b).1, h]
  have hN : {n | typeAt R₀ (l n) ∈ A}.Finite :=
    (hfin.preimage hinj.injOn).subset fun n hn => ⟨(hl n).2.1, hn⟩
  have h0 : 0 ∈ {n | typeAt R₀ (l n) ∈ A} := by
    have : l 0 = [] := List.length_eq_zero_iff.1 (hl 0).1
    simp [this, hR₀]
  have hne : hN.toFinset.Nonempty := ⟨0, hN.mem_toFinset.2 h0⟩
  set m := hN.toFinset.max' hne
  have hm : typeAt R₀ (l m) ∈ A := hN.mem_toFinset.1 (Finset.max'_mem _ _)
  have hgt : ∀ n, m < n → typeAt R₀ (l n) ∉ A := fun n hn hA =>
    absurd (Finset.le_max' _ n (hN.mem_toFinset.2 hA)) (not_le.2 hn)
  refine ⟨l m, (hl m).2.1, hm,
    exists_isInfiniteLine_iff_notMem_extinct.1 ⟨_, hl.killedChildren_drop m hgt⟩, ?_⟩
  refine (hfin.image fun x => x.drop (l m).length).subset ?_
  rintro u ⟨hu, hn⟩
  refine ⟨l m ++ u, ⟨(isNode_append R₀ ω _ _).2 ⟨(hl m).2.1, hn⟩, ?_⟩, List.drop_left⟩
  rw [typeAt_append]
  exact hu.typeAt_mem _

/-- **The entrance line is the set of nodes entering `A`.** -/
theorem entranceLine_eq_setOf_entersAt (A : Set V) (R₀ : V) (ω : Sample P) :
    entranceLine c A R₀ ω = {u | EntersAt A u ∧ IsNode c R₀ ω u} := by
  ext u
  simp only [entranceLine, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hne, hn, hA, hk⟩
    refine ⟨⟨u.dropLast, u.getLast hne, (List.dropLast_append_getLast hne).symm, ?_, ?_⟩, hn⟩
    · rw [← typeAt_eq_getLast R₀ hne]
      exact hA
    · intro s hs
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
      rw [List.length_dropLast] at hj
      rw [List.getElem_dropLast, ← typeAt_take_succ R₀ (by omega)]
      exact hk (j + 1) (by omega) (by omega)
  · rintro ⟨⟨v, s, rfl, hs, hv⟩, hn⟩
    refine ⟨by simp, hn, EntersAt.typeAt_mem ⟨v, s, rfl, hs, hv⟩ R₀, fun k hk0 hk => ?_⟩
    rw [List.length_append, List.length_singleton] at hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [typeAt_take_succ R₀ (by simp; omega), List.getElem_append_left (by omega)]
    exact hv _ (List.getElem_mem _)

open Classical in
/-- **The number of first `o`-nodes below the root** is the sum, over the nodes of the tree killed
at `{o}`, of their numbers of `o`-children. -/
theorem encard_entersAt_singleton (o R₀ : V) (ω : Sample P) :
    (({u | EntersAt {o} u ∧ IsNode c R₀ ω u}.encard : ℕ∞) : ℝ≥0∞) =
      ∑' n, ∑ v ∈ generation (killedChildren {o} c) n R₀ ω,
        (c (typeAt R₀ v) (markAt R₀ ω v) o : ℝ≥0∞) := by
  set E := {u | EntersAt {o} u ∧ IsNode c R₀ ω u}
  set f : Address V → ℝ≥0∞ := fun v => (c (typeAt R₀ v) (markAt R₀ ω v) o : ℝ≥0∞)
  have hmem : ∀ v i, v ++ [(o, i)] ∈ E ↔
      IsNode (killedChildren {o} c) R₀ ω v ∧ i < c (typeAt R₀ v) (markAt R₀ ω v) o := by
    intro v i
    rw [isNode_killedChildren_iff]
    simp only [E, Set.mem_ofPred_eq, isNode_append, isNode_cons, isNode_nil, and_true,
      shift_apply, List.append_nil]
    constructor
    · rintro ⟨⟨v', s, hvs, -, hv'⟩, hn, hi⟩
      obtain ⟨rfl, -⟩ := List.append_inj' hvs rfl
      exact ⟨⟨hn, hv'⟩, hi⟩
    · rintro ⟨⟨hn, hv⟩, hi⟩
      exact ⟨⟨v, (o, i), rfl, rfl, hv⟩, hn, hi⟩
  have hinj : Function.Injective fun p : Address V × ℕ => p.1 ++ [(o, p.2)] := by
    rintro ⟨v, i⟩ ⟨v', i'⟩ h
    obtain ⟨rfl, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h2
    rw [h2]
  have hsupp : Function.support (E.indicator (1 : Address V → ℝ≥0∞)) ⊆
      Set.range fun p : Address V × ℕ => p.1 ++ [(o, p.2)] := by
    intro x hx
    obtain ⟨⟨v, ⟨S, j⟩, rfl, hs, -⟩, -⟩ := Set.mem_of_indicator_ne_zero hx
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨(v, j), rfl⟩
  have hrow : ∀ v, ∑' i, E.indicator (1 : Address V → ℝ≥0∞) (v ++ [(o, i)]) =
      {v | IsNode (killedChildren {o} c) R₀ ω v}.indicator f v := by
    intro v
    by_cases hv : IsNode (killedChildren {o} c) R₀ ω v
    · rw [Set.indicator_of_mem (show v ∈ {v | IsNode (killedChildren {o} c) R₀ ω v} from hv),
        tsum_eq_sum (s := Finset.range (c (typeAt R₀ v) (markAt R₀ ω v) o)) fun i hi => ?_]
      · rw [Finset.sum_congr rfl fun i hi => Set.indicator_of_mem
          ((hmem v i).2 ⟨hv, Finset.mem_range.1 hi⟩) (1 : Address V → ℝ≥0∞)]
        simp [f]
      · exact Set.indicator_of_notMem (fun h => hi (Finset.mem_range.2 ((hmem v i).1 h).2)) _
    · rw [Set.indicator_of_notMem (show v ∉ {v | IsNode (killedChildren {o} c) R₀ ω v} from hv)]
      exact ENNReal.tsum_eq_zero.2 fun i =>
        Set.indicator_of_notMem (fun h => hv ((hmem v i).1 h).1) _
  have hgen : ∀ v, {v | IsNode (killedChildren {o} c) R₀ ω v}.indicator f v =
      ∑' n, (↑(generation (killedChildren {o} c) n R₀ ω) : Set (Address V)).indicator f v := by
    intro v
    rw [tsum_eq_single v.length fun n hn => Set.indicator_of_notMem
      (fun h => hn (mem_generation.1 (Finset.mem_coe.1 h)).1.symm) _]
    by_cases hv : IsNode (killedChildren {o} c) R₀ ω v
    · rw [Set.indicator_of_mem (show v ∈ {v | IsNode (killedChildren {o} c) R₀ ω v} from hv),
        Set.indicator_of_mem (Finset.mem_coe.2 (mem_generation.2 ⟨rfl, hv⟩))]
    · rw [Set.indicator_of_notMem (show v ∉ {v | IsNode (killedChildren {o} c) R₀ ω v} from hv),
        Set.indicator_of_notMem (fun h => hv (mem_generation.1 (Finset.mem_coe.1 h)).2)]
  calc (E.encard : ℝ≥0∞) = ∑' x, E.indicator 1 x := by
        rw [← ENNReal.tsum_set_one, ← _root_.tsum_subtype E 1]
        rfl
    _ = ∑' p : Address V × ℕ, E.indicator 1 (p.1 ++ [(o, p.2)]) :=
        (hinj.tsum_eq hsupp).symm
    _ = ∑' v, ∑' i, E.indicator 1 (v ++ [(o, i)]) :=
        ENNReal.tsum_prod (f := fun v i => E.indicator 1 (v ++ [(o, i)]))
    _ = ∑' v, ∑' n, (↑(generation (killedChildren {o} c) n R₀ ω) : Set (Address V)).indicator f v :=
        tsum_congr fun v => (hrow v).trans (hgen v)
    _ = ∑' n, ∑ v ∈ generation (killedChildren {o} c) n R₀ ω, f v := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun n => (sum_eq_tsum_indicator _ _).symm

/-! ### Events of the killed tree -/

section Measurability

variable [∀ R, MeasurableSpace (P R)]

/-- Whether an address is a node of the killed tree is decided by the marks at the addresses
with no slot in `A`. -/
theorem measurableSet_isNode_killedChildren (hc : MeasurableChildren c) (A : Set V) (R₀ : V)
    (u : Address V) :
    MeasurableSet[marksAt {w : Address V | ∀ s ∈ w, s.1 ∉ A}]
      {ω : Sample P | IsNode (killedChildren A c) R₀ ω u} := by
  by_cases h : ∀ s ∈ u, s.1 ∉ A
  · exact marksAt_mono (show {w : Address V | w <+: u ∧ w ≠ u} ⊆ {w | ∀ s ∈ w, s.1 ∉ A} from
      fun w hw s hs => h s (hw.1.subset hs)) _
      (measurableSet_isNode_strictPrefixes (hc.killedChildren A) R₀ u)
  · convert MeasurableSet.empty using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hn => h ((isNode_killedChildren_iff A).1 hn).2

/-- Whether an address entering `A` is a node is decided by the marks at the addresses with no
slot in `A`. -/
theorem measurableSet_entersAt_isNode (hc : MeasurableChildren c) (A : Set V) (R₀ : V)
    (u : Address V) :
    MeasurableSet[marksAt {w : Address V | ∀ s ∈ w, s.1 ∉ A}]
      {ω : Sample P | EntersAt A u ∧ IsNode c R₀ ω u} := by
  by_cases hu : EntersAt A u
  · obtain ⟨v, s, rfl, hs, hv⟩ := hu
    simp only [show EntersAt A (v ++ [s]) from ⟨v, s, rfl, hs, hv⟩, true_and]
    refine marksAt_mono (show {w : Address V | w <+: v ++ [s] ∧ w ≠ v ++ [s]} ⊆
      {w | ∀ s ∈ w, s.1 ∉ A} from fun w hw s' hs' => ?_) _
      (measurableSet_isNode_strictPrefixes hc R₀ _)
    rcases List.prefix_concat_iff.1 hw.1 with h | h
    · exact absurd h hw.2
    · exact hv s' (h.subset hs')
  · convert MeasurableSet.empty using 1
    ext ω
    simp [hu]

variable [Countable V]

/-- The finiteness of the killed tree is decided by the marks at the addresses with no slot in
`A`. -/
theorem measurableSet_extinct_killedChildren (hc : MeasurableChildren c) (A : Set V) (R₀ : V) :
    MeasurableSet[marksAt {w : Address V | ∀ s ∈ w, s.1 ∉ A}]
      (Extinct (killedChildren A c) R₀ : Set (Sample P)) := by
  have h : (Extinct (killedChildren A c) R₀ : Set (Sample P)) =
      ⋃ n, ⋂ u : Address V, {ω | u.length = n → ¬ IsNode (killedChildren A c) R₀ ω u} := by
    ext ω
    simp only [Extinct, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
      Finset.eq_empty_iff_forall_notMem, mem_generation, not_and]
  rw [h]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun u => ?_
  by_cases hl : u.length = n
  · convert (measurableSet_isNode_killedChildren hc A R₀ u).compl using 1
    ext
    simp [hl]
  · simp [hl]

/-- The finiteness of the set of nodes entering `A` is decided by the marks at the addresses with
no slot in `A`. -/
theorem measurableSet_finite_entersAt (hc : MeasurableChildren c) (A : Set V) (R₀ : V) :
    MeasurableSet[marksAt {w : Address V | ∀ s ∈ w, s.1 ∉ A}]
      {ω : Sample P | {u | EntersAt A u ∧ IsNode c R₀ ω u}.Finite} := by
  have h : {ω : Sample P | {u | EntersAt A u ∧ IsNode c R₀ ω u}.Finite} =
      ⋃ N : ℕ, ⋂ u : Address V, {ω | EntersAt A u ∧ IsNode c R₀ ω u → u.length ≤ N} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hf
      exact ⟨hf.toFinset.sup List.length, fun u hu => Finset.le_sup (f := List.length)
        (hf.mem_toFinset.2 hu)⟩
    · rintro ⟨N, hN⟩
      refine ((Finset.range (N + 1)).finite_toSet.biUnion fun k _ =>
        finite_setOf_isNode_length (c := c) k R₀ ω).subset fun u hu => ?_
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hN u hu))))
        ⟨rfl, hu.2⟩
  rw [h]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun u => ?_
  by_cases hl : u.length ≤ N
  · simp [hl]
  · convert (measurableSet_entersAt_isNode hc A R₀ u).compl using 1
    ext
    simp [hl]

end Measurability

/-! ### Probabilities -/

section Probability

variable [∀ R, MeasurableSpace (P R)] [Countable V] (μ : ∀ R, Measure (P R))
  [∀ R, IsProbabilityMeasure (μ R)]

/-- **A positive mean number of `T`-nodes puts a fixed node of type `T` at positive probability**:
if the expected number of type-`T` nodes in generation `k` is positive, some address of length `k`
and type `T` is a node with positive probability. Here every `μ R` is a probability law. -/
theorem exists_measure_isNode_pos_of_lintegral_generationVector_ne_zero {k : ℕ} {R₀ T : V}
    (h : ∫⁻ ω, (generationVector c k R₀ ω T : ℝ≥0∞) ∂markArrayLaw μ ≠ 0) :
    ∃ u : Address V, u.length = k ∧ typeAt R₀ u = T ∧
      0 < markArrayLaw μ {ω | IsNode c R₀ ω u} := by
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  apply h
  have hae : ∀ᵐ ω ∂markArrayLaw μ, ∀ u : Address V, u.length = k → typeAt R₀ u = T →
      ¬ IsNode c R₀ ω u := by
    rw [ae_all_iff]
    intro u
    by_cases hu : u.length = k ∧ typeAt R₀ u = T
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (le_antisymm (hne u hu.1 hu.2) bot_le)]
        with ω hω _ _ using hω
    · exact ae_of_all _ fun ω h1 h2 => absurd ⟨h1, h2⟩ hu
  have h0 : (fun ω => (generationVector c k R₀ ω T : ℝ≥0∞)) =ᵐ[markArrayLaw μ] 0 := by
    filter_upwards [hae] with ω hω
    rw [Pi.zero_apply, Nat.cast_eq_zero, generationVector, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun u hu => ?_
    obtain ⟨hl, hn⟩ := mem_generation.1 hu
    classical
    rw [Finsupp.single_apply, if_neg fun h' => hω u hl h' hn]
  rw [lintegral_congr_ae h0]
  simp

omit [Countable V] in
/-- **A node of a type in `A` at positive probability puts meeting `A` at positive probability**:
then the tree avoids `A` with probability below one. Here every `μ R` is a probability law. -/
theorem measure_avoidsFrom_zero_lt_one_of_measure_isNode_pos (hc : MeasurableChildren c)
    {A : Set V} {R₀ : V} {u : Address V} (hA : typeAt R₀ u ∈ A)
    (hu : 0 < markArrayLaw μ {ω | IsNode c R₀ ω u}) :
    markArrayLaw μ (AvoidsFrom c A 0 R₀) < 1 := by
  have hm : MeasurableSet {ω : Sample P | IsNode c R₀ ω u} :=
    filtration.le _ _ (measurableSet_isNode hc R₀ u)
  calc markArrayLaw μ (AvoidsFrom c A 0 R₀) ≤ markArrayLaw μ {ω | IsNode c R₀ ω u}ᶜ :=
        measure_mono fun ω hω hn => hω u.length (Nat.zero_le _) u (mem_generation.2 ⟨rfl, hn⟩) hA
    _ = 1 - markArrayLaw μ {ω | IsNode c R₀ ω u} := prob_compl_eq_one_sub hm
    _ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hu.ne'

/-- **Lévy's step: local extinction at `A` spreads to `A ∪ F`**: if every type of a finite set `F`
meets `A` with positive probability, then almost surely, if types of `A` occur at finitely many
generations, so do types of `A ∪ F`. Here every `μ R` is a probability law. -/
theorem ae_mem_locallyExtinct_union_of_avoid_lt_one (hc : MeasurableChildren c) {A F : Set V}
    (hF : F.Finite) (hFA : ∀ T ∈ F, markArrayLaw μ (AvoidsFrom c A 0 T) < 1) (R₀ : V) :
    ∀ᵐ ω ∂markArrayLaw μ, ω ∈ LocallyExtinct c A R₀ → ω ∈ LocallyExtinct c (A ∪ F) R₀ := by
  have h : ∀ᵐ ω ∂markArrayLaw μ, ∀ T ∈ F, ∀ n,
      ω ∈ AvoidsFrom c A n R₀ → ω ∈ LocallyExtinct c {T} R₀ := by
    rw [ae_ball_iff hF.countable]
    intro T hT
    rw [ae_all_iff]
    exact fun n => ae_mem_locallyExtinct_of_avoid_lt_one μ hc A n R₀ T (hFA T hT)
  filter_upwards [h] with ω h hω
  obtain ⟨n, hn⟩ : ∃ n, ω ∈ AvoidsFrom c A n R₀ := by
    rw [locallyExtinct_eq_iUnion_avoidsFrom] at hω
    simpa using hω
  rw [mem_locallyExtinct_iff_finite]
  refine ((mem_locallyExtinct_iff_finite.1 hω).union (hF.biUnion fun T hT =>
    mem_locallyExtinct_iff_finite.1 (h T hT n hn))).subset ?_
  rintro u ⟨hu, hA | hF'⟩
  · exact Or.inl ⟨hu, hA⟩
  · exact Or.inr (Set.mem_biUnion hF' ⟨hu, rfl⟩)

/-- **Surviving with finitely many visits to `A` or to `A ∪ F`: one probability**, when every type
of the finite set `F` meets `A` with positive probability. Here every `μ R` is a probability law. -/
theorem measure_locallyExtinct_union_diff_extinct (hc : MeasurableChildren c) {A F : Set V}
    (hF : F.Finite) (hFA : ∀ T ∈ F, markArrayLaw μ (AvoidsFrom c A 0 T) < 1) (R₀ : V) :
    markArrayLaw μ (LocallyExtinct c (A ∪ F) R₀ \ Extinct c R₀) =
      markArrayLaw μ (LocallyExtinct c A R₀ \ Extinct c R₀) := by
  refine le_antisymm (measure_mono (Set.sdiff_subset_sdiff_left fun ω ⟨n, hn⟩ =>
    ⟨n, fun m hm u hu hA => hn m hm u hu (Or.inl hA)⟩)) (measure_mono_ae ?_)
  filter_upwards [ae_mem_locallyExtinct_union_of_avoid_lt_one μ hc hF hFA R₀] with ω h hω
  exact ⟨h hω.1, hω.2⟩

open Classical in
/-- **An open killed subtree at positive probability**: if the tree from a type `R₀` of `A` survives
with finitely many nodes of a type in `A` with positive probability, then from some type `T` of `A`
the tree killed at `A` is infinite with finitely many nodes having a child of a type in `A`, with
positive probability. Here every `μ R` is a probability law. -/
theorem exists_measure_finite_diff_extinct_killedChildren_ne_zero {A : Set V} {R₀ : V}
    (hR₀ : R₀ ∈ A) (h : markArrayLaw μ (LocallyExtinct c A R₀ \ Extinct c R₀) ≠ 0) :
    ∃ T ∈ A, markArrayLaw μ ({ω | {v | IsNode (killedChildren A c) T ω v ∧
      ((c (typeAt T v) (markAt T ω v)).filter (· ∈ A)).degree ≠ 0}.Finite} \
        Extinct (killedChildren A c) T) ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  apply h
  refine measure_mono_null (t := ⋃ w : Address V, ⋃ (_ : typeAt R₀ w ∈ A),
    shift w ⁻¹' ({ω | {v | IsNode (killedChildren A c) (typeAt R₀ w) ω v ∧
      ((c (typeAt (typeAt R₀ w) v) (markAt (typeAt R₀ w) ω v)).filter (· ∈ A)).degree ≠ 0}.Finite}
        \ Extinct (killedChildren A c) (typeAt R₀ w))) (fun ω hω => ?_)
    (measure_iUnion_null fun w => measure_iUnion_null fun hw =>
      (measurePreserving_shift μ w).quasiMeasurePreserving.preimage_null (hne _ hw))
  obtain ⟨w, -, hA, hext, hfin⟩ :=
    exists_notMem_extinct_killedChildren_of_mem_locallyExtinct_diff_extinct hR₀ hω
  exact Set.mem_iUnion.2 ⟨w, Set.mem_iUnion.2 ⟨hA, finite_coreLeaves_of_finite_entersAt hfin, hext⟩⟩

/-- **Survival with finitely many visits passes up a node**: let a fixed address `u₀` be a node of
the tree from `R₀` with positive probability, the tree from its type survive with finitely many
nodes of a type in `A` with positive probability, and the tree from every type be finite with
positive probability. Then the tree from `R₀` survives with finitely many nodes of a type in `A`
with positive probability. Here every `μ R` is a probability law. -/
theorem measure_locallyExtinct_diff_extinct_pos_of_isNode (hc : MeasurableChildren c)
    {A : Set V} {R₀ : V} {u₀ : Address V} (hu₀ : 0 < markArrayLaw μ {ω | IsNode c R₀ ω u₀})
    (hN : 0 < markArrayLaw μ (LocallyExtinct c A (typeAt R₀ u₀) \ Extinct c (typeAt R₀ u₀)))
    (hq : ∀ S, 0 < markArrayLaw μ (Extinct c S)) :
    0 < markArrayLaw μ (LocallyExtinct c A R₀ \ Extinct c R₀) := by
  classical
  set m := u₀.length
  set X := {ω : Sample P | IsNode c R₀ ω u₀}
  have hXm : MeasurableSet[filtration m] X := measurableSet_isNode hc R₀ u₀
  set f : Address V → Sample P → ℝ≥0∞ := fun u => if u = u₀ then
    (LocallyExtinct c A (typeAt R₀ u) \ Extinct c (typeAt R₀ u)).indicator 1 else
    (Extinct c (typeAt R₀ u)).indicator 1
  have hf : ∀ u, Measurable (f u) := fun u => by
    simp only [f]
    split_ifs
    · exact measurable_const.indicator
        ((measurableSet_locallyExtinct hc _ _).diff (measurableSet_extinct hc _))
    · exact measurable_const.indicator (measurableSet_extinct hc _)
  have hC : ∀ u, ∫⁻ ω', f u ω' ∂markArrayLaw μ ≠ 0 := fun u => by
    simp only [f]
    split_ifs with hu
    · rw [lintegral_indicator_one
        ((measurableSet_locallyExtinct hc _ _).diff (measurableSet_extinct hc _)), hu]
      exact hN.ne'
    · rw [lintegral_indicator_one (measurableSet_extinct hc _)]
      exact (hq _).ne'
  have h1 : Measurable[filtration m] fun _ : Sample P => (1 : ℝ≥0∞) := measurable_const
  have key := lintegral_mul_prod_generation_shift μ hc m R₀
    (g := X.indicator fun _ => 1) (h1.indicator hXm) hf
  have hT : MeasurableSet (LocallyExtinct c A R₀ \ Extinct c R₀) :=
    (measurableSet_locallyExtinct hc _ _).diff (measurableSet_extinct hc _)
  rw [← lintegral_indicator_one hT]
  refine lt_of_lt_of_le ?_ ((key.symm.trans_le (lintegral_mono fun ω => ?_)))
  · have hm : Measurable fun ω => X.indicator (1 : Sample P → ℝ≥0∞) ω *
        ∏ u ∈ generation c m R₀ ω, ∫⁻ ω', f u ω' ∂markArrayLaw μ :=
      (measurable_const.indicator (filtration.le m _ hXm)).mul
        (measurable_apply_of_measurableSet_eq measurable_id
          (fun t => filtration.le m _ (measurableSet_generation_eq hc m R₀ t))
          (F := fun t (_ : Sample P) => ∏ u ∈ t, ∫⁻ ω', f u ω' ∂markArrayLaw μ)
          fun _ => measurable_const)
    refine pos_iff_ne_zero.2 fun hz => hu₀.ne' (measure_mono_null (fun ω hω => ?_)
      (ae_iff.1 ((lintegral_eq_zero_iff hm).1 hz)))
    simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    rw [Set.indicator_of_mem hω, Pi.one_apply, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun u _ => hC u
  · by_cases hω : ω ∈ LocallyExtinct c A R₀ \ Extinct c R₀
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      refine mul_le_one' (Set.indicator_le_self' (fun _ _ => zero_le_one) ω |>.trans le_rfl |>.trans
        (by simp)) (Finset.prod_le_one' fun u _ => ?_)
      simp only [f]
      split_ifs <;> exact Set.indicator_le (fun _ _ => le_rfl) _
    · rw [Set.indicator_of_notMem hω]
      refine le_of_eq (by_contra fun hne => hω ?_)
      obtain ⟨hX, hP⟩ := mul_ne_zero_iff.1 hne
      have hX' : ω ∈ X := by
        by_contra h
        exact hX (Set.indicator_of_notMem h _)
      have hgen : u₀ ∈ generation c m R₀ ω := mem_generation.2 ⟨rfl, hX'⟩
      have hall := Finset.prod_ne_zero_iff.1 hP
      have hsub : ∀ u ∈ generation c m R₀ ω, f u (shift u ω) ≠ 0 := hall
      have h0 := hsub u₀ hgen
      simp only [f, if_pos rfl] at h0
      have h0' := Set.mem_of_indicator_ne_zero h0
      refine ⟨(mem_locallyExtinct_iff_shift m).2 fun u hu => ?_, fun hext => h0'.2
        ((mem_extinct_iff_shift m).1 hext u₀ hgen)⟩
      by_cases hu' : u = u₀
      · subst hu'
        exact h0'.1
      · have h1 := hsub u hu
        simp only [f, if_neg hu'] at h1
        exact extinct_subset_locallyExtinct _ _ (Set.mem_of_indicator_ne_zero h1)

/-- **An infinite killed tree with finitely many entrances gives survival with finitely many
visits**: if with positive probability the tree from `R₀` killed at `A` is infinite and the tree has
finitely many nodes entering `A`, and the tree from every type is finite with positive probability,
then the tree from `R₀` survives with finitely many nodes of a type in `A` with positive
probability. The subtrees at the entrances are independent of the killed tree (the branching
property at the line of entrances). Here every `μ R` is a probability law. -/
theorem measure_locallyExtinct_diff_extinct_pos_of_finite_entersAt (hc : MeasurableChildren c)
    {A : Set V} {R₀ : V}
    (h : 0 < markArrayLaw μ ((Extinct (killedChildren A c) R₀)ᶜ ∩
      {ω | {u | EntersAt A u ∧ IsNode c R₀ ω u}.Finite}))
    (hq : ∀ S, 0 < markArrayLaw μ (Extinct c S)) :
    0 < markArrayLaw μ (LocallyExtinct c A R₀ \ Extinct c R₀) := by
  classical
  set N : Set (Address V) := {w | ∀ s ∈ w, s.1 ∉ A}
  set L : Sample P → Set (Address V) := fun ω => {u | EntersAt A u ∧ IsNode c R₀ ω u}
  set J : Sample P → Finset (Address V) := fun ω =>
    if hf : (L ω).Finite then hf.toFinset else ∅
  have hJL : ∀ ω u, u ∈ J ω → u ∈ L ω := fun ω u hu => by
    simp only [J] at hu
    split_ifs at hu with hf
    · exact hf.mem_toFinset.1 hu
    · simp at hu
  have hJeq : ∀ ω, (L ω).Finite → ∀ u, u ∈ L ω → u ∈ J ω := fun ω hf u hu => by
    simp only [J, dif_pos hf]
    exact hf.mem_toFinset.2 hu
  have hLm : ∀ u, MeasurableSet[marksAt (P := P) N] {ω | u ∈ L ω} := fun u =>
    measurableSet_entersAt_isNode hc A R₀ u
  have hLf : MeasurableSet[marksAt (P := P) N] {ω | (L ω).Finite} :=
    measurableSet_finite_entersAt hc A R₀
  have hJt : ∀ t, MeasurableSet[marksAt (P := P) N] {ω | J ω = t} := fun t => by
    have he : {ω | J ω = t} = ({ω | (L ω).Finite} ∩ ⋂ u, {ω | u ∈ L ω ↔ u ∈ t}) ∪
        ({ω | (L ω).Finite}ᶜ ∩ {_ω | (∅ : Finset (Address V)) = t}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff]
      by_cases hf : (L ω).Finite
      · simp only [J, dif_pos hf, hf, true_and, not_true_eq_false, false_and, or_false]
        constructor
        · rintro rfl u
          exact hf.mem_toFinset.symm
        · intro hu
          ext u
          rw [hf.mem_toFinset]
          exact hu u
      · simp only [J, dif_neg hf, hf, false_and, not_false_eq_true, true_and, false_or]
    rw [he]
    refine (hLf.inter (MeasurableSet.iInter fun u => ?_)).union (hLf.compl.inter ?_)
    · by_cases hu : u ∈ t
      · simpa [hu] using hLm u
      · convert (hLm u).compl using 1
        ext
        simp [hu]
    · by_cases ht : (∅ : Finset (Address V)) = t
      · simp [ht]
      · simp [ht]
  have hMS : ∀ S, MeasurableSet[marksAt (P := P) N] S → ∀ t : Finset (Address V),
      MeasurableSet[marksAt (outside (t : Set (Address V)))] (S ∩ {ω | J ω = t}) := by
    intro S hS t
    by_cases ht : ∀ u ∈ t, EntersAt A u
    · exact marksAt_mono (fun w hw => mem_outside.2 fun u hu => (ht u hu).not_prefix hw) _
        (hS.inter (hJt t))
    · convert MeasurableSet.empty using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro _ hJ
      exact ht fun u hu => (hJL ω u (hJ ▸ hu)).1
  have hJ : IsStoppingLine J := ⟨fun ω u hu u' hu' hp =>
    (hJL ω u hu).1.eq_of_prefix (hJL ω u' hu').1 hp,
    fun t => by simpa using hMS Set.univ MeasurableSet.univ t⟩
  set E := (Extinct (killedChildren A c) R₀)ᶜ ∩ {ω | (L ω).Finite}
  have hE : MeasurableSet[marksAt (P := P) N] E :=
    (measurableSet_extinct_killedChildren hc A R₀).compl.inter hLf
  have h1 : Measurable[marksAt (P := P) N] fun _ : Sample P => (1 : ℝ≥0∞) :=
    measurable_const
  have hG : Measurable[hJ.measurableSpace] (E.indicator fun _ => (1 : ℝ≥0∞)) :=
    fun B hB t => hMS _ (h1.indicator hE hB) t
  set f : Address V → Sample P → ℝ≥0∞ := fun u => (Extinct c (typeAt R₀ u)).indicator 1
  have hf : ∀ u, Measurable (f u) := fun u =>
    measurable_const.indicator (measurableSet_extinct hc _)
  have hC : ∀ u, ∫⁻ ω', f u ω' ∂markArrayLaw μ ≠ 0 := fun u => by
    simp only [f]
    rw [lintegral_indicator_one (measurableSet_extinct hc _)]
    exact (hq _).ne'
  have key := hJ.lintegral_mul_prod_shift μ hG hf
  have hT : MeasurableSet (LocallyExtinct c A R₀ \ Extinct c R₀) :=
    (measurableSet_locallyExtinct hc _ _).diff (measurableSet_extinct hc _)
  have hEm : MeasurableSet E := marksAt_le _ _ hE
  rw [← lintegral_indicator_one hT]
  refine lt_of_lt_of_le ?_ ((key.symm.trans_le (lintegral_mono fun ω => ?_)))
  · have hm : Measurable fun ω => E.indicator (fun _ => (1 : ℝ≥0∞)) ω *
        ∏ u ∈ J ω, ∫⁻ ω', f u ω' ∂markArrayLaw μ :=
      (measurable_const.indicator hEm).mul
        (measurable_apply_of_measurableSet_eq measurable_id
          (fun t => marksAt_le _ _ (hJ.2 t))
          (F := fun t (_ : Sample P) => ∏ u ∈ t, ∫⁻ ω', f u ω' ∂markArrayLaw μ)
          fun _ => measurable_const)
    refine pos_iff_ne_zero.2 fun hz => h.ne' (measure_mono_null (fun ω hω => ?_)
      (ae_iff.1 ((lintegral_eq_zero_iff hm).1 hz)))
    simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    rw [Set.indicator_of_mem hω, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun u _ => hC u
  · by_cases hω : ω ∈ LocallyExtinct c A R₀ \ Extinct c R₀
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      refine mul_le_one' (Set.indicator_le (fun _ _ => le_rfl) _)
        (Finset.prod_le_one' fun u _ => Set.indicator_le (fun _ _ => le_rfl) _)
    · rw [Set.indicator_of_notMem hω]
      refine le_of_eq (by_contra fun hne => hω ?_)
      obtain ⟨hX, hP⟩ := mul_ne_zero_iff.1 hne
      have hE' : ω ∈ E := by
        by_contra h'
        exact hX (Set.indicator_of_notMem h' _)
      have hall := Finset.prod_ne_zero_iff.1 hP
      exact mem_locallyExtinct_diff_extinct_of_forall_entersAt hE'.1 hE'.2 fun u hu hn =>
        Set.mem_of_indicator_ne_zero (hall u (hJeq ω hE'.2 u ⟨hu, hn⟩))

end Probability

end MarkedGaltonWatson
