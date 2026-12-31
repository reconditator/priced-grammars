/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Process
import Mathlib.Order.KonigLemma

/-!
# Infinite lines of the marked branching tree (Kőnig's lemma)

An *infinite line* of the tree from a root of type `R₀` is a sequence of nodes, one at every
depth, each the parent of the next. Every node has finitely many children, so the tree is infinite
(it does not die out) exactly when it has an infinite line: Kőnig's lemma, here through Mathlib's
`exists_seq_forall_proj_of_forall_finite` on the generations.

## Main definitions

* `MarkedGaltonWatson.IsInfiniteLine` — a sequence of addresses, the `n`-th a node at depth `n`
  and a prefix of the next.

## Main results

* `MarkedGaltonWatson.exists_isInfiniteLine_iff_notMem_extinct` — the tree from `R₀` has an
  infinite line iff it is not extinct; no hypothesis on the types, marks or children map.
* `MarkedGaltonWatson.IsInfiniteLine.prefix_of_le`, `MarkedGaltonWatson.IsInfiniteLine.eq_take`
  — the earlier nodes of a line are prefixes of the later ones.

## Modeling decisions

* A line is a sequence of addresses rather than of slots: its `n`-th term is its node at depth
  `n`, and it passes through the root.
* Nothing here is random: the statements hold sample by sample.

## Scope

No event of the lines is built: statements that need one read it through extinction, which is an
event (`MarkedGaltonWatson.measurableSet_extinct`).

## Tags

branching process, Galton–Watson tree, infinite line, ray, Kőnig's lemma
-/

@[expose] public section

namespace MarkedGaltonWatson

universe u v

variable {V : Type u} {P : V → Type v}

variable (c : ∀ R, P R → V →₀ ℕ) in
/-- An **infinite line** of the tree from a root of type `R₀`: for every `n`, `l n` is a node at
depth `n` and a prefix of `l (n + 1)`. -/
def IsInfiniteLine (R₀ : V) (ω : Sample P) (l : ℕ → Address V) : Prop :=
  ∀ n, (l n).length = n ∧ IsNode c R₀ ω (l n) ∧ l n <+: l (n + 1)

variable {c : ∀ R, P R → V →₀ ℕ}

/-- The earlier nodes of an infinite line are prefixes of the later ones. -/
theorem IsInfiniteLine.prefix_of_le {R₀ : V} {ω : Sample P} {l : ℕ → Address V}
    (hl : IsInfiniteLine c R₀ ω l) {m n : ℕ} (hmn : m ≤ n) : l m <+: l n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (hl n).2.2

/-- The node of an infinite line at depth `m` is the first `m` slots of every later node. -/
theorem IsInfiniteLine.eq_take {R₀ : V} {ω : Sample P} {l : ℕ → Address V}
    (hl : IsInfiniteLine c R₀ ω l) {m n : ℕ} (hmn : m ≤ n) : l m = (l n).take m := by
  have h := List.prefix_iff_eq_take.1 (hl.prefix_of_le hmn)
  rwa [(hl m).1] at h

/-- **Kőnig's lemma for the marked branching tree**: the tree from `R₀` has an infinite line
iff it is not extinct. -/
theorem exists_isInfiniteLine_iff_notMem_extinct {R₀ : V} {ω : Sample P} :
    (∃ l, IsInfiniteLine c R₀ ω l) ↔ ω ∉ Extinct c R₀ := by
  constructor
  · rintro ⟨l, hl⟩ ⟨n, hn⟩
    have h : l n ∈ generation c n R₀ ω := mem_generation.2 ⟨(hl n).1, (hl n).2.1⟩
    simp [hn] at h
  · intro hω
    have hne : ∀ n, (generation c n R₀ ω).Nonempty := fun n =>
      Finset.nonempty_iff_ne_empty.2 fun h => hω ⟨n, h⟩
    let α : ℕ → Type u := fun n => {w : Address V // w ∈ generation c n R₀ ω}
    have hα : ∀ n, Nonempty (α n) := fun n => (hne n).to_subtype
    let π : {i j : ℕ} → i ≤ j → α j → α i := fun {i j} hij w =>
      ⟨w.1.take i, take_mem_generation (mem_generation.1 w.2).2
        ((length_of_mem_generation w.2).symm ▸ hij)⟩
    obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := α) π
      (fun i w => Subtype.ext (by
        simp only [π]
        exact List.take_of_length_le (length_of_mem_generation w.2).le))
      (fun i j k hij hjk w => Subtype.ext (by
        simp only [π, List.take_take]
        rw [min_eq_left hij]))
      (fun i w => Set.toFinite _)
    refine ⟨fun n => (f n).1, fun n => ⟨length_of_mem_generation (f n).2,
      (mem_generation.1 (f n).2).2, ?_⟩⟩
    have h := congrArg Subtype.val (hf (Nat.le_succ n))
    simp only [π] at h
    change ((f n).1 : Address V) <+: (f (n + 1)).1
    rw [← h]
    exact List.take_prefix _ _

/-- **A line below a node, read from the root**: an infinite line `l'` of the subtree at a node
`u`, preceded by the ancestors of `u`, is an infinite line of the tree; its node at depth
`|u| + k` is `u ++ l' k`. -/
theorem IsInfiniteLine.append {R₀ : V} {ω : Sample P} {u : Address V} {l' : ℕ → Address V}
    (hu : IsNode c R₀ ω u) (hl' : IsInfiniteLine c (typeAt R₀ u) (shift u ω) l') :
    IsInfiniteLine c R₀ ω fun n => (u ++ l' (n - u.length)).take n := by
  have hnode : ∀ k, IsNode c R₀ ω (u ++ l' k) := fun k =>
    (isNode_append R₀ ω u (l' k)).2 ⟨hu, (hl' k).2.1⟩
  have hlen : ∀ k, (u ++ l' k).length = u.length + k := fun k => by
    rw [List.length_append, (hl' k).1]
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_take, hlen]
    omega
  · exact isNode_of_isNode_append (v := (u ++ l' (n - u.length)).drop n)
      (by rw [List.take_append_drop]; exact hnode _)
  · have hp : u ++ l' (n - u.length) <+: u ++ l' (n + 1 - u.length) :=
      (List.prefix_append_right_inj u).2 (hl'.prefix_of_le (by omega))
    have h : (u ++ l' (n - u.length)).take n = (u ++ l' (n + 1 - u.length)).take n := by
      rw [List.prefix_iff_eq_take.1 hp, List.take_take, min_eq_left (by rw [hlen]; omega)]
    beta_reduce
    rw [h]
    exact List.take_prefix_take_left (Nat.le_succ n)

/-- The node at depth `|u| + k` of the line `IsInfiniteLine.append` is `u ++ l' k`. -/
theorem take_append_length_add {u : Address V} {l' : ℕ → Address V} {R₀ : V} {ω : Sample P}
    (hl' : IsInfiniteLine c R₀ ω l') (k : ℕ) :
    (u ++ l' (u.length + k - u.length)).take (u.length + k) = u ++ l' k := by
  rw [Nat.add_sub_cancel_left]
  exact List.take_of_length_le (by rw [List.length_append, (hl' k).1])

end MarkedGaltonWatson
