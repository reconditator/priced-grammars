/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KilledTree
import Mathlib.Data.Finsupp.Encodable
import PricedGrammars.Classical.MeasureTheory.SigmaMeasurable
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.TreeTransform
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# The piece tree of a marked branching process

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` and a set `A` of types, cut
the tree at its nodes of types in `A` below the root. The *piece* below a node is the tree killed
at `A` (`MarkedGaltonWatson.killedChildren`) from that node, read as a labelled tree; its *holes*
are the addresses `v ++ [(S, i)]`, `S ∈ A`, of the children in `A` of its nodes. Give every hole a
label `ℓ` read from its address in the piece, in a set `W` of labels over the types (`κ : W → V`).
The *piece tree* from a label `w` has a root carrying the piece from `κ w` and, below the slot of
each hole, the piece tree from the hole's label of the subtree at the hole. This module proves
that the piece tree is itself a marked branching process: its law is the tree law of the process
on the labels whose type-`w` marks are the pieces from `κ w`, with the law of the tree killed at
`A`, and whose children are the holes of the piece, counted by label.

## Main definitions

* `MarkedGaltonWatson.LabeledTree` — the labelled trees over `V` (the mark space of the pieces).
* `MarkedGaltonWatson.holes`, `MarkedGaltonWatson.holeFinset` — the holes of a labelled tree at
  `A`; as a finite set when finitely many, empty otherwise.
* `MarkedGaltonWatson.holeRank`, `MarkedGaltonWatson.holeSlot`, `MarkedGaltonWatson.holeAt` — the
  slot `(ℓ u, rank)` of an address of a finite set by label and rank in a fixed enumeration of
  the addresses, and the address at a slot.
* `MarkedGaltonWatson.pieceChildren` — the children of a piece: its holes, by label.
* `MarkedGaltonWatson.pieceSample`, `MarkedGaltonWatson.pieceTree` — the sample of pieces read
  from a sample of the process, and the labelled tree of pieces.

## Main results

Countably many types and labels, measurable children counts and probability mark laws where a law
is read; any set `A`, any labels `κ`, `ℓ`.

* `MarkedGaltonWatson.treeLaw_pieceChildren` — **the piece tree is a marked branching process**:
  `treeLaw (pieceChildren A c ℓ) (fun w => treeLaw (killedChildren A c) μ (κ w)) w` is the image
  of the law of the sample under `pieceTree A c κ ℓ w`, for every label `w`.
* `MarkedGaltonWatson.lintegral_prod_indicator_pieceTree` — its cylinder form at every finite
  depth.
* `MarkedGaltonWatson.markArrayLaw_extinct_pieceChildren` — when the label of every address
  ending in `s` lies over `s.1` and almost surely every piece below the root and below the nodes
  in `A` is finite, the piece process from `w` dies out with the probability that the tree from
  `κ w` does.
* `MarkedGaltonWatson.mem_extinct_pieceSample` (the labels over the types),
  `MarkedGaltonWatson.mem_extinct_of_mem_extinct_pieceSample` (also every piece below the root
  and below the nodes in `A` finite) — sample by sample, a finite tree has a finite piece tree,
  and a finite piece tree of finite pieces comes from a finite tree;
  `MarkedGaltonWatson.mem_extinct_pieceSample_iff` — the piece tree is finite iff the piece trees
  below the holes of the root's piece are.
* `MarkedGaltonWatson.mem_extinct_iff_killedChildren` — the first-entrance recursion of
  extinction: the tree is finite iff the tree killed at `A` is finite and every subtree at a node
  entering `A` is finite.
* `MarkedGaltonWatson.IsStoppingLine.lintegral_mul_prod_shift_line` — the Markov property at a
  finite stopping line with functions that read the line's value.
* `MarkedGaltonWatson.isStoppingLine_holeFinset`,
  `MarkedGaltonWatson.measurable_measurableSpace_isStoppingLine_holeFinset` — the holes of the
  piece form a stopping line, and every function of the marks at the addresses with no slot in
  `A` (the piece among them, `MarkedGaltonWatson.measurable_tree_killedChildren`) is known before
  it.
* `MarkedGaltonWatson.holes_tree_killedChildren` — the holes of the piece from `R` are the nodes of
  the tree from `R` that enter `A` at their last slot.
* `MarkedGaltonWatson.pieceTree_nil`, `MarkedGaltonWatson.pieceTree_holeSlot_cons`,
  `MarkedGaltonWatson.slots_pieceChildren`, `MarkedGaltonWatson.kappa_label_of_mem_holeFinset` —
  what the piece tree reads, sample by sample: the root's piece; below the slot of a hole, the
  piece tree of the subtree at the hole; the root's child slots are the slots of its holes; and
  when the label of every address ending in `s` lies over `s.1`, a hole's label lies over the
  hole's type.
* `MarkedGaltonWatson.prod_slots_sum_single`, `MarkedGaltonWatson.holeSlot_injOn`,
  `MarkedGaltonWatson.image_holeSlot` — the slots of the offspring vector counting a finite set by
  label are the slots of its addresses.
* `MarkedGaltonWatson.measurableChildren_pieceChildren`, `MarkedGaltonWatson.measurable_pieceTree`
  — the children of a piece and the piece tree are measurable.

## Modeling decisions

* A piece is the labelled tree of the process killed at `A` from the node; its holes are read
  from its marks through `c`. The law of the pieces from `R` is the tree law of the killed process
  from `R`, `treeLaw (killedChildren A c) μ R`; no other name is given to it.
* A piece may be infinite, and may have infinitely many holes. A piece with infinitely many holes
  is given no children (`holeFinset` is empty there); a piece that is infinite with finitely many
  holes keeps them. The identity of laws holds with these conventions on every sample; on the
  event that every piece of the piece tree is finite, the piece tree describes the whole tree.
* The children of a piece are indexed by slots `(label, rank)`, the rank counting the holes of the
  same label that come before in a fixed injection of the addresses into `ℕ`; this indexing is a
  function of the hole set alone, which makes the indices known before the line of holes.
* The labels are a parameter: `W = V`, `κ = id` and `ℓ` the type of the last slot give the tree of
  the nodes in `A` with their pieces; `W = V × ℕ`, `κ = Prod.fst` and `ℓ u` the type of the last
  slot with the depth of `u` give the nodes in `A` with their delays since the last ancestor in
  `A`. The law statement does not use the compatibility of `κ` and `ℓ`; the sample-by-sample
  reading does (`MarkedGaltonWatson.kappa_label_of_mem_holeFinset`).
* The root's label `w` is arbitrary: the root's piece is drawn from `κ w`, which need not be in
  `A`.

## Scope

* The cut is at a set of types (the first entrances into `A` below each piece's root). Cuts along
  general nested stopping lines that are not of this form are not treated.
* Only the law of the labelled piece tree and its extinction are identified; no statement relates
  other functionals of the original tree (sizes, depths) to the piece tree beyond what the marks
  carry, and the inverse map from the piece tree to the tree is not constructed.
* The extinction statements ask the pieces to be finite; a finite piece tree with an infinite piece
  is not treated.
* Countably many types are assumed for the measurability of the children of a piece and of the piece
  tree, for the stopping line of the holes and for the statements on laws.

## References

* P. Jagers, *General branching processes as Markov fields*, Stochastic Process. Appl. 32 (1989).
* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986).

## Tags

branching process, marked tree, stopping line, embedded branching process, piece, first entrance
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} {W : Type*}

/-- The space of **labelled trees** over the types `V` with marks `P`: at every address, a type
and a mark of that type, or `none`. -/
abbrev LabeledTree (V : Type*) (P : V → Type*) := Address V → Option (Σ R, P R)

/-! ### Holes and their slots -/

/-- The **holes** of a labelled tree `t` at a set `A` of types: the addresses `v ++ [(S, i)]` with
`S ∈ A` and a node at `v` whose mark has more than `i` children of type `S`. -/
def holes (A : Set V) (c : ∀ R, P R → V →₀ ℕ) (t : LabeledTree V P) : Set (Address V) :=
  {u | ∃ v S i, u = v ++ [(S, i)] ∧ S ∈ A ∧ i < (t v).elim 0 fun p => c p.1 p.2 S}

open Classical in
/-- The holes of a labelled tree as a finite set when there are finitely many, and the empty set
otherwise. -/
def holeFinset (A : Set V) (c : ∀ R, P R → V →₀ ℕ) (t : LabeledTree V P) : Finset (Address V) :=
  if h : (holes A c t).Finite then h.toFinset else ∅

variable {A : Set V} {c : ∀ R, P R → V →₀ ℕ}

theorem mem_holes_append {t : LabeledTree V P} {v : Address V} {S : V} {i : ℕ} :
    v ++ [(S, i)] ∈ holes A c t ↔ S ∈ A ∧ i < (t v).elim 0 fun p => c p.1 p.2 S := by
  constructor
  · rintro ⟨v', S', i', h, hS, hi⟩
    obtain ⟨rfl, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨hS, hi⟩
  · rintro ⟨hS, hi⟩
    exact ⟨v, S, i, rfl, hS, hi⟩

theorem nil_notMem_holes {t : LabeledTree V P} : [] ∉ holes A c t := by
  rintro ⟨v, S, i, h, -⟩
  simp at h

theorem mem_holeFinset {t : LabeledTree V P} {u : Address V} :
    u ∈ holeFinset A c t ↔ (holes A c t).Finite ∧ u ∈ holes A c t := by
  unfold holeFinset
  split_ifs with h
  · simp [h]
  · simp [h]

open Classical in
/-- The offspring vector counting the addresses of a finite set by label. -/
theorem sum_single_apply (ℓ : Address V → W) (H : Finset (Address V)) (w : W) :
    (∑ u ∈ H, Finsupp.single (ℓ u) 1 : W →₀ ℕ) w = #{u ∈ H | ℓ u = w} := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun u _ => by rw [Finsupp.single_apply]

theorem card_slots_sum_single (ℓ : Address V → W) (H : Finset (Address V)) :
    #(slots (∑ u ∈ H, Finsupp.single (ℓ u) 1)) = #H := by
  have h := sum_slots (∑ u ∈ H, Finsupp.single (ℓ u) 1) fun _ => (1 : ℕ)
  rw [Finset.card_eq_sum_ones, h, ← Finsupp.sum_finsetSum_index (fun _ => rfl)
    fun _ _ _ => add_smul _ _ _, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun u _ => Finsupp.sum_single_index (zero_smul _ _)

section Slots

variable [Countable V]

open Classical in
/-- The **rank** of an address `u` in a finite set `H`, among the addresses of `H` with the label
`ℓ u`: the number of those that come before `u` in a fixed enumeration of the addresses. -/
def holeRank (ℓ : Address V → W) (H : Finset (Address V)) (u : Address V) : ℕ :=
  #{w ∈ H | ℓ w = ℓ u ∧
    (Countable.exists_injective_nat (Address V)).choose w <
      (Countable.exists_injective_nat (Address V)).choose u}

/-- The **slot** of an address of a finite set `H` labelled by `ℓ`: the label and the rank. -/
def holeSlot (ℓ : Address V → W) (H : Finset (Address V)) (u : Address V) : W × ℕ :=
  (ℓ u, holeRank ℓ H u)

theorem holeSlot_mem_slots {ℓ : Address V → W} {H : Finset (Address V)} {u : Address V}
    (hu : u ∈ H) : holeSlot ℓ H u ∈ slots (∑ u ∈ H, Finsupp.single (ℓ u) 1) := by
  classical
  rw [mem_slots, holeSlot, sum_single_apply]
  refine Finset.card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.1⟩
  · have := h (Finset.mem_filter.2 ⟨hu, rfl⟩)
    simp at this

/-- **The slots of a finite set of addresses are distinct**: `holeSlot ℓ H` is injective on `H`. -/
theorem holeSlot_injOn (ℓ : Address V → W) (H : Finset (Address V)) :
    Set.InjOn (holeSlot ℓ H) H := by
  classical
  set e := (Countable.exists_injective_nat (Address V)).choose
  have he : Function.Injective e := (Countable.exists_injective_nat (Address V)).choose_spec
  have hlt : ∀ u u', u ∈ H → u' ∈ H → ℓ u = ℓ u' → e u < e u' →
      holeRank ℓ H u < holeRank ℓ H u' := by
    intro u u' hu hu' hl hlt
    refine Finset.card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.1.trans hl, hw.2.2.trans hlt⟩
    · have := h (Finset.mem_filter.2 ⟨hu, hl, hlt⟩)
      simp at this
  intro u hu u' hu' h
  simp only [holeSlot, Prod.mk.injEq] at h
  rcases lt_trichotomy (e u) (e u') with h' | h' | h'
  · exact absurd h.2 (hlt u u' hu hu' h.1 h').ne
  · exact he h'
  · exact absurd h.2 (hlt u' u hu' hu h.1.symm h').ne'

/-- **The slots of the addresses are the child slots**: the slots of the addresses of `H` are the
child slots of the offspring vector counting `H` by label. -/
theorem image_holeSlot (ℓ : Address V → W) (H : Finset (Address V)) [DecidableEq W] :
    H.image (holeSlot ℓ H) = slots (∑ u ∈ H, Finsupp.single (ℓ u) 1) :=
  Finset.eq_of_subset_of_card_le
    (fun x hx => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      exact holeSlot_mem_slots hu)
    (by rw [card_slots_sum_single, Finset.card_image_of_injOn (holeSlot_injOn ℓ H)])

/-- **A product over the child slots is a product over the addresses**: the slots of the
offspring vector counting a finite set `H` by label are the slots of the addresses of `H`. -/
theorem prod_slots_sum_single {M : Type*} [CommMonoid M] (ℓ : Address V → W)
    (H : Finset (Address V)) (F : W × ℕ → M) :
    ∏ x ∈ slots (∑ u ∈ H, Finsupp.single (ℓ u) 1), F x = ∏ u ∈ H, F (holeSlot ℓ H u) := by
  classical
  rw [← image_holeSlot, Finset.prod_image (holeSlot_injOn ℓ H)]

open Classical in
/-- The address of a finite set `H` at a slot `x`, if any. -/
def holeAt (ℓ : Address V → W) (H : Finset (Address V)) (x : W × ℕ) : Option (Address V) :=
  if h : ∃ u ∈ H, holeSlot ℓ H u = x then some h.choose else none

theorem holeAt_holeSlot {ℓ : Address V → W} {H : Finset (Address V)} {u : Address V}
    (hu : u ∈ H) : holeAt ℓ H (holeSlot ℓ H u) = some u := by
  have h : ∃ u' ∈ H, holeSlot ℓ H u' = holeSlot ℓ H u := ⟨u, hu, rfl⟩
  rw [holeAt, dif_pos h]
  exact congrArg some (holeSlot_injOn ℓ H h.choose_spec.1 hu h.choose_spec.2)

end Slots

/-! ### The piece tree -/

section PieceTree

variable [Countable V] (A c) (κ : W → V) (ℓ : Address V → W)

/-- The **children of a piece**: one child per hole of the piece, of the type given by the label
of the hole; a piece with infinitely many holes has no children. -/
def pieceChildren : ∀ _ : W, LabeledTree V P → W →₀ ℕ :=
  fun _ t => ∑ u ∈ holeFinset A c t, Finsupp.single (ℓ u) 1

/-- The **piece sample** from a root of type `w`: at the root, the piece from `κ w'` (the tree
killed at `A`) at every type `w'`; below the child slot `x` of the root, the piece sample from `x.1`
of the subtree sample at the hole in that slot, and `none` at every type at and below a slot of the
root that holds no hole. -/
def pieceSample : W → Sample P → Sample (fun _ : W => LabeledTree V P)
  | _, ω, [] => fun w' => tree (killedChildren A c) (κ w') ω
  | w, ω, x :: a =>
    match holeAt ℓ (holeFinset A c (tree (killedChildren A c) (κ w) ω)) x with
    | some u => pieceSample x.1 (shift u ω) a
    | none => fun _ _ => none

/-- The **piece tree** from a root of type `w`: the labelled tree whose nodes are the root and
the holes of the pieces, each carrying its piece. -/
def pieceTree (w : W) (ω : Sample P) : Address W → Option (Σ _ : W, LabeledTree V P) :=
  tree (pieceChildren A c ℓ) w (pieceSample A c κ ℓ w ω)

variable {A c κ ℓ}

@[simp] theorem pieceSample_nil (w : W) (ω : Sample P) (w' : W) :
    pieceSample A c κ ℓ w ω [] w' = tree (killedChildren A c) (κ w') ω := rfl

theorem shift_pieceSample {w : W} {ω : Sample P} {x : W × ℕ} {u : Address V}
    (h : holeAt ℓ (holeFinset A c (tree (killedChildren A c) (κ w) ω)) x = some u) :
    shift [x] (pieceSample A c κ ℓ w ω) = pieceSample A c κ ℓ x.1 (shift u ω) := by
  funext a
  simp [shift, pieceSample, h]

/-- The root of the piece tree carries the piece from `κ w`. -/
@[simp] theorem pieceTree_nil (w : W) (ω : Sample P) :
    pieceTree A c κ ℓ w ω [] = some ⟨w, tree (killedChildren A c) (κ w) ω⟩ :=
  tree_nil _ _

/-- **Below a hole the piece tree is the piece tree of the subtree at the hole**: at the slot of
a hole `u` of the root's piece, the piece tree from `w` continues as the piece tree from `ℓ u` of
the subtree sample at `u`. -/
theorem pieceTree_holeSlot_cons {w : W} {ω : Sample P} {u : Address V}
    (hu : u ∈ holeFinset A c (tree (killedChildren A c) (κ w) ω)) (a : Address W) :
    pieceTree A c κ ℓ w ω
        (holeSlot ℓ (holeFinset A c (tree (killedChildren A c) (κ w) ω)) u :: a) =
      pieceTree A c κ ℓ (ℓ u) (shift u ω) a := by
  have hs := mem_slots.1 (holeSlot_mem_slots (ℓ := ℓ) hu)
  rw [pieceTree, tree_cons, if_pos (by exact hs)]
  exact congrArg (fun ω' => tree (pieceChildren A c ℓ) (ℓ u) ω' a)
    (shift_pieceSample (holeAt_holeSlot hu))

/-- The child slots of the root of the piece tree are the slots of the holes of the root's
piece. -/
theorem slots_pieceChildren [DecidableEq W] (w : W) (t : LabeledTree V P) :
    slots (pieceChildren A c ℓ w t) = (holeFinset A c t).image (holeSlot ℓ (holeFinset A c t)) :=
  (image_holeSlot ℓ _).symm

end PieceTree

/-! ### The holes of the killed tree -/

/-- **The holes of the piece are the entrances**: the holes at `A` of the tree killed at `A` are
the nodes of the tree that enter `A` at their last slot. -/
theorem holes_tree_killedChildren (R : V) (ω : Sample P) :
    holes A c (tree (killedChildren A c) R ω) = {u | EntersAt A u ∧ IsNode c R ω u} := by
  ext u
  constructor
  · rintro ⟨v, S, i, rfl, hS, hi⟩
    by_cases hv : IsNode (killedChildren A c) R ω v
    · rw [tree_of_isNode hv] at hi
      obtain ⟨hn, hA⟩ := (isNode_killedChildren_iff A).1 hv
      refine ⟨⟨v, (S, i), rfl, hS, hA⟩, (isNode_append R ω v _).2 ⟨hn, ?_⟩⟩
      simpa [markAt] using hi
    · rw [tree_of_not_isNode hv] at hi
      simp at hi
  · rintro ⟨⟨v, ⟨S, i⟩, rfl, hS, hv⟩, hn⟩
    obtain ⟨hn, hi⟩ := (isNode_append R ω v _).1 hn
    have hk : IsNode (killedChildren A c) R ω v := (isNode_killedChildren_iff A).2 ⟨hn, hv⟩
    refine mem_holes_append.2 ⟨hS, ?_⟩
    rw [tree_of_isNode hk]
    simpa [markAt] using hi

/-- **The labels read the types**: when the label of every address ending in the slot `s` lies over
the type `s.1`, the label of a hole of the piece from `R` lies over the type of the hole in the tree
from `R`; the piece tree then carries, at the slot of each hole, the piece of the tree at that hole
(`MarkedGaltonWatson.pieceTree_holeSlot_cons`, `MarkedGaltonWatson.pieceTree_nil`). -/
theorem kappa_label_of_mem_holeFinset {κ : W → V} {ℓ : Address V → W}
    (hℓ : ∀ v s, κ (ℓ (v ++ [s])) = s.1) {R : V} {ω : Sample P} {u : Address V}
    (hu : u ∈ holeFinset A c (tree (killedChildren A c) R ω)) : κ (ℓ u) = typeAt R u := by
  obtain ⟨v, S, i, rfl, -⟩ := (mem_holeFinset.1 hu).2
  rw [hℓ, typeAt_append]
  rfl

/-- **The first-entrance recursion of extinction**: the tree from `R` is finite iff the tree
killed at `A` is finite and the subtree at every node entering `A` is finite. -/
theorem mem_extinct_iff_killedChildren {R : V} {ω : Sample P} :
    ω ∈ Extinct c R ↔ ω ∈ Extinct (killedChildren A c) R ∧
      ∀ u, EntersAt A u → IsNode c R ω u → shift u ω ∈ Extinct c (typeAt R u) := by
  classical
  constructor
  · intro h
    refine ⟨mem_extinct_iff_finite.2 ((mem_extinct_iff_finite.1 h).subset fun u hu =>
      ((isNode_killedChildren_iff A).1 hu).1), fun u _ hn => ?_⟩
    exact (mem_extinct_iff_shift u.length).1 h u (mem_generation.2 ⟨rfl, hn⟩)
  · rintro ⟨hk, hs⟩
    have hkf := mem_extinct_iff_finite.1 hk
    have he : {u | EntersAt A u ∧ IsNode c R ω u}.Finite :=
      finite_entersAt_of_finite_coreLeaves (hkf.subset fun v hv => hv.1)
    refine mem_extinct_iff_finite.2 ((hkf.union (he.biUnion fun u hu =>
      ((mem_extinct_iff_finite.1 (hs u hu.1 hu.2)).image (u ++ ·)))).subset fun w hw => ?_)
    rcases forall_notMem_or_exists_entersAt A w with hA | ⟨u, r, hu, rfl⟩
    · exact Or.inl ((isNode_killedChildren_iff A).2 ⟨hw, hA⟩)
    · obtain ⟨h1, h2⟩ := (isNode_append R ω u r).1 hw
      exact Or.inr (Set.mem_biUnion ⟨hu, h1⟩ ⟨r, h2, rfl⟩)

/-! ### Measurability -/

section Measurability

variable [∀ R, MeasurableSpace (P R)]

/-- The number of children of type `S` at an address of a labelled tree (`0` at a non-node) is a
measurable function of the tree. -/
theorem measurable_elim_tree_apply (hc : MeasurableChildren c) (v : Address V) (S : V) :
    Measurable fun t : LabeledTree V P => (t v).elim 0 fun p => c p.1 p.2 S :=
  have h : Measurable fun p : Σ R, P R => c p.1 p.2 S := measurable_sigma fun R => hc R S
  (show Measurable fun o : Option (Σ R, P R) => o.elim 0 fun p => c p.1 p.2 S from
    fun _ hB => h hB).comp (measurable_pi_apply v)

theorem measurableSet_mem_holes (hc : MeasurableChildren c) (u : Address V) :
    MeasurableSet {t : LabeledTree V P | u ∈ holes A c t} := by
  rcases List.eq_nil_or_concat u with rfl | ⟨v, ⟨S, i⟩, rfl⟩
  · convert MeasurableSet.empty
    exact Set.eq_empty_of_forall_notMem fun t h => nil_notMem_holes h
  · simp only [List.concat_eq_append, mem_holes_append]
    by_cases hS : S ∈ A
    · simp only [hS, true_and]
      exact measurable_elim_tree_apply hc v S MeasurableSet.of_discrete
    · simp [hS]

/-- **The piece is known from the marks off the subtrees at the entrances**: the tree killed at
`A` is measurable for the marks at the addresses with no slot in `A`. -/
theorem measurable_tree_killedChildren (hc : MeasurableChildren c) (R : V) :
    Measurable[marksAt {w : Address V | ∀ s ∈ w, s.1 ∉ A}]
      (tree (P := P) (killedChildren A c) R) := by
  classical
  refine @measurable_pi_lambda _ _ _ (marksAt _) _ _ fun u => ?_
  by_cases hu : ∀ s ∈ u, s.1 ∉ A
  · have hm : Measurable[marksAt {w : Address V | ∀ s ∈ w, s.1 ∉ A}] fun ω : Sample P =>
        (some ⟨typeAt R u, markAt R ω u⟩ : Option (Σ R, P R)) :=
      measurable_some.comp ((measurable_sigmaMk _).comp
        ((measurable_pi_apply _).comp (measurable_apply_marksAt (S := {w : Address V |
          ∀ s ∈ w, s.1 ∉ A}) hu)))
    exact Measurable.ite (measurableSet_isNode_killedChildren hc A R u) hm measurable_const
  · have h : (fun ω : Sample P => tree (killedChildren A c) R ω u) = fun _ => none :=
      funext fun ω => tree_of_not_isNode fun h => hu ((isNode_killedChildren_iff A).1 h).2
    rw [h]
    exact measurable_const

variable [Countable V]

theorem measurableSet_holes_finite (hc : MeasurableChildren c) :
    MeasurableSet {t : LabeledTree V P | (holes A c t).Finite} := by
  have h : {t : LabeledTree V P | (holes A c t).Finite} =
      ⋃ F : Finset (Address V), ⋂ u, {t | u ∈ holes A c t → u ∈ F} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    exact ⟨fun hf => ⟨hf.toFinset, fun u hu => hf.mem_toFinset.2 hu⟩,
      fun ⟨F, hF⟩ => F.finite_toSet.subset fun u hu => hF u hu⟩
  rw [h]
  refine MeasurableSet.iUnion fun F => MeasurableSet.iInter fun u => ?_
  by_cases hu : u ∈ F
  · simp [hu]
  · convert (measurableSet_mem_holes (A := A) hc u).compl using 1
    ext
    simp [hu]

theorem measurableSet_holeFinset_eq (hc : MeasurableChildren c) (F : Finset (Address V)) :
    MeasurableSet {t : LabeledTree V P | holeFinset A c t = F} := by
  have h : {t : LabeledTree V P | holeFinset A c t = F} =
      ({t | (holes A c t).Finite} ∩ ⋂ u, {t | u ∈ holes A c t ↔ u ∈ F}) ∪
        ({t | (holes A c t).Finite}ᶜ ∩ {_t | (∅ : Finset (Address V)) = F}) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
    by_cases hf : (holes A c t).Finite
    · rw [show holeFinset A c t = hf.toFinset from dif_pos hf]
      simp only [hf, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro rfl u
        exact hf.mem_toFinset.symm
      · intro hu
        ext u
        rw [hf.mem_toFinset]
        exact hu u
    · rw [show holeFinset A c t = ∅ from dif_neg hf]
      simp [hf]
  rw [h]
  refine ((measurableSet_holes_finite hc).inter (MeasurableSet.iInter fun u => ?_)).union
    ((measurableSet_holes_finite hc).compl.inter ?_)
  · by_cases hu : u ∈ F
    · convert measurableSet_mem_holes (A := A) hc u using 1
      ext
      simp [hu]
    · convert (measurableSet_mem_holes (A := A) hc u).compl using 1
      ext
      simp [hu]
  · by_cases hF : (∅ : Finset (Address V)) = F
    · simp [hF]
    · simp [hF]

/-- The children counts of the pieces are measurable. -/
theorem measurableChildren_pieceChildren (hc : MeasurableChildren c) (ℓ : Address V → W) :
    MeasurableChildren (pieceChildren (P := P) A c ℓ) := fun _ w' =>
  measurable_apply_of_measurableSet_eq measurable_id (measurableSet_holeFinset_eq hc)
    (F := fun H (_ : LabeledTree V P) => (∑ u ∈ H, Finsupp.single (ℓ u) 1 : W →₀ ℕ) w')
    fun _ => measurable_const

variable {κ : W → V} {ℓ : Address V → W}

theorem measurable_pieceSample (hc : MeasurableChildren c) (w : W) :
    Measurable (pieceSample A c κ ℓ w) := by
  refine measurable_pi_lambda _ fun a => ?_
  induction a generalizing w with
  | nil =>
    exact measurable_pi_lambda _ fun w' =>
      (measurable_tree_killedChildren hc (κ w')).mono (marksAt_le _) le_rfl
  | cons x a ih =>
    have hT : ∀ b : Option (Address V), MeasurableSet {ω : Sample P |
        holeAt ℓ (holeFinset A c (tree (killedChildren A c) (κ w) ω)) x = b} := fun b => by
      have h : {ω : Sample P | holeAt ℓ (holeFinset A c (tree (killedChildren A c) (κ w) ω)) x =
          b} = ⋃ H ∈ {H : Finset (Address V) | holeAt ℓ H x = b},
            (tree (killedChildren A c) (κ w)) ⁻¹' {t | holeFinset A c t = H} := by
        ext ω
        simp
      rw [h]
      exact MeasurableSet.biUnion (Set.to_countable _) fun H _ =>
        ((measurable_tree_killedChildren hc (κ w)).mono (marksAt_le _) le_rfl)
          (measurableSet_holeFinset_eq hc H)
    exact measurable_apply_of_measurableSet_eq measurable_id hT
      (F := fun b ω => match b with
        | some u => pieceSample A c κ ℓ x.1 (shift u ω) a
        | none => fun _ => (fun _ => none : LabeledTree V P))
      fun b => by
        cases b with
        | some u => exact (ih x.1).comp (measurable_shift u)
        | none => exact measurable_const

/-- **The piece tree is measurable**: `pieceTree A c κ ℓ w` is measurable when the children counts
are. -/
theorem measurable_pieceTree (hc : MeasurableChildren c) (w : W) :
    Measurable (pieceTree A c κ ℓ w) :=
  (measurable_tree (measurableChildren_pieceChildren hc ℓ) w).comp (measurable_pieceSample hc w)

end Measurability

/-! ### Finiteness of the piece tree -/

section Finiteness

variable [Countable V] {κ : W → V} {ℓ : Address V → W}

/-- **Extinction of the piece tree through the holes**: the piece tree from `w` is finite iff the
piece tree from the label of every hole of the root's piece, of the subtree at the hole, is. -/
theorem mem_extinct_pieceSample_iff {w : W} {ω : Sample P} :
    pieceSample A c κ ℓ w ω ∈ Extinct (pieceChildren A c ℓ) w ↔
      ∀ u ∈ holeFinset A c (tree (killedChildren A c) (κ w) ω),
        pieceSample A c κ ℓ (ℓ u) (shift u ω) ∈ Extinct (pieceChildren A c ℓ) (ℓ u) := by
  classical
  rw [mem_extinct_iff_slots, show pieceSample A c κ ℓ w ω [] w =
    tree (killedChildren A c) (κ w) ω from rfl, slots_pieceChildren]
  constructor
  · intro h u hu
    have := h _ (Finset.mem_image_of_mem _ hu)
    rwa [shift_pieceSample (holeAt_holeSlot hu)] at this
  · intro h x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    rw [shift_pieceSample (holeAt_holeSlot hu)]
    exact h u hu

/-- **A finite tree has a finite piece tree**: when the label of every address ending in `s` lies
over `s.1`, the piece tree of a finite tree is finite. -/
theorem mem_extinct_pieceSample (hℓ : ∀ v s, κ (ℓ (v ++ [s])) = s.1) {w : W} {ω : Sample P}
    (h : ω ∈ Extinct c (κ w)) : pieceSample A c κ ℓ w ω ∈ Extinct (pieceChildren A c ℓ) w := by
  obtain ⟨N, hN⟩ := h
  induction N generalizing w ω with
  | zero => simp at hN
  | succ N ih =>
    rw [mem_extinct_pieceSample_iff]
    intro u hu
    have hu' := (mem_holeFinset.1 hu).2
    rw [holes_tree_killedChildren] at hu'
    have hlen : 1 ≤ u.length := by
      obtain ⟨v, s, rfl, -⟩ := hu'.1
      simp
    refine ih (w := ℓ u) (ω := shift u ω) ?_
    rw [kappa_label_of_mem_holeFinset hℓ hu]
    refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
    have hw := mem_generation_add.2 ⟨u, mem_generation.2 ⟨rfl, hu'.2⟩, v, hv, rfl⟩
    rw [generation_eq_empty_of_le (show N + 1 ≤ u.length + N by omega) hN] at hw
    simp at hw

/-- **A finite piece tree of finite pieces is a finite tree**: when the label of every address
ending in `s` lies over `s.1` and the piece below the root and below every node of a type in `A`
is finite, the tree is finite as soon as its piece tree is. -/
theorem mem_extinct_of_mem_extinct_pieceSample (hℓ : ∀ v s, κ (ℓ (v ++ [s])) = s.1) {w : W}
    {ω : Sample P} (hfin : ∀ u, IsNode c (κ w) ω u → (u = [] ∨ typeAt (κ w) u ∈ A) →
      shift u ω ∈ Extinct (killedChildren A c) (typeAt (κ w) u))
    (h : pieceSample A c κ ℓ w ω ∈ Extinct (pieceChildren A c ℓ) w) : ω ∈ Extinct c (κ w) := by
  classical
  obtain ⟨N, hN⟩ := h
  induction N generalizing w ω with
  | zero => simp at hN
  | succ N ih =>
    have hk : ω ∈ Extinct (killedChildren A c) (κ w) := by
      simpa using hfin [] trivial (Or.inl rfl)
    refine mem_extinct_iff_killedChildren.2 ⟨hk, fun u he hn => ?_⟩
    have hholes : (holes A c (tree (killedChildren A c) (κ w) ω)).Finite := by
      rw [holes_tree_killedChildren]
      exact finite_entersAt_of_finite_coreLeaves ((mem_extinct_iff_finite.1 hk).subset
        fun v hv => hv.1)
    have hu : u ∈ holeFinset A c (tree (killedChildren A c) (κ w) ω) := by
      rw [mem_holeFinset, holes_tree_killedChildren]
      exact ⟨by rwa [← holes_tree_killedChildren], he, hn⟩
    have hκ := kappa_label_of_mem_holeFinset hℓ hu
    rw [← hκ]
    refine ih (w := ℓ u) (ω := shift u ω) (fun u' hn' hu' => ?_) ?_
    · rw [hκ, ← typeAt_append, shift_shift]
      refine hfin (u ++ u') ((isNode_append _ _ _ _).2 ⟨hn, by rwa [← hκ]⟩) (Or.inr ?_)
      rcases hu' with rfl | hu'
      · rw [List.append_nil]
        exact he.typeAt_mem _
      · rwa [typeAt_append, ← hκ]
    · refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      have hx : holeSlot ℓ (holeFinset A c (tree (killedChildren A c) (κ w) ω)) u ∈
          slots (pieceChildren A c ℓ w (pieceSample A c κ ℓ w ω [] w)) :=
        holeSlot_mem_slots (ℓ := ℓ) hu
      have hv' : v ∈ generation (pieceChildren A c ℓ) N
          (holeSlot ℓ (holeFinset A c (tree (killedChildren A c) (κ w) ω)) u).1
          (shift [holeSlot ℓ (holeFinset A c (tree (killedChildren A c) (κ w) ω)) u]
            (pieceSample A c κ ℓ w ω)) := by
        rw [shift_pieceSample (holeAt_holeSlot hu)]
        exact hv
      have h1 : [holeSlot ℓ (holeFinset A c (tree (killedChildren A c) (κ w) ω)) u] ∈
          generation (pieceChildren A c ℓ) 1 w (pieceSample A c κ ℓ w ω) :=
        mem_generation_one.2 ⟨_, hx, rfl⟩
      have hw := (mem_generation_add (m := 1) (n := N)).2 ⟨_, h1, v, hv', rfl⟩
      rw [show 1 + N = N + 1 by omega, hN] at hw
      simp at hw

end Finiteness

/-! ### The branching property at the holes of the piece -/

section Line

variable [∀ R, MeasurableSpace (P R)] [Countable V]

/-- Events decided by the marks at the addresses with no slot in `A` are, on each value `t` of the
hole set of the piece, decided by the marks outside the subtrees at `t`. -/
theorem measurableSet_inter_holeFinset_eq (hc : MeasurableChildren c) (R : V)
    {S : Set (Sample P)} (hS : MeasurableSet[marksAt {w : Address V | ∀ s ∈ w, s.1 ∉ A}] S)
    (t : Finset (Address V)) :
    MeasurableSet[marksAt (outside (t : Set (Address V)))]
      (S ∩ {ω | holeFinset A c (tree (killedChildren A c) R ω) = t}) := by
  have hJ : MeasurableSet[marksAt {w : Address V | ∀ s ∈ w, s.1 ∉ A}]
      {ω : Sample P | holeFinset A c (tree (killedChildren A c) R ω) = t} :=
    measurable_tree_killedChildren hc R (measurableSet_holeFinset_eq hc t)
  by_cases ht : ∀ u ∈ t, EntersAt A u
  · exact marksAt_mono (fun w hw => mem_outside.2 fun u hu => (ht u hu).not_prefix hw) _
      (hS.inter hJ)
  · convert MeasurableSet.empty using 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro - rfl
    refine ht fun u hu => ?_
    have h := (mem_holeFinset.1 hu).2
    rw [holes_tree_killedChildren] at h
    exact h.1

/-- **The holes of the piece form a stopping line**: the hole set of the piece from `R`, finite
or replaced by the empty set, is prefix-free and known from the marks outside the subtrees at its
values. -/
theorem isStoppingLine_holeFinset (hc : MeasurableChildren c) (R : V) :
    IsStoppingLine fun ω : Sample P => holeFinset A c (tree (killedChildren A c) R ω) := by
  refine ⟨fun ω u hu u' hu' hp => ?_, fun t => by
    simpa using measurableSet_inter_holeFinset_eq hc R MeasurableSet.univ t⟩
  have h1 := (mem_holeFinset.1 hu).2
  have h2 := (mem_holeFinset.1 hu').2
  rw [holes_tree_killedChildren] at h1 h2
  exact h1.1.eq_of_prefix h2.1 hp

/-- A function of the marks at the addresses with no slot in `A` is known before the holes of
the piece. -/
theorem measurable_measurableSpace_isStoppingLine_holeFinset (hc : MeasurableChildren c) (R : V)
    {G : Sample P → ℝ≥0∞} (hG : Measurable[marksAt {w : Address V | ∀ s ∈ w, s.1 ∉ A}] G) :
    Measurable[(isStoppingLine_holeFinset (A := A) hc R).measurableSpace] G :=
  fun _ hB t => measurableSet_inter_holeFinset_eq hc R (hG hB) t

variable (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-- **The Markov property at a stopping line, with functions read from the line**: for `G ≥ 0`
measurable before the line and measurable `f t u ≥ 0`,
`𝔼[G · ∏_{u ∈ J} f J u (shift u ω)] = 𝔼[G · ∏_{u ∈ J} 𝔼[f J u]]`. -/
theorem IsStoppingLine.lintegral_mul_prod_shift_line {J : Sample P → Finset (Address V)}
    (hJ : IsStoppingLine J) {G : Sample P → ℝ≥0∞} (hG : Measurable[hJ.measurableSpace] G)
    {f : Finset (Address V) → Address V → Sample P → ℝ≥0∞} (hf : ∀ t u, Measurable (f t u)) :
    ∫⁻ ω, G ω * ∏ u ∈ J ω, f (J ω) u (shift u ω) ∂markArrayLaw μ =
      ∫⁻ ω, G ω * ∏ u ∈ J ω, ∫⁻ ω', f (J ω) u ω' ∂markArrayLaw μ ∂markArrayLaw μ := by
  classical
  have hGt : ∀ t, Measurable[hJ.measurableSpace] ({ω | J ω = t}.indicator G) := fun t =>
    hG.indicator (hJ.measurableSet_eq t)
  have hGt' : ∀ t, Measurable ({ω | J ω = t}.indicator G) := fun t =>
    (hGt t).mono hJ.measurableSpace_le le_rfl
  have hsplit : ∀ (H : Finset (Address V) → Sample P → ℝ≥0∞) ω,
      G ω * H (J ω) ω = ∑' t, {ω | J ω = t}.indicator G ω * H t ω := by
    intro H ω
    rw [tsum_eq_single (J ω) fun t ht => by simp [Set.indicator, Ne.symm ht]]
    simp [Set.indicator]
  have hrep : ∀ t (H : Finset (Address V) → Sample P → ℝ≥0∞) ω,
      {ω | J ω = t}.indicator G ω * H (J ω) ω = {ω | J ω = t}.indicator G ω * H t ω := by
    intro t H ω
    by_cases h : J ω = t
    · rw [h]
    · simp [Set.indicator, h]
  have key : ∀ t, ∫⁻ ω, {ω | J ω = t}.indicator G ω * ∏ u ∈ t, f t u (shift u ω)
      ∂markArrayLaw μ = ∫⁻ ω, {ω | J ω = t}.indicator G ω * ∏ u ∈ t,
        ∫⁻ ω', f t u ω' ∂markArrayLaw μ ∂markArrayLaw μ := by
    intro t
    have h := hJ.lintegral_mul_prod_shift μ (hGt t) (hf t)
    rw [lintegral_congr fun ω => hrep t (fun t' ω => ∏ u ∈ t', f t u (shift u ω)) ω] at h
    rw [lintegral_congr fun ω => hrep t (fun t' _ => ∏ u ∈ t', ∫⁻ ω', f t u ω' ∂markArrayLaw μ)
      ω] at h
    exact h
  calc ∫⁻ ω, G ω * ∏ u ∈ J ω, f (J ω) u (shift u ω) ∂markArrayLaw μ
      = ∑' t, ∫⁻ ω, {ω | J ω = t}.indicator G ω * ∏ u ∈ t, f t u (shift u ω)
          ∂markArrayLaw μ := by
        rw [lintegral_congr fun ω => hsplit (fun t ω => ∏ u ∈ t, f t u (shift u ω)) ω]
        exact lintegral_tsum fun t => ((hGt' t).mul (Finset.measurable_prod _ fun u _ =>
          (hf t u).comp (measurable_shift u))).aemeasurable
    _ = ∑' t, ∫⁻ ω, {ω | J ω = t}.indicator G ω * ∏ u ∈ t,
          ∫⁻ ω', f t u ω' ∂markArrayLaw μ ∂markArrayLaw μ := tsum_congr key
    _ = _ := by
        rw [lintegral_congr fun ω => hsplit (fun t _ => ∏ u ∈ t,
          ∫⁻ ω', f t u ω' ∂markArrayLaw μ) ω]
        exact (lintegral_tsum fun t => ((hGt' t).mul_const _).aemeasurable).symm

end Line

/-! ### The law of the piece tree -/

section Law

variable [∀ R, MeasurableSpace (P R)] [Countable V] [Countable W] (μ : ∀ R, Measure (P R))
  [∀ R, IsProbabilityMeasure (μ R)] {κ : W → V} {ℓ : Address V → W}

open Classical in
/-- **The cylinder identity of the piece tree**: for a cylinder at addresses of depth `< n`, its
probability under the piece tree of the sample equals its probability under the marked branching
process whose type-`w` marks are pieces from `κ w` and whose children are the labelled holes. -/
theorem lintegral_prod_indicator_pieceTree (hc : MeasurableChildren c) (n : ℕ) (w : W)
    (I : Finset (Address W)) {C : Address W → Set (Option (Σ _ : W, LabeledTree V P))}
    (hC : ∀ a, MeasurableSet (C a)) (hI : ∀ a ∈ I, a.length < n) :
    ∫⁻ ω, ∏ a ∈ I, (C a).indicator 1 (pieceTree A c κ ℓ w ω a) ∂markArrayLaw μ =
      ∫⁻ ω, ∏ a ∈ I, (C a).indicator 1 (tree (pieceChildren A c ℓ) w ω a)
        ∂markArrayLaw fun w => treeLaw (killedChildren A c) μ (κ w) := by
  have hμ' : ∀ w, IsProbabilityMeasure (treeLaw (killedChildren A c) μ (κ w)) := fun w =>
    isProbabilityMeasure_treeLaw (hc.killedChildren A) μ (κ w)
  have hc' := measurableChildren_pieceChildren (P := P) (A := A) hc ℓ
  induction n generalizing w I C with
  | zero =>
    have hI0 : I = ∅ := eq_empty_of_forall_notMem fun u hu => Nat.not_lt_zero _ (hI u hu)
    subst hI0
    simp
  | succ n ih =>
    set μ' : ∀ _ : W, Measure (LabeledTree V P) := fun w =>
      treeLaw (killedChildren A c) μ (κ w) with hμ'_def
    set c' := pieceChildren (P := P) A c ℓ with hc'_def
    set Ix : W × ℕ → Finset (Address W) := fun x => I.preimage (x :: ·)
      List.cons_injective.injOn with hIx_def
    set G : W × ℕ → Sample (fun _ : W => LabeledTree V P) → ℝ≥0∞ := fun x ω' =>
      ∏ v ∈ Ix x, (C (x :: v)).indicator 1 (tree c' x.1 ω' v) with hG
    set Wf : (W →₀ ℕ) → LabeledTree V P → ℝ≥0∞ := fun f y => ∏ u ∈ I, if hu : u = [] then
      (C []).indicator 1 (some ⟨w, y⟩) else if u.head hu ∈ slots f then 1
        else (C u).indicator 1 none with hW_def
    have hWf : ∀ f, Measurable (Wf f) := fun f => Finset.measurable_prod _ fun u _ => by
      by_cases hu : u = []
      · subst hu
        simp only [dif_pos]
        exact (measurable_one.indicator (hC [])).comp (measurable_some.comp (measurable_sigmaMk w))
      · simp only [dif_neg hu]
        exact measurable_const
    have hW : Measurable fun y : LabeledTree V P => Wf (c' w y) y :=
      measurable_apply_of_measurableSet_eq measurable_id (hc'.measurableSet_eq w id) (F := Wf) hWf
    have hGm : ∀ x, Measurable (G x) := fun x =>
      measurable_prod_indicator_tree hc' (Ix x) (fun v => hC _) x.1
    have hIx : ∀ x, ∀ v ∈ Ix x, v.length < n := fun x v hv => by
      have h := hI _ (mem_preimage.1 hv)
      simp only [List.length_cons] at h
      omega
    have hstep : ∀ x : W × ℕ, ∫⁻ ω, G x (pieceSample A c κ ℓ x.1 ω) ∂markArrayLaw μ =
        ∫⁻ ω', G x ω' ∂markArrayLaw μ' := fun x =>
      ih x.1 (Ix x) (fun v => hC _) (hIx x)
    have hy := measurable_tree_killedChildren (P := P) (A := A) hc (κ w)
    have hJ := isStoppingLine_holeFinset (P := P) (A := A) hc (κ w)
    calc ∫⁻ ω, ∏ a ∈ I, (C a).indicator 1 (pieceTree A c κ ℓ w ω a) ∂markArrayLaw μ
        = ∫⁻ ω, Wf (c' w (tree (killedChildren A c) (κ w) ω))
            (tree (killedChildren A c) (κ w) ω) *
            ∏ u ∈ holeFinset A c (tree (killedChildren A c) (κ w) ω),
              G (holeSlot ℓ (holeFinset A c (tree (killedChildren A c) (κ w) ω)) u)
                (pieceSample A c κ ℓ (ℓ u) (shift u ω)) ∂markArrayLaw μ := by
          refine lintegral_congr fun ω => ?_
          rw [pieceTree, prod_indicator_tree_eq]
          congr 1
          rw [show pieceChildren A c ℓ w (pieceSample A c κ ℓ w ω [] w) = ∑ u ∈ holeFinset A c
            (tree (killedChildren A c) (κ w) ω), Finsupp.single (ℓ u) 1 from rfl,
            prod_slots_sum_single]
          refine Finset.prod_congr rfl fun u hu => ?_
          rw [shift_pieceSample (holeAt_holeSlot hu)]
          rfl
      _ = ∫⁻ ω, Wf (c' w (tree (killedChildren A c) (κ w) ω))
            (tree (killedChildren A c) (κ w) ω) *
            ∏ u ∈ holeFinset A c (tree (killedChildren A c) (κ w) ω),
              ∫⁻ ω', G (holeSlot ℓ (holeFinset A c (tree (killedChildren A c) (κ w) ω)) u)
                (pieceSample A c κ ℓ (ℓ u) ω') ∂markArrayLaw μ ∂markArrayLaw μ :=
          hJ.lintegral_mul_prod_shift_line μ
            (measurable_measurableSpace_isStoppingLine_holeFinset hc (κ w) (hW.comp hy))
            (f := fun t u ω' => G (holeSlot ℓ t u) (pieceSample A c κ ℓ (ℓ u) ω'))
            fun t u => (hGm _).comp (measurable_pieceSample hc _)
      _ = ∫⁻ ω, Wf (c' w (tree (killedChildren A c) (κ w) ω))
            (tree (killedChildren A c) (κ w) ω) *
            ∏ x ∈ slots (c' w (tree (killedChildren A c) (κ w) ω)),
              ∫⁻ ω', G x ω' ∂markArrayLaw μ' ∂markArrayLaw μ := by
          refine lintegral_congr fun ω => ?_
          rw [show c' w (tree (killedChildren A c) (κ w) ω) = ∑ u ∈ holeFinset A c
            (tree (killedChildren A c) (κ w) ω), Finsupp.single (ℓ u) 1 from rfl,
            prod_slots_sum_single]
          exact congrArg _ (Finset.prod_congr rfl fun u _ => hstep _)
      _ = ∫⁻ y, Wf (c' w y) y * ∏ x ∈ slots (c' w y), ∫⁻ ω', G x ω' ∂markArrayLaw μ' ∂μ' w := by
          have hm : Measurable fun y => Wf (c' w y) y *
              ∏ x ∈ slots (c' w y), ∫⁻ ω', G x ω' ∂markArrayLaw μ' :=
            hW.mul (measurable_apply_of_measurableSet_eq measurable_id
              (hc'.measurableSet_eq w (fun f => slots f))
              (F := fun t (_ : LabeledTree V P) => ∏ x ∈ t, ∫⁻ ω', G x ω' ∂markArrayLaw μ')
              fun _ => measurable_const)
          rw [show μ' w = (markArrayLaw μ).map (tree (killedChildren A c) (κ w)) from rfl,
            lintegral_map hm (hy.mono (marksAt_le _) le_rfl)]
      _ = ∫⁻ ω', Wf (c' w (ω' [] w)) (ω' [] w) *
            ∏ x ∈ slots (c' w (ω' [] w)), G x (shift [x] ω') ∂markArrayLaw μ' :=
          (lintegral_mul_prod_slots μ' hc' w hW hGm).symm
      _ = _ := lintegral_congr fun ω' => by rw [prod_indicator_tree_eq]

/-- **The piece tree is a marked branching process**: cut the tree of a marked branching process
from `κ w` at its nodes of types in `A`, and give each hole of a piece the label `ℓ` of its
address in the piece. The tree of the pieces has the law of the marked branching process on the
labels whose type-`w'` marks are the pieces from `κ w'`, with the law of the tree killed at `A`,
and whose children are the holes of the piece, by label. -/
theorem treeLaw_pieceChildren (hc : MeasurableChildren c) (w : W) :
    treeLaw (pieceChildren A c ℓ) (fun w => treeLaw (killedChildren A c) μ (κ w)) w =
      (markArrayLaw μ).map (pieceTree A c κ ℓ w) := by
  have hμ' : ∀ w, IsProbabilityMeasure (treeLaw (killedChildren A c) μ (κ w)) := fun w =>
    isProbabilityMeasure_treeLaw (hc.killedChildren A) μ (κ w)
  have hc' := measurableChildren_pieceChildren (P := P) (A := A) hc ℓ
  have hT := measurable_tree (P := fun _ : W => LabeledTree V P) hc' w
  have hT' := measurable_pieceTree (A := A) (κ := κ) (ℓ := ℓ) hc w
  have : IsProbabilityMeasure ((markArrayLaw μ).map (pieceTree A c κ ℓ w)) :=
    Measure.isProbabilityMeasure_map hT'.aemeasurable
  have : IsProbabilityMeasure
      (treeLaw (pieceChildren A c ℓ) (fun w => treeLaw (killedChildren A c) μ (κ w)) w) :=
    isProbabilityMeasure_treeLaw hc' _ w
  have key : ∀ (I : Finset (Address W)) (t : Address W → Set (Option (Σ _ : W, LabeledTree V P))),
      (∀ u, MeasurableSet (t u)) →
      treeLaw (pieceChildren A c ℓ) (fun w => treeLaw (killedChildren A c) μ (κ w)) w
          ((I : Set (Address W)).pi t) =
        (markArrayLaw μ).map (pieceTree A c κ ℓ w) ((I : Set (Address W)).pi t) := by
    intro I t ht
    have hS : MeasurableSet ((I : Set (Address W)).pi t) :=
      MeasurableSet.pi I.countable_toSet fun u _ => ht u
    rw [treeLaw, Measure.map_apply hT hS, Measure.map_apply hT' hS,
      ← lintegral_indicator_one (hT hS), ← lintegral_indicator_one (hT' hS)]
    have h1 : (tree (pieceChildren A c ℓ) w ⁻¹' (I : Set (Address W)).pi t).indicator 1 =
        fun ω => ∏ u ∈ I, (t u).indicator (1 : Option (Σ _ : W, LabeledTree V P) → ℝ≥0∞)
          (tree (pieceChildren A c ℓ) w ω u) :=
      funext fun ω => Set.indicator_pi_one_apply I t (tree (pieceChildren A c ℓ) w ω)
    have h2 : (pieceTree A c κ ℓ w ⁻¹' (I : Set (Address W)).pi t).indicator 1 =
        fun ω => ∏ u ∈ I, (t u).indicator (1 : Option (Σ _ : W, LabeledTree V P) → ℝ≥0∞)
          (pieceTree A c κ ℓ w ω u) :=
      funext fun ω => Set.indicator_pi_one_apply I t (pieceTree A c κ ℓ w ω)
    rw [h1, h2]
    exact (lintegral_prod_indicator_pieceTree μ hc (I.sup List.length + 1) w I ht
      fun u hu => Nat.lt_succ_of_le (le_sup hu)).symm
  refine ext_of_generate_finite _ generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      fun _ => by simp) ?_ ?_
  · rintro S ⟨I, t, ht, rfl⟩
    exact key I t fun u => ht u (Set.mem_univ u)
  · have h := key ∅ (fun _ => Set.univ) fun _ => MeasurableSet.univ
    simp only [Finset.coe_empty, Set.empty_pi] at h
    exact h

/-- **The piece process dies out with the same probability as the tree**: when the label of every
address ending in `s` lies over `s.1` and almost surely the piece below the root and below every
node of a type in `A` is finite, the extinction probability of the marked branching process of the
pieces from `w` is the extinction probability of the tree from `κ w`. -/
theorem markArrayLaw_extinct_pieceChildren (hc : MeasurableChildren c)
    (hℓ : ∀ v s, κ (ℓ (v ++ [s])) = s.1) (w : W)
    (hfin : ∀ᵐ ω ∂markArrayLaw μ, ∀ u, IsNode c (κ w) ω u → (u = [] ∨ typeAt (κ w) u ∈ A) →
      shift u ω ∈ Extinct (killedChildren A c) (typeAt (κ w) u)) :
    markArrayLaw (fun w => treeLaw (killedChildren A c) μ (κ w))
        (Extinct (pieceChildren A c ℓ) w) = markArrayLaw μ (Extinct c (κ w)) := by
  have hc' := measurableChildren_pieceChildren (P := P) (A := A) hc ℓ
  set E : Set (Address W → Option (Σ _ : W, LabeledTree V P)) :=
    {t | {a | (t a).isSome}.Finite} with hE
  have hEm : MeasurableSet E := by
    have h : E = ⋃ F : Finset (Address W), ⋂ a, {t | a ∈ F ∨ t a = none} := by
      ext t
      simp only [hE, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro hf
        refine ⟨hf.toFinset, fun a => ?_⟩
        by_cases ha : (t a).isSome
        · exact Or.inl (hf.mem_toFinset.2 ha)
        · exact Or.inr (Option.not_isSome_iff_eq_none.1 ha)
      · rintro ⟨F, hF⟩
        refine F.finite_toSet.subset fun a ha => ?_
        rcases hF a with h | h
        · exact h
        · simp [h] at ha
    rw [h]
    refine MeasurableSet.iUnion fun F => MeasurableSet.iInter fun a => ?_
    by_cases ha : a ∈ F
    · simp [ha]
    · have hm : MeasurableSet {t : Address W → Option (Σ _ : W, LabeledTree V P) | t a = none} :=
        (measurable_pi_apply (X := fun _ : Address W => Option (Σ _ : W, LabeledTree V P)) a)
          measurableSet_none
      simpa [ha] using hm
  have hext : ∀ (w : W), (Extinct (pieceChildren A c ℓ) w :
      Set (Sample fun _ : W => LabeledTree V P)) = tree (pieceChildren A c ℓ) w ⁻¹' E := by
    intro w
    ext ω
    exact mem_extinct_iff_finite_tree
  rw [hext, ← Measure.map_apply (measurable_tree hc' w) hEm]
  change treeLaw (pieceChildren A c ℓ) (fun w => treeLaw (killedChildren A c) μ (κ w)) w E = _
  rw [treeLaw_pieceChildren μ hc w, Measure.map_apply (measurable_pieceTree hc w) hEm]
  refine measure_congr ?_
  filter_upwards [hfin] with ω hω
  change (pieceSample A c κ ℓ w ω ∈ tree (pieceChildren A c ℓ) w ⁻¹' E) = (ω ∈ Extinct c (κ w))
  rw [← hext]
  exact propext ⟨mem_extinct_of_mem_extinct_pieceSample hℓ hω, mem_extinct_pieceSample hℓ⟩

end Law

end MarkedGaltonWatson
