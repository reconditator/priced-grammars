/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.List.Pi
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
public import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw

/-!
# Listing the derivations of a given size, and exact-size uniform sampling by unranking

Fix an order on the productions of every rule and on the references of every production. The
derivations from a rule `R` that apply exactly `n` productions then come in one **canonical list**:
by the root production, then by the tuple of the children's sizes (lexicographically, the first
child most significant), then by the tuple of the children's own positions in their canonical lists
(again lexicographically, the first child most significant). This module defines that list, the
**rank** of a derivation (its position in the list of its own size) and its inverse, the **global
index** (by size, then canonically), and the **probability order** of the derivations under given
rows. Drawing a position uniformly among the `d_n` positions of the derivations of size `n` and
returning the derivation at that position (`SizeEnumeration.unrank`) samples uniformly from the
derivations of size `n`: each gets mass `d_n⁻¹`, and every other derivation gets mass `0`. On a
preconditioned productive grammar this is also the Boltzmann law at any positive parameter below the
radius of convergence of the counting series, conditioned on the size `n`.

## Main definitions

* `SizeEnumeration.EnumOrder` — the order data: a duplicate-free complete list of the productions
  of every rule and of the references of every production.
* `SizeEnumeration.sizeTuples` — the size tuples of the children of a production that total `m`,
  in lexicographic order.
* `SizeEnumeration.canonList` — the canonical list of the derivations from `R` of size `n`.
* `SizeEnumeration.rank`, `SizeEnumeration.unrank` — the position of a derivation in the list of
  its own size, and the derivation at a position.
* `SizeEnumeration.globalIndex`, `SizeEnumeration.globalUnrank` — the index of a derivation among
  all derivations from the start, by size and then canonically, and its inverse.
* `SizeEnumeration.ProbBefore`, `SizeEnumeration.probRank`, `SizeEnumeration.probRankUpTo` — the
  probability order at rows `Q` (larger probability first, ties by global index) and the number
  of derivations strictly before a given one, in all and among those of size at most `L`.

## Main results

### The canonical list and ranking

* `SizeEnumeration.canonList_succ` — the canonical list satisfies its defining recursion.
* `SizeEnumeration.mem_canonList_iff` — the canonical list at size `n` contains exactly the
  derivations of size `n`.
* `SizeEnumeration.nodup_canonList` — it has no duplicates.
* `SizeEnumeration.length_canonList` — its length is the exact count of derivations of size `n`.
* `SizeEnumeration.rank_lt`, `SizeEnumeration.unrank_rank`, `SizeEnumeration.rank_unrank` —
  rank and unrank are inverse bijections between the derivations of size `n` and the positions
  below the exact count.
* `SizeEnumeration.unrank_bijection` — at every size, the unrank has that size and rank its index,
  and every derivation of that size is an unrank.
* `SizeEnumeration.preimage_unrank_singleton` — the positions unranked to a derivation: its rank
  when it has the size, none otherwise.
* `SizeEnumeration.globalUnrank_globalIndex`, `SizeEnumeration.globalIndex_injective` — the
  global index is inverted by the global unrank; in particular it is injective.
* `SizeEnumeration.globalIndex_eq_of_globalUnrank_eq_some`,
  `SizeEnumeration.globalUnrank_eq_some_iff` — the global unrank at `i` returns `τ` exactly when
  the global index of `τ` is `i`.
* `SizeEnumeration.globalIndex_lt_of_nodeCount_lt` — a shorter derivation has a smaller index.
* `SizeEnumeration.isLowerSet_range_globalIndex` — the range of the global index is downward
  closed.
* `SizeEnumeration.probBefore_irrefl`, `SizeEnumeration.probBefore_trans`,
  `SizeEnumeration.probBefore_trichotomous`, `SizeEnumeration.isStrictTotalOrder_probBefore` — the
  probability order is a strict total order.

### Uniform sampling at an exact size

* `SizeEnumeration.map_unrank_uniform_singleton` — the image of the uniform law on the positions
  under the unrank gives `d_n⁻¹` to every derivation of size `n` and `0` to every other.
* `SizeEnumeration.cond_boltzmann_singleton_eq_map_unrank` — for a preconditioned and productive
  grammar: the Boltzmann law at a positive parameter below the radius of convergence, given the size
  `n`, agrees with the unranked uniform law on every derivation of size `n`.

## Modeling decisions

* **The order is data.** A production is not a string here: `G.Production R` carries no order, and a
  production records only how many occurrences of each rule it has. Both the order of the
  productions of a rule and the order of the references of a production (the order of the
  occurrences in a right-hand side) are therefore supplied as lists. Every statement below holds
  for every such choice.
* **The size is the number of production applications** (`nodeCount`); every derivation has
  size at least `1`, so the list at size `0` is empty.
* **The list is defined by the recursion itself.** `canonList` at size `m + 1` runs over the
  productions in order, then over the size tuples in lexicographic order, then over the
  lexicographic product of the children's canonical lists (`List.pi`, first reference outermost).
  The recursion is on the size: every child of a derivation of size `m + 1` has size at most `m`.
* **Rank reads the size off the derivation.** `rank o τ` is the position of `τ` in the canonical
  list of its own size `nodeCount τ`; there is no junk value. `unrank` is defined on the positions
  `Fin (exactCount G R n)`, so it has no junk value either. `globalUnrank` returns `none` at an
  index beyond the (finite) number of derivations.
* **The probability order reads rows and edits nothing.** `ProbBefore o Q τ' τ` compares the
  probabilities `τ.prob Q` of two derivations under the rows `Q` (the pricing output), breaking ties
  by the global index. `probRank` counts the derivations strictly before `τ` by a `Nat.card`: its
  junk value `0` arises exactly when infinitely many derivations come before `τ`, which by
  `SizeEnumeration.finite_probBefore` cannot happen at proper, strictly positive, subcritical rows
  (a law puts mass at least `P(τ)` on only finitely many derivations). `probRankUpTo` counts only
  derivations of size at most `L` and is always an honest count.
* **The uniform law on the positions is `d_n⁻¹ • Measure.count`** on `Fin d_n`; its image is the
  pushforward `Measure.map (unrank o R n)`. Both spaces carry the discrete σ-algebra, so the
  unrank is measurable and the pushforward is read on singletons.
* **The Boltzmann law is the derivation law of the rows `G.sizeTiltRows G.unitCharge x`**, read
  through the pricing output; nothing edits a probability.

## Scope

* The unranking *algorithm* — the root production read off cumulative counts, the size tuple off
  cumulative counts of the compositions, the children's positions by mixed radix — is not proved
  here: `unrank` is defined as the entry of the canonical list, and the arithmetic recursion that
  computes it from the exact counts is a separate statement.
* Of the image of the global index only its downward closure is proved here (which initial
  segment of `ℕ` it is, is not), and nothing about the probability order as a bijection onto the
  positions; beyond the definitions, the global index is injective, read back by the global
  unrank and monotone in the size, and the probability order is a strict total order.
* Of the sampling statements only the singleton masses are compared; the two laws then agree as
  measures on the derivations of size `n`, which is not restated.
* The Boltzmann comparison needs preconditioning and productivity,
  as in `Skeleton.boltzmann_uniform_within_sizes`, whose uniformity it restates through the
  unrank.

## Tags

enumeration, ranking, unranking, canonical order, derivation, exact size, probability order,
uniform sampling, Boltzmann law
-/

@[expose] public section
section CanonicalRanking

open scoped BigOperators

namespace PricedGrammars

namespace SizeEnumeration

open DerivationLaw DerivationSizeCount

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The order data -/

/-- **The order data of an enumeration**: for every rule, its productions listed once each in the
chosen order; for every production, its references listed once each in the chosen order, the
first child first. -/
structure EnumOrder (G : Skeleton V) where
  /-- The productions of a rule, in the chosen order. -/
  prods : ∀ R : V, List (G.Production R)
  /-- Every production is listed at most once. -/
  prods_nodup : ∀ R : V, (prods R).Nodup
  /-- Every production is listed. -/
  mem_prods : ∀ (R : V) (p : G.Production R), p ∈ prods R
  /-- The references of a production, in the chosen order (the first child first). -/
  refs : ∀ {R : V} (p : G.Production R), List (Σ S : V, Fin (G.mult R p S))
  /-- Every reference is listed at most once. -/
  refs_nodup : ∀ {R : V} (p : G.Production R), (refs p).Nodup
  /-- Every reference is listed. -/
  mem_refs : ∀ {R : V} (p : G.Production R) (c : Σ S : V, Fin (G.mult R p S)), c ∈ refs p

/-! ### Offspring read off the reference list -/

/-- **The offspring of a production read off the listed references**: a family of derivations
indexed by the members of the reference list, as the children of a node. -/
def offspringOf (o : EnumOrder G) {R : V} (p : G.Production R)
    (ch : ∀ c ∈ o.refs p, G.Derivation c.1) : ∀ S, Fin (G.mult R p S) → G.Derivation S :=
  fun S i => ch ⟨S, i⟩ (o.mem_refs p ⟨S, i⟩)

/-- Reading the offspring off the listed references is injective. -/
theorem offspringOf_injective (o : EnumOrder G) {R : V} (p : G.Production R) :
    Function.Injective (offspringOf o p) := by
  intro a b hab
  funext c hc
  exact congrFun (congrFun hab c.1) c.2

/-! ### Size tuples -/

variable [DecidableEq V]

/-- **The size tuples of a production at total `m`**: the assignments of a size to every
reference of `p` with total `m`, listed lexicographically along the reference order (the first
reference most significant). -/
def sizeTuples (o : EnumOrder G) {R : V} (p : G.Production R) (m : ℕ) :
    List ((Σ S : V, Fin (G.mult R p S)) → ℕ) :=
  ((List.pi (o.refs p) fun _ => List.range (m + 1)).map
    fun sz c => sz c (o.mem_refs p c)).filter fun sz => ∑ c, sz c = m

/-- A size tuple lies in the list exactly when its sizes total `m`. -/
theorem mem_sizeTuples (o : EnumOrder G) {R : V} (p : G.Production R) (m : ℕ)
    (sz : (Σ S : V, Fin (G.mult R p S)) → ℕ) :
    sz ∈ sizeTuples o p m ↔ ∑ c, sz c = m := by
  unfold sizeTuples
  simp only [List.mem_filter, List.mem_map, List.mem_pi, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨⟨fun c _ => sz c, fun c _ => ?_, rfl⟩, h⟩
    change sz c < m + 1
    have := Finset.single_le_sum (f := sz) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    omega

/-- Every size in a listed tuple is at most the total. -/
theorem le_of_mem_sizeTuples {o : EnumOrder G} {R : V} {p : G.Production R} {m : ℕ}
    {sz : (Σ S : V, Fin (G.mult R p S)) → ℕ} (h : sz ∈ sizeTuples o p m)
    (c : Σ S : V, Fin (G.mult R p S)) : sz c ≤ m := by
  rw [← (mem_sizeTuples o p m sz).mp h]
  exact Finset.single_le_sum (f := sz) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)

/-- The dependent product of duplicate-free lists over a duplicate-free list of indices has no
duplicates. -/
theorem nodup_pi {ι : Type*} [DecidableEq ι] {α : ι → Type*} {l : List ι} (hl : l.Nodup)
    {fs : ∀ i, List (α i)} (hfs : ∀ i, (fs i).Nodup) : (List.pi l fs).Nodup := by
  have h := Multiset.Nodup.pi (s := (l : Multiset ι)) (t := fun i => (fs i : Multiset (α i)))
    (Multiset.coe_nodup.mpr hl) (fun i _ => Multiset.coe_nodup.mpr (hfs i))
  rw [Multiset.pi_coe] at h
  exact Multiset.coe_nodup.mp h

/-- The size tuples are listed without duplicates. -/
theorem nodup_sizeTuples (o : EnumOrder G) {R : V} (p : G.Production R) (m : ℕ) :
    (sizeTuples o p m).Nodup := by
  unfold sizeTuples
  refine List.Nodup.filter _ (List.Nodup.map ?_ (nodup_pi (o.refs_nodup p)
    fun _ => List.nodup_range))
  intro a b hab
  funext c hc
  exact congrFun hab c

/-! ### The canonical list -/

/-- **The canonical list of the derivations from `R` of size `n`.** At size `0`: nothing
(`canonList_zero`). At size `m + 1`: for every production `p` of `R` in order, for
every size tuple of its children totalling `m` in lexicographic order, the derivations with root
`p` whose children run over the canonical lists at their sizes, lexicographically along the
reference order (the first child most significant). No junk value: the list is empty exactly at
the sizes no derivation from `R` has. -/
def canonList (o : EnumOrder G) (R : V) (n : ℕ) : List (G.Derivation R) :=
  match n with
  | 0 => []
  | m + 1 => (o.prods R).flatMap fun p => (sizeTuples o p m).attach.flatMap fun sz =>
      (List.pi (o.refs p) fun c => canonList o c.1 (sz.1 c)).map fun ch =>
        .node p (offspringOf o p ch)
termination_by n
decreasing_by exact Nat.lt_succ_of_le (le_of_mem_sizeTuples sz.2 c)

/-- At size `0` the canonical list is empty. -/
theorem canonList_zero (o : EnumOrder G) (R : V) : canonList o R 0 = [] := by
  rw [canonList]

/-- **The defining recursion of the canonical list**: by the root production, then by the size
tuple of the children, then by the children's canonical lists, lexicographically along the
reference order. -/
theorem canonList_succ (o : EnumOrder G) (R : V) (m : ℕ) :
    canonList o R (m + 1) = (o.prods R).flatMap fun p => (sizeTuples o p m).flatMap fun sz =>
      (List.pi (o.refs p) fun c => canonList o c.1 (sz c)).map fun ch =>
        .node p (offspringOf o p ch) := by
  rw [canonList]
  congr 1
  funext p
  conv_rhs => rw [← List.attach_map_subtype_val (sizeTuples o p m), List.flatMap_map]

/-- **Every listed derivation has the listed size.** -/
theorem nodeCount_of_mem_canonList (o : EnumOrder G) (n : ℕ) :
    ∀ {R : V} {τ : G.Derivation R}, τ ∈ canonList o R n → nodeCount τ = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R τ hτ
  cases n with
  | zero =>
    rw [canonList_zero] at hτ
    simp at hτ
  | succ m =>
    rw [canonList_succ] at hτ
    simp only [List.mem_flatMap, List.mem_map] at hτ
    obtain ⟨p, -, sz, hsz, ch, hch, rfl⟩ := hτ
    rw [List.mem_pi] at hch
    have hc : ∀ c : Σ S : V, Fin (G.mult R p S),
        nodeCount (offspringOf o p ch c.1 c.2) = sz c := fun c =>
      ih (sz c) (Nat.lt_succ_of_le (le_of_mem_sizeTuples hsz c)) (hch c (o.mem_refs p c))
    rw [nodeCount_node, Finset.sum_congr rfl fun c _ => hc c, (mem_sizeTuples o p m sz).mp hsz]
    omega

/-- **Every derivation is listed at its size.** -/
theorem mem_canonList_of_nodeCount (o : EnumOrder G) :
    ∀ {R : V} (τ : G.Derivation R), τ ∈ canonList o R (nodeCount τ) := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    rw [nodeCount_node, add_comm, canonList_succ]
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨p, o.mem_prods R p, fun c => nodeCount (ch c.1 c.2), ?_,
      fun c _ => ch c.1 c.2, ?_, rfl⟩
    · exact (mem_sizeTuples o p _ _).mpr rfl
    · rw [List.mem_pi]
      intro c _
      exact ih c.1 c.2

/-- **The canonical list at size `n` contains exactly the derivations of size `n`.** -/
theorem mem_canonList_iff (o : EnumOrder G) {R : V} (n : ℕ) (τ : G.Derivation R) :
    τ ∈ canonList o R n ↔ nodeCount τ = n :=
  ⟨nodeCount_of_mem_canonList o n, fun h => h ▸ mem_canonList_of_nodeCount o τ⟩

/-- **The canonical list has no duplicates.** -/
theorem nodup_canonList (o : EnumOrder G) (n : ℕ) : ∀ R : V, (canonList o R n).Nodup := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R
  cases n with
  | zero =>
    rw [canonList_zero]
    exact List.nodup_nil
  | succ m =>
    rw [canonList_succ, List.nodup_flatMap]
    refine ⟨fun p _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun sz hsz => ?_, ?_⟩
      · refine List.Nodup.map (fun a b hab => offspringOf_injective o p ?_) (nodup_pi
          (o.refs_nodup p) fun c => ih (sz c) (Nat.lt_succ_of_le (le_of_mem_sizeTuples hsz c))
            c.1)
        have := Skeleton.Derivation.node.inj hab
        exact eq_of_heq this.2
      · refine (nodup_sizeTuples o p m).imp_of_mem fun {sz sz'} hsz hsz' hne τ hτ hτ' => hne ?_
        simp only [List.mem_map] at hτ hτ'
        obtain ⟨ch, hch, rfl⟩ := hτ
        obtain ⟨ch', hch', hτ⟩ := hτ'
        obtain ⟨-, hbrood⟩ := Skeleton.Derivation.node.inj hτ
        have hb := eq_of_heq hbrood
        rw [List.mem_pi] at hch hch'
        funext c
        have h1 := nodeCount_of_mem_canonList o _ (hch c (o.mem_refs p c))
        have h2 := nodeCount_of_mem_canonList o _ (hch' c (o.mem_refs p c))
        have h3 : offspringOf o p ch' c.1 c.2 = offspringOf o p ch c.1 c.2 := by rw [hb]
        change nodeCount (offspringOf o p ch c.1 c.2) = sz c at h1
        change nodeCount (offspringOf o p ch' c.1 c.2) = sz' c at h2
        rw [← h1, ← h2, h3]
    · refine (o.prods_nodup R).imp fun {p p'} hne τ hτ hτ' => hne ?_
      simp only [List.mem_flatMap, List.mem_map] at hτ hτ'
      obtain ⟨-, -, ch, -, rfl⟩ := hτ
      obtain ⟨-, -, ch', -, hτ⟩ := hτ'
      exact ((Skeleton.Derivation.node.inj hτ).1).symm

/-- **The length of the canonical list is the exact count** of the derivations of size `n`. -/
theorem length_canonList (o : EnumOrder G) (R : V) (n : ℕ) :
    (canonList o R n).length = exactCount G R n := by
  classical
  rw [exactCount, ← Nat.card_congr (Equiv.subtypeEquivRight fun τ => mem_canonList_iff o n τ),
    ← Nat.card_congr (List.Nodup.getEquiv _ (nodup_canonList o n R)), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ### Rank and unrank -/

open scoped Classical in
/-- **The rank of a derivation**: its position in the canonical list of its own size (counting
from `0`). No junk value: the size is read off the derivation, which is always listed there. -/
noncomputable def rank (o : EnumOrder G) {R : V} (τ : G.Derivation R) : ℕ :=
  (canonList o R (nodeCount τ)).idxOf τ

/-- The rank of a derivation is below the exact count of its size. -/
theorem rank_lt (o : EnumOrder G) {R : V} (τ : G.Derivation R) :
    rank o τ < exactCount G R (nodeCount τ) := by
  classical
  rw [← length_canonList, rank]
  exact List.idxOf_lt_length_of_mem (mem_canonList_of_nodeCount o τ)

/-- **The unrank**: the derivation at position `i` of the canonical list at size `n`. It is
defined only on the positions below the exact count, so it has no junk value. -/
def unrank (o : EnumOrder G) (R : V) (n : ℕ) (i : Fin (exactCount G R n)) : G.Derivation R :=
  (canonList o R n)[i.1]'(by rw [length_canonList]; exact i.2)

/-- The unrank at size `n` is a derivation of size `n`. -/
theorem nodeCount_unrank (o : EnumOrder G) (R : V) (n : ℕ) (i : Fin (exactCount G R n)) :
    nodeCount (unrank o R n i) = n :=
  (mem_canonList_iff o n _).mp (List.getElem_mem _)

/-- **Unrank inverts rank.** -/
theorem unrank_rank (o : EnumOrder G) {R : V} (τ : G.Derivation R) :
    unrank o R (nodeCount τ) ⟨rank o τ, rank_lt o τ⟩ = τ := by
  classical
  unfold unrank rank
  exact List.getElem_idxOf _

/-- The unrank at a size and position is the derivation of that size and rank. -/
theorem unrank_eq_of_rank_eq (o : EnumOrder G) {R : V} {n j : ℕ} (hj : j < exactCount G R n)
    (τ : G.Derivation R) (hn : nodeCount τ = n) (hr : rank o τ = j) :
    unrank o R n ⟨j, hj⟩ = τ := by
  subst hn hr
  exact unrank_rank o τ

/-- **Rank inverts unrank.** -/
theorem rank_unrank (o : EnumOrder G) (R : V) (n : ℕ) (i : Fin (exactCount G R n)) :
    rank o (unrank o R n i) = i := by
  classical
  have hn := nodeCount_unrank o R n i
  unfold rank
  rw [hn]
  unfold unrank
  exact List.Nodup.idxOf_getElem (nodup_canonList o n R) _ _

/-! ### The global index -/

/-- **The global index** of a derivation from `s`: the number of derivations from `s` of smaller
size, plus its rank among those of its own size. No junk value. -/
noncomputable def globalIndex (o : EnumOrder G) {s : V} (τ : G.Derivation s) : ℕ :=
  ∑ m ∈ Finset.range (nodeCount τ), exactCount G s m + rank o τ

/-- The first size at which the cumulative count exceeds `i` leaves a remainder below that
size's count. -/
theorem sub_sum_lt_of_find {d : ℕ → ℕ} {i : ℕ} (h : ∃ n, i < ∑ m ∈ Finset.range (n + 1), d m) :
    i - ∑ m ∈ Finset.range (Nat.find h), d m < d (Nat.find h) := by
  have hs := Nat.find_spec h
  rw [Finset.sum_range_succ] at hs
  rcases hk : Nat.find h with _ | k
  · rw [hk] at hs
    simp only [Finset.range_zero, Finset.sum_empty] at hs ⊢
    omega
  · have hmin := Nat.find_min h (show k < Nat.find h by omega)
    rw [hk] at hs
    omega

open scoped Classical in
/-- **The global unrank**: the derivation from `s` at global index `i` — the first size `n` at
which the cumulative count exceeds `i`, then the unrank at size `n` of the remainder. It is
`none` when `i` is at least the (then finite) number of derivations from `s`. -/
noncomputable def globalUnrank (o : EnumOrder G) (s : V) (i : ℕ) : Option (G.Derivation s) :=
  if h : ∃ n, i < ∑ m ∈ Finset.range (n + 1), exactCount G s m then
    some (unrank o s (Nat.find h)
      ⟨i - ∑ m ∈ Finset.range (Nat.find h), exactCount G s m, sub_sum_lt_of_find h⟩)
  else none

/-- **The global unrank inverts the global index.** -/
theorem globalUnrank_globalIndex (o : EnumOrder G) {s : V} (τ : G.Derivation s) :
    globalUnrank o s (globalIndex o τ) = some τ := by
  have hr := rank_lt o τ
  have hmono : ∀ n, n < nodeCount τ →
      ∑ m ∈ Finset.range (n + 1), exactCount G s m ≤
        ∑ m ∈ Finset.range (nodeCount τ), exactCount G s m := fun n hn =>
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hn)
  have h : ∃ n, globalIndex o τ < ∑ m ∈ Finset.range (n + 1), exactCount G s m :=
    ⟨nodeCount τ, by rw [Finset.sum_range_succ, globalIndex]; omega⟩
  have hN : Nat.find h = nodeCount τ := by
    rw [Nat.find_eq_iff]
    refine ⟨by rw [Finset.sum_range_succ, globalIndex]; omega, fun n hn => ?_⟩
    have := hmono n hn
    rw [globalIndex]
    omega
  rw [globalUnrank, dif_pos h]
  exact congrArg some (unrank_eq_of_rank_eq o _ τ hN.symm (by rw [hN, globalIndex]; omega))

/-- **The global index is injective.** -/
theorem globalIndex_injective (o : EnumOrder G) (s : V) :
    Function.Injective (globalIndex o : G.Derivation s → ℕ) := by
  intro a b hab
  apply Option.some_injective
  rw [← globalUnrank_globalIndex o a, ← globalUnrank_globalIndex o b, hab]

/-! ### The probability order -/

/-- **The probability order at rows `Q`**: `τ'` comes strictly before `τ` when it has larger
probability `τ'.prob Q`, or equal probability and smaller global index. The rows are read (they
are the pricing output) and nothing is edited. -/
def ProbBefore (o : EnumOrder G) (Q : G.ProdFun) {s : V} (τ' τ : G.Derivation s) : Prop :=
  τ.prob Q < τ'.prob Q ∨ (τ'.prob Q = τ.prob Q ∧ globalIndex o τ' < globalIndex o τ)

/-- No derivation comes before itself. -/
theorem probBefore_irrefl (o : EnumOrder G) (Q : G.ProdFun) {s : V} (τ : G.Derivation s) :
    ¬ ProbBefore o Q τ τ := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

/-- The probability order is transitive. -/
theorem probBefore_trans (o : EnumOrder G) (Q : G.ProdFun) {s : V}
    {τ₁ τ₂ τ₃ : G.Derivation s} (h₁₂ : ProbBefore o Q τ₁ τ₂) (h₂₃ : ProbBefore o Q τ₂ τ₃) :
    ProbBefore o Q τ₁ τ₃ := by
  rcases h₁₂ with h | ⟨he, h⟩ <;> rcases h₂₃ with h' | ⟨he', h'⟩
  · exact Or.inl (h'.trans h)
  · exact Or.inl (he' ▸ h)
  · exact Or.inl (he ▸ h')
  · exact Or.inr ⟨he.trans he', h.trans h'⟩

/-- **The probability order is total**: of two distinct derivations one comes before the
other. -/
theorem probBefore_trichotomous (o : EnumOrder G) (Q : G.ProdFun) {s : V}
    {τ τ' : G.Derivation s} (hne : τ ≠ τ') : ProbBefore o Q τ τ' ∨ ProbBefore o Q τ' τ := by
  rcases lt_trichotomy (τ.prob Q) (τ'.prob Q) with h | h | h
  · exact Or.inr (Or.inl h)
  · have hi : globalIndex o τ ≠ globalIndex o τ' := fun hi => hne (globalIndex_injective o s hi)
    rcases lt_or_gt_of_ne hi with hi | hi
    · exact Or.inl (Or.inr ⟨h, hi⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hi⟩)
  · exact Or.inl (Or.inl h)

/-- **The probability rank** of a derivation at rows `Q`: the number of derivations from `s`
strictly before it in the probability order. Junk value: `0` when infinitely many derivations come
before it (impossible at a proper, strictly positive, subcritical law, `finite_probBefore`). -/
noncomputable def probRank (o : EnumOrder G) (Q : G.ProdFun) {s : V} (τ : G.Derivation s) : ℕ :=
  Nat.card {τ' : G.Derivation s // ProbBefore o Q τ' τ}

/-- **The probability rank within size `L`**: the number of derivations from `s` of size at most `L`
strictly before `τ` in the probability order. The set counted is finite. -/
noncomputable def probRankUpTo (o : EnumOrder G) (Q : G.ProdFun) (L : ℕ) {s : V}
    (τ : G.Derivation s) : ℕ :=
  Nat.card {τ' : G.Derivation s // nodeCount τ' ≤ L ∧ ProbBefore o Q τ' τ}

/-- **Unrank is a bijection onto the derivations of a size, inverse to rank.** At every size `n`,
the unrank at every position has size `n` and rank that position, and every derivation of size `n`
is the unrank of some position. -/
theorem unrank_bijection {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    [DecidableEq V] (o : PricedGrammars.SizeEnumeration.EnumOrder G) (R : V) (n : ℕ) : (∀
    (i : Fin (PricedGrammars.DerivationSizeCount.exactCount G R n)),
    PricedGrammars.DerivationLaw.nodeCount
    (PricedGrammars.SizeEnumeration.unrank o R n i) = n ∧
    PricedGrammars.SizeEnumeration.rank o (PricedGrammars.SizeEnumeration.unrank o
    R n i) = (↑i : ℕ)) ∧ ∀ (τ : G.Derivation R),
    PricedGrammars.DerivationLaw.nodeCount τ = n → ∃ i,
    PricedGrammars.SizeEnumeration.unrank o R n i = τ :=
  ⟨fun i => ⟨nodeCount_unrank o R n i, rank_unrank o R n i⟩, fun τ hτ =>
    ⟨⟨rank o τ, hτ ▸ rank_lt o τ⟩, unrank_eq_of_rank_eq o _ τ hτ rfl⟩⟩

/-- **What the global unrank returns has the requested index.** If the global unrank at `i`
returns `τ`, then the global index of `τ` is `i`. -/
theorem globalIndex_eq_of_globalUnrank_eq_some {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    (o : PricedGrammars.SizeEnumeration.EnumOrder G) {s : V} {i : ℕ} {τ : G.Derivation s}
    (h : PricedGrammars.SizeEnumeration.globalUnrank o s i = Option.some τ) :
    PricedGrammars.SizeEnumeration.globalIndex o τ = i := by
  unfold globalUnrank at h
  split_ifs at h with hex
  obtain rfl := Option.some_injective _ h
  have hle : ∑ m ∈ Finset.range (Nat.find hex), exactCount G s m ≤ i := by
    rcases hk : Nat.find hex with _ | k
    · simp
    · have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
      exact Nat.le_of_not_lt hmin
  have hn := nodeCount_unrank o s (Nat.find hex)
    ⟨i - ∑ m ∈ Finset.range (Nat.find hex), exactCount G s m, sub_sum_lt_of_find hex⟩
  have hr := rank_unrank o s (Nat.find hex)
    ⟨i - ∑ m ∈ Finset.range (Nat.find hex), exactCount G s m, sub_sum_lt_of_find hex⟩
  rw [globalIndex, hn, hr]
  dsimp only
  omega

/-- **Listing is running the index.** The global unrank at `i` returns `τ` exactly when the
global index of `τ` is `i`. -/
theorem globalUnrank_eq_some_iff {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    (o : PricedGrammars.SizeEnumeration.EnumOrder G) (s : V) (i : ℕ) (τ : G.Derivation s)
    :
    PricedGrammars.SizeEnumeration.globalUnrank o s i = Option.some τ ↔
    PricedGrammars.SizeEnumeration.globalIndex o τ = i :=
  ⟨globalIndex_eq_of_globalUnrank_eq_some o, fun h => h ▸ globalUnrank_globalIndex o τ⟩

section

variable {V : Type*} [Fintype V] {G : Skeleton V} [DecidableEq V]

/-- **The global index has no gaps**: every number below an index is an index. -/
theorem isLowerSet_range_globalIndex (o : EnumOrder G) (s : V) :
    IsLowerSet (Set.range (globalIndex o : G.Derivation s → ℕ)) := by
  rintro a i hi ⟨τ, rfl⟩
  have hex : ∃ n, i < ∑ m ∈ Finset.range (n + 1), exactCount G s m := by
    refine ⟨nodeCount τ, ?_⟩
    have hr := rank_lt o τ
    rw [Finset.sum_range_succ]
    unfold globalIndex at hi
    omega
  refine ⟨unrank o s (Nat.find hex)
    ⟨i - ∑ m ∈ Finset.range (Nat.find hex), exactCount G s m, sub_sum_lt_of_find hex⟩,
    globalIndex_eq_of_globalUnrank_eq_some o ?_⟩
  unfold globalUnrank
  rw [dif_pos hex]

/-- **A shorter derivation has a smaller global index.** -/
theorem globalIndex_lt_of_nodeCount_lt {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    (o : PricedGrammars.SizeEnumeration.EnumOrder G) {s : V} {τ τ' : G.Derivation s}
    (h : PricedGrammars.DerivationLaw.nodeCount τ <
    PricedGrammars.DerivationLaw.nodeCount τ') :
    PricedGrammars.SizeEnumeration.globalIndex o τ <
    PricedGrammars.SizeEnumeration.globalIndex o τ' := by
  have hr := rank_lt o τ
  have hsum : ∑ m ∈ Finset.range (nodeCount τ + 1), exactCount G s m ≤
      ∑ m ∈ Finset.range (nodeCount τ'), exactCount G s m :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)
  rw [Finset.sum_range_succ] at hsum
  unfold globalIndex
  omega

open MeasureTheory in
open scoped ENNReal in
/-- **The positions unranked to a derivation**: the position of its rank when it has size `n`,
and no position otherwise. -/
theorem preimage_unrank_singleton {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    (o : PricedGrammars.SizeEnumeration.EnumOrder G) (R : V) (n : ℕ) (τ : G.Derivation R)
    :
    PricedGrammars.SizeEnumeration.unrank o R n ⁻¹' {τ} = if h :
    PricedGrammars.DerivationLaw.nodeCount τ = n then {Fin.mk
    (PricedGrammars.SizeEnumeration.rank o τ) (h ▸
    PricedGrammars.SizeEnumeration.rank_lt o τ)} else ∅ := by
  split_ifs with h
  · ext i
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact Fin.ext (rank_unrank o R n i).symm
    · rintro rfl
      exact unrank_eq_of_rank_eq o _ τ h rfl
  · ext i
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro rfl
    exact h (nodeCount_unrank o R n i)

open MeasureTheory Filter Topology in
/-- **The probability order is a strict total order** on the derivations from `s`: irreflexive,
transitive and total (`probBefore_irrefl`, `probBefore_trans`, `probBefore_trichotomous`). -/
instance isStrictTotalOrder_probBefore {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    (o : PricedGrammars.SizeEnumeration.EnumOrder G) (Q : G.ProdFun) (s : V) :
    IsStrictTotalOrder (G.Derivation s) (PricedGrammars.SizeEnumeration.ProbBefore o Q)
    where
  trichotomous a b hab hba := by
    by_contra hne
    rcases probBefore_trichotomous o Q hne with h | h
    · exact hab h
    · exact hba h
  irrefl := probBefore_irrefl o Q
  trans _ _ _ := probBefore_trans o Q

end

end SizeEnumeration

end PricedGrammars

end CanonicalRanking

section UniformUnrank

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace SizeEnumeration

open DerivationLaw DerivationSizeCount

variable {V : Type*} [Fintype V] {G : Skeleton V} [DecidableEq V]

/-- **Unranking a uniform position samples uniformly at the size.** The image of the uniform law
`d_n⁻¹ • count` on the positions `Fin d_n` under the unrank gives mass `d_n⁻¹` to every derivation
of size `n` and `0` to every other derivation. -/
theorem map_unrank_uniform_singleton (o : EnumOrder G) (R : V) (n : ℕ) (τ : G.Derivation R) :
    Measure.map (unrank o R n)
        (((exactCount G R n : ℕ) : ℝ≥0∞)⁻¹ •
          (Measure.count : Measure (Fin (exactCount G R n)))) {τ} =
      if nodeCount τ = n then ((exactCount G R n : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton τ), Measure.smul_apply,
    smul_eq_mul, preimage_unrank_singleton]
  split_ifs with h
  · rw [Measure.count_singleton, mul_one]
  · rw [measure_empty, mul_zero]

/-- **The Boltzmann law given the size is the unranked uniform law.** On a preconditioned
productive grammar, at every parameter `0 < x` below the radius of convergence and
every proof that
the Boltzmann rows are proper, the Boltzmann law conditioned on size `n` gives every derivation of
size `n` the same mass as the unrank of a uniform position. -/
theorem cond_boltzmann_singleton_eq_map_unrank (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) (o : EnumOrder G) (n : ℕ) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s)
    (hP : G.IsProperLaw (G.sizeTiltRows G.unitCharge x)) (τ : G.Derivation s)
    (hτ : nodeCount τ = n) :
    ProbabilityTheory.cond (G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hP s)
        {τ' | nodeCount τ' = n} {τ} =
      Measure.map (unrank o s n)
        (((exactCount G s n : ℕ) : ℝ≥0∞)⁻¹ •
          (Measure.count : Measure (Fin (exactCount G s n)))) {τ} := by
  rw [map_unrank_uniform_singleton, if_pos hτ]
  exact (Skeleton.boltzmann_uniform_within_sizes hG s hpre x hx hxw hP).1 s n τ hτ

end SizeEnumeration

end PricedGrammars

end UniformUnrank
