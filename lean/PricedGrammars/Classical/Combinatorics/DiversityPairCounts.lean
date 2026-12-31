/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring.RingNF

/-!
# The count of the pairs of batch pairs meeting in one position

Take `n` positions `Fin n` (a batch: the positions of `n` samples). The ordered pairs of batch
pairs (two-element subsets of the positions) fall into three classes — equal, meeting in one
position, disjoint. This module counts the second, for every `n`:

    `|sharing| = n(n−1)(n−2)`.

In the variance of a collision count (the number of pairs of samples that agree) this is the
class that contributes covariance terms: pairs of positions that do not meet are independent
under i.i.d. sampling, and equal pairs give the variance terms.

The route is a bijection with the **triples of distinct positions**. An ordered
pair of distinct batch pairs meeting in one position is exactly a shared
position together with the two positions the pairs do not share, in order — and
that is a triple of distinct positions, of which there are `n(n−1)(n−2)`. The
count of the triples is itself a fibrewise count: fixing the shared position
leaves an ordered pair of distinct positions from the remaining `n−1`, of which
there are `(n−1)(n−2)`. The equal and disjoint classes are not counted here.

## Main definitions

* `batchPairs` — the pairs of positions of a batch of size `n`, each unordered pair listed once
  (as `(i, j)` with `i < j`).
* `sharingPairs` — the ordered pairs of different batch pairs that share a position.
* `sharingTriples` — the triples of pairwise distinct positions of a batch.

## Main results

* `mem_batchPairs` — membership in `batchPairs n` is `i < j`.
* `card_sharingTriples` — there are `n(n−1)(n−2)` of them.
* `card_sharingPairs` — and as many ordered pairs of distinct batch pairs
  meeting in one position.

## Modeling decisions

* **A batch pair is carried as a sorted ordered pair.** `batchPairs n` is the set of
  `(i, j)` with `i < j` in `Fin n`, so the bijection sorts: the triple `(s, x, y)` is sent to
  `((min s x, max s x), (min s y, max s y))`, and the inverse reads the shared position off by
  comparing the four coordinates. The four-way comparison is written out rather than hidden
  behind a choice, so both round trips are equalities of concrete pairs.
* **Natural-number subtraction.** The counts are stated in `ℕ` with truncated subtraction,
  and every identity holds at every `n` with no side condition (small `n` included).
* **Pure counting.** Every statement is about `Fin n`, a
  `Finset` over it, or a natural number.

## Scope

* The module is pure counting; it states no variance or rate identity itself.
* No closed form for the disjoint class, `C(n,2)·C(n−2,2)` or otherwise, is stated.

## Tags

batch pair, collision count, variance, binomial coefficient, combinatorial identity
-/

@[expose] public section

open scoped BigOperators

namespace Finset

/-! ### Batch pairs and sharing pairs -/

/-- **The pairs of positions of a batch of size `n`**, each unordered pair listed
once. -/
def batchPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => q.1 < q.2

/-- **Membership in the batch pairs**: a pair of positions is a batch pair exactly when its first
entry is less than its second. -/
theorem mem_batchPairs {n : ℕ} {q : Fin n × Fin n} : q ∈ batchPairs n ↔ q.1 < q.2 := by
  rw [batchPairs, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ q)

/-- The ordered pairs of different batch pairs that share a position. -/
def sharingPairs (n : ℕ) : Finset ((Fin n × Fin n) × Fin n × Fin n) :=
  (batchPairs n ×ˢ batchPairs n).filter
    fun z => ¬ Disjoint ({z.1.1, z.1.2} : Finset (Fin n)) {z.2.1, z.2.2} ∧ z.1 ≠ z.2

/-! ### Support: two facts about sorted pairs and one about binomials -/

/-- Sorting a pair does not change the set of its two entries. -/
theorem pair_min_max {n : ℕ} (a b : Fin n) :
    ({min a b, max a b} : Finset (Fin n)) = {a, b} := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Finset.pair_comm]

/-- Twice a binomial coefficient at two, on a successor. -/
theorem _root_.Nat.two_mul_choose_two_succ (k : ℕ) : 2 * (k + 1).choose 2 = (k + 1) * k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, Nat.mul_add, ih]
      ring

/-- Twice a binomial coefficient at two. -/
theorem _root_.Nat.two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  cases m with
  | zero => rfl
  | succ k => rw [Nat.two_mul_choose_two_succ k, Nat.succ_sub_one]

/-! ### The triples of distinct positions -/

/-- **The triples of pairwise distinct positions of a batch**: a shared position
followed by the two positions two batch pairs meeting there do not share. -/
def sharingTriples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

theorem mem_sharingTriples {n : ℕ} {t : Fin n × Fin n × Fin n} :
    t ∈ sharingTriples n ↔ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  rw [sharingTriples, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ t)

/-- **There are `n(n−1)(n−2)` triples of distinct positions.** Fixing the first
coordinate leaves the off-diagonal of the other `n−1` positions. -/
theorem card_sharingTriples (n : ℕ) :
    (sharingTriples n).card = n * (n - 1) * (n - 2) := by
  classical
  have hfib : ∀ s : Fin n,
      (Finset.univ.filter fun q : Fin n × Fin n => s ≠ q.1 ∧ s ≠ q.2 ∧ q.1 ≠ q.2).card
        = (n - 1) * (n - 2) := by
    intro s
    have hset : (Finset.univ.filter fun q : Fin n × Fin n => s ≠ q.1 ∧ s ≠ q.2 ∧ q.1 ≠ q.2)
        = (Finset.univ.erase s).offDiag := by
      ext q
      rw [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_erase, Finset.mem_erase]
      constructor
      · rintro ⟨-, h1, h2, h3⟩
        exact ⟨⟨fun h => h1 h.symm, Finset.mem_univ _⟩,
          ⟨fun h => h2 h.symm, Finset.mem_univ _⟩, h3⟩
      · rintro ⟨⟨h1, -⟩, ⟨h2, -⟩, h3⟩
        exact ⟨Finset.mem_univ _, fun h => h1 h.symm, fun h => h2 h.symm, h3⟩
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hset, Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ s),
      Finset.card_univ, Fintype.card_fin, ← Nat.mul_pred, Nat.pred_eq_sub_one, hsub]
  have hsum : ∀ s : Fin n,
      (∑ q : Fin n × Fin n, if s ≠ q.1 ∧ s ≠ q.2 ∧ q.1 ≠ q.2 then 1 else 0)
        = (n - 1) * (n - 2) := fun s => by
    rw [← Finset.card_filter]
    exact hfib s
  rw [sharingTriples, Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun s _ => hsum s, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]

/-! ### The pairs of batch pairs meeting in one position -/

theorem mem_sharingPairs {n : ℕ} {z : (Fin n × Fin n) × Fin n × Fin n} :
    z ∈ sharingPairs n ↔
      (z.1.1 < z.1.2 ∧ z.2.1 < z.2.2) ∧
        ¬ Disjoint ({z.1.1, z.1.2} : Finset (Fin n)) {z.2.1, z.2.2} ∧ z.1 ≠ z.2 := by
  rw [sharingPairs, Finset.mem_filter, Finset.mem_product, mem_batchPairs, mem_batchPairs]

/-- Two batch pairs that are not disjoint agree in one of the four possible
ways. -/
theorem eq_or_of_mem_sharingPairs {n : ℕ} {z : (Fin n × Fin n) × Fin n × Fin n}
    (hz : z ∈ sharingPairs n) :
    z.1.1 = z.2.1 ∨ z.1.1 = z.2.2 ∨ z.1.2 = z.2.1 ∨ z.1.2 = z.2.2 := by
  obtain ⟨-, hdis, -⟩ := mem_sharingPairs.mp hz
  obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp hdis
  rcases Finset.mem_insert.mp he1 with rfl | he1'
  · rcases Finset.mem_insert.mp he2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp h))
  · rw [Finset.mem_singleton] at he1'
    subst he1'
    rcases Finset.mem_insert.mp he2 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h)))

/-- The sorting map from a triple of distinct positions to a pair of batch pairs
meeting at the triple's first position. -/
private def ofTriple {n : ℕ} : Fin n × Fin n × Fin n → (Fin n × Fin n) × Fin n × Fin n
  | (s, x, y) => ((min s x, max s x), (min s y, max s y))

private theorem ofTriple_mk {n : ℕ} (s x y : Fin n) :
    ofTriple (s, x, y) = ((min s x, max s x), (min s y, max s y)) := rfl

/-- The map back: read the shared position off the four coordinates. -/
private def toTriple {n : ℕ} : (Fin n × Fin n) × Fin n × Fin n → Fin n × Fin n × Fin n
  | ((a, b), c, d) =>
      if a = c then (a, b, d) else if a = d then (a, b, c)
      else if b = c then (b, a, d) else (b, a, c)

private theorem toTriple_mk {n : ℕ} (a b c d : Fin n) :
    toTriple ((a, b), c, d)
      = (if a = c then (a, b, d) else if a = d then (a, b, c)
         else if b = c then (b, a, d) else (b, a, c)) := rfl

/-- **There are `n(n−1)(n−2)` ordered pairs of distinct batch pairs meeting in
one position.** The bijection sends a triple of distinct positions to the two
batch pairs it spans, and reads the shared position back off the four
coordinates. -/
theorem card_sharingPairs (n : ℕ) :
    (sharingPairs n).card = n * (n - 1) * (n - 2) := by
  classical
  rw [← card_sharingTriples n]
  refine (Finset.card_bij' (fun t _ => ofTriple t) (fun z _ => toTriple z)
    ?_ ?_ ?_ ?_).symm
  · -- the sorting map lands in `sharingPairs`
    rintro ⟨s, x, y⟩ ht
    have hsx : s ≠ x := (mem_sharingTriples.mp ht).1
    have hsy : s ≠ y := (mem_sharingTriples.mp ht).2.1
    have hxy : x ≠ y := (mem_sharingTriples.mp ht).2.2
    rw [ofTriple_mk]
    refine mem_sharingPairs.mpr ⟨⟨min_lt_max.mpr hsx, min_lt_max.mpr hsy⟩, ?_, ?_⟩
    · rw [pair_min_max s x, pair_min_max s y]
      exact Finset.not_disjoint_iff.mpr
        ⟨s, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    · intro heq
      have h1 : min s x = min s y := congrArg Prod.fst heq
      have h2 : max s x = max s y := congrArg Prod.snd heq
      have hset : ({s, x} : Finset (Fin n)) = {s, y} := by
        rw [← pair_min_max s x, ← pair_min_max s y, h1, h2]
      have hx : x ∈ ({s, y} : Finset (Fin n)) := by
        rw [← hset]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
      rcases Finset.mem_insert.mp hx with h | h
      · exact hsx h.symm
      · exact hxy (Finset.mem_singleton.mp h)
  · -- the reading map lands in `sharingTriples`
    rintro ⟨⟨a, b⟩, c, d⟩ hz
    have hab : a < b := (mem_sharingPairs.mp hz).1.1
    have hcd : c < d := (mem_sharingPairs.mp hz).1.2
    have hne : (a, b) ≠ (c, d) := (mem_sharingPairs.mp hz).2.2
    rw [toTriple_mk]
    by_cases h1 : a = c
    · rw [if_pos h1]
      have had : a < d := h1 ▸ hcd
      refine mem_sharingTriples.mpr ⟨ne_of_lt hab, ne_of_lt had, ?_⟩
      intro hbd
      exact hne (Prod.ext h1 hbd)
    · rw [if_neg h1]
      by_cases h2 : a = d
      · rw [if_pos h2]
        have hcb : c < b := lt_trans (h2 ▸ hcd) hab
        exact mem_sharingTriples.mpr ⟨ne_of_lt hab, h1, (ne_of_lt hcb).symm⟩
      · rw [if_neg h2]
        by_cases h3 : b = c
        · rw [if_pos h3]
          have hbd : b < d := h3 ▸ hcd
          exact mem_sharingTriples.mpr ⟨(ne_of_lt hab).symm, ne_of_lt hbd, h2⟩
        · rw [if_neg h3]
          exact mem_sharingTriples.mpr ⟨(ne_of_lt hab).symm, h3, h1⟩
  · -- reading a sorted triple returns it
    rintro ⟨s, x, y⟩ ht
    have hsx : s ≠ x := (mem_sharingTriples.mp ht).1
    have hsy : s ≠ y := (mem_sharingTriples.mp ht).2.1
    have hxy : x ≠ y := (mem_sharingTriples.mp ht).2.2
    rw [ofTriple_mk]
    rcases lt_or_gt_of_ne hsx with hx | hx <;> rcases lt_or_gt_of_ne hsy with hy | hy
    · rw [min_eq_left hx.le, max_eq_right hx.le, min_eq_left hy.le, max_eq_right hy.le,
        toTriple_mk, if_pos rfl]
    · rw [min_eq_left hx.le, max_eq_right hx.le, min_eq_right hy.le, max_eq_left hy.le,
        toTriple_mk, if_neg (ne_of_gt hy), if_pos rfl]
    · rw [min_eq_right hx.le, max_eq_left hx.le, min_eq_left hy.le, max_eq_right hy.le,
        toTriple_mk, if_neg (ne_of_lt hx), if_neg hxy, if_pos rfl]
    · rw [min_eq_right hx.le, max_eq_left hx.le, min_eq_right hy.le, max_eq_left hy.le,
        toTriple_mk, if_neg hxy, if_neg (ne_of_lt hx), if_neg (ne_of_gt hy)]
  · -- sorting a read pair returns it
    rintro ⟨⟨a, b⟩, c, d⟩ hz
    have hab : a < b := (mem_sharingPairs.mp hz).1.1
    have hcd : c < d := (mem_sharingPairs.mp hz).1.2
    rw [toTriple_mk]
    by_cases h1 : a = c
    · have had : a < d := h1 ▸ hcd
      rw [if_pos h1, ofTriple_mk, min_eq_left hab.le, max_eq_right hab.le,
        min_eq_left had.le, max_eq_right had.le, h1]
    · rw [if_neg h1]
      by_cases h2 : a = d
      · have hca : c < a := h2 ▸ hcd
        rw [if_pos h2, ofTriple_mk, min_eq_left hab.le, max_eq_right hab.le,
          min_eq_right hca.le, max_eq_left hca.le, h2]
      · rw [if_neg h2]
        by_cases h3 : b = c
        · have hbd : b < d := h3 ▸ hcd
          rw [if_pos h3, ofTriple_mk, min_eq_right hab.le, max_eq_left hab.le,
            min_eq_left hbd.le, max_eq_right hbd.le, h3]
        · have h4 : b = d := by
            rcases eq_or_of_mem_sharingPairs hz with h | h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact absurd h h3
            · exact h
          have hcb : c < b := h4 ▸ hcd
          rw [if_neg h3, ofTriple_mk, min_eq_right hab.le, max_eq_left hab.le,
            min_eq_right hcb.le, max_eq_left hcb.le, h4]

end Finset
