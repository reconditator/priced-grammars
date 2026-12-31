/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.SetPartitionCumulants
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring.RingNF

/-!
# The set partitions of at most four points

The set partitions of one, two, three and four distinct points listed explicitly (one, two, five
and fifteen of them), from the recursion that adds a point either as a new singleton block or to
one existing block, and the resulting closed forms of the partition logarithm: the second, third
and fourth cumulants in terms of the moments of the subsets.

## Main results

* `SetPartition.sum_blockSets_insert_eq_sum` — adding a point to a set partition.
* `SetPartition.sum_blockSets_singleton`, `SetPartition.sum_blockSets_pair`,
  `SetPartition.sum_blockSets_triple`, `SetPartition.sum_blockSets_quad` — the explicit lists.
* `SetPartition.logSum_pair`, `SetPartition.logSum_triple`, `SetPartition.logSum_quad` — the
  cumulants of two, three and four points in moments.

## Modeling decisions

* **Distinct points in any type.** The points are any distinct elements of a type with decidable
  equality, so the same lemmas serve the points of `Fin k` and the blocks of a set partition.

## Scope

Only up to four points. Nothing is claimed about larger sets beyond the general theory of
`SetPartitionCumulants`.

## References

* V. P. Leonov and A. N. Shiryaev, *On a method of calculation of semi-invariants*, Theory Probab.
  Appl. 4 (1959), 319–329.
* T. P. Speed, *Cumulants and partition lattices*, Austral. J. Statist. 25 (1983), 378–388.

## Tags

set partition, cumulant, moment, explicit enumeration
-/

@[expose] public section

open scoped BigOperators

namespace SetPartition

open Finset

variable {ι : Type*} [DecidableEq ι] {M : Type*} [AddCommMonoid M]

/-- **Adding a point.** For `a ∉ T`, the set partitions of `insert a T` are obtained from the set
partitions `P'` of `T` by adding `a` either as a new singleton block or to one block `B ∈ P'`. -/
theorem sum_blockSets_insert_eq_sum (a : ι) {T : Finset ι} (ha : a ∉ T)
    (F : Finset (Finset ι) → M) :
    ∑ P ∈ blockSets (insert a T), F P =
      ∑ P' ∈ blockSets T,
        (F (insert {a} P') + ∑ B ∈ P', F (insert (insert a B) (P'.erase B))) := by
  rw [sum_blockSets_insert ha, Finset.sum_add_distrib]
  have h := sum_blockSets_sum_mem T fun B R => F (insert (insert a B) R)
  rw [h, ← Finset.sum_filter_add_sum_filter_not T.powerset (·.Nonempty), add_comm]
  congr 1
  have h0 : (T.powerset.filter fun E => ¬ E.Nonempty) = {∅} := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset T, h⟩⟩
  rw [h0, Finset.sum_singleton, Finset.sdiff_empty]
  rfl

/-- The one set partition of a singleton. -/
theorem sum_blockSets_singleton (a : ι) (F : Finset (Finset ι) → M) :
    ∑ P ∈ blockSets {a}, F P = F {{a}} := by
  rw [← Finset.insert_empty, sum_blockSets_insert_eq_sum a (Finset.notMem_empty a)]
  simp

/-- The two set partitions of two points. -/
theorem sum_blockSets_pair {a b : ι} (hab : a ≠ b) (F : Finset (Finset ι) → M) :
    ∑ P ∈ blockSets {a, b}, F P = F {{a}, {b}} + F {{a, b}} := by
  rw [sum_blockSets_insert_eq_sum a (by simpa using hab), sum_blockSets_singleton]
  simp

/-- The five set partitions of three points. -/
theorem sum_blockSets_triple {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (F : Finset (Finset ι) → M) :
    ∑ P ∈ blockSets {a, b, c}, F P =
      F {{a}, {b}, {c}} + F {{a, b}, {c}} + F {{a, c}, {b}} + F {{a}, {b, c}} +
        F {{a, b, c}} := by
  have hbc' : ({b} : Finset ι) ≠ {c} := by simpa using hbc
  rw [sum_blockSets_insert_eq_sum a (by simp [hab, hac]), sum_blockSets_pair hbc]
  rw [Finset.sum_pair hbc', Finset.sum_singleton, Finset.erase_insert (by simpa using hbc'),
    Finset.erase_singleton, Finset.erase_insert_of_ne hbc', Finset.erase_singleton]
  simp only [Finset.insert_empty]
  abel

/-- The fifteen set partitions of four points. -/
theorem sum_blockSets_quad {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (F : Finset (Finset ι) → M) :
    ∑ P ∈ blockSets {a, b, c, d}, F P =
      F {{a}, {b}, {c}, {d}} +
      (F {{a, b}, {c}, {d}} + F {{a, c}, {b}, {d}} + F {{a, d}, {b}, {c}} +
        F {{a}, {b, c}, {d}} + F {{a}, {b, d}, {c}} + F {{a}, {b}, {c, d}}) +
      (F {{a, b}, {c, d}} + F {{a, c}, {b, d}} + F {{a, d}, {b, c}}) +
      (F {{a, b, c}, {d}} + F {{a, b, d}, {c}} + F {{a, c, d}, {b}} + F {{a}, {b, c, d}}) +
      F {{a, b, c, d}} := by
  have h1 : ({b} : Finset ι) ≠ {c} := by simpa using hbc
  have h2 : ({b} : Finset ι) ≠ {d} := by simpa using hbd
  have h3 : ({c} : Finset ι) ≠ {d} := by simpa using hcd
  have h4 : ({b, c} : Finset ι) ≠ {d} := fun h => by
    have : b ∈ ({d} : Finset ι) := h ▸ Finset.mem_insert_self b {c}
    exact hbd (Finset.mem_singleton.mp this)
  have h5 : ({b, d} : Finset ι) ≠ {c} := fun h => by
    have : b ∈ ({c} : Finset ι) := h ▸ Finset.mem_insert_self b {d}
    exact hbc (Finset.mem_singleton.mp this)
  have h6 : ({b} : Finset ι) ≠ {c, d} := fun h => by
    have : c ∈ ({b} : Finset ι) := h ▸ Finset.mem_insert_self c {d}
    exact hbc (Finset.mem_singleton.mp this).symm
  have h7 : ({b} : Finset ι) ∉ ({{c}, {d}} : Finset (Finset ι)) := by simp [h1, h2]
  rw [sum_blockSets_insert_eq_sum a (by simp [hab, hac, had]), sum_blockSets_triple hbc hbd hcd]
  rw [Finset.sum_insert h7, Finset.sum_pair h3, Finset.sum_pair h4, Finset.sum_pair h5,
    Finset.sum_pair h6, Finset.sum_singleton]
  rw [Finset.erase_insert h7, Finset.erase_insert_of_ne h1, Finset.erase_insert_of_ne h2,
    Finset.erase_insert (by simpa using h3), Finset.erase_insert_of_ne h3, Finset.erase_singleton,
    Finset.erase_insert (by simpa using h4), Finset.erase_insert_of_ne h4, Finset.erase_singleton,
    Finset.erase_insert (by simpa using h5), Finset.erase_insert_of_ne h5, Finset.erase_singleton,
    Finset.erase_insert (by simpa using h6), Finset.erase_insert_of_ne h6, Finset.erase_singleton,
    Finset.erase_singleton]
  simp only [Finset.insert_empty]
  abel

section Formulas

variable {R : Type*} [CommRing R] (m : Finset ι → R)

/-- **The second cumulant** of two distinct points `a`, `b`: `κ(a, b) = m(ab) − m(a)·m(b)`. -/
theorem logSum_pair {a b : ι} (hab : a ≠ b) :
    logSum m {a, b} = m {a, b} - m {a} * m {b} := by
  have h1 : ({a} : Finset ι) ∉ ({{b}} : Finset (Finset ι)) := by simpa using hab
  rw [logSum, sum_blockSets_pair hab]
  simp only [Finset.card_insert_of_notMem h1, Finset.card_singleton, Finset.prod_insert h1,
    Finset.prod_singleton]
  norm_num
  ring

/-- A two-point block is not a one-point block of another point. -/
lemma pair_ne_singleton {a b c : ι} (hac : a ≠ c) : ({a, b} : Finset ι) ≠ {c} := fun h => by
  have : a ∈ ({c} : Finset ι) := h ▸ Finset.mem_insert_self a {b}
  exact hac (Finset.mem_singleton.mp this)

/-- A three-point block is not a one-point block of another point. -/
lemma triple_ne_singleton {a b c d : ι} (had : a ≠ d) : ({a, b, c} : Finset ι) ≠ {d} :=
  fun h => by
  have : a ∈ ({d} : Finset ι) := h ▸ Finset.mem_insert_self a {b, c}
  exact had (Finset.mem_singleton.mp this)

/-- Two two-point blocks differ when the first point of one is neither point of the other. -/
lemma pair_ne_pair {a b c d : ι} (hac : a ≠ c) (had : a ≠ d) : ({a, b} : Finset ι) ≠ {c, d} :=
  fun h => by
  have : a ∈ ({c, d} : Finset ι) := h ▸ Finset.mem_insert_self a {b}
  rcases Finset.mem_insert.mp this with h' | h'
  · exact hac h'
  · exact had (Finset.mem_singleton.mp h')

/-- **The third cumulant** of three points. -/
theorem logSum_triple {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    logSum m {a, b, c} = m {a, b, c} - m {a, b} * m {c} - m {a, c} * m {b} -
      m {a} * m {b, c} + 2 * m {a} * m {b} * m {c} := by
  have e1 : ({a} : Finset ι) ∉ ({{b}, {c}} : Finset (Finset ι)) := by simp [hab, hac]
  have e2 : ({b} : Finset ι) ∉ ({{c}} : Finset (Finset ι)) := by simp [hbc]
  have e3 : ({a, b} : Finset ι) ∉ ({{c}} : Finset (Finset ι)) := by
    simpa using pair_ne_singleton hac
  have e4 : ({a, c} : Finset ι) ∉ ({{b}} : Finset (Finset ι)) := by
    simpa using pair_ne_singleton hab
  have e5 : ({a} : Finset ι) ∉ ({{b, c}} : Finset (Finset ι)) := by
    simpa using (pair_ne_singleton hab.symm (b := c)).symm
  rw [logSum, sum_blockSets_triple hab hac hbc]
  simp only [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
    Finset.card_insert_of_notMem e3, Finset.card_insert_of_notMem e4,
    Finset.card_insert_of_notMem e5, Finset.card_singleton, Finset.prod_insert e1,
    Finset.prod_insert e2, Finset.prod_insert e3, Finset.prod_insert e4, Finset.prod_insert e5,
    Finset.prod_singleton]
  norm_num
  ring

/-- **The fourth cumulant** of four points. -/
theorem logSum_quad {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    logSum m {a, b, c, d} =
      m {a, b, c, d} -
      (m {a, b, c} * m {d} + m {a, b, d} * m {c} + m {a, c, d} * m {b} +
        m {a} * m {b, c, d}) -
      (m {a, b} * m {c, d} + m {a, c} * m {b, d} + m {a, d} * m {b, c}) +
      2 * (m {a, b} * m {c} * m {d} + m {a, c} * m {b} * m {d} + m {a, d} * m {b} * m {c} +
        m {a} * m {b, c} * m {d} + m {a} * m {b, d} * m {c} + m {a} * m {b} * m {c, d}) -
      6 * (m {a} * m {b} * m {c} * m {d}) := by
  have eA1 : ({a} : Finset ι) ∉ ({{b}, {c}, {d}} : Finset (Finset ι)) := by simp [hab, hac, had]
  have eA2 : ({b} : Finset ι) ∉ ({{c}, {d}} : Finset (Finset ι)) := by simp [hbc, hbd]
  have eA3 : ({c} : Finset ι) ∉ ({{d}} : Finset (Finset ι)) := by simp [hcd]
  have eB1 : ({a, b} : Finset ι) ∉ ({{c}, {d}} : Finset (Finset ι)) :=
    by simp [pair_ne_singleton hac, pair_ne_singleton had]
  have eB2 : ({a, c} : Finset ι) ∉ ({{b}, {d}} : Finset (Finset ι)) :=
    by simp [pair_ne_singleton hab, pair_ne_singleton had]
  have eB2p : ({b} : Finset ι) ∉ ({{d}} : Finset (Finset ι)) := by simp [hbd]
  have eB3 : ({a, d} : Finset ι) ∉ ({{b}, {c}} : Finset (Finset ι)) :=
    by simp [pair_ne_singleton hab, pair_ne_singleton hac]
  have eB3p : ({b} : Finset ι) ∉ ({{c}} : Finset (Finset ι)) := by simp [hbc]
  have eB4 : ({a} : Finset ι) ∉ ({{b, c}, {d}} : Finset (Finset ι)) :=
    by simp [(pair_ne_singleton hab.symm (b := c)).symm, had]
  have eB4p : ({b, c} : Finset ι) ∉ ({{d}} : Finset (Finset ι)) := by simp [pair_ne_singleton hbd]
  have eB5 : ({a} : Finset ι) ∉ ({{b, d}, {c}} : Finset (Finset ι)) :=
    by simp [(pair_ne_singleton hab.symm (b := d)).symm, hac]
  have eB5p : ({b, d} : Finset ι) ∉ ({{c}} : Finset (Finset ι)) := by simp [pair_ne_singleton hbc]
  have eB6 : ({a} : Finset ι) ∉ ({{b}, {c, d}} : Finset (Finset ι)) :=
    by simp [(pair_ne_singleton hac.symm (b := d)).symm, hab]
  have eB6p : ({b} : Finset ι) ∉ ({{c, d}} : Finset (Finset ι)) :=
    by simp [(pair_ne_singleton hbc.symm (b := d)).symm]
  have eC1 : ({a, b} : Finset ι) ∉ ({{c, d}} : Finset (Finset ι)) := by simp [pair_ne_pair hac had]
  have eC2 : ({a, c} : Finset ι) ∉ ({{b, d}} : Finset (Finset ι)) := by simp [pair_ne_pair hab had]
  have eC3 : ({a, d} : Finset ι) ∉ ({{b, c}} : Finset (Finset ι)) := by simp [pair_ne_pair hab hac]
  have eD1 : ({a, b, c} : Finset ι) ∉ ({{d}} : Finset (Finset ι)) :=
    by simp [triple_ne_singleton had]
  have eD2 : ({a, b, d} : Finset ι) ∉ ({{c}} : Finset (Finset ι)) :=
    by simp [triple_ne_singleton hac]
  have eD3 : ({a, c, d} : Finset ι) ∉ ({{b}} : Finset (Finset ι)) :=
    by simp [triple_ne_singleton hab]
  have eD4 : ({a} : Finset ι) ∉ ({{b, c, d}} : Finset (Finset ι)) :=
    by simp [(triple_ne_singleton hab.symm (b := c) (c := d)).symm]
  rw [logSum, sum_blockSets_quad hab hac had hbc hbd hcd]
  simp only [Finset.card_insert_of_notMem eA1, Finset.card_insert_of_notMem eA2,
      Finset.card_insert_of_notMem eA3, Finset.card_insert_of_notMem eB1,
      Finset.card_insert_of_notMem eB2, Finset.card_insert_of_notMem eB2p,
      Finset.card_insert_of_notMem eB3, Finset.card_insert_of_notMem eB3p,
      Finset.card_insert_of_notMem eB4, Finset.card_insert_of_notMem eB4p,
      Finset.card_insert_of_notMem eB5, Finset.card_insert_of_notMem eB5p,
      Finset.card_insert_of_notMem eB6, Finset.card_insert_of_notMem eB6p,
      Finset.card_insert_of_notMem eC1, Finset.card_insert_of_notMem eC2,
      Finset.card_insert_of_notMem eC3, Finset.card_insert_of_notMem eD1,
      Finset.card_insert_of_notMem eD2, Finset.card_insert_of_notMem eD3,
      Finset.card_insert_of_notMem eD4, Finset.card_singleton, Finset.prod_insert eA1,
      Finset.prod_insert eA2, Finset.prod_insert eA3, Finset.prod_insert eB1,
      Finset.prod_insert eB2, Finset.prod_insert eB2p, Finset.prod_insert eB3,
      Finset.prod_insert eB3p, Finset.prod_insert eB4, Finset.prod_insert eB4p,
      Finset.prod_insert eB5, Finset.prod_insert eB5p, Finset.prod_insert eB6,
      Finset.prod_insert eB6p, Finset.prod_insert eC1, Finset.prod_insert eC2,
      Finset.prod_insert eC3, Finset.prod_insert eD1, Finset.prod_insert eD2,
      Finset.prod_insert eD3, Finset.prod_insert eD4, Finset.prod_singleton]
  norm_num [Nat.factorial]
  ring

end Formulas

end SetPartition
