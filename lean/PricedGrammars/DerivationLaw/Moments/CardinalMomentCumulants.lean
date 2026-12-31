/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.SetPartitionCumulants
public import PricedGrammars.Skeleton.GrammarSkeleton -- shake: keep (variable)

/-!
# Moments and cumulants that depend only on the number of copies

A set function that depends only on the size of its argument is a sequence `μ : ℕ → R` read at
`|B|`; the moments of `|B|` copies of one random variable have this form. For such set functions
the partition exponential and the partition logarithm of `SetPartitionCumulants` reduce to the
classical one-variable moment–cumulant recursion
`μ_{n+1} = Σ_{i=0}^{n} C(n, i)·κ_{i+1}·μ_{n−i}`, which this file proves in both directions, and it
compares the cumulant sequences of two moment sequences that agree below an order `j`.

## Main results

* `SetPartition.expSum_card_eq_of_recursion` — if `κ` and `μ` (with `μ 0 = 1`) satisfy the
  recursion below `N`, the partition exponential of `κ` read at `|C|` is `μ` read at `|B|` on
  every set of at most `N` points.
* `SetPartition.logSum_card_eq_of_recursion` — under the same hypotheses, the partition logarithm
  of `μ` read at `|B|` is `κ` read at `|s|` on every nonempty set of at most `N` points.
* `SetPartition.logSum_card_eq_univ` — the partition logarithm of a set function read at `|B|`
  depends only on the size of the set.
* `SetPartition.moment_card_recursion` — the cumulant sequence of a moment sequence with `μ 0 = 1`
  satisfies the recursion at every order.
* `SetPartition.logSum_card_compare` — two moment sequences equal below an order `j ≥ 2`: their
  cumulants agree below `j`, differ at `j` by the moment difference, and differ at `j + 1` by
  `Δμ_{j+1} − (j + 1)·μ_1·Δμ_j`.

## Modeling decisions

* **Sequences as set functions.** A sequence `μ` enters as the set function `B ↦ μ |B|`; its
  cumulant of order `k` is the partition logarithm of that set function at the whole of `Fin k`.
  The value `μ 0` is read only by the empty set, where both transforms are `1`; the recursions
  ask `μ 0 = 1`.
* **Bounded orders.** The two recursion lemmas carry a bound `N` on the sizes read, so a finite
  table of moments and cumulants can be checked against them.

## Scope

The sequence lemmas are pure algebra over a commutative ring. The comparison lemma treats the
first two orders at which the moments may differ and nothing beyond. Their reading at a rule of a
grammar whose productions carry no reference is
`PricedGrammars.DerivationLaw.Moments.CumulantVectorGrammar`.

## Tags

cumulant, moment, set partition, binomial recursion
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace SetPartition

open Finset

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]

/-- **Moments from a cumulant sequence by the binomial recursion.** If `μ 0 = 1` and
`μ_{n+1} = Σ_{i ≤ n} C(n, i)·κ_{i+1}·μ_{n−i}` for every `n < N`, then the partition exponential
of `C ↦ κ |C|` at a set of at most `N` points is `μ` at its size. -/
theorem expSum_card_eq_of_recursion (κ μ : ℕ → R) (N : ℕ) (h0 : μ 0 = 1)
    (hrec : ∀ n < N, μ (n + 1) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : R) * κ (i + 1) * μ (n - i))
    (B : Finset ι) (hB : B.card ≤ N) : SetPartition.expSum (fun C => κ C.card) B = μ B.card := by
  induction B using Finset.strongInduction with
  | H B ih =>
  rcases B.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp [h0]
  have hs : B = insert a (B.erase a) := (Finset.insert_erase ha).symm
  have haT : a ∉ B.erase a := Finset.notMem_erase a B
  have hcard : (B.erase a).card + 1 = B.card := Finset.card_erase_add_one ha
  have step : ∀ E ∈ (B.erase a).powerset, κ (insert a E).card *
      SetPartition.expSum (fun C => κ C.card) (B.erase a \ E) =
        (fun m => κ (m + 1) * μ ((B.erase a).card - m)) E.card := by
    intro E hE
    have hET : E ⊆ B.erase a := Finset.mem_powerset.mp hE
    have haE : a ∉ E := fun h => haT (hET h)
    have hsub : B.erase a \ E ⊂ B := by
      have h := SetPartition.sdiff_ssubset_insert haT E
      rwa [← hs] at h
    have hle : (B.erase a \ E).card ≤ N :=
      (Finset.card_le_card (Finset.sdiff_subset.trans (Finset.erase_subset a B))).trans hB
    rw [Finset.card_insert_of_notMem haE, ih _ hsub hle, Finset.card_sdiff_of_subset hET]
  rw [hs, SetPartition.expSum_insert _ haT, Finset.sum_congr rfl step,
    Finset.sum_powerset_apply_card (fun m => κ (m + 1) * μ ((B.erase a).card - m)),
    Finset.card_insert_of_notMem haT, hrec _ (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- **Cumulants from moments by the binomial recursion.** If `μ 0 = 1` and
`μ_{n+1} = Σ_{i ≤ n} C(n, i)·κ_{i+1}·μ_{n−i}` for every `n < N`, the partition logarithm of
`B ↦ μ |B|` at a nonempty set of at most `N` points is `κ` at its size. -/
theorem logSum_card_eq_of_recursion (κ μ : ℕ → R) (N : ℕ) (h0 : μ 0 = 1)
    (hrec : ∀ n < N, μ (n + 1) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : R) * κ (i + 1) * μ (n - i))
    (s : Finset ι) (hs : s.Nonempty) (hsN : s.card ≤ N) :
    SetPartition.logSum (fun B => μ B.card) s = κ s.card := by
  have h := SetPartition.logSum_expSum (fun C : Finset ι => κ C.card) hs
  rw [← h]
  refine SetPartition.logSum_congr fun t ht _ => ?_
  exact (expSum_card_eq_of_recursion κ μ N h0 hrec t ((Finset.card_le_card ht).trans hsN)).symm

/-- **A cumulant read at the size of a set.** The partition logarithm of a set function that
depends only on the size of its argument depends only on the size of the set: at `s` it is the
partition logarithm at the whole of `Fin |s|`. -/
theorem logSum_card_eq_univ (μ : ℕ → R) (s : Finset ι) :
    SetPartition.logSum (fun B => μ B.card) s =
      SetPartition.logSum (fun B : Finset (Fin s.card) => μ B.card) Finset.univ := by
  set e : Fin s.card ↪ ι := s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hs : (Finset.univ : Finset (Fin s.card)).map e = s := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · intro hx
      exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
  have hmap := SetPartition.logSum_map e (fun B => μ B.card) Finset.univ
  rw [hs] at hmap
  rw [hmap]
  simp only [Finset.card_map]

/-- **The cumulant sequence satisfies the binomial recursion.** For a moment sequence with
`μ 0 = 1`, write `κ_k` for the partition logarithm of `B ↦ μ |B|` on `Fin k`; then
`μ_{n+1} = Σ_{i ≤ n} C(n, i)·κ_{i+1}·μ_{n−i}` at every `n`. -/
theorem moment_card_recursion (μ : ℕ → R) (h0 : μ 0 = 1) (n : ℕ) :
    μ (n + 1) = ∑ i ∈ Finset.range (n + 1), (n.choose i : R) *
      SetPartition.logSum (fun B : Finset (Fin (i + 1)) => μ B.card) Finset.univ * μ (n - i) := by
  have hn : n ∉ Finset.range n := Finset.notMem_range_self
  have h1 := SetPartition.expSum_logSum (fun B : Finset ℕ => μ B.card) (insert n (Finset.range n))
  rw [SetPartition.withEmpty_of_nonempty _ (Finset.insert_nonempty _ _),
      Finset.card_insert_of_notMem hn,
    Finset.card_range] at h1
  rw [← h1, SetPartition.expSum_insert _ hn]
  have step : ∀ E ∈ (Finset.range n).powerset,
      SetPartition.logSum (fun B : Finset ℕ => μ B.card) (insert n E) *
        SetPartition.expSum (SetPartition.logSum fun B : Finset ℕ => μ B.card) (Finset.range n \ E)
            =
        (fun m => SetPartition.logSum (fun B : Finset (Fin (m + 1)) => μ B.card) Finset.univ *
          μ (n - m)) E.card := by
    intro E hE
    have hET : E ⊆ Finset.range n := Finset.mem_powerset.mp hE
    have hnE : n ∉ E := fun h => hn (hET h)
    rw [SetPartition.expSum_logSum, logSum_card_eq_univ, Finset.card_insert_of_notMem hnE]
    congr 1
    by_cases he : Finset.range n \ E = ∅
    · rw [he, SetPartition.withEmpty_empty]
      have hc := congrArg Finset.card he
      rw [Finset.card_sdiff_of_subset hET, Finset.card_range, Finset.card_empty] at hc
      rw [hc, h0]
    · rw [SetPartition.withEmpty_of_nonempty _ (Finset.nonempty_iff_ne_empty.mpr he),
        Finset.card_sdiff_of_subset hET, Finset.card_range]
  rw [Finset.sum_congr rfl step, Finset.sum_powerset_apply_card (fun m =>
    SetPartition.logSum (fun B : Finset (Fin (m + 1)) => μ B.card) Finset.univ * μ (n - m)),
        Finset.card_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- **Comparing two cumulant sequences.** Let two moment sequences with `μ 0 = μ' 0 = 1` agree
below an order `j ≥ 2`, and write `κ_k`, `κ'_k` for their cumulants (partition logarithms on
`Fin k`). Then the cumulants agree below `j`, `κ_j − κ'_j = μ_j − μ'_j`, and
`κ_{j+1} − κ'_{j+1} = μ_{j+1} − μ'_{j+1} − (j + 1)·μ_1·(μ_j − μ'_j)`. -/
theorem logSum_card_compare (μ μ' : ℕ → R) (h0 : μ 0 = 1) (h0' : μ' 0 = 1) {j : ℕ}
    (hj : 2 ≤ j) (hlt : ∀ i < j, μ i = μ' i) :
    (∀ i < j, SetPartition.logSum (fun B : Finset (Fin i) => μ B.card) Finset.univ =
      SetPartition.logSum (fun B : Finset (Fin i) => μ' B.card) Finset.univ) ∧
    SetPartition.logSum (fun B : Finset (Fin j) => μ B.card) Finset.univ -
        SetPartition.logSum (fun B : Finset (Fin j) => μ' B.card) Finset.univ = μ j - μ' j ∧
    SetPartition.logSum (fun B : Finset (Fin (j + 1)) => μ B.card) Finset.univ -
        SetPartition.logSum (fun B : Finset (Fin (j + 1)) => μ' B.card) Finset.univ =
      μ (j + 1) - μ' (j + 1) - ((j : R) + 1) * μ 1 * (μ j - μ' j) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  set κ : ℕ → R := fun k => SetPartition.logSum (fun B : Finset (Fin k) => μ B.card) Finset.univ
      with hκ
  set κ' : ℕ → R := fun k => SetPartition.logSum (fun B : Finset (Fin k) => μ' B.card) Finset.univ
      with hκ'
  have hbelow : ∀ i < m + 2, κ i = κ' i := by
    intro i hi
    refine SetPartition.logSum_congr fun t _ _ => ?_
    exact hlt _ ((Finset.card_le_univ t).trans_lt (by simpa using hi))
  have hone : κ 1 = μ 1 := by
    simp only [hκ, Finset.univ_unique, Fin.default_eq_zero, SetPartition.logSum_singleton,
      Finset.card_singleton]
  have hone' : κ' 1 = μ 1 := by
    rw [← hbelow 1 (by omega), hone]
  have hμ1 : μ' 1 = μ 1 := (hlt 1 (by omega)).symm
  have r1 : μ (m + 1 + 1) = ∑ i ∈ Finset.range (m + 1 + 1),
      ((m + 1).choose i : R) * κ (i + 1) * μ (m + 1 - i) := moment_card_recursion μ h0 (m + 1)
  have r1' : μ' (m + 1 + 1) = ∑ i ∈ Finset.range (m + 1 + 1),
      ((m + 1).choose i : R) * κ' (i + 1) * μ' (m + 1 - i) :=
    moment_card_recursion μ' h0' (m + 1)
  have r2 : μ (m + 2 + 1) = ∑ i ∈ Finset.range (m + 2 + 1),
      ((m + 2).choose i : R) * κ (i + 1) * μ (m + 2 - i) := moment_card_recursion μ h0 (m + 2)
  have r2' : μ' (m + 2 + 1) = ∑ i ∈ Finset.range (m + 2 + 1),
      ((m + 2).choose i : R) * κ' (i + 1) * μ' (m + 2 - i) :=
    moment_card_recursion μ' h0' (m + 2)
  rw [Finset.sum_range_succ] at r1 r1' r2 r2'
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at r2 r2'
  have hsum1 : ∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : R) * κ (i + 1) * μ (m + 1 - i) =
      ∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : R) * κ' (i + 1) * μ' (m + 1 - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [hbelow (i + 1) (by omega), hlt (m + 1 - i) (by omega)]
  have hsum2 : ∑ i ∈ Finset.range m, ((m + 2).choose (i + 1) : R) * κ (i + 1 + 1) *
        μ (m + 2 - (i + 1)) =
      ∑ i ∈ Finset.range m, ((m + 2).choose (i + 1) : R) * κ' (i + 1 + 1) *
        μ' (m + 2 - (i + 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [hbelow (i + 1 + 1) (by omega), hlt (m + 2 - (i + 1)) (by omega)]
  rw [hsum1] at r1
  rw [hsum2] at r2
  simp only [Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul, Nat.choose_zero_right,
    Nat.sub_zero, Nat.choose_succ_self_right, zero_add, h0, h0', mul_one,
    show m + 2 - (m + 1) = 1 by omega] at r1 r1' r2 r2'
  have hd2 : κ (m + 2) - κ' (m + 2) = μ (m + 2) - μ' (m + 2) := by
    linear_combination r1' - r1
  refine ⟨hbelow, hd2, ?_⟩
  change κ (m + 2 + 1) - κ' (m + 2 + 1) = _
  rw [hone] at r2
  rw [hone', hμ1] at r2'
  have e : m + 1 + 1 = m + 2 := rfl
  rw [e] at r2 r2'
  push_cast at r2 r2' ⊢
  linear_combination r2' - r2 - ((m : R) + 2) * μ 1 * hd2

end SetPartition

open PricedGrammars.SetPartition _root_.SetPartition

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} [DecidableEq V] {Q : G.ProdFun}

end Skeleton

end PricedGrammars
