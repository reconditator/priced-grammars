/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Ring.Defs
public import PricedGrammars.Classical.Combinatorics.SetPartitionSums
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Tactic.Ring.RingNF

/-!
# Moments and cumulants as set functions: the partition exponential and logarithm

A set function assigns a value to every finite set of points. Its partition exponential sums,
over the set partitions of a set, the product of the values on the blocks (cumulants to moments);
its partition logarithm is the moment–cumulant partition formula
`Σ_P (−1)^{|P|−1}·(|P|−1)!·Π_{B∈P} m B` (moments to cumulants). This file proves that the two are
inverse to each other on nonempty sets, that the partition exponential of a sum is the subset
convolution of the partition exponentials, and the law of total cumulance for a finite mixture.

## Main definitions

* `SetPartition.expSum K s`, `SetPartition.logSum m s`, `SetPartition.invSum m s` — the partition
  exponential, the partition logarithm and the partition inverse of set functions.
* `SetPartition.withEmpty m` — `m` with its value at `∅` replaced by `1`.

## Main results

* `SetPartition.expSum_insert`, `SetPartition.logSum_insert` — the recursions at a distinguished
  point.
* `SetPartition.expSum_logSum` — moments from cumulants from moments: `exp (log m) = m` on
  nonempty sets.
* `SetPartition.logSum_expSum` — cumulants from moments from cumulants: `log (exp K) = K` on
  nonempty sets.
* `SetPartition.eq_of_expSum_eq` — the partition exponential is injective on nonempty sets.
* `SetPartition.sum_blockSets_expSum` — the nested-partition identity: a partition exponential
  over the blocks of every set partition sums to one partition exponential.
* `SetPartition.expSum_add` — the partition exponential of a sum is a subset convolution
  (cumulants of independent pieces add).
* `SetPartition.logSum_mixture` — the law of total cumulance: the cumulant of a finite mixture of
  partition exponentials is a sum over set partitions of mixture joint cumulants.
* `SetPartition.logSum_map` — invariance of the cumulant under relabelling.

## Modeling decisions

* **Set functions on all finite sets.** Moments and cumulants are functions `Finset ι → R` into a
  commutative ring, read at every finite set of points; a joint cumulant of a family indexed by a
  finite type is the partition logarithm at the whole index set. The empty set is special: the
  partition exponential and logarithm are `1` there, whatever the set function.
* **No analysis.** The inversion is proved by the recursion at a distinguished point and the
  subset convolution with the partition inverse; no generating function is formed.

## Scope

Pure algebra of finite sums. No measure or probability enters this file.

## References

* V. P. Leonov and A. N. Shiryaev, *On a method of calculation of semi-invariants*, Theory Probab.
  Appl. 4 (1959), 319–329 (the moment–cumulant partition formula).
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 2 (1964), 340–368 (Möbius inversion on the
  partition lattice).
* T. P. Speed, *Cumulants and partition lattices*, Austral. J. Statist. 25 (1983), 378–388.
* D. R. Brillinger, *The calculation of cumulants via conditioning*, Ann. Inst. Statist. Math. 21
  (1969), 215–218 (the law of total cumulance).

## Tags

cumulant, moment, set partition, Möbius inversion, law of total cumulance, subset convolution
-/

@[expose] public section

open scoped BigOperators

namespace SetPartition

open Finset

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]

/-- **The partition exponential** of a set function `K`: at `s`, the sum over the set partitions
of `s` of the product of `K` over the blocks. It turns cumulants into moments. -/
def expSum (K : Finset ι → R) (s : Finset ι) : R :=
  ∑ P ∈ blockSets s, ∏ B ∈ P, K B

/-- **The partition logarithm** of a set function `m`: at `s`, the moment–cumulant partition
formula `Σ_P (−1)^{|P|−1}·(|P|−1)!·Π_{B∈P} m B` over the set partitions of `s`. It turns
moments into cumulants. -/
def logSum (m : Finset ι → R) (s : Finset ι) : R :=
  ∑ P ∈ blockSets s, (-1 : R) ^ (P.card - 1) * ((P.card - 1).factorial : R) * ∏ B ∈ P, m B

/-- **The partition inverse** of a set function `m`: at `s`, `Σ_P (−1)^{|P|}·|P|!·Π_{B∈P} m B`
over the set partitions of `s`, the inverse of `m` (with value `1` at `∅`) for the subset
convolution. -/
def invSum (m : Finset ι → R) (s : Finset ι) : R :=
  ∑ P ∈ blockSets s, (-1 : R) ^ P.card * (P.card.factorial : R) * ∏ B ∈ P, m B

/-- A set function with its value at the empty set replaced by `1`. -/
def withEmpty (m : Finset ι → R) (s : Finset ι) : R :=
  if s = ∅ then 1 else m s

/-- The partition exponential at the empty set is `1`. -/
@[simp]
lemma expSum_empty (K : Finset ι → R) : expSum K ∅ = 1 := by
  simp [expSum]

/-- The partition logarithm at the empty set is `1`. -/
@[simp]
lemma logSum_empty (m : Finset ι → R) : logSum m ∅ = 1 := by
  simp [logSum]

/-- The partition inverse at the empty set is `1`. -/
@[simp]
lemma invSum_empty (m : Finset ι → R) : invSum m ∅ = 1 := by
  simp [invSum]

/-- `withEmpty m` is `1` at the empty set. -/
@[simp]
lemma withEmpty_empty (m : Finset ι → R) : withEmpty m ∅ = 1 := if_pos rfl

/-- `withEmpty m` is `m` on a nonempty set. -/
lemma withEmpty_of_nonempty (m : Finset ι → R) {s : Finset ι} (hs : s.Nonempty) :
    withEmpty m s = m s := if_neg (Finset.nonempty_iff_ne_empty.mp hs)

/-- The block `insert a E` of a distinguished point is not a block of a set partition of a set
avoiding `a`. -/
lemma insert_notMem_of_mem_blockSets {a : ι} {T E : Finset ι} (ha : a ∉ T)
    {P' : Finset (Finset ι)} (hP' : P' ∈ blockSets (T \ E)) : insert a E ∉ P' := fun h =>
  ha (Finset.mem_sdiff.mp ((mem_blockSets.mp hP').subset_of_mem h (Finset.mem_insert_self a E))).1

/-- **The exponential recursion at a distinguished point** `a ∉ T`:
`exp K (insert a T) = Σ_{E⊆T} K(insert a E)·exp K (T \ E)`. -/
theorem expSum_insert (K : Finset ι → R) {a : ι} {T : Finset ι} (ha : a ∉ T) :
    expSum K (insert a T) = ∑ E ∈ T.powerset, K (insert a E) * expSum K (T \ E) := by
  rw [expSum, sum_blockSets_insert ha]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [expSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P' hP' => ?_
  rw [Finset.prod_insert (insert_notMem_of_mem_blockSets ha hP')]

/-- **The logarithm at a distinguished point** `a ∉ T`:
`log m (insert a T) = Σ_{E⊆T} m(insert a E)·inv m (T \ E)`. -/
theorem logSum_insert (m : Finset ι → R) {a : ι} {T : Finset ι} (ha : a ∉ T) :
    logSum m (insert a T) = ∑ E ∈ T.powerset, m (insert a E) * invSum m (T \ E) := by
  rw [logSum, sum_blockSets_insert ha]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [invSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P' hP' => ?_
  rw [Finset.prod_insert (insert_notMem_of_mem_blockSets ha hP'),
    Finset.card_insert_of_notMem (insert_notMem_of_mem_blockSets ha hP'), Nat.add_sub_cancel]
  ring

/-- **The inverse recursion**: on a nonempty set,
`inv m S = −Σ_{∅≠E⊆S} m E·inv m (S \ E)`. -/
theorem invSum_eq_neg_sum (m : Finset ι → R) {S : Finset ι} (hS : S.Nonempty) :
    invSum m S = -∑ E ∈ S.powerset.filter (·.Nonempty), m E * invSum m (S \ E) := by
  have h1 : ∀ P ∈ blockSets S, (-1 : R) ^ P.card * (P.card.factorial : R) * ∏ B ∈ P, m B =
      ∑ E ∈ P, -((-1 : R) ^ (P.erase E).card * ((P.erase E).card.factorial : R) *
        (m E * ∏ B ∈ P.erase E, m B)) := by
    intro P hP
    have hPne : P.Nonempty := by
      obtain ⟨x, hx⟩ := hS
      rw [← (mem_blockSets.mp hP).2.2] at hx
      obtain ⟨B, hB, -⟩ := Finset.mem_biUnion.mp hx
      exact ⟨B, hB⟩
    have hc : ∀ E ∈ P, (P.erase E).card + 1 = P.card := fun E hE => Finset.card_erase_add_one hE
    have : ∀ E ∈ P, -((-1 : R) ^ (P.erase E).card * ((P.erase E).card.factorial : R) *
        (m E * ∏ B ∈ P.erase E, m B)) =
          (-1 : R) ^ P.card * (((P.card - 1).factorial : ℕ) : R) * ∏ B ∈ P, m B := by
      intro E hE
      rw [Finset.mul_prod_erase P m hE, ← hc E hE, Nat.add_sub_cancel, pow_succ]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨E, hE⟩ := hPne
    rw [← hc E hE, Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    ring
  rw [invSum, Finset.sum_congr rfl h1]
  have h2 := sum_blockSets_sum_mem S fun E P' =>
    -((-1 : R) ^ P'.card * (P'.card.factorial : R) * (m E * ∏ B ∈ P', m B))
  rw [h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [invSum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun P' _ => ?_
  ring

/-- Summing over the subsets of `U` is summing over their complements in `U`. -/
lemma sum_powerset_sdiff {M : Type*} [AddCommMonoid M] (U : Finset ι) (g : Finset ι → M) :
    ∑ F ∈ U.powerset, g F = ∑ E ∈ U.powerset, g (U \ E) := by
  refine Finset.sum_nbij' (fun F => U \ F) (fun E => U \ E) ?_ ?_ ?_ ?_ ?_
  · intro F _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro E _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro F hF
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hF)
  · intro E hE
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hE)
  · intro F hF
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hF)]

/-- **The inverse inverts**: the subset convolution of `inv m` with `m` (valued `1` at `∅`) is
`1` at `∅` and `0` elsewhere. -/
theorem sum_invSum_mul_withEmpty (m : Finset ι → R) (U : Finset ι) :
    ∑ F ∈ U.powerset, invSum m F * withEmpty m (U \ F) = if U = ∅ then 1 else 0 := by
  split_ifs with hU
  · subst hU
    simp
  have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
  rw [sum_powerset_sdiff, ← Finset.sum_filter_add_sum_filter_not U.powerset (·.Nonempty)]
  have h0 : (U.powerset.filter fun E => ¬ E.Nonempty) = {∅} := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset U, h⟩⟩
  rw [h0, Finset.sum_singleton, Finset.sdiff_empty, Finset.sdiff_self, withEmpty_empty, mul_one,
    invSum_eq_neg_sum m hUne]
  have h3 : ∀ E ∈ U.powerset.filter (·.Nonempty),
      invSum m (U \ E) * withEmpty m (U \ (U \ E)) = m E * invSum m (U \ E) := by
    intro E hE
    simp only [Finset.mem_filter, Finset.mem_powerset] at hE
    rw [Finset.sdiff_sdiff_eq_self hE.1, withEmpty_of_nonempty m hE.2, mul_comm]
  rw [Finset.sum_congr rfl h3]
  ring

/-- **Reindexing a double subset sum**: pairs `E ⊆ G ⊆ T` are pairs `E ⊆ T`, `F ⊆ T \ E`
(with `G = E ∪ F`). -/
lemma sum_powerset_powerset {M : Type*} [AddCommMonoid M] (T : Finset ι)
    (h : Finset ι → Finset ι → Finset ι → M) :
    ∑ G ∈ T.powerset, ∑ E ∈ G.powerset, h E (G \ E) (T \ G) =
      ∑ E ∈ T.powerset, ∑ F ∈ (T \ E).powerset, h E F ((T \ E) \ F) := by
  calc ∑ G ∈ T.powerset, ∑ E ∈ G.powerset, h E (G \ E) (T \ G)
      = ∑ x ∈ T.powerset.sigma fun G => G.powerset, h x.2 (x.1 \ x.2) (T \ x.1) := by
        rw [Finset.sum_sigma]
    _ = ∑ y ∈ T.powerset.sigma fun E => (T \ E).powerset, h y.1 y.2 ((T \ y.1) \ y.2) := ?_
    _ = _ := by rw [Finset.sum_sigma]
  refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 \ x.2⟩) (fun y => ⟨y.1 ∪ y.2, y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨G, E⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx ⊢
    exact ⟨hx.2.trans hx.1, Finset.sdiff_subset_sdiff hx.1 le_rfl⟩
  · rintro ⟨E, F⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hy ⊢
    exact ⟨Finset.union_subset hy.1 (hy.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · rintro ⟨G, E⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    simp only [Finset.union_sdiff_of_subset hx.2]
  · rintro ⟨E, F⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hy
    have hd : Disjoint E F :=
      Finset.disjoint_of_subset_right hy.2 Finset.disjoint_sdiff
    simp only [Finset.union_sdiff_cancel_left hd]
  · rintro ⟨G, E⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    simp only
    congr 1
    rw [sdiff_sdiff_left]
    change T \ G = T \ (E ∪ G \ E)
    rw [Finset.union_sdiff_of_subset hx.2]

/-- A proper subset of `insert a T` for `a ∉ T`: `T \ G`. -/
lemma sdiff_ssubset_insert {a : ι} {T : Finset ι} (ha : a ∉ T) (G : Finset ι) :
    T \ G ⊂ insert a T :=
  (Finset.sdiff_subset.trans (Finset.subset_insert a T)).ssubset_of_not_subset fun h =>
    ha (Finset.mem_sdiff.mp (h (Finset.mem_insert_self a T))).1

/-- Sum over the subsets `E ⊆ T` of a term that survives only at `T \ E = ∅`. -/
lemma sum_powerset_ite_sdiff_eq_empty {M : Type*} [AddCommMonoid M] (T : Finset ι)
    (g : Finset ι → M) :
    ∑ E ∈ T.powerset, (if T \ E = ∅ then g E else 0) = g T := by
  rw [Finset.sum_eq_single_of_mem T (Finset.mem_powerset_self T)]
  · rw [Finset.sdiff_self, if_pos rfl]
  · intro E hE hET
    rw [if_neg]
    intro h
    exact hET (Finset.Subset.antisymm (Finset.mem_powerset.mp hE)
      (Finset.sdiff_eq_empty_iff_subset.mp h))

/-- **Moments from cumulants from moments**: the partition exponential of the partition
logarithm of `m` is `m` on every nonempty set (and `1` at `∅`). -/
theorem expSum_logSum (m : Finset ι → R) (s : Finset ι) :
    expSum (logSum m) s = withEmpty m s := by
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hs : s = insert a (s.erase a) := (Finset.insert_erase ha).symm
  have haT : a ∉ s.erase a := Finset.notMem_erase a s
  set T := s.erase a
  rw [hs, expSum_insert _ haT]
  have step1 : ∀ G ∈ T.powerset, logSum m (insert a G) * expSum (logSum m) (T \ G) =
      ∑ E ∈ G.powerset, m (insert a E) * invSum m (G \ E) * withEmpty m (T \ G) := by
    intro G hG
    have haG : a ∉ G := fun h => haT (Finset.mem_powerset.mp hG h)
    rw [ih (T \ G) (hs ▸ sdiff_ssubset_insert haT G), logSum_insert m haG, Finset.sum_mul]
  rw [Finset.sum_congr rfl step1]
  have h2 := sum_powerset_powerset T
    (fun E F U => m (insert a E) * invSum m F * withEmpty m U)
  rw [h2]
  have h3 : ∀ E ∈ T.powerset, ∑ F ∈ (T \ E).powerset,
      m (insert a E) * invSum m F * withEmpty m ((T \ E) \ F) =
        if T \ E = ∅ then m (insert a E) else 0 := by
    intro E _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, sum_invSum_mul_withEmpty]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h3, sum_powerset_ite_sdiff_eq_empty,
    withEmpty_of_nonempty m (Finset.insert_nonempty a T)]

/-- The partition exponential reads a set function only on the nonempty subsets. -/
lemma expSum_congr {K K' : Finset ι → R} {s : Finset ι}
    (h : ∀ t ⊆ s, t.Nonempty → K t = K' t) : expSum K s = expSum K' s := by
  refine Finset.sum_congr rfl fun P hP => Finset.prod_congr rfl fun B hB => ?_
  exact h B ((mem_blockSets.mp hP).subset_of_mem hB) ((mem_blockSets.mp hP).nonempty_of_mem hB)

/-- The partition logarithm reads a set function only on the nonempty subsets. -/
lemma logSum_congr {m m' : Finset ι → R} {s : Finset ι}
    (h : ∀ t ⊆ s, t.Nonempty → m t = m' t) : logSum m s = logSum m' s := by
  refine Finset.sum_congr rfl fun P hP => ?_
  congr 1
  refine Finset.prod_congr rfl fun B hB => ?_
  exact h B ((mem_blockSets.mp hP).subset_of_mem hB) ((mem_blockSets.mp hP).nonempty_of_mem hB)

/-- **The partition exponential is injective**: two set functions with the same partition
exponential on every nonempty subset of `s` agree on `s` when `s` is nonempty. -/
theorem eq_of_expSum_eq {K K' : Finset ι → R} (s : Finset ι) (hs : s.Nonempty)
    (h : ∀ t ⊆ s, t.Nonempty → expSum K t = expSum K' t) : K s = K' s := by
  induction s using Finset.strongInduction with
  | H s ih =>
  obtain ⟨a, ha⟩ := hs
  have hs : s = insert a (s.erase a) := (Finset.insert_erase ha).symm
  have haT : a ∉ s.erase a := Finset.notMem_erase a s
  set T := s.erase a
  have hK : ∀ t ⊂ s, t.Nonempty → K t = K' t := fun t ht htn =>
    ih t ht htn fun u hu hun => h u (hu.trans ht.subset) hun
  have hexp := h s le_rfl ⟨a, ha⟩
  rw [hs, expSum_insert _ haT, expSum_insert _ haT,
    ← Finset.sum_erase_add _ _ (Finset.mem_powerset_self T),
    ← Finset.sum_erase_add _ _ (Finset.mem_powerset_self T), Finset.sdiff_self,
    expSum_empty, expSum_empty, mul_one, mul_one] at hexp
  have hrest : ∑ E ∈ T.powerset.erase T, K (insert a E) * expSum K (T \ E) =
      ∑ E ∈ T.powerset.erase T, K' (insert a E) * expSum K' (T \ E) := by
    refine Finset.sum_congr rfl fun E hE => ?_
    obtain ⟨hET, hE⟩ := Finset.mem_erase.mp hE
    have hEs : insert a E ⊂ s := by
      have hET' := (Finset.mem_powerset.mp hE).ssubset_of_ne hET
      obtain ⟨x, hxT, hxE⟩ := Finset.exists_of_ssubset hET'
      rw [hs]
      refine (Finset.ssubset_iff_of_subset (Finset.insert_subset_insert a hET'.subset)).mpr
        ⟨x, Finset.mem_insert_of_mem hxT, ?_⟩
      rw [Finset.mem_insert]
      rintro (rfl | h)
      · exact haT hxT
      · exact hxE h
    rw [hK _ hEs (Finset.insert_nonempty a E)]
    congr 1
    refine expSum_congr fun t ht htn => hK t ?_ htn
    exact ht.trans_ssubset (hs ▸ sdiff_ssubset_insert haT E)
  rw [hrest, add_left_cancel_iff, ← hs] at hexp
  exact hexp

/-- **Cumulants from moments from cumulants**: the partition logarithm of the partition
exponential of `K` is `K` on every nonempty set. -/
theorem logSum_expSum (K : Finset ι → R) {s : Finset ι} (hs : s.Nonempty) :
    logSum (expSum K) s = K s := by
  refine eq_of_expSum_eq s hs fun t _ htn => ?_
  rw [expSum_logSum, withEmpty_of_nonempty _ htn]

/-- The partition logarithm at a singleton is the value there. -/
@[simp]
lemma logSum_singleton (m : Finset ι → R) (a : ι) : logSum m {a} = m {a} := by
  rw [← Finset.insert_empty, logSum_insert m (Finset.notMem_empty a)]
  simp

/-- The partition exponential at a singleton is the value there. -/
@[simp]
lemma expSum_singleton (K : Finset ι → R) (a : ι) : expSum K {a} = K {a} := by
  rw [← Finset.insert_empty, expSum_insert K (Finset.notMem_empty a)]
  simp

/-- A set partition of a nonempty set has a block. -/
lemma nonempty_of_mem_blockSets {S : Finset ι} (hS : S.Nonempty) {P : Finset (Finset ι)}
    (hP : P ∈ blockSets S) : P.Nonempty := by
  obtain ⟨x, hx⟩ := hS
  rw [← (mem_blockSets.mp hP).2.2] at hx
  obtain ⟨B, hB, -⟩ := Finset.mem_biUnion.mp hx
  exact ⟨B, hB⟩

/-- **Nested set partitions.** Summing, over the set partitions `P` of `S`, the partition
exponential of `H` on the block set `P` (a sum over the set partitions of the blocks) is the
partition exponential on `S` of the set function `C ↦ Σ_{τ} H τ` summed over the set partitions
`τ` of `C`. -/
theorem sum_blockSets_expSum (H : Finset (Finset ι) → R) (S : Finset ι) :
    ∑ P ∈ blockSets S, expSum H P = expSum (fun C => ∑ τ ∈ blockSets C, H τ) S := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hs : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
  have haT : a ∉ S.erase a := Finset.notMem_erase a S
  set T := S.erase a
  set K' : Finset ι → R := fun C => ∑ τ ∈ blockSets C, H τ
  have hL : ∀ E ∈ T.powerset, ∑ P' ∈ blockSets (T \ E), expSum H (insert (insert a E) P') =
      ∑ F ∈ (T \ E).powerset,
        (∑ P₁ ∈ blockSets F, H (insert (insert a E) P₁)) * expSum K' ((T \ E) \ F) := by
    intro E _
    have h1 : ∀ P' ∈ blockSets (T \ E), expSum H (insert (insert a E) P') =
        ∑ D ∈ P'.powerset, H (insert (insert a E) D) * expSum H (P' \ D) := fun P' hP' =>
      expSum_insert H (insert_notMem_of_mem_blockSets haT hP')
    rw [Finset.sum_congr rfl h1]
    have h2 := sum_blockSets_powerset (T \ E)
      (fun D U => H (insert (insert a E) D) * expSum H U)
    rw [h2]
    refine Finset.sum_congr rfl fun F hF => ?_
    have hsub : (T \ E) \ F ⊂ S := by
      rw [hs]
      exact (Finset.sdiff_subset.trans Finset.sdiff_subset).trans_ssubset
        (Finset.ssubset_insert haT)
    rw [← ih _ hsub, Finset.sum_mul_sum]
  rw [hs, sum_blockSets_insert haT, Finset.sum_congr rfl hL, expSum_insert _ haT]
  have hR : ∀ G ∈ T.powerset, K' (insert a G) * expSum K' (T \ G) =
      ∑ E ∈ G.powerset,
        (∑ P₁ ∈ blockSets (G \ E), H (insert (insert a E) P₁)) * expSum K' (T \ G) := by
    intro G hG
    have haG : a ∉ G := fun h => haT (Finset.mem_powerset.mp hG h)
    rw [show K' (insert a G) = ∑ τ ∈ blockSets (insert a G), H τ from rfl,
      sum_blockSets_insert haG, Finset.sum_mul]
  rw [Finset.sum_congr rfl hR]
  have h3 := sum_powerset_powerset T
    (fun E F U => (∑ P₁ ∈ blockSets F, H (insert (insert a E) P₁)) * expSum K' U)
  rw [h3]

/-- **Cumulants of independent pieces add**: the partition exponential of a sum of two set
functions is the subset convolution of their partition exponentials. -/
theorem expSum_add (K₁ K₂ : Finset ι → R) (S : Finset ι) :
    expSum (K₁ + K₂) S = ∑ F ∈ S.powerset, expSum K₁ F * expSum K₂ (S \ F) := by
  have h1 : ∀ P ∈ blockSets S, ∏ B ∈ P, (K₁ + K₂) B =
      ∑ D ∈ P.powerset, (∏ B ∈ D, K₁ B) * ∏ B ∈ P \ D, K₂ B := fun P _ => by
    simp only [Pi.add_apply]
    exact Finset.prod_add K₁ K₂ P
  rw [expSum, Finset.sum_congr rfl h1]
  have h2 := sum_blockSets_powerset S (fun D U => (∏ B ∈ D, K₁ B) * ∏ B ∈ U, K₂ B)
  rw [h2]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [expSum, expSum, Finset.sum_mul_sum]

/-- **The law of total cumulance, in set-function form.** Let the moments be a finite mixture,
`m B = Σ_{ω∈A} q ω · exp (c ω) B`, of partition exponentials of set functions `c ω` (the
conditional cumulants). Then on a nonempty set `S` the cumulant `log m S` is the sum, over the
set partitions `P` of `S`, of the mixture cumulant of the family `(c · C)_{C ∈ P}`: the partition
logarithm, over the subsets `D` of the blocks, of the mixture moments `Σ_ω q ω · Π_{C∈D} c ω C`.
-/
theorem logSum_mixture {Ω : Type*} (A : Finset Ω) (q : Ω → R) (c : Ω → Finset ι → R)
    {S : Finset ι} (hS : S.Nonempty) :
    logSum (fun B => ∑ ω ∈ A, q ω * expSum (c ω) B) S =
      ∑ P ∈ blockSets S,
        logSum (fun D : Finset (Finset ι) => ∑ ω ∈ A, q ω * ∏ C ∈ D, c ω C) P := by
  set rowMom : Finset (Finset ι) → R := fun D => ∑ ω ∈ A, q ω * ∏ C ∈ D, c ω C
  set K' : Finset ι → R := fun C => ∑ τ ∈ blockSets C, logSum rowMom τ
  have hm : ∀ B ⊆ S, B.Nonempty → (∑ ω ∈ A, q ω * expSum (c ω) B) = expSum K' B := by
    intro B _ hB
    have h1 : (∑ ω ∈ A, q ω * expSum (c ω) B) = ∑ P ∈ blockSets B, rowMom P := by
      simp only [expSum, Finset.mul_sum, rowMom]
      exact Finset.sum_comm
    have h2 : ∀ P ∈ blockSets B, rowMom P = expSum (logSum rowMom) P := fun P hP => by
      rw [expSum_logSum, withEmpty_of_nonempty _ (nonempty_of_mem_blockSets hB hP)]
    rw [h1, Finset.sum_congr rfl h2, sum_blockSets_expSum]
  rw [logSum_congr hm, logSum_expSum K' hS]

section Map

variable {κ : Type*} [DecidableEq κ]

/-- **Relabelling the partition logarithm** along an injective map of the points. -/
lemma logSum_map (e : ι ↪ κ) (m : Finset κ → R) (s : Finset ι) :
    logSum m (s.map e) = logSum (fun B => m (B.map e)) s := by
  rw [logSum, sum_blockSets_map]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.card_map, Finset.prod_map]
  rfl

/-- **A joint cumulant with a constant member vanishes.** If `a ∉ T` and the moments factor a
constant `c` off the point `a` (`m (insert a E) = c · m E` for every `E ⊆ T`, with `m ∅` read as
`1`), the partition logarithm at `insert a T` is zero as soon as `T` is nonempty. -/
theorem logSum_insert_eq_zero_of_const {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]
    (m : Finset ι → R) {a : ι} {T : Finset ι} (ha : a ∉ T) (hT : T.Nonempty) (c : R)
    (hm : ∀ E ⊆ T, m (Insert.insert a E) = c * SetPartition.withEmpty m E) :
    SetPartition.logSum m (Insert.insert a T) = (0 : R) := by
  have h1 : ∀ E ∈ T.powerset, m (insert a E) * invSum m (T \ E) =
      c * (withEmpty m E * invSum m (T \ E)) := by
    intro E hE
    rw [hm E (Finset.mem_powerset.mp hE)]
    ring
  have h2 : ∀ E ∈ T.powerset, withEmpty m (T \ E) * invSum m (T \ (T \ E)) =
      invSum m E * withEmpty m (T \ E) := by
    intro E hE
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hE), mul_comm]
  rw [logSum_insert m ha, Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_powerset_sdiff,
    Finset.sum_congr rfl h2, sum_invSum_mul_withEmpty, if_neg hT.ne_empty, mul_zero]

end Map

end SetPartition
