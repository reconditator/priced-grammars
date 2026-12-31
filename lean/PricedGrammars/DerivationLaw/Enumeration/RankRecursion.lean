/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Enumeration.SizeEnumeration
import PricedGrammars.Classical.Combinatorics.ListPosition

/-!
# The rank of a derivation by cumulative counts and mixed radix

The canonical list of the derivations of a given size (`SizeEnumeration.canonList`) runs over the
root productions in order, then over the size tuples of the children, then lexicographically over
the children's own canonical lists. Reading off the position of a derivation `node p ch` in that
list gives the classical ranking recursion: the number of derivations with an earlier root
production, plus the number with root `p` and an earlier size tuple, plus the children's ranks
read as a mixed-radix number along the reference order, the first child most significant. Every
count is an exact count `exactCount G S k`.

## Main results

* `ListPosition.idxOf_pi` — the position of a tuple in the dependent product of lists is the
  mixed-radix number of its coordinates' positions, the first index most significant.
* `SizeEnumeration.rank_node` — the ranking recursion of a derivation `node p ch`.

## Modeling decisions

* **Positions are `List.idxOf`.** The rank of `SizeEnumeration` is an `idxOf` in the canonical
  list, so the list lemmas here are stated for `idxOf` over any lawful boolean equality.
* **"Before" is a `takeWhile`.** The blocks before the block of `a` in a list `l` are
  `l.takeWhile q` for any test `q` that holds exactly away from `a`; the ranking recursion uses
  `q p' = decide (p' ≠ p)`.
* **Mixed radix is a left fold.** The children's ranks enter as
  `foldl (fun acc c => acc * d_c + r_c) 0` along the reference order, which makes the first
  reference the most significant digit, as in the lexicographic order of `List.pi`.

## Scope

* The recursion is proved for the position of a given derivation (ranking); the recursive
  unranking it determines is the inverse, which `SizeEnumeration.unrank_rank` already provides.
  No separate executable unranking procedure is defined.
* The counts are the exact counts `exactCount`; no computation of those counts is made here.

## Tags

ranking, unranking, mixed radix, lexicographic product, canonical order, derivation
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ListPosition

/-- The part of a list before the first occurrence of `a` is as long as the position of `a`. -/
theorem length_takeWhile_not_beq {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (a : α) :
    (l.takeWhile fun b => !(b == a)).length = l.idxOf a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb
      simp
    · have : (b == a) = false := by simpa using hb
      rw [List.takeWhile_cons_of_pos (by simp [this]), List.length_cons, ih, List.idxOf_cons,
        this]
      simp

open scoped Classical in
/-- The mixed-radix reading of the positions, with a general leading value `a`: the fold equals `a`
times the number of tuples plus the position of the tuple. Here `l` lists the indices without
repetition and each `g i`, `i` in `l`, lies in the list `fs i`. -/
theorem foldl_eq_idxOf_pi {ι : Type*} [DecidableEq ι] {α : ι → Type*} (l : List ι)
    (hl : l.Nodup) (fs : ∀ i, List (α i)) (g : ∀ i, α i) (hg : ∀ i ∈ l, g i ∈ fs i) (a : ℕ) :
    l.foldl (fun acc i => acc * (fs i).length + (fs i).idxOf (g i)) a =
      a * (l.map fun i => (fs i).length).prod + (List.pi l fs).idxOf (fun i _ => g i) := by
  induction l generalizing a with
  | nil =>
    have h0 : (fun i (_ : i ∈ ([] : List ι)) => g i) = List.Pi.nil α := by
      funext i hi
      simp at hi
    simp [h0]
  | cons i l ih =>
    have hil : i ∉ l := (List.nodup_cons.mp hl).1
    have hg' : ∀ j ∈ l, g j ∈ fs j := fun j hj => hg j (List.mem_cons_of_mem _ hj)
    rw [List.foldl_cons, ih (List.nodup_cons.mp hl).2 hg', List.pi_cons,
      List.idxOf_flatMap_of_mem (fs i) _ (fun b => !(b == g i)) (hg i List.mem_cons_self)
        (fun b _ => by simp)
        (List.mem_map.mpr ⟨fun j _ => g j, (List.mem_pi _ _).mpr hg',
          List.Pi.cons_eta (fun j (_ : j ∈ i :: l) => g j)⟩)
        (fun b _ hb => by
          obtain ⟨f', -, hf'⟩ := List.mem_map.mp hb
          have := congrFun (congrFun hf' i) List.mem_cons_self
          simpa [List.Pi.cons_def] using this),
      List.idxOf_map_of_injective (F := List.Pi.cons i l (g i))
        (Multiset.Pi.cons_injective (s := (l : Multiset ι)) (by simpa using hil)) _
        (y := fun j _ => g j) (List.Pi.cons_eta (fun j (_ : j ∈ i :: l) => g j))]
    simp only [List.length_map, List.length_pi]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, length_takeWhile_not_beq,
      List.map_cons, List.prod_cons]
    ring

open scoped Classical in
/-- **The position of a tuple in the dependent product of lists is its mixed-radix number**: with
the indices listed without repetition and every `g i` in `fs i`, the position of `(g i)_i` in
`List.pi l fs` is the left fold of `acc * |fs i| + pos(g i)` along `l`, the first index most
significant. The position of the tuple is read with any lawful boolean equality on the tuples. -/
theorem idxOf_pi {ι : Type*} [DecidableEq ι] {α : ι → Type*} (l : List ι)
    [inst : BEq (∀ i, i ∈ l → α i)] [LawfulBEq (∀ i, i ∈ l → α i)] (hl : l.Nodup)
    (fs : ∀ i, List (α i)) (g : ∀ i, α i) (hg : ∀ i ∈ l, g i ∈ fs i) :
    (List.pi l fs).idxOf (fun i _ => g i) =
      l.foldl (fun acc i => acc * (fs i).length + (fs i).idxOf (g i)) 0 := by
  rw [foldl_eq_idxOf_pi l hl fs g hg 0, zero_mul, zero_add,
    lawful_beq_subsingleton inst instBEqOfDecidableEq]

end ListPosition

namespace SizeEnumeration

open DerivationLaw DerivationSizeCount

variable {V : Type*} [Fintype V] {G : Skeleton V} [DecidableEq V]

/-- The number of derivations with root `p'` and children of total size `m`: the sum over the
size tuples of the product of the children's exact counts. -/
theorem length_rootBlock (o : EnumOrder G) {R : V} (p' : G.Production R) (m : ℕ) :
    ((sizeTuples o p' m).flatMap fun sz =>
        (List.pi (o.refs p') fun c => canonList o c.1 (sz c)).map fun ch =>
          Skeleton.Derivation.node p' (offspringOf o p' ch)).length =
      ((sizeTuples o p' m).map fun sz =>
        ((o.refs p').map fun c => exactCount G c.1 (sz c)).prod).sum := by
  rw [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun sz _ => ?_
  rw [List.length_map, List.length_pi]
  congr 1
  exact List.map_congr_left fun c _ => length_canonList o c.1 (sz c)

open scoped Classical in
/-- **The ranking recursion.** The rank of a derivation `node p ch` is the number of derivations of
its size with an earlier root production (each a sum over its size tuples of the product of the
children's exact counts), plus the number with root `p` and a size tuple before the children's
own, plus the children's ranks read in mixed radix along the reference order, the first child most
significant. -/
theorem rank_node (o : EnumOrder G) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    rank o (Skeleton.Derivation.node p ch) =
      (((o.prods R).takeWhile fun p' => p' ≠ p).map fun p' =>
          ((sizeTuples o p'
              (∑ c : Σ S, Fin (G.mult R p S), nodeCount (ch c.1 c.2))).map
            fun sz => ((o.refs p').map fun c =>
              exactCount G c.1 (sz c)).prod).sum).sum +
        ((List.takeWhile (fun sz => sz ≠ fun c => nodeCount (ch c.1 c.2))
            (sizeTuples o p
              (∑ c : Σ S, Fin (G.mult R p S), nodeCount (ch c.1 c.2)))).map
          fun sz => ((o.refs p).map fun c =>
            exactCount G c.1 (sz c)).prod).sum +
        (o.refs p).foldl (fun acc c => acc * exactCount G c.1
            (nodeCount (ch c.1 c.2)) + rank o (ch c.1 c.2)) 0 := by
  set m := ∑ c : Σ S, Fin (G.mult R p S), nodeCount (ch c.1 c.2)
  set sz₀ : (Σ S, Fin (G.mult R p S)) → ℕ := fun c => nodeCount (ch c.1 c.2)
  have hsize : nodeCount (Skeleton.Derivation.node p ch) = m + 1 := by
    rw [nodeCount_node, add_comm]
  have hrank : rank o (Skeleton.Derivation.node p ch) =
      (canonList o R (m + 1)).idxOf (Skeleton.Derivation.node p ch) := by
    rw [rank, hsize]
  -- the children, read off the listed references
  have hbrood : offspringOf o p (fun c _ => ch c.1 c.2) = ch := rfl
  have hmemc : ∀ c ∈ o.refs p, ch c.1 c.2 ∈ canonList o c.1 (sz₀ c) :=
    fun c _ => mem_canonList_of_nodeCount o (ch c.1 c.2)
  have hmem₀ : (fun c (_ : c ∈ o.refs p) => ch c.1 c.2) ∈
      List.pi (o.refs p) fun c => canonList o c.1 (sz₀ c) :=
    (List.mem_pi _ _).mpr hmemc
  -- the node lies in the block of its own root production and size tuple
  have hsz₀ : sz₀ ∈ sizeTuples o p m := (mem_sizeTuples o p m sz₀).mpr rfl
  have hin_sz : Skeleton.Derivation.node p ch ∈
      (List.pi (o.refs p) fun c => canonList o c.1 (sz₀ c)).map fun ch' =>
        Skeleton.Derivation.node p (offspringOf o p ch') :=
    List.mem_map.mpr ⟨_, hmem₀, hbrood ▸ rfl⟩
  have hin_p : Skeleton.Derivation.node p ch ∈
      (sizeTuples o p m).flatMap fun sz =>
        (List.pi (o.refs p) fun c => canonList o c.1 (sz c)).map fun ch' =>
          Skeleton.Derivation.node p (offspringOf o p ch') :=
    List.mem_flatMap.mpr ⟨sz₀, hsz₀, hin_sz⟩
  -- no other root production and no other size tuple lists it
  have huniq_p : ∀ p' ∈ o.prods R, Skeleton.Derivation.node p ch ∈
      ((sizeTuples o p' m).flatMap fun sz =>
        (List.pi (o.refs p') fun c => canonList o c.1 (sz c)).map fun ch' =>
          Skeleton.Derivation.node p' (offspringOf o p' ch')) → p' = p := by
    intro p' _ h
    obtain ⟨sz, _, h'⟩ := List.mem_flatMap.mp h
    obtain ⟨ch', _, h''⟩ := List.mem_map.mp h'
    exact (Skeleton.Derivation.node.inj h'').1
  have huniq_sz : ∀ sz ∈ sizeTuples o p m, Skeleton.Derivation.node p ch ∈
      ((List.pi (o.refs p) fun c => canonList o c.1 (sz c)).map fun ch' =>
        Skeleton.Derivation.node p (offspringOf o p ch')) → sz = sz₀ := by
    intro sz _ h
    obtain ⟨ch', hch', h⟩ := List.mem_map.mp h
    have hb : offspringOf o p ch' = ch := eq_of_heq (Skeleton.Derivation.node.inj h).2
    rw [List.mem_pi] at hch'
    funext c
    have h1 := nodeCount_of_mem_canonList o _ (hch' c (o.mem_refs p c))
    change nodeCount (offspringOf o p ch' c.1 c.2) = sz c at h1
    rw [← h1, hb]
  have hinj : Function.Injective fun ch' : (∀ c ∈ o.refs p, G.Derivation c.1) =>
      Skeleton.Derivation.node p (offspringOf o p ch') := fun a b h =>
    offspringOf_injective o p (eq_of_heq (Skeleton.Derivation.node.inj h).2)
  rw [hrank, canonList_succ,
    List.idxOf_flatMap_of_mem (o.prods R) _ (fun p' => decide (p' ≠ p))
      (o.mem_prods R p) (fun _ _ => decide_eq_true_iff) hin_p huniq_p,
    List.idxOf_flatMap_of_mem (sizeTuples o p m) _ (fun sz => decide (sz ≠ sz₀))
      hsz₀ (fun _ _ => decide_eq_true_iff) hin_sz huniq_sz,
    List.idxOf_map_of_injective hinj _ (y := fun c _ => ch c.1 c.2)
      (x := Skeleton.Derivation.node p ch) rfl,
    ListPosition.idxOf_pi (o.refs p) (o.refs_nodup p) _ (fun c => ch c.1 c.2) hmemc]
  simp only [length_rootBlock, List.length_map, List.length_pi, length_canonList]
  rw [add_assoc]
  rfl

end SizeEnumeration

end PricedGrammars
