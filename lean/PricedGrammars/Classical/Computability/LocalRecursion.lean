/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.List

/-!
# Local recursion for computable functions

Closure facts for `Computable` functions between `Primcodable` types: folds, images and
concatenations of a computable list under a computable step, lists of copies, lookup in an
association list, and
recursion in which the value at a point is computed from the values at the entries of a list that
is itself only computable. The last comes in two forms: along a measure that decreases on the
list, and on a depth `n : ℕ`, where the values at depth `n + 1` read values at depth `n` at listed
nodes. The counterparts for primitive recursive functions are `Primrec.list_foldl`,
`Primrec.list_foldr`, `Primrec.list_map`, `Primrec.list_flatMap`, `Primrec.listFilterMap`,
`Primrec.listLookup`, `Primrec.nat_omega_rec'` and `Primrec.nat_omega_rec`.

## Main results

* `Computable.list_foldl`, `Computable.list_foldr`: a fold over a computable list is computable,
  for a computable start and a step computable jointly in the parameter and its two arguments.
* `Computable.list_map`, `Computable.list_flatMap`, `Computable.listFilterMap`: the image, the
  concatenated image and the filtered image of a computable list under a function computable
  jointly in the parameter and the entry.
* `Computable.list_any`, `Computable.list_all`: testing whether some entry, or every entry, of a
  computable list passes a test computable jointly in the parameter and the entry.
* `Computable.list_replicate`: the list of a computable number of copies of a computable entry.
* `Computable.listLookup`: `List.lookup` is computable, for keys with decidable equality.
* `Computable.nat_omega_rec'`, `Computable.nat_omega_rec` (with a parameter): `f` is computable
  when `f b` is computed from the values of `f` at the entries of a computable list `l b`, every
  entry of which is strictly smaller than `b` in a computable measure with values in `ℕ`.
* `Computable.nat_local_rec`: a family `f a n b` is computable jointly in the parameter `a` and the
  pair `(n, b)` when `f a 0 b` is computable in `(a, b)` and `f a (n + 1) b` is a computable
  function of `a`, `n`, `b` and the list of the values `f a n b'` over `b'` in a list `l a b`
  computable in `(a, b)`. `Computable.nat_local_rec_graph` hands the step the pairs
  `(b', f a n b')` instead.

## Modeling decisions

* Computability is Mathlib's `Computable` and `Computable₂` on `Primcodable` types; every
  function here is total. A function of several arguments is computable jointly, through pairs:
  the step of a fold is `h : α → σ × β → σ`, the step of the depth recursion is
  `g : α → ℕ × β × List σ → σ`, read at `(n, b, values)`.
* The recursion equations are hypotheses about a given function `f`, not a definition of it: in
  `Computable.nat_omega_rec'` the hypothesis is `g b ((l b).map f) = some (f b)`, with an
  `Option`-valued step as in `Primrec.nat_omega_rec'`; in `Computable.nat_local_rec` the two
  hypotheses are `f a 0 b = z a b` and `f a (n + 1) b = g a (n, b, (l a b).map (f a n))`.
* In `Computable.nat_local_rec` the values arrive in the order of the list `l a b`, with
  repetitions; in `Computable.nat_local_rec_graph` they arrive as the association list
  `(l a b).map fun b' ↦ (b', f a n b')`, which `List.lookup` reads at a listed node
  (`List.lookup_graph`).
* The depth recursion is the measure recursion on the nodes `ℕ × β`, the measure being the depth:
  the node `(n + 1, b)` lists the nodes `(n, b')` for `b'` in `l a b`, and a node at depth `0`
  lists nothing.

## Scope

* Total functions only: no statement for `Partrec` steps or lists.
* In the depth recursion the list `l a b` does not depend on the depth, and the value at depth
  `n + 1` reads depth `n` only; a recursion whose list varies with the depth, or which reads
  several earlier depths, is covered by `Computable.nat_omega_rec` on a suitable node type, not by
  `Computable.nat_local_rec` as stated.
* `Computable.nat_omega_rec'` assumes that the measure decreases strictly along the list; no
  statement is made for a well-founded order that is not given by a computable measure in `ℕ`.
* Nothing is said about running time or about primitive recursion: the conclusions are
  `Computable`, also when the data happen to be primitive recursive.

## Tags

computable function, recursion, list, fold, association list
-/

@[expose] public section

namespace Computable

variable {α : Type*} {β : Type*} {σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]

/-- A left fold over a computable list, with a computable start and a computable step, is
computable. -/
theorem list_foldl {f : α → List β} {g : α → σ} {h : α → σ × β → σ} (hf : Computable f)
    (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a) := by
  have hstep : Computable₂ fun (a : α) (q : ℕ × σ) ↦
      Option.casesOn (motive := fun _ ↦ σ) ((f a)[q.1]?) q.2 fun b ↦ h a (q.2, b) :=
    option_casesOn (list_getElem?.comp (hf.comp fst) (fst.comp snd)) (snd.comp snd)
      (hh.comp (fst.comp fst) ((snd.comp (snd.comp fst)).pair snd))
  refine (nat_rec (list_length.comp hf) hg hstep).of_eq fun a ↦ ?_
  let F : ℕ → σ := fun n ↦ Nat.rec (motive := fun _ ↦ σ) (g a)
    (fun y IH ↦ Option.casesOn (motive := fun _ ↦ σ) ((f a)[y]?) IH fun b ↦ h a (IH, b)) n
  have hF : ∀ n, F (n + 1) =
      Option.casesOn (motive := fun _ ↦ σ) ((f a)[n]?) (F n) fun b ↦ h a (F n, b) := fun _ ↦ rfl
  suffices ∀ n, F n = ((f a).take n).foldl (fun s b ↦ h a (s, b)) (g a) by
    change F (f a).length = _
    rw [this, List.take_length]
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_add_one, List.foldl_append, ← ih, hF]
    cases (f a)[n]? <;> rfl

/-- A right fold over a computable list, with a computable start and a computable step, is
computable. -/
theorem list_foldr {f : α → List β} {g : α → σ} {h : α → β × σ → σ} (hf : Computable f)
    (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a ↦ (f a).foldr (fun b s ↦ h a (b, s)) (g a) :=
  (list_foldl (list_reverse.comp hf) hg
    (hh.comp fst ((snd.comp snd).pair (fst.comp snd))).to₂).of_eq fun a ↦ by
      simp [List.foldl_reverse]

/-- The image of a computable list under a computable function of the parameter and the entry is
computable. -/
theorem list_map {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).map (g a) :=
  (list_foldr hf (const [])
    (list_cons.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a ↦ by
      induction f a <;> simp [*]

/-- Concatenating the lists a computable function attaches to the entries of a computable list is
computable. -/
theorem list_flatMap {f : α → List β} {g : α → β → List σ} (hf : Computable f)
    (hg : Computable₂ g) : Computable fun a ↦ (f a).flatMap (g a) :=
  Primrec.list_flatten.to_comp.comp (list_map hf hg)

/-- Keeping the values a computable partial choice returns on the entries of a computable list is
computable. -/
theorem listFilterMap {f : α → List β} {g : α → β → Option σ} (hf : Computable f)
    (hg : Computable₂ g) : Computable fun a ↦ (f a).filterMap (g a) :=
  (list_flatMap hf (Primrec.optionToList.to_comp.comp₂ hg)).of_eq fun _ ↦
    (List.filterMap_eq_flatMap_toList _ _).symm

/-- Testing whether some entry of a computable list passes a computable test is computable. -/
theorem list_any {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).any (p a) :=
  (list_foldr hf (const false)
    (Primrec.or.to_comp.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a ↦ by
      induction f a <;> simp [*]

/-- Testing whether every entry of a computable list passes a computable test is computable. -/
theorem list_all {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).all (p a) :=
  (list_foldr hf (const true)
    (Primrec.and.to_comp.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a ↦ by
      induction f a <;> simp [*]

/-- **A list of copies is computable** when the number of copies and the entry are. -/
theorem list_replicate {f : α → ℕ} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ List.replicate (f a) (g a) :=
  (list_map (Primrec.list_range.to_comp.comp hf) (hg.comp fst).to₂).of_eq
    fun a ↦ by simp [List.map_const']

/-- Looking a key up in an association list is computable. -/
theorem listLookup [DecidableEq α] : Computable₂ (List.lookup : α → List (α × β) → Option β) :=
  Primrec.listLookup.to_comp

/-- **Recursion along a computable dependency list.** A function `f` on a coded type is computable
as soon as its value at `b` is computed (by `g`) from its values at the entries of a computable
list `l b`, every entry of which is strictly smaller than `b` in a computable measure `m`. It
is the counterpart for `Computable` of `Primrec.nat_omega_rec'`. -/
theorem nat_omega_rec' (f : β → σ) {m : β → ℕ} {l : β → List β} {g : β → List σ → Option σ}
    (hm : Computable m) (hl : Computable l) (hg : Computable₂ g)
    (Ord : ∀ b, ∀ b' ∈ l b, m b' < m b)
    (H : ∀ b, g b ((l b).map f) = some (f b)) : Computable f := by
  have : DecidableEq β := Encodable.decidableEqOfEncodable β
  let mapGraph (M : List (β × σ)) (bs : List β) : List σ := bs.filterMap (M.lookup ·)
  let bindList (b : β) : ℕ → List β := fun n ↦ n.rec [b] fun _ bs ↦ bs.flatMap l
  let graph (b : β) : ℕ → List (β × σ) := fun i ↦ i.rec [] fun i ih ↦
    (bindList b (m b - i)).filterMap fun b' ↦ (g b' <| mapGraph ih (l b')).map (b', ·)
  have mapGraph_comp : Computable₂ mapGraph :=
    listFilterMap snd (listLookup.comp snd (fst.comp fst)).to₂
  have bindList_comp : Computable₂ bindList :=
    nat_rec snd (list_cons.comp fst (const []))
      (list_flatMap (snd.comp snd) (hl.comp snd).to₂).to₂
  have graph_comp : Computable₂ graph :=
    nat_rec snd (const [])
      (listFilterMap
        (bindList_comp.comp (fst.comp fst)
          (Primrec.nat_sub.to_comp.comp (hm.comp (fst.comp fst)) (fst.comp snd)))
        (option_map (hg.comp snd (mapGraph_comp.comp (snd.comp (snd.comp fst)) (hl.comp snd)))
          (pair (snd.comp fst) snd).to₂).to₂).to₂
  have : Computable fun b ↦ (graph b (m b + 1))[0]?.map Prod.snd :=
    option_map (list_getElem?.comp (graph_comp.comp .id (succ.comp hm)) (const 0))
      (snd.comp snd).to₂
  refine option_some_iff.1 (this.of_eq fun b ↦ ?_)
  have bindList_succ : ∀ k, bindList b (k + 1) = (bindList b k).flatMap l := fun _ ↦ rfl
  have graph_succ : ∀ i, graph b (i + 1) = (bindList b (m b - i)).filterMap fun b' ↦
      (g b' <| mapGraph (graph b i) (l b')).map (b', ·) := fun _ ↦ rfl
  have bindList_le : ∀ k, ∀ b' ∈ bindList b k, m b' + k ≤ m b := by
    intro k
    induction k with
    | zero =>
      intro b' hb'
      rw [List.mem_singleton.1 hb']
      rfl
    | succ k ih =>
      intro b' hb'
      rw [bindList_succ, List.mem_flatMap] at hb'
      obtain ⟨c, hc, hb'⟩ := hb'
      have h1 := ih c hc
      have h2 := Ord c b' hb'
      omega
  have mapGraph_graph : ∀ {bs bs' : List β}, bs' ⊆ bs →
      mapGraph (bs.map fun x ↦ (x, f x)) bs' = bs'.map f := fun h ↦
    List.filterMap_eq_map_iff_forall_eq_some.2 fun x hx ↦ List.lookup_graph f (h hx)
  have graph_eq : ∀ i, i ≤ m b + 1 →
      graph b i = (bindList b (m b + 1 - i)).map fun x ↦ (x, f x) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hnil : bindList b (m b + 1) = [] := List.eq_nil_iff_forall_not_mem.2 fun b' hb' ↦ by
        have := bindList_le (m b + 1) b' hb'
        omega
      rw [Nat.sub_zero, hnil]
      rfl
    | succ i ih =>
      intro hi
      rw [graph_succ, ih (by omega), Nat.add_sub_add_right,
        show m b + 1 - i = m b - i + 1 by omega, bindList_succ]
      refine List.filterMap_eq_map_iff_forall_eq_some.2 fun b' hb' ↦ ?_
      rw [mapGraph_graph (List.infix_flatMap_of_mem hb' l).subset, H]
      rfl
  rw [graph_eq _ le_rfl, Nat.sub_self]
  rfl

/-- **Recursion along a computable dependency list, with a parameter**: `Computable.nat_omega_rec'`
uniformly in a parameter `a`, the counterpart for `Computable` of `Primrec.nat_omega_rec`. Here the
measure `m a b`, the list `l a b` and the step `g` are computable, every `b'` in `l a b` has
`m a b' < m a b`, and `g a (b, (l a b).map (f a)) = some (f a b)`. -/
theorem nat_omega_rec (f : α → β → σ) {m : α → β → ℕ} {l : α → β → List β}
    {g : α → β × List σ → Option σ} (hm : Computable₂ m) (hl : Computable₂ l)
    (hg : Computable₂ g) (Ord : ∀ a b, ∀ b' ∈ l a b, m a b' < m a b)
    (H : ∀ a b, g a (b, (l a b).map (f a)) = some (f a b)) : Computable₂ f :=
  nat_omega_rec' (fun p : α × β ↦ f p.1 p.2) (m := fun p ↦ m p.1 p.2)
    (l := fun p ↦ (l p.1 p.2).map (Prod.mk p.1)) (g := fun p vs ↦ g p.1 (p.2, vs))
    hm (list_map hl (pair (fst.comp fst) snd).to₂)
    (hg.comp (fst.comp fst) (pair (snd.comp fst) snd)).to₂
    (fun p b' hb' ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb'
      exact Ord p.1 p.2 c hc)
    (fun p ↦ by
      rw [List.map_map]
      exact H p.1 p.2)

/-- **Local recursion on the depth.** A family `f a n b` (parameter `a`, depth `n`, node `b`) is
computable, jointly in the parameter and the pair of the depth and the node, as soon as its values
at depth `0` are computable and its value at depth `n + 1` at a node `b` is computed by a computable
`g` from its values at depth `n` at the nodes of a list `l a b` that is computable in the parameter
and the node. -/
theorem nat_local_rec (f : α → ℕ → β → σ) {l : α → β → List β} {z : α → β → σ}
    {g : α → ℕ × β × List σ → σ} (hl : Computable₂ l) (hz : Computable₂ z) (hg : Computable₂ g)
    (H0 : ∀ a b, f a 0 b = z a b)
    (HS : ∀ a n b, f a (n + 1) b = g a (n, b, (l a b).map (f a n))) :
    Computable₂ fun a (p : ℕ × β) ↦ f a p.1 p.2 :=
  nat_omega_rec (fun a (p : ℕ × β) ↦ f a p.1 p.2) (m := fun _ p ↦ p.1)
    (l := fun a p ↦ Nat.casesOn (motive := fun _ ↦ List (ℕ × β)) p.1 []
      fun k ↦ (l a p.2).map (Prod.mk k))
    (g := fun a q ↦ Nat.casesOn (motive := fun _ ↦ Option σ) q.1.1 (some (z a q.1.2))
      fun k ↦ some (g a (k, q.1.2, q.2)))
    (fst.comp snd)
    (nat_casesOn (fst.comp snd) (const [])
      (list_map (hl.comp (fst.comp fst) (snd.comp (snd.comp fst)))
        (pair (snd.comp fst) snd).to₂).to₂)
    (nat_casesOn (fst.comp (fst.comp snd))
      (option_some.comp (hz.comp fst (snd.comp (fst.comp snd))))
      (option_some.comp (hg.comp (fst.comp fst)
        (pair snd (pair (snd.comp (fst.comp (snd.comp fst))) (snd.comp (snd.comp fst)))))).to₂)
    (fun a p p' hp' ↦ by
      obtain ⟨n, b⟩ := p
      cases n with
      | zero => exact absurd hp' List.not_mem_nil
      | succ k =>
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hp'
        exact Nat.lt_succ_self k)
    (fun a p ↦ by
      obtain ⟨n, b⟩ := p
      cases n with
      | zero => exact congrArg some (H0 a b).symm
      | succ k =>
        change some (g a (k, b, ((l a b).map (Prod.mk k)).map fun p ↦ f a p.1 p.2)) = _
        rw [HS, List.map_map]
        rfl)

/-- **Local recursion on the depth, the step reading an association list.** The same as
`Computable.nat_local_rec`, with the step `g` handed the values at depth `n` as the list of the
pairs `(b', f a n b')` over the nodes `b'` of `l a b`, so that it reads the value at a listed node
by `List.lookup`. Here the list `l a b`, the values at depth `0` and the step `g` are computable. -/
theorem nat_local_rec_graph (f : α → ℕ → β → σ) {l : α → β → List β} {z : α → β → σ}
    {g : α → ℕ × β × List (β × σ) → σ} (hl : Computable₂ l) (hz : Computable₂ z)
    (hg : Computable₂ g) (H0 : ∀ a b, f a 0 b = z a b)
    (HS : ∀ a n b, f a (n + 1) b = g a (n, b, (l a b).map fun b' ↦ (b', f a n b'))) :
    Computable₂ fun a (p : ℕ × β) ↦ f a p.1 p.2 :=
  snd.comp₂ (nat_local_rec (fun a n b ↦ (b, f a n b)) (z := fun a b ↦ (b, z a b))
    (g := fun a q ↦ (q.2.1, g a q)) hl (pair snd hz).to₂
    (pair (fst.comp (snd.comp snd)) hg).to₂ (fun a b ↦ congrArg (Prod.mk b) (H0 a b))
    (fun a n b ↦ congrArg (Prod.mk b) (HS a n b)))

end Computable
