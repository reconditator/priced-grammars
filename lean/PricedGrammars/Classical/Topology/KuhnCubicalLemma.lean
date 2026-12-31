/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.ZMod.Basic

/-!
# Kuhn's cubical lemma

The grid `{0, …, k}ⁿ` is cut into Kuhn simplices: a simplex is a base point together with an
order of the `n` unit steps, and its vertices are the base point raised one step at a time. Label
the grid points by `0, …, n` so that a point whose coordinate `i` is `0` never carries label
`i + 1`, and a point whose coordinate `i` is `k` carries a label at least `i + 1`. Then the number
of Kuhn simplices whose `n + 1` vertices carry all `n + 1` labels is odd; in particular there is
one. The proof is the door-in-door-out parity count: a facet carrying every label `1, …, n` is a
door; a completely labelled simplex has one door and any other simplex an even number; an
interior door lies in exactly two simplices, and the doors on the boundary of the cube are the
completely labelled simplices of the face `x 0 = k`, odd in number by induction on `n`.

## Main definitions

* `KuhnSimplex n k` — a Kuhn simplex of the grid `{0, …, k}ⁿ` (base point with coordinates below
  `k`, step order a permutation of `Fin n`).
* `KuhnSimplex.vertex` — its vertex `j`, the base point raised in the first `j` steps.
* `KuhnSimplex.facet` — its facet opposite vertex `j`, as a set of grid points.
* `KuhnSimplex.IsLabeling` — Kuhn's boundary conditions on a labelling by `0, …, n`.
* `KuhnSimplex.IsComplete` — the vertices carry all `n + 1` labels.
* `KuhnSimplex.IsDoor` — the facet carries every label `1, …, n`.
* `KuhnSimplex.partner` — the Kuhn simplex across a facet, with the facet's index in it (the
  pair itself when the facet lies on the boundary of the cube).
* `KuhnSimplex.faceLabeling`, `KuhnSimplex.faceLift` — the labelling read on the face `x 0 = k`
  one dimension down, and the simplex one dimension up built on a simplex of that face.

## Main results

* `KuhnSimplex.odd_card_isComplete` — for a labelling meeting Kuhn's boundary
  conditions, the number of completely labelled Kuhn simplices is odd.
* `KuhnSimplex.IsLabeling.pos` — in dimension at least one such a labelling exists only for `0 < k`.
* `KuhnSimplex.exists_isComplete` — under the same hypotheses a completely labelled Kuhn simplex
  exists.
* `KuhnSimplex.odd_card_isComplete_iff_face` — the inductive step, under the same hypotheses: in
  dimension `m + 1` the count is odd exactly when the count for the face labelling in dimension `m`
  is odd.
* `KuhnSimplex.partner_partner`, `KuhnSimplex.facet_partner`, `KuhnSimplex.partner_eq_self_iff`
  — crossing a facet is an involution that keeps the facet, and fixes exactly the facets in the
  bottom face of the last step's coordinate and the top face of the first step's coordinate.
* `KuhnSimplex.odd_card_isDoor_iff` — a single simplex has an odd number of doors exactly when
  it is completely labelled; `KuhnSimplex.odd_card_door_iff_surjective` is the same count for an
  abstract vertex labelling `g : Fin (n + 1) → Fin (n + 1)`, odd exactly when `g` is surjective.

## Modeling decisions

* Grid points are maps `Fin n → ℕ`; a labelling is defined on all of them and its conditions are
  required only at points with every coordinate at most `k`.
* A Kuhn simplex stores its base point in `Fin n → Fin k`, so every vertex lies in the grid and
  the simplices form a finite type; vertex `j` raises coordinate `i` exactly when `i` is among
  the first `j` steps.
* Label `0` is the special label; label `i + 1` is attached to coordinate `i`. The face used in
  the induction is `x 0 = k`, on which every label is at least `1`; the face labelling subtracts
  one.
* Facets are compared as sets of grid points, so a door is a property of the facet itself and
  is shared by the two simplices on either side of it.

## Scope

Only the cubical grid with its Kuhn subdivision is treated, with the boundary conditions above; the
simplicial Sperner lemma and other labelling conventions are not stated. Parity and existence are
proved; no bound on the number of completely labelled simplices is given beyond oddness.

## References

* H. W. Kuhn, *Some combinatorial lemmas in topology*, IBM J. Res. Dev. 4 (1960), 518–524.
* J. Harrison, *A HOL theory of Euclidean space*, in Theorem Proving in Higher Order Logics
  (TPHOLs 2005), LNCS 3603, Springer, 2005.

## Tags

Kuhn triangulation, Sperner lemma, cubical Sperner lemma, door-in-door-out, parity
-/

@[expose] public section

open Finset

/-- A Kuhn simplex of the grid `{0, …, k}ⁿ`: a base point with every coordinate below `k` and an
order in which the `n` unit steps are taken. -/
structure KuhnSimplex (n k : ℕ) where
  /-- The base vertex; every coordinate is below `k`. -/
  base : Fin n → Fin k
  /-- The step order: step `t` raises coordinate `perm t` by one. -/
  perm : Equiv.Perm (Fin n)
  deriving DecidableEq

namespace KuhnSimplex

variable {n m k : ℕ}

/-- A Kuhn simplex is its pair (base point, step order). -/
def equivProd : KuhnSimplex n k ≃ (Fin n → Fin k) × Equiv.Perm (Fin n) where
  toFun s := (s.base, s.perm)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Kuhn simplices of a grid form a finite type. -/
instance : Fintype (KuhnSimplex n k) := Fintype.ofEquiv _ equivProd.symm

/-- The vertex `j` of a Kuhn simplex: the base point raised by one in the coordinates of the first
`j` steps. -/
def vertex (s : KuhnSimplex n k) (j : Fin (n + 1)) : Fin n → ℕ :=
  fun i => s.base i + if (s.perm.symm i).castSucc < j then 1 else 0

theorem vertex_zero (s : KuhnSimplex n k) : s.vertex 0 = fun i => (s.base i : ℕ) := by
  funext i
  simp [vertex]

theorem vertex_last (s : KuhnSimplex n k) :
    s.vertex (Fin.last n) = fun i => (s.base i : ℕ) + 1 := by
  funext i
  simp [vertex, Fin.castSucc_lt_last]

theorem vertex_le (s : KuhnSimplex n k) (j : Fin (n + 1)) (i : Fin n) : s.vertex j i ≤ k := by
  have := (s.base i).isLt
  unfold vertex
  split_ifs <;> omega

/-- The facet of a Kuhn simplex opposite its vertex `j`, as a set of grid points. -/
def facet (s : KuhnSimplex n k) (j : Fin (n + 1)) : Finset (Fin n → ℕ) :=
  (univ.erase j).image s.vertex

/-- Kuhn's boundary conditions on a labelling of the grid `{0, …, k}ⁿ` by `0, …, n`: at a grid
point with coordinate `i` equal to `0` the label is not `i + 1`, and at one with coordinate `i`
equal to `k` the label is at least `i + 1`. -/
def IsLabeling (k : ℕ) (ℓ : (Fin n → ℕ) → Fin (n + 1)) : Prop :=
  ∀ x : Fin n → ℕ, (∀ i, x i ≤ k) → ∀ i : Fin n,
    (x i = 0 → ℓ x ≠ i.succ) ∧ (x i = k → i.succ ≤ ℓ x)

/-- In dimension at least one a labelling meeting Kuhn's boundary conditions exists only for
`k > 0`: at `k = 0` the two conditions contradict each other at the origin. -/
theorem IsLabeling.pos {m : ℕ} {ℓ : (Fin (m + 1) → ℕ) → Fin (m + 2)} (hℓ : IsLabeling k ℓ) :
    0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h := hℓ 0 (fun _ => le_rfl) (Fin.last m)
    exact absurd (le_antisymm (Fin.le_last _) (h.2 rfl)) (h.1 rfl)
  · exact hk

/-- A Kuhn simplex is completely labelled when its `n + 1` vertices carry all `n + 1` labels. -/
def IsComplete (ℓ : (Fin n → ℕ) → Fin (n + 1)) (s : KuhnSimplex n k) : Prop :=
  Function.Surjective (ℓ ∘ s.vertex)

/-- Completeness of a Kuhn simplex is decidable. -/
instance (ℓ : (Fin n → ℕ) → Fin (n + 1)) : DecidablePred (IsComplete (k := k) ℓ) := fun _ => by
  unfold IsComplete
  infer_instance

/-- A door: a facet whose vertices carry every label `1, …, n` (label `0` may be absent). -/
def IsDoor (ℓ : (Fin n → ℕ) → Fin (n + 1)) (s : KuhnSimplex n k) (j : Fin (n + 1)) : Prop :=
  ∀ c : Fin n, c.succ ∈ (s.facet j).image ℓ

/-- Being a door is decidable. -/
instance (ℓ : (Fin n → ℕ) → Fin (n + 1)) (s : KuhnSimplex n k) (j : Fin (n + 1)) :
    Decidable (IsDoor ℓ s j) := by
  unfold IsDoor
  infer_instance

theorem isDoor_iff {ℓ : (Fin n → ℕ) → Fin (n + 1)} {s : KuhnSimplex n k} {j : Fin (n + 1)} :
    IsDoor ℓ s j ↔ ∀ c : Fin n, c.succ ∈ (univ.erase j).image (ℓ ∘ s.vertex) := by
  simp [IsDoor, facet, image_image]

/-- The door count of a single simplex: for labels `g` on the `n + 1` vertices, the number of
vertices whose removal leaves every label `1, …, n` is odd exactly when `g` hits every label. -/
theorem odd_card_door_iff_surjective (g : Fin (n + 1) → Fin (n + 1)) :
    Odd #{j | ∀ c : Fin n, c.succ ∈ (univ.erase j).image g} ↔ Function.Surjective g := by
  have hmem : ∀ j, j ∈ ({j | ∀ c : Fin n, c.succ ∈ (univ.erase j).image g} : Finset _) ↔
      ∀ c : Fin n, ∃ t, t ≠ j ∧ g t = c.succ := fun j => by
    simp
  by_cases hs : Function.Surjective g
  · have hinj : Function.Injective g := Finite.injective_iff_surjective.2 hs
    obtain ⟨j0, hj0⟩ := hs 0
    have hD : ({j | ∀ c : Fin n, c.succ ∈ (univ.erase j).image g} : Finset _) = {j0} := by
      ext j
      rw [hmem, mem_singleton]
      constructor
      · intro h
        by_contra hne
        have hgj : g j ≠ 0 := fun e => hne (hinj (e.trans hj0.symm))
        obtain ⟨t, ht, hgt⟩ := h ((g j).pred hgj)
        rw [Fin.succ_pred] at hgt
        exact ht (hinj hgt)
      · rintro rfl c
        obtain ⟨t, ht⟩ := hs c.succ
        refine ⟨t, fun e => ?_, ht⟩
        subst e
        rw [hj0] at ht
        exact Fin.succ_ne_zero c ht.symm
    rw [hD, card_singleton]
    exact iff_of_true odd_one hs
  · simp only [hs, iff_false, Nat.not_odd_iff_even]
    by_cases hall : ∀ c : Fin n, ∃ u, g u = c.succ
    · have h0 : ∀ j, g j ≠ 0 := by
        intro j hj
        refine hs fun v => Fin.cases ⟨j, hj⟩ (fun c => hall c) v
      obtain ⟨j1, j2, hne, heq⟩ : ∃ j1 j2, j1 ≠ j2 ∧ g j1 = g j2 := by
        by_contra hc
        simp only [not_exists, not_and] at hc
        exact hs (Finite.injective_iff_surjective.1 fun a b h => by_contra fun hab => hc a b hab h)
      -- every label is carried by a vertex outside any two given ones, one of them `j1`
      have hpick : ∀ c : Fin n, ∀ j, j ≠ j2 → ∃ u, u ≠ j ∧ u ≠ j1 ∧ g u = c.succ ∨
          (u = j ∧ g u = c.succ) := by
        intro c j hj2
        obtain ⟨u, hu⟩ := hall c
        by_cases huj : u = j
        · exact ⟨u, Or.inr ⟨huj, hu⟩⟩
        by_cases hu1 : u = j1
        · exact ⟨j2, Or.inl ⟨Ne.symm hj2, hne.symm, by rw [← heq, ← hu1, hu]⟩⟩
        · exact ⟨u, Or.inl ⟨huj, hu1, hu⟩⟩
      have hD : ({j | ∀ c : Fin n, c.succ ∈ (univ.erase j).image g} : Finset _) = {j1, j2} := by
        ext j
        rw [hmem, mem_insert, mem_singleton]
        constructor
        · intro h
          by_contra hj
          simp only [not_or] at hj
          obtain ⟨t, ht, hgt⟩ := h ((g j).pred (h0 j))
          rw [Fin.succ_pred] at hgt
          have hsub : univ.image (fun c : Fin n => c.succ) ⊆ ((univ.erase j).erase j1).image g := by
            intro v hv
            obtain ⟨c, -, rfl⟩ := mem_image.1 hv
            obtain ⟨u, hu | ⟨rfl, hu⟩⟩ := hpick c j hj.2
            · exact mem_image.2 ⟨u, by simp [hu.1, hu.2.1], hu.2.2⟩
            · by_cases ht1 : t = j1
              · refine mem_image.2 ⟨j2, by simp [Ne.symm hj.2, hne.symm], ?_⟩
                rw [← heq, ← ht1, hgt, hu]
              · exact mem_image.2 ⟨t, by simp [ht, ht1], by rw [hgt, hu]⟩
          have hc := card_le_card hsub
          rw [card_image_of_injective _ (Fin.succ_injective _), card_univ, Fintype.card_fin] at hc
          have h2 := card_image_le (s := (univ.erase j).erase j1) (f := g)
          rw [card_erase_of_mem (by simp [Ne.symm hj.1]), card_erase_of_mem (mem_univ _),
            card_univ, Fintype.card_fin] at h2
          omega
        · intro hj c
          obtain ⟨u, hu⟩ := hall c
          by_cases huj : u = j
          · subst huj
            rcases hj with rfl | rfl
            · exact ⟨j2, hne.symm, by rw [← heq, hu]⟩
            · exact ⟨j1, hne, by rw [heq, hu]⟩
          · exact ⟨u, huj, hu⟩
      rw [hD, card_pair hne]
      exact even_two
    · simp only [not_forall, not_exists] at hall
      obtain ⟨c, hc⟩ := hall
      have hD : ({j | ∀ c : Fin n, c.succ ∈ (univ.erase j).image g} : Finset _) = ∅ := by
        ext j
        rw [hmem]
        simp only [notMem_empty, iff_false, not_forall, not_exists, not_and]
        exact ⟨c, fun t _ => hc t⟩
      rw [hD, card_empty]
      exact ⟨0, rfl⟩

/-- **A Kuhn simplex has an odd number of doors exactly when it is completely labelled**, for any
labelling `ℓ` of the grid by `0, …, n`. -/
theorem odd_card_isDoor_iff {ℓ : (Fin n → ℕ) → Fin (n + 1)} {s : KuhnSimplex n k} :
    Odd #{j | IsDoor ℓ s j} ↔ IsComplete ℓ s := by
  simp_rw [isDoor_iff]
  exact odd_card_door_iff_surjective _

/-- Parity of complete simplices equals parity of (simplex, door) incidences. -/
theorem odd_card_isComplete_iff_odd_card_isDoor (ℓ : (Fin n → ℕ) → Fin (n + 1)) :
    Odd #{s : KuhnSimplex n k | IsComplete ℓ s} ↔
      Odd #{p : KuhnSimplex n k × Fin (n + 1) | IsDoor ℓ p.1 p.2} := by
  have h1 : #{p : KuhnSimplex n k × Fin (n + 1) | IsDoor ℓ p.1 p.2} =
      ∑ s : KuhnSimplex n k, #{j | IsDoor ℓ s j} := by
    rw [card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun s _ => (card_filter _ _).symm
  have h2 : ∀ s : KuhnSimplex n k,
      ((#{j | IsDoor ℓ s j} : ℕ) : ZMod 2) = if IsComplete ℓ s then 1 else 0 := by
    intro s
    split_ifs with h
    · exact ZMod.natCast_eq_one_iff_odd.2 (odd_card_isDoor_iff.2 h)
    · exact ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 (mt odd_card_isDoor_iff.1 h))
  rw [← ZMod.natCast_eq_one_iff_odd, ← ZMod.natCast_eq_one_iff_odd, h1, Nat.cast_sum]
  simp_rw [h2]
  rw [sum_boole]

/-! ### The face `x 0 = k` -/

/-- The labelling read on the face `x 0 = k` of the grid one dimension up, shifted down by one; a
label `0` stays `0`. -/
def faceLabeling (k : ℕ) (ℓ : (Fin (m + 1) → ℕ) → Fin (m + 2)) (y : Fin m → ℕ) : Fin (m + 1) :=
  ⟨(ℓ (Fin.cons k y) : ℕ) - 1, by have := (ℓ (Fin.cons k y)).isLt; omega⟩

theorem IsLabeling.faceLabeling {ℓ : (Fin (m + 1) → ℕ) → Fin (m + 2)} (hℓ : IsLabeling k ℓ) :
    IsLabeling k (faceLabeling k ℓ) := by
  intro y hy i
  have hx : ∀ i, (Fin.cons k y : Fin (m + 1) → ℕ) i ≤ k := fun i =>
    Fin.cases (by simp) (fun i => by simpa using hy i) i
  have h0 := (hℓ _ hx 0).2 (by simp)
  have hi := hℓ _ hx i.succ
  simp only [Fin.cons_succ] at hi
  simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_zero, ne_eq, Fin.ext_iff] at h0 hi ⊢
  refine ⟨fun hyi h => hi.1 hyi ?_, fun hyi => ?_⟩
  · simp only [KuhnSimplex.faceLabeling] at h
    omega
  · have := hi.2 hyi
    simp only [KuhnSimplex.faceLabeling]
    omega

/-- The Kuhn simplex one dimension up whose facet opposite vertex `0` is `s` placed in the face
`x 0 = k`: its first step raises coordinate `0` from `k - 1` to `k`. -/
def faceLift (hk : 0 < k) (s : KuhnSimplex m k) : KuhnSimplex (m + 1) k where
  base := Fin.cons ⟨k - 1, by omega⟩ s.base
  perm := Equiv.Perm.decomposeFin.symm (0, s.perm)

theorem faceLift_perm_zero (hk : 0 < k) (s : KuhnSimplex m k) : (faceLift hk s).perm 0 = 0 := by
  simp [faceLift]

theorem faceLift_base_zero (hk : 0 < k) (s : KuhnSimplex m k) :
    ((faceLift hk s).base 0 : ℕ) = k - 1 := by
  simp [faceLift]

theorem faceLift_injective (hk : 0 < k) : Function.Injective (faceLift (m := m) hk) := by
  rintro ⟨b, σ⟩ ⟨b', σ'⟩ h
  simp only [faceLift, mk.injEq, Fin.cons_inj, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    true_and] at h
  rw [h.1, h.2]

theorem exists_faceLift_eq (hk : 0 < k) {s : KuhnSimplex (m + 1) k} (h0 : s.perm 0 = 0)
    (hb : (s.base 0 : ℕ) + 1 = k) : ∃ t, faceLift hk t = s := by
  obtain ⟨b, σ⟩ := s
  dsimp only at h0 hb
  obtain ⟨⟨p, e⟩, he⟩ : ∃ q, Equiv.Perm.decomposeFin.symm q = σ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hp : p = 0 := by rw [← h0, ← he, Equiv.Perm.decomposeFin_symm_apply_zero]
  subst hp he
  refine ⟨⟨Fin.tail b, e⟩, ?_⟩
  simp only [faceLift, mk.injEq, and_true]
  conv_rhs => rw [← Fin.cons_self_tail b]
  congr 1
  ext
  simp only
  omega

theorem vertex_faceLift_succ (hk : 0 < k) (t : KuhnSimplex m k) (j : Fin (m + 1)) :
    (faceLift hk t).vertex j.succ = Fin.cons k (t.vertex j) := by
  have h0 : (Equiv.Perm.decomposeFin.symm (0, t.perm)).symm 0 = 0 := by
    rw [Equiv.symm_apply_eq]
    simp
  have hs : ∀ i, (Equiv.Perm.decomposeFin.symm (0, t.perm)).symm i.succ = (t.perm.symm i).succ :=
    fun i => by
      rw [Equiv.symm_apply_eq]
      simp
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [vertex, faceLift, h0]
    omega
  · simp [vertex, faceLift, hs]

/-- A facet opposite vertex `0` of a lifted simplex is a door exactly when the face simplex is
completely labelled for the face labelling. Here `0 < k` and `ℓ` meets Kuhn's boundary conditions.
-/
theorem isDoor_faceLift_zero_iff (hk : 0 < k) {ℓ : (Fin (m + 1) → ℕ) → Fin (m + 2)}
    (hℓ : IsLabeling k ℓ) (t : KuhnSimplex m k) :
    IsDoor ℓ (faceLift hk t) 0 ↔ IsComplete (faceLabeling k ℓ) t := by
  have key : ∀ c : Fin (m + 2), c ∈ (univ.erase 0).image (ℓ ∘ (faceLift hk t).vertex) ↔
      ∃ j : Fin (m + 1), ℓ (Fin.cons k (t.vertex j)) = c := by
    intro c
    simp only [mem_image, mem_erase, mem_univ, and_true, Function.comp]
    constructor
    · rintro ⟨j, hj, h⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact ⟨j, by rwa [vertex_faceLift_succ] at h⟩
    · rintro ⟨j, h⟩
      exact ⟨j.succ, Fin.succ_ne_zero j, by rwa [vertex_faceLift_succ]⟩
  have hpos : ∀ j, 1 ≤ (ℓ (Fin.cons k (t.vertex j)) : ℕ) := fun j => by
    have hx : ∀ i, (Fin.cons k (t.vertex j) : Fin (m + 1) → ℕ) i ≤ k := fun i =>
      Fin.cases (by simp) (fun i => by simpa using t.vertex_le j i) i
    have := (hℓ _ hx 0).2 (by simp)
    simpa [Fin.le_iff_val_le_val] using this
  rw [isDoor_iff]
  simp_rw [key]
  constructor
  · intro h c
    obtain ⟨j, hj⟩ := h c
    exact ⟨j, by ext; simp [faceLabeling, hj]⟩
  · intro h c
    obtain ⟨j, hj⟩ := h c
    refine ⟨j, ?_⟩
    have := hpos j
    simp only [Function.comp, faceLabeling, Fin.ext_iff] at hj
    ext
    simp only [Fin.val_succ]
    omega

/-! ### Crossing a facet -/

/-- The Kuhn simplex across the facet opposite vertex `0`: the base point moved one step along the
first step's coordinate, the first step moved to the end of the order. Here the base point's
coordinate along the first step is below `k − 1`. -/
def shiftUp (s : KuhnSimplex (m + 1) k) (h : (s.base (s.perm 0) : ℕ) + 1 < k) :
    KuhnSimplex (m + 1) k :=
  ⟨Function.update s.base (s.perm 0) ⟨_, h⟩, s.perm * finRotate (m + 1)⟩

/-- The Kuhn simplex across the facet opposite the last vertex: the base point moved one step back
along the last step's coordinate, the last step moved to the front of the order. Here the base
point's coordinate along the last step is positive. -/
def shiftDown (s : KuhnSimplex (m + 1) k) (h : 0 < (s.base (s.perm (Fin.last m)) : ℕ)) :
    KuhnSimplex (m + 1) k :=
  ⟨Function.update s.base (s.perm (Fin.last m))
      ⟨(s.base (s.perm (Fin.last m)) : ℕ) - 1, by omega⟩,
    s.perm * (finRotate (m + 1)).symm⟩

/-- The Kuhn simplex with the same base point and the steps at positions `a` and `b` exchanged. -/
def swapSteps (s : KuhnSimplex n k) (a b : Fin n) : KuhnSimplex n k :=
  ⟨s.base, s.perm * Equiv.swap a b⟩

theorem shiftUp_perm_last (s : KuhnSimplex (m + 1) k) (h : (s.base (s.perm 0) : ℕ) + 1 < k) :
    (shiftUp s h).perm (Fin.last m) = s.perm 0 := by
  simp [shiftUp]

theorem shiftUp_base_perm_last (s : KuhnSimplex (m + 1) k)
    (h : (s.base (s.perm 0) : ℕ) + 1 < k) :
    ((shiftUp s h).base ((shiftUp s h).perm (Fin.last m)) : ℕ) = s.base (s.perm 0) + 1 := by
  rw [shiftUp_perm_last]
  simp [shiftUp]

theorem shiftDown_perm_zero (s : KuhnSimplex (m + 1) k)
    (h : 0 < (s.base (s.perm (Fin.last m)) : ℕ)) :
    (shiftDown s h).perm 0 = s.perm (Fin.last m) := by
  have : (finRotate (m + 1)).symm 0 = Fin.last m := by
    rw [Equiv.symm_apply_eq, finRotate_last]
  simp [shiftDown, this]

theorem shiftDown_base_perm_zero (s : KuhnSimplex (m + 1) k)
    (h : 0 < (s.base (s.perm (Fin.last m)) : ℕ)) :
    ((shiftDown s h).base ((shiftDown s h).perm 0) : ℕ) = s.base (s.perm (Fin.last m)) - 1 := by
  rw [shiftDown_perm_zero]
  simp [shiftDown]

theorem shiftDown_shiftUp (s : KuhnSimplex (m + 1) k) (h : (s.base (s.perm 0) : ℕ) + 1 < k)
    (h' : 0 < ((shiftUp s h).base ((shiftUp s h).perm (Fin.last m)) : ℕ)) :
    shiftDown (shiftUp s h) h' = s := by
  obtain ⟨b, σ⟩ := s
  simp only [shiftDown, mk.injEq]
  refine ⟨?_, ?_⟩
  · have hp := shiftUp_perm_last ⟨b, σ⟩ h
    ext i
    rw [Function.update_apply]
    split_ifs with hi
    · rw [Fin.val_mk, hp]
      rw [hp] at hi
      subst hi
      simp [shiftUp]
    · rw [hp] at hi
      simp [shiftUp, hi]
  · ext x
    simp [shiftUp]

theorem shiftUp_shiftDown (s : KuhnSimplex (m + 1) k)
    (h : 0 < (s.base (s.perm (Fin.last m)) : ℕ))
    (h' : ((shiftDown s h).base ((shiftDown s h).perm 0) : ℕ) + 1 < k) :
    shiftUp (shiftDown s h) h' = s := by
  obtain ⟨b, σ⟩ := s
  simp only [shiftUp, mk.injEq]
  refine ⟨?_, ?_⟩
  · have hp := shiftDown_perm_zero ⟨b, σ⟩ h
    ext i
    rw [Function.update_apply]
    split_ifs with hi
    · rw [Fin.val_mk, hp]
      rw [hp] at hi
      subst hi
      simp only [shiftDown, Function.update_self]
      dsimp only at h
      omega
    · rw [hp] at hi
      simp [shiftDown, hi]
  · ext x
    simp [shiftDown]

theorem swapSteps_swapSteps (s : KuhnSimplex n k) (a b : Fin n) :
    swapSteps (swapSteps s a b) a b = s := by
  simp [swapSteps, mul_assoc]

/-- The vertices `1, …, n` of a Kuhn simplex are the vertices `0, …, n - 1` of the simplex across
its facet opposite vertex `0`. Here the base point's coordinate along the first step is below
`k − 1`. -/
theorem vertex_shiftUp (s : KuhnSimplex (m + 1) k) (h : (s.base (s.perm 0) : ℕ) + 1 < k)
    (t : Fin (m + 1)) : (shiftUp s h).vertex t.castSucc = s.vertex t.succ := by
  funext i
  have hp : (shiftUp s h).perm.symm i = (finRotate (m + 1)).symm (s.perm.symm i) := rfl
  simp only [vertex, hp]
  have ht := t.isLt
  by_cases hi : i = s.perm 0
  · subst hi
    have h0 : (finRotate (m + 1)).symm 0 = Fin.last m := by
      rw [Equiv.symm_apply_eq, finRotate_last]
    simp only [Equiv.symm_apply_apply, h0, shiftUp, Function.update_self, Fin.lt_def,
      Fin.val_castSucc, Fin.val_last, Fin.val_succ, Fin.val_zero]
    split_ifs <;> omega
  · have hne : s.perm.symm i ≠ 0 := fun e => hi (by rw [← e, Equiv.apply_symm_apply])
    have hv := coe_finRotate_symm_of_ne_zero hne
    have hne' : (s.perm.symm i : ℕ) ≠ 0 := fun e => hne (Fin.ext e)
    have hb : (shiftUp s h).base i = s.base i := by simp [shiftUp, hi]
    rw [hb]
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hv]
    split_ifs <;> omega

/-- Exchanging the steps at positions `j - 1` and `j` moves only vertex `j`. -/
theorem vertex_swapSteps (s : KuhnSimplex n k) {j : Fin (n + 1)} (h0 : j ≠ 0)
    (hl : j ≠ Fin.last n) {t : Fin (n + 1)} (ht : t ≠ j) :
    (swapSteps s (j.pred h0) (j.castPred hl)).vertex t = s.vertex t := by
  funext i
  have hs : (swapSteps s (j.pred h0) (j.castPred hl)).perm.symm i =
      Equiv.swap (j.pred h0) (j.castPred hl) (s.perm.symm i) := rfl
  simp only [vertex, hs]
  congr 1
  have hj0 : j.val ≠ 0 := fun e => h0 (Fin.ext e)
  have htj : t.val ≠ j.val := fun e => ht (Fin.ext e)
  generalize s.perm.symm i = p
  rcases eq_or_ne p (j.pred h0) with rfl | hpa
  · rw [Equiv.swap_apply_left]
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_pred]
    split_ifs <;> omega
  rcases eq_or_ne p (j.castPred hl) with rfl | hpb
  · rw [Equiv.swap_apply_right]
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_pred]
    split_ifs <;> omega
  rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]

theorem facet_shiftUp (s : KuhnSimplex (m + 1) k) (h : (s.base (s.perm 0) : ℕ) + 1 < k) :
    (shiftUp s h).facet (Fin.last (m + 1)) = s.facet 0 := by
  ext x
  simp only [facet, mem_image, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨t, rfl⟩ := Fin.exists_castSucc_eq.2 ht
    exact ⟨t.succ, Fin.succ_ne_zero t, (vertex_shiftUp s h t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 ht
    exact ⟨t.castSucc, Fin.castSucc_ne_last t, vertex_shiftUp s h t⟩

theorem facet_swapSteps (s : KuhnSimplex n k) {j : Fin (n + 1)} (h0 : j ≠ 0)
    (hl : j ≠ Fin.last n) : (swapSteps s (j.pred h0) (j.castPred hl)).facet j = s.facet j := by
  simp only [facet]
  exact image_congr fun t ht => vertex_swapSteps s h0 hl (mem_erase.1 ht).1

/-- The neighbour across a facet: the other Kuhn simplex of the grid sharing the facet opposite
vertex `p.2` of `p.1`, with the index of that facet in it; `p` itself when the facet lies on the
boundary of the cube. -/
def partner (p : KuhnSimplex (m + 1) k × Fin (m + 2)) : KuhnSimplex (m + 1) k × Fin (m + 2) :=
  if h0 : p.2 = 0 then
    if h : (p.1.base (p.1.perm 0) : ℕ) + 1 < k then (shiftUp p.1 h, Fin.last (m + 1)) else p
  else if hl : p.2 = Fin.last (m + 1) then
    if h : 0 < (p.1.base (p.1.perm (Fin.last m)) : ℕ) then (shiftDown p.1 h, 0) else p
  else (swapSteps p.1 (p.2.pred h0) (p.2.castPred hl), p.2)

theorem partner_zero (s : KuhnSimplex (m + 1) k) (h : (s.base (s.perm 0) : ℕ) + 1 < k) :
    partner (s, 0) = (shiftUp s h, Fin.last (m + 1)) := by
  simp [partner, h]

theorem partner_zero_of_not_lt (s : KuhnSimplex (m + 1) k)
    (h : ¬ (s.base (s.perm 0) : ℕ) + 1 < k) : partner (s, 0) = (s, 0) := by
  simp [partner, h]

theorem partner_last (s : KuhnSimplex (m + 1) k) (h : 0 < (s.base (s.perm (Fin.last m)) : ℕ)) :
    partner (s, Fin.last (m + 1)) = (shiftDown s h, 0) := by
  have hl : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.last_pos.ne'
  simp [partner, h, hl]

theorem partner_last_of_not_pos (s : KuhnSimplex (m + 1) k)
    (h : ¬ 0 < (s.base (s.perm (Fin.last m)) : ℕ)) :
    partner (s, Fin.last (m + 1)) = (s, Fin.last (m + 1)) := by
  have hl : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := Fin.last_pos.ne'
  simp only [partner, hl, dite_false, dite_true]
  rw [dif_neg h]

theorem partner_of_ne (s : KuhnSimplex (m + 1) k) {j : Fin (m + 2)} (h0 : j ≠ 0)
    (hl : j ≠ Fin.last (m + 1)) :
    partner (s, j) = (swapSteps s (j.pred h0) (j.castPred hl), j) := by
  simp [partner, h0, hl]

/-- **Crossing a facet twice returns to the start**: `partner (partner p) = p` for every Kuhn
simplex and facet index `p`. -/
theorem partner_partner (p : KuhnSimplex (m + 1) k × Fin (m + 2)) : partner (partner p) = p := by
  obtain ⟨s, j⟩ := p
  by_cases h0 : j = 0
  · subst h0
    by_cases h : (s.base (s.perm 0) : ℕ) + 1 < k
    · have h' : 0 < ((shiftUp s h).base ((shiftUp s h).perm (Fin.last m)) : ℕ) := by
        rw [shiftUp_base_perm_last]
        omega
      rw [partner_zero s h, partner_last _ h', shiftDown_shiftUp]
    · rw [partner_zero_of_not_lt s h, partner_zero_of_not_lt s h]
  by_cases hl : j = Fin.last (m + 1)
  · subst hl
    by_cases h : 0 < (s.base (s.perm (Fin.last m)) : ℕ)
    · have h' : ((shiftDown s h).base ((shiftDown s h).perm 0) : ℕ) + 1 < k := by
        rw [shiftDown_base_perm_zero]
        have := (s.base (s.perm (Fin.last m))).isLt
        omega
      rw [partner_last s h, partner_zero _ h', shiftUp_shiftDown]
    · rw [partner_last_of_not_pos s h, partner_last_of_not_pos s h]
  · rw [partner_of_ne s h0 hl, partner_of_ne _ h0 hl, swapSteps_swapSteps]

/-- **Crossing a facet keeps the facet**: the facet named by `partner p` is, as a set of grid
points, the facet named by `p`. -/
theorem facet_partner (p : KuhnSimplex (m + 1) k × Fin (m + 2)) :
    (partner p).1.facet (partner p).2 = p.1.facet p.2 := by
  obtain ⟨s, j⟩ := p
  by_cases h0 : j = 0
  · subst h0
    by_cases h : (s.base (s.perm 0) : ℕ) + 1 < k
    · rw [partner_zero s h]
      exact facet_shiftUp s h
    · rw [partner_zero_of_not_lt s h]
  by_cases hl : j = Fin.last (m + 1)
  · subst hl
    by_cases h : 0 < (s.base (s.perm (Fin.last m)) : ℕ)
    · have h' : ((shiftDown s h).base ((shiftDown s h).perm 0) : ℕ) + 1 < k := by
        rw [shiftDown_base_perm_zero]
        have := (s.base (s.perm (Fin.last m))).isLt
        omega
      rw [partner_last s h]
      conv_rhs => rw [← shiftUp_shiftDown s h h']
      exact (facet_shiftUp _ h').symm
    · rw [partner_last_of_not_pos s h]
  · rw [partner_of_ne s h0 hl]
    exact facet_swapSteps s h0 hl

/-- **The facets on the boundary**: `partner p = p` exactly when `p` names the facet opposite vertex
`0` and the base point's coordinate along the first step is `k − 1`, or the facet opposite the last
vertex and the base point's coordinate along the last step is `0`. -/
theorem partner_eq_self_iff {p : KuhnSimplex (m + 1) k × Fin (m + 2)} :
    partner p = p ↔ (p.2 = 0 ∧ (p.1.base (p.1.perm 0) : ℕ) + 1 = k) ∨
      (p.2 = Fin.last (m + 1) ∧ (p.1.base (p.1.perm (Fin.last m)) : ℕ) = 0) := by
  obtain ⟨s, j⟩ := p
  have hb0 := (s.base (s.perm 0)).isLt
  have hbl := (s.base (s.perm (Fin.last m))).isLt
  have hlast : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := fun e => by simp [Fin.ext_iff] at e
  unfold partner
  dsimp only
  split_ifs with h0 h hl h'
  · subst h0
    refine iff_of_false (fun H => hlast (Prod.ext_iff.1 H).2) ?_
    rintro (⟨-, h1⟩ | ⟨h1, -⟩)
    · omega
    · exact hlast h1.symm
  · exact iff_of_true rfl (Or.inl ⟨h0, by omega⟩)
  · subst hl
    refine iff_of_false (fun H => hlast (Prod.ext_iff.1 H).2.symm) ?_
    rintro (⟨h1, -⟩ | ⟨-, h1⟩)
    · exact hlast h1
    · omega
  · exact iff_of_true rfl (Or.inr ⟨hl, by omega⟩)
  · refine iff_of_false (fun H => ?_) ?_
    · have hσ := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) => σ (j.pred h0))
        (congrArg KuhnSimplex.perm (Prod.ext_iff.1 H).1)
      simp only [swapSteps, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        EmbeddingLike.apply_eq_iff_eq] at hσ
      have := congrArg Fin.val hσ
      simp only [Fin.coe_castPred, Fin.val_pred] at this
      have : j.val ≠ 0 := fun e => h0 (Fin.ext e)
      omega
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact h0 h1
      · exact hl h1

theorem isDoor_partner {ℓ : (Fin (m + 1) → ℕ) → Fin (m + 2)}
    (p : KuhnSimplex (m + 1) k × Fin (m + 2)) :
    IsDoor ℓ (partner p).1 (partner p).2 ↔ IsDoor ℓ p.1 p.2 := by
  rw [IsDoor, IsDoor, facet_partner]

/-- No door lies in the bottom face where the last step's coordinate is `0`. Here `ℓ` is a labelling
that meets Kuhn's boundary conditions. -/
theorem not_isDoor_last {ℓ : (Fin (m + 1) → ℕ) → Fin (m + 2)} (hℓ : IsLabeling k ℓ)
    {s : KuhnSimplex (m + 1) k} (h : (s.base (s.perm (Fin.last m)) : ℕ) = 0) :
    ¬ IsDoor ℓ s (Fin.last (m + 1)) := by
  intro hd
  obtain ⟨x, hx, hlx⟩ := mem_image.1 (hd (s.perm (Fin.last m)))
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
  have ht' : t.val ≠ m + 1 := fun e => (mem_erase.1 ht).1 (Fin.ext e)
  have := t.isLt
  refine (hℓ _ (s.vertex_le t) (s.perm (Fin.last m))).1 ?_ hlx
  simp only [vertex, Equiv.symm_apply_apply, Fin.lt_def, Fin.val_castSucc,
    Fin.val_last, h]
  split_ifs <;> omega

/-- A door in the top face of the first step's coordinate lies in the face `x 0 = k`. Here `ℓ` is a
labelling that meets Kuhn's boundary conditions. -/
theorem perm_zero_eq_zero_of_isDoor {ℓ : (Fin (m + 1) → ℕ) → Fin (m + 2)} (hℓ : IsLabeling k ℓ)
    {s : KuhnSimplex (m + 1) k} (h : (s.base (s.perm 0) : ℕ) + 1 = k) (hd : IsDoor ℓ s 0) :
    s.perm 0 = 0 := by
  obtain ⟨x, hx, hlx⟩ := mem_image.1 (hd 0)
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
  have ht' : t.val ≠ 0 := fun e => (mem_erase.1 ht).1 (Fin.ext e)
  have hv : s.vertex t (s.perm 0) = k := by
    simp only [vertex, Equiv.symm_apply_apply, Fin.lt_def, Fin.val_castSucc,
      Fin.val_zero]
    split_ifs <;> omega
  have := (hℓ _ (s.vertex_le t) (s.perm 0)).2 hv
  rw [hlx] at this
  simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_zero] at this
  ext
  simp only [Fin.val_zero]
  omega

/-! ### The parity argument -/

theorem even_card_isDoor_partner_ne (ℓ : (Fin (m + 1) → ℕ) → Fin (m + 2)) :
    Even #{p : KuhnSimplex (m + 1) k × Fin (m + 2) | IsDoor ℓ p.1 p.2 ∧ partner p ≠ p} := by
  rw [← ZMod.natCast_eq_zero_iff_even, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_involution (fun p _ => partner p) (fun _ _ => by decide) (fun p hp _ => ?_)
    (fun p hp => ?_) (fun p _ => partner_partner p)
  · exact (mem_filter.1 hp).2.2
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨(isDoor_partner p).2 hp.1, fun h => hp.2 (by rw [← h, partner_partner])⟩

theorem card_isDoor_partner_eq (hk : 0 < k) {ℓ : (Fin (m + 1) → ℕ) → Fin (m + 2)}
    (hℓ : IsLabeling k ℓ) :
    #{p : KuhnSimplex (m + 1) k × Fin (m + 2) | IsDoor ℓ p.1 p.2 ∧ partner p = p} =
      #{t : KuhnSimplex m k | IsComplete (faceLabeling k ℓ) t} := by
  symm
  refine card_bij (fun t _ => (faceLift hk t, 0)) (fun t ht => ?_)
    (fun t₁ _ t₂ _ h => faceLift_injective hk (Prod.ext_iff.1 h).1) ?_
  · simp only [mem_filter, mem_univ, true_and] at ht ⊢
    refine ⟨(isDoor_faceLift_zero_iff hk hℓ t).2 ht, partner_eq_self_iff.2 (Or.inl ⟨rfl, ?_⟩)⟩
    rw [faceLift_perm_zero, faceLift_base_zero]
    omega
  · rintro ⟨s, j⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨hd, hfix⟩ := hp
    rcases partner_eq_self_iff.1 hfix with ⟨hj, hb⟩ | ⟨hj, hb⟩
    · dsimp only at hj hb hd
      subst hj
      have h0 := perm_zero_eq_zero_of_isDoor hℓ hb hd
      rw [h0] at hb
      obtain ⟨t, rfl⟩ := exists_faceLift_eq hk h0 hb
      exact ⟨t, by simpa using (isDoor_faceLift_zero_iff hk hℓ t).1 hd, rfl⟩
    · dsimp only at hj hb hd
      subst hj
      exact absurd hd (not_isDoor_last hℓ hb)

/-- **The inductive step of the parity count.** For a labelling `ℓ` of the grid in
dimension `m + 1` meeting Kuhn's boundary conditions, the number of completely labelled Kuhn
simplices is odd exactly when the number of those completely labelled for the face labelling, in
dimension `m`, is odd. -/
theorem odd_card_isComplete_iff_face {ℓ : (Fin (m + 1) → ℕ) → Fin (m + 2)}
    (hℓ : IsLabeling k ℓ) :
    Odd #{s : KuhnSimplex (m + 1) k | IsComplete ℓ s} ↔
      Odd #{t : KuhnSimplex m k | IsComplete (faceLabeling k ℓ) t} := by
  rw [odd_card_isComplete_iff_odd_card_isDoor, ← card_isDoor_partner_eq hℓ.pos hℓ]
  have hsplit := card_filter_add_card_filter_not
    (s := ({p | IsDoor ℓ p.1 p.2} : Finset (KuhnSimplex (m + 1) k × Fin (m + 2))))
    (fun p => partner p = p)
  rw [filter_filter, filter_filter] at hsplit
  have he := even_card_isDoor_partner_ne (k := k) ℓ
  simp only [ne_eq] at he
  rw [← hsplit, Nat.odd_add]
  exact ⟨fun h => h.2 he, fun h => ⟨fun _ => he, fun _ => h⟩⟩

/-- **Kuhn's cubical lemma**: for a labelling meeting Kuhn's boundary conditions on the grid
`{0, …, k}ⁿ`, the number of completely labelled Kuhn simplices is odd. -/
theorem odd_card_isComplete {ℓ : (Fin n → ℕ) → Fin (n + 1)} (hℓ : IsLabeling k ℓ) :
    Odd #{s : KuhnSimplex n k | IsComplete ℓ s} := by
  induction n with
  | zero =>
    have hall : ∀ s : KuhnSimplex 0 k, IsComplete ℓ s := fun s c =>
      ⟨0, by have := c.isLt; have := ((ℓ ∘ s.vertex) 0).isLt; ext; omega⟩
    have hcard : Fintype.card (KuhnSimplex 0 k) = 1 := by
      rw [Fintype.card_congr equivProd]
      simp
    simp [filter_true_of_mem (fun s _ => hall s), card_univ, hcard]
  | succ m ih => exact (odd_card_isComplete_iff_face hℓ).2 (ih hℓ.faceLabeling)

/-- A labelling of the grid `{0, …, k}ⁿ` meeting Kuhn's boundary conditions has a completely
labelled Kuhn simplex. -/
theorem exists_isComplete {ℓ : (Fin n → ℕ) → Fin (n + 1)} (hℓ : IsLabeling k ℓ) :
    ∃ s : KuhnSimplex n k, IsComplete ℓ s := by
  obtain ⟨s, hs⟩ := card_pos.1 (odd_card_isComplete hℓ).pos
  exact ⟨s, (mem_filter.1 hs).2⟩

end KuhnSimplex
