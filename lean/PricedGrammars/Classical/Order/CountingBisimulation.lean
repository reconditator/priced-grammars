/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Setoid.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.FixedPoints
import Mathlib.Data.Fintype.Pigeonhole
import PricedGrammars.Classical.Order.CountableProductFixedPoint

/-!
# Counting bisimulation and partition refinement in `ω` rounds

A *branching system* on a type `α` of states gives every state `x` a type `O x` of options, each
option `o` carrying a label `ℓ x o ∈ D` and a finitely supported multiset `b x o : α →₀ ℕ` of
successor states. Two states are *twins* under an equivalence `E` on the states when some
bijection of their options keeps the label and the multiset of `E`-classes of the successors.
Given an initial equivalence `E₀`, the *refinement* `E ↦ E₀ ⊓ twins(E)` is monotone; its greatest
fixed point is the *coarsest counting bisimulation* below `E₀`, and its rounds iterate the
refinement from the one-class relation.

When every state has finitely many options (an image-finite system), the refinement commutes
with the infimum of a decreasing sequence of equivalences: a bijection between two finite option
sets that works at infinitely many rounds works at every round, and two finite multisets whose
class counts agree at every round agree at the limit, because the finitely many states they
involve are separated at a finite round. By the dual of Kleene's fixed point theorem
(`OrderHom.gfp_eq_iInf_iterate`), the coarsest counting bisimulation is then the intersection of
the rounds: partition refinement reaches it in `ω` rounds.

## Main definitions

* `CountingBisimulation.Twins` — twins under an equivalence.
* `CountingBisimulation.twinSetoid` — the equivalence "twins under `E`".
* `CountingBisimulation.refine` — the refinement `E ↦ E₀ ⊓ twins(E)`, a monotone map.
* `CountingBisimulation.coarsest` — its greatest fixed point.
* `CountingBisimulation.round` — the `n`-th round from the one-class relation.

## Main results

* `Finsupp.mapDomain_quotientMk_iInf_eq` — two finitely supported multisets whose class counts
  agree under every equivalence of a decreasing sequence have equal class counts under the
  infimum.
* `Finsupp.mapDomain_quotientMk_apply`, `Finsupp.mapDomain_quotientMk_of_le` — class counts at a
  class, and under a coarser equivalence.
* `CountingBisimulation.Twins.refl`, `.symm`, `.trans`, `.mono` — twins form an equivalence,
  and twins under a finer equivalence are twins under a coarser one.
* `CountingBisimulation.le_coarsest`, `CountingBisimulation.refine_coarsest`,
  `CountingBisimulation.coarsest_le_initial`,
  `CountingBisimulation.twins_of_coarsest` — the coarsest counting bisimulation: the greatest
  equivalence below `E₀` whose related states are twins under it.
* `CountingBisimulation.iInf_refine_le_refine_iInf` — on an image-finite system the refinement
  commutes with decreasing infima.
* `CountingBisimulation.iInf_round_eq_coarsest` — on an image-finite system the intersection of
  the rounds is the coarsest counting bisimulation (`ω` rounds).

## Modeling decisions

* Equivalences are Mathlib's `Setoid α`, ordered by inclusion, so `⊤` is the one-class relation.
* Successors are counted per class through `Finsupp.mapDomain (Quotient.mk E)`; option labels are
  compared by equality in an arbitrary type `D`, and the order of successors is not modelled.
* The initial equivalence `E₀` is a parameter, so constraints such as "a distinguished state is
  alone" or "related states lie in one block of a given partition" are the instances `E₀`.

## Scope

The `ω`-round theorem needs finitely many options at every state; nothing is claimed about
systems with infinitely many options at some state, where transfinite rounds may be needed. No
bound on the number of rounds below `ω`, no algorithm and no complexity bound are given.

## References

* M. Hennessy, R. Milner, *Algebraic laws for nondeterminism and concurrency*, J. ACM 32 (1985),
  137–161.
* R. Paige, R. E. Tarjan, *Three partition refinement algorithms*, SIAM J. Comput. 16 (1987),
  973–989.
* B. A. Davey, H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, ch. 8.

## Tags

bisimulation, counting bisimulation, graded bisimulation, partition refinement, image-finite,
greatest fixed point, Kleene
-/

@[expose] public section

namespace Finsupp

open Classical in
/-- The class counts of a finitely supported multiset at the class of `u`: the sum of its values
at the states related to `u`. -/
theorem mapDomain_quotientMk_apply {α : Type*} (E : Setoid α) (c : α →₀ ℕ) (u : α) :
    c.mapDomain (Quotient.mk E) (Quotient.mk E u) =
      ∑ v ∈ c.support, if E v u then c v else 0 := by
  classical
  simp only [mapDomain, sum_apply, single_apply, Quotient.eq]
  rfl

/-- **Class counts at a decreasing limit.** If two finitely supported multisets have equal class
counts under every equivalence of a decreasing sequence, they have equal class counts under its
infimum. -/
theorem mapDomain_quotientMk_iInf_eq {α : Type*} {E : ℕ → Setoid α} (hE : Antitone E)
    {c c' : α →₀ ℕ}
    (h : ∀ n, c.mapDomain (Quotient.mk (E n)) = c'.mapDomain (Quotient.mk (E n))) :
    c.mapDomain (Quotient.mk (⨅ n, E n)) = c'.mapDomain (Quotient.mk (⨅ n, E n)) := by
  classical
  have hrel : ∀ x y, (⨅ n, E n) x y ↔ ∀ n, E n x y := fun x y => by
    rw [iInf, Setoid.sInf_iff, Set.forall_mem_range]
  ext t
  induction t using Quotient.ind with
  | _ u =>
  set F := c.support ∪ c'.support
  let k : α → ℕ := fun v => if hv : ∃ n, ¬ E n v u then Nat.find hv else 0
  set N := F.sup k
  have hN : ∀ v ∈ F, E N v u → (⨅ n, E n) v u := by
    intro v hv hvu
    by_contra hL
    have hex : ∃ n, ¬ E n v u := by
      by_contra hno
      exact hL ((hrel v u).2 fun n => by_contra fun h' => hno ⟨n, h'⟩)
    have hk : k v = Nat.find hex := dif_pos hex
    have hle : k v ≤ N := Finset.le_sup (f := k) hv
    exact Nat.find_spec hex (hE (hk ▸ hle) hvu)
  have hsum : ∀ c'' : α →₀ ℕ, c''.support ⊆ F →
      c''.mapDomain (Quotient.mk (⨅ n, E n)) (Quotient.mk _ u) =
        c''.mapDomain (Quotient.mk (E N)) (Quotient.mk _ u) := by
    intro c'' hsub
    rw [mapDomain_quotientMk_apply, mapDomain_quotientMk_apply]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hiff : (⨅ n, E n) v u ↔ E N v u :=
      ⟨fun h' => (hrel v u).1 h' N, hN v (hsub hv)⟩
    simp only [hiff]
  rw [hsum c Finset.subset_union_left, hsum c' Finset.subset_union_right, h N]

/-- Class counts under a coarser equivalence are the image of those under a finer one. -/
theorem mapDomain_quotientMk_of_le {α : Type*} {E E' : Setoid α} (hle : E ≤ E')
    (c : α →₀ ℕ) :
    c.mapDomain (Quotient.mk E') =
      (c.mapDomain (Quotient.mk E)).mapDomain (Quotient.map' id hle) := by
  rw [← Finsupp.mapDomain_comp]
  rfl

end Finsupp

namespace CountingBisimulation

variable {α D : Type*} {O : α → Type*} (ℓ : ∀ x, O x → D) (b : ∀ x, O x → α →₀ ℕ)

/-- **Twins under `E`**: some bijection of the options of `x` onto those of `y` keeps the label
and the multiset of `E`-classes of the successors of every option. -/
def Twins (E : Setoid α) (x y : α) : Prop :=
  ∃ e : O x ≃ O y, ∀ o, ℓ y (e o) = ℓ x o ∧
    (b y (e o)).mapDomain (Quotient.mk E) = (b x o).mapDomain (Quotient.mk E)

namespace Twins

variable {ℓ b}

/-- Every state is its own twin. -/
theorem refl (E : Setoid α) (x : α) : Twins ℓ b E x x :=
  ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩

/-- Twins are symmetric. -/
theorem symm {E : Setoid α} {x y : α} (h : Twins ℓ b E x y) : Twins ℓ b E y x := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun o => ?_⟩
  have := he (e.symm o)
  simp only [Equiv.apply_symm_apply] at this
  exact ⟨this.1.symm, this.2.symm⟩

/-- **Twin bijections compose**: twins are transitive. -/
theorem trans {E : Setoid α} {x y z : α} (h : Twins ℓ b E x y) (h' : Twins ℓ b E y z) :
    Twins ℓ b E x z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun o => ⟨(he' (e o)).1.trans (he o).1, (he' (e o)).2.trans (he o).2⟩⟩

/-- Twins under a finer equivalence are twins under any coarser one. -/
theorem mono {E E' : Setoid α} (hle : E ≤ E') {x y : α} (h : Twins ℓ b E x y) :
    Twins ℓ b E' x y := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun o => ⟨(he o).1, ?_⟩⟩
  rw [Finsupp.mapDomain_quotientMk_of_le hle, Finsupp.mapDomain_quotientMk_of_le hle, (he o).2]

end Twins

/-- **The equivalence "twins under `E`"**. -/
def twinSetoid (E : Setoid α) : Setoid α where
  r := Twins ℓ b E
  iseqv := ⟨Twins.refl E, Twins.symm, Twins.trans⟩

/-- **The refinement** below an initial equivalence `E₀`: `E ↦ E₀ ⊓ twins(E)`, monotone. -/
def refine (E₀ : Setoid α) : Setoid α →o Setoid α where
  toFun E := E₀ ⊓ twinSetoid ℓ b E
  monotone' _ _ hle := inf_le_inf_left _ fun _ _ h => Twins.mono hle h

/-- **The coarsest counting bisimulation** below `E₀`: the greatest fixed point of the
refinement. -/
def coarsest (E₀ : Setoid α) : Setoid α := OrderHom.gfp (refine ℓ b E₀)

/-- **The `n`-th round** of refinement below `E₀`, from the one-class relation. -/
def round (E₀ : Setoid α) (n : ℕ) : Setoid α := (refine ℓ b E₀)^[n] ⊤

variable {ℓ b}

/-- Related states under the refinement: related by `E₀` and twins under `E`. -/
theorem refine_apply_iff (E₀ E : Setoid α) {x y : α} :
    refine ℓ b E₀ E x y ↔ E₀ x y ∧ Twins ℓ b E x y :=
  Iff.rfl

/-- The post-fixed points of the refinement are the equivalences below `E₀` whose related states
are twins under them. -/
theorem le_refine_iff (E₀ E : Setoid α) :
    E ≤ refine ℓ b E₀ E ↔ E ≤ E₀ ∧ ∀ x y, E x y → Twins ℓ b E x y :=
  ⟨fun h => ⟨fun _ _ hxy => (h hxy).1, fun _ _ hxy => (h hxy).2⟩,
    fun h _ _ hxy => ⟨h.1 hxy, h.2 _ _ hxy⟩⟩

/-- **The fixed-point equation** of the coarsest counting bisimulation. -/
theorem refine_coarsest (E₀ : Setoid α) : refine ℓ b E₀ (coarsest ℓ b E₀) = coarsest ℓ b E₀ :=
  OrderHom.map_gfp _

/-- **Every post-fixed equivalence lies below the coarsest counting bisimulation.** -/
theorem le_coarsest {E₀ E : Setoid α} (h : E ≤ refine ℓ b E₀ E) : E ≤ coarsest ℓ b E₀ :=
  OrderHom.le_gfp _ h

/-- The coarsest counting bisimulation lies below `E₀`. -/
theorem coarsest_le_initial (E₀ : Setoid α) : coarsest ℓ b E₀ ≤ E₀ :=
  ((le_refine_iff E₀ _).1 (refine_coarsest E₀).ge).1

/-- States related by the coarsest counting bisimulation are twins under it. -/
theorem twins_of_coarsest {E₀ : Setoid α} {x y : α} (h : coarsest ℓ b E₀ x y) :
    Twins ℓ b (coarsest ℓ b E₀) x y :=
  ((le_refine_iff E₀ _).1 (refine_coarsest E₀).ge).2 x y h

/-- The rounds decrease. -/
theorem round_antitone (E₀ : Setoid α) : Antitone (round ℓ b E₀) :=
  (refine ℓ b E₀).monotone.antitone_iterate_of_map_le le_top

/-- The coarsest counting bisimulation lies below every round. -/
theorem coarsest_le_round (E₀ : Setoid α) (n : ℕ) : coarsest ℓ b E₀ ≤ round ℓ b E₀ n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [round, Function.iterate_succ_apply', ← refine_coarsest E₀]
    exact (refine ℓ b E₀).monotone ih

/-- **Image-finite refinement commutes with decreasing infima**: with finitely many options at
every state, states that are twins under every equivalence of a decreasing sequence are twins
under its infimum. -/
theorem iInf_refine_le_refine_iInf [∀ x, Finite (O x)] (E₀ : Setoid α) {E : ℕ → Setoid α}
    (hE : Antitone E) : ⨅ n, refine ℓ b E₀ (E n) ≤ refine ℓ b E₀ (⨅ n, E n) := by
  have hrel : ∀ (F : ℕ → Setoid α) x y, (⨅ n, F n) x y ↔ ∀ n, F n x y := fun F x y => by
    rw [iInf, Setoid.sInf_iff, Set.forall_mem_range]
  intro x y hxy
  have hall := (hrel _ x y).1 hxy
  refine ⟨(hall 0).1, ?_⟩
  choose e he using fun n => (hall n).2
  obtain ⟨e₀, he₀⟩ := Finite.exists_infinite_fiber e
  have hwork : ∀ n o, (b y (e₀ o)).mapDomain (Quotient.mk (E n)) =
      (b x o).mapDomain (Quotient.mk (E n)) := by
    intro n o
    obtain ⟨m, hm, hnm⟩ := Set.Infinite.exists_gt (Set.infinite_coe_iff.1 he₀) n
    replace hnm := hnm.le
    have hm' : e m = e₀ := hm
    have := (he m o).2
    rw [hm'] at this
    rw [Finsupp.mapDomain_quotientMk_of_le (hE hnm), Finsupp.mapDomain_quotientMk_of_le (hE hnm),
      this]
  refine ⟨e₀, fun o => ⟨?_, Finsupp.mapDomain_quotientMk_iInf_eq hE fun n => hwork n o⟩⟩
  obtain ⟨m, hm⟩ := (Set.infinite_coe_iff.1 he₀).nonempty
  have hm' : e m = e₀ := hm
  have := (he m o).1
  rwa [hm'] at this

/-- **Partition refinement in `ω` rounds**: on an image-finite system the coarsest counting
bisimulation below `E₀` is the intersection of the rounds. -/
theorem iInf_round_eq_coarsest [∀ x, Finite (O x)] (E₀ : Setoid α) :
    ⨅ n, round ℓ b E₀ n = coarsest ℓ b E₀ :=
  ((refine ℓ b E₀).gfp_eq_iInf_iterate fun _ ha => le_antisymm
    (le_iInf fun n => (refine ℓ b E₀).monotone (iInf_le _ n))
    (iInf_refine_le_refine_iInf E₀ ha)).symm

end CountingBisimulation
