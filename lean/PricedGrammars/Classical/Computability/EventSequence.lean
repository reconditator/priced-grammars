/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
import Mathlib.Order.Lattice.Nat
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Classical.Computability.PrimrecElementary

/-!
# Second- and third-level predicates as events of computable sequences

A computable sequence of truth values `ev 0, ev 1, …` has an *event* at `t` where `ev t` is true.
"Infinitely many events" is a `Π⁰₂` condition on the sequence, and every `Π⁰₂` predicate on a coded
type has this form: a machine watches the first `m` of the recursively enumerable conditions and
marks an event at the step at which all `m` are confirmed for the first time. One level up, every
`Π⁰₃` predicate is "every one of countably many sequences has finitely many events". A chain that
reads such a sequence stage by stage then carries every question of the level.

## Main results

* `ArithmeticalHierarchy.IsPi.exists_events` — every `Π⁰₂` predicate `p` has a computable family
  of event sequences with `p a` exactly where the sequence of `a` has infinitely many events.
* `ArithmeticalHierarchy.exists_events_infinite_iff_forall_eval_dom` — over the codes of programs,
  one computable family with infinitely many events exactly where the program halts on every input.
* `ArithmeticalHierarchy.isPiComplete_of_iff_infinite`,
  `ArithmeticalHierarchy.isSigmaComplete_of_iff_finite` — a question that such a family answers is
  complete at its level.
* `ArithmeticalHierarchy.exists_isPiComplete_forall_finite_events` — over the codes, one computable
  double family for which "every sequence has finitely many events" is `Π⁰₃`-complete.

## Modeling decisions

* **An event sequence is a computable function to `Bool`** in the parameter and the stage, so that
  the set of event stages is decidable at every parameter; its being infinite is the question.

## Scope

* Levels two and three. No normal form is given at higher levels.

## Tags

arithmetical hierarchy, event sequence, normal form, infinitely often
-/

@[expose] public section

open Nat.Partrec Encodable

namespace ArithmeticalHierarchy

variable {α : Type*} [Primcodable α]

/-- **Every `Π⁰₂` predicate is "infinitely many events"** of a computable family of event
sequences. -/
theorem IsPi.exists_events {p : α → Prop} (h : IsPi 2 p) :
    ∃ ev : α → ℕ → Bool, Computable₂ ev ∧ ∀ a, p a ↔ {t | ev a t = true}.Infinite := by
  obtain ⟨r, hr, hp⟩ := isPi_succ_iff.1 h
  obtain ⟨f, hf, hfr⟩ := rePred_iff_exists_computable₂.1 (isSigma_one_iff.1 hr)
  -- `A a (m, k)`: the first `m` conditions are all confirmed within `k` steps
  let A : α → ℕ × ℕ → Bool := fun a x ↦
    (List.range x.1).all fun n ↦ (List.range (x.2 + 1)).any fun j ↦ f (a, n) j
  have hB : Computable₂ fun (w : (α × (ℕ × ℕ)) × ℕ) (j : ℕ) ↦ f (w.1.1, w.2) j :=
    (hf.comp (((Computable.fst.comp Computable.fst).comp Computable.fst).pair
      (Computable.snd.comp Computable.fst)) Computable.snd).to₂
  have hR : Computable fun w : (α × (ℕ × ℕ)) × ℕ ↦ List.range (w.1.2.2 + 1) :=
    Primrec.list_range.to_comp.comp (Computable.succ.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have hC : Computable₂ fun (y : α × (ℕ × ℕ)) (n : ℕ) ↦
      (List.range (y.2.2 + 1)).any fun j ↦ f (y.1, n) j := (Computable.list_any hR hB).to₂
  have hA : Computable₂ A := (Computable.list_all (f := fun y : α × (ℕ × ℕ) ↦ List.range y.2.1)
    (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.snd)) hC).to₂
  have A_iff : ∀ a m k, A a (m, k) = true ↔ ∀ n < m, ∃ j ≤ k, f (a, n) j = true := by
    intro a m k
    simp [A, List.all_eq_true, List.any_eq_true]
  have A_mono : ∀ a m k k', k ≤ k' → A a (m, k) = true → A a (m, k') = true := by
    intro a m k k' hk hA
    rw [A_iff] at hA ⊢
    intro n hn
    obtain ⟨j, hj, hf⟩ := hA n hn
    exact ⟨j, hj.trans hk, hf⟩
  -- the event at `(m, k)`: `k` is the first step count confirming the first `m` conditions
  refine ⟨fun a t ↦ A a t.unpair && (decide (t.unpair.2 = 0) ||
    !A a (t.unpair.1, t.unpair.2 - 1)), ?_, fun a ↦ ?_⟩
  · have hu : Computable fun x : α × ℕ ↦ x.2.unpair := Computable.unpair.comp Computable.snd
    exact (Primrec.and.to_comp.comp (hA.comp Computable.fst hu) (Primrec.or.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp hu) (Computable.const 0))
      (Primrec.not.to_comp.comp (hA.comp Computable.fst ((Computable.fst.comp hu).pair
        (Primrec.pred.to_comp.comp (Computable.snd.comp hu))))))).to₂
  rw [hp]
  have ev_iff : ∀ m k, (A a (m, k) && (decide (k = 0) || !A a (m, k - 1))) = true ↔
      A a (m, k) = true ∧ ∀ j < k, A a (m, j) ≠ true := by
    intro m k
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      ne_eq, Bool.not_eq_true]
    refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ?_⟩
    · rintro (h | h) j hj
      · omega
      · by_contra hc
        have := A_mono a m j (k - 1) (by omega) (by simpa using hc)
        simp_all
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · exact Or.inl hk
      · exact Or.inr (h _ (by omega))
  constructor
  · intro h
    have hex : ∀ m, ∃ k, A a (m, k) = true := by
      intro m
      choose j hj using fun n ↦ (hfr (a, n)).1 (h n)
      refine ⟨(Finset.range m).sup j, (A_iff ..).2 fun n hn ↦
        ⟨j n, Finset.le_sup (f := j) (Finset.mem_range.2 hn), hj n⟩⟩
    classical
    refine Set.infinite_of_injective_forall_mem (f := fun m ↦ Nat.pair m (Nat.find (hex m)))
      (fun m m' e ↦ (Nat.pair_eq_pair.1 e).1) fun m ↦ ?_
    have := (ev_iff m (Nat.find (hex m))).2 ⟨Nat.find_spec (hex m), fun j hj ↦ Nat.find_min _ hj⟩
    simpa using this
  · intro h n
    have hinj : Set.InjOn (fun t : ℕ ↦ t.unpair.1) {t | (A a t.unpair &&
        (decide (t.unpair.2 = 0) || !A a (t.unpair.1, t.unpair.2 - 1))) = true} := by
      intro t ht t' ht' e
      have h1 := (ev_iff t.unpair.1 t.unpair.2).1 ht
      have h2 := (ev_iff t'.unpair.1 t'.unpair.2).1 ht'
      simp only at e
      rw [← e] at h2
      have : t.unpair.2 = t'.unpair.2 := by
        rcases lt_trichotomy t.unpair.2 t'.unpair.2 with hl | hl | hl
        · exact absurd h1.1 (h2.2 _ hl)
        · exact hl
        · exact absurd h2.1 (h1.2 _ hl)
      rw [← Nat.pair_unpair t, ← Nat.pair_unpair t', e, this]
    obtain ⟨m, ⟨t, ht, rfl⟩, hm⟩ := (h.image hinj).exists_gt n
    have h1 := ((ev_iff t.unpair.1 t.unpair.2).1 ht).1
    obtain ⟨j, -, hj⟩ := (A_iff ..).1 h1 n hm
    exact (hfr (a, n)).2 ⟨j, hj⟩

/-- **One computable family over the codes**: infinitely many events exactly where the program halts
on every input. -/
theorem exists_events_infinite_iff_forall_eval_dom : ∃ ev : Code → ℕ → Bool, Computable₂ ev ∧
    ∀ c, {t | ev c t = true}.Infinite ↔ ∀ k, (c.eval k).Dom := by
  obtain ⟨ev, hev, he⟩ := isPiComplete_forall_eval_dom.1.exists_events
  exact ⟨ev, hev, fun c ↦ (he c).symm⟩

/-- For event sequences over the codes of programs with infinitely many events exactly where the
program halts on every input, a question on codes answered "yes" exactly at infinitely many events
is `Π⁰₂`-complete. -/
theorem isPiComplete_of_iff_infinite {ev : Code → ℕ → Bool}
    (he : ∀ c, {t | ev c t = true}.Infinite ↔ ∀ k, (c.eval k).Dom) {p : Code → Prop}
    (hp : ∀ c, p c ↔ {t | ev c t = true}.Infinite) : IsPiComplete 2 p :=
  isPiComplete_forall_eval_dom.of_eq fun c ↦ ((hp c).trans (he c)).symm

/-- For event sequences over the codes of programs with infinitely many events exactly where the
program halts on every input, a question on codes answered "yes" exactly at finitely many events is
`Σ⁰₂`-complete. -/
theorem isSigmaComplete_of_iff_finite {ev : Code → ℕ → Bool}
    (he : ∀ c, {t | ev c t = true}.Infinite ↔ ∀ k, (c.eval k).Dom) {p : Code → Prop}
    (hp : ∀ c, p c ↔ {t | ev c t = true}.Finite) : IsSigmaComplete 2 p :=
  isPiComplete_forall_eval_dom.not.of_eq fun c ↦ by rw [hp, ← he, Set.not_infinite]

/-- **One computable double family over the codes**: "every sequence of the row has finitely many
events" is `Π⁰₃`-complete. -/
theorem exists_isPiComplete_forall_finite_events : ∃ ev : Code × ℕ → ℕ → Bool, Computable₂ ev ∧
    IsPiComplete 3 fun c ↦ ∀ n, {t | ev (c, n) t = true}.Finite := by
  obtain ⟨p, hp⟩ := exists_isSigmaComplete_code 2
  obtain ⟨r, hr, h⟩ := isPi_succ_iff.1 hp.not.1
  obtain ⟨ev, hev, he⟩ := IsPi.exists_events (isPi_not_iff.2 hr)
  refine ⟨ev, hev, hp.not.of_eq fun c ↦ (h c).trans (forall_congr' fun n ↦ ?_)⟩
  rw [← not_iff_not, Set.not_finite]
  exact he (c, n)

end ArithmeticalHierarchy
