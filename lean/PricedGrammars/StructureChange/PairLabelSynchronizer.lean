/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.SynchronizedState
public import PricedGrammars.StructureChange.YieldAutomatonInstances

/-!
# The pair-label kept set of a token checker: the span form

A token checker (`TokenChecker`) reads the ordered yield of a derivation. Its *pair-label kept
set* asks of a subtree not only whether its yield is accepted but where it takes the checker: a
kept set of the state synchronizer by the pairs of checker states (`stateSynchronizer`), whose copy
`⟨R, (k, q)⟩` stands for "a subtree of `R` taking the checker from `k` to `q`". A label of a
production `p` at that copy assigns a pair `(kₓ, qₓ)` to every reference `x` of `p`, as it occurs
in the body of `p`; it is kept when the pairs *chain* along the body:
reading the body left to right from `k`, a token steps the checker, a reference occurrence starts
where the reading stands and leaves it at its `qₓ`, and the reading ends at `q`. Because the
checker is deterministic, a run of these labels on a derivation is unique and exists exactly when
the yield takes `k` to `q`. For the sentence checker of a sentence `w` this kept set is the *span
form*: its copies at positions `(i, j)` are the CKY items "`R` spells the words `i + 1, …, j`", its
kept labels the splits of `i, …, j` along a body; dropping the copies whose span crosses a marked
constituent gives the span form with marked constituents.

## Main definitions

* `TokenChecker.ChainsAlong` — pairs of states chaining along body positions.
* `TokenChecker.pairLabelMask` — the pair-label kept set of a checker on a grammar with bodies.
* `TokenChecker.spanForm` — the span form of a sentence: the pair-label kept set of its sentence
  checker; `TokenChecker.SpanKept` — the type of kept sets of its synchronizer.
* `TokenChecker.SpanCrosses`, `TokenChecker.CrossesMark` — a span crossing a mark.
* `TokenChecker.markedSpanForm` — the span form with marked constituents.
* `TokenChecker.prefixFill` — the token word read before a reference in a body.
* `TokenChecker.RespectsFrom`, `TokenChecker.RespectsMarks` — a derivation whose every node's span,
  its yield read as the words of the sentence from its position, crosses no mark.

## Main results

* `TokenChecker.run_pairLabelMask_nonempty_iff` — on a grammar, a derivation has a run
  of the pair-label kept set from `(k, q)` iff the checker, reading its yield from `k`, ends at
  `q`.
* `TokenChecker.run_subsingleton_of_subset_pairLabelMask`,
  `TokenChecker.run_pairLabelMask_subsingleton` — on a grammar, at any kept set inside
  the pair-label kept set, a derivation has at most one run from each pair.
* `TokenChecker.effect_yield_of_run` — such a run from `(k, q)` lies on a derivation whose yield
  takes `k` to `q`.
* `TokenChecker.run_pairLabelMask_start_theory` — the start copies `⟨s, (start, f)⟩`, `f`
  accepting: on a grammar a derivation from `s` has a run from one of them iff the
  checker accepts its yield, and the accepting state together with the run is unique.
* `TokenChecker.run_spanForm_nonempty_iff`, `TokenChecker.run_spanForm_none_nonempty_iff`,
  `TokenChecker.run_spanForm_start_nonempty_iff`, `TokenChecker.run_spanForm_subsingleton` — on a
  grammar, a run of the span form from the positions `(i, j)` exists iff the yield is
  spelt by `w` from `i` and `j = i + |yield|`; from the dead state iff the pair ends dead; from
  `(0, |w|)` iff the yield is `w`; and runs are unique.
* `TokenChecker.exists_span_of_mem_reachSet`, `TokenChecker.card_copies_le_sq_of_subset_spanForm`
  — on a grammar, at any kept set inside the span form (the marked span form
  included, `TokenChecker.markedSpanForm_subset`), from a start copy at positions `(i₀, j₀)` with
  `i₀ ≤ j₀` that derives, every copy of the synchronised grammar sits at positions `(i, j)` with
  `i ≤ j`, so each rule has at most `(|w| + 1)²` copies.
* `TokenChecker.run_markedSpanForm_subsingleton` — marked constituents keep runs unique.
* `TokenChecker.run_markedSpanForm_nonempty_iff` — on a grammar, a derivation from `s`
  has a run of the marked span form from `(0, |w|)` iff it yields `w` and respects the marks;
  `TokenChecker.run_markedSpanForm_some_nonempty_iff` is the same from any positions `(i, j)`.
* `TokenChecker.ChainsAlong.fst_eq_effect_prefixFill` — a chain consistent with the words at the
  references starts every reference where the word read before it takes the start.
* `Skeleton.Body.fill_eq_of_forall_ne` — a body whose other positions fill to the empty word fills
  to the word at the remaining reference.

## Modeling decisions

* **The pair-label synchroniser is the state synchroniser by `K × K`.** Its labels (a pair at
  every reference) and its surcharge (the production's own) are exactly those of
  `stateSynchronizer` at the state type `K × K`, so no new synchroniser is minted: the
  construction is the kept set `pairLabelMask`, and the runs, the synchronised grammar
  (`Synchronizer.atStart`) and the general correspondence (`Synchronizer.runEquiv_theory`) are
  read off the state synchroniser.
* **Each reference occurs once in a body.** A body lists every reference exactly once
  (`Skeleton.Body.nodup_refs`), the `k`-th occurrence of `S` being the reference `⟨S, k⟩`, so a
  pair per reference is a pair per position of the body that is a reference.
* **Chaining is structural over the body's positions**, in the reading order of
  `TokenChecker.bodyEffect`; under pairs at the references consistent with the children's effects it
  ends where the body effect sends the start (`TokenChecker.ChainsAlong.foldr_eq`). The kept set is
  formed with classical decidability.
* **The start.** The synchronised grammar is taken at a start copy. For a checker with several
  accepting states the start copies `⟨s, (start, f)⟩`, `f` accepting, sit below a fresh start, as
  for the constrained grammar; `run_pairLabelMask_start_theory` states what that fresh start
  needs, the pairs (accepting state, run). The sentence checker has one accepting state, so the
  span form's start is the copy at the positions `(0, |w|)`.
* **Respecting the marks** is stated on the derivation: a node starting at position `i` spans
  `(i, i + |yield|)`, and a child starts at `i` plus the length of the word read before it in its
  parent's body (`prefixFill`); the sentence enters only through the run statement.
* **Positions and marks.** The sentence checker's states are `Option (Fin (|w| + 1))`, `some i`
  the position `i` and `none` the dead state. A mark `(a, b)` brackets the words `a + 1, …, b`; a
  span `(i, j)` crosses it when `i < a < j < b` or `a < i < b < j`; a pair with a dead state
  crosses nothing. Marked constituents empty the kept set at every crossing copy.

## Scope

* Nothing here concerns laws, charges, share vectors or pricing. The conditional law given "admits
  a run" at kept sets with unique runs, the posterior over parses, the draw law of the span grammar
  and the probability that a constituent sits at a span are not treated.
* The identification of the derivations of the span grammar with those of the constrained grammar
  of the yield automaton (one derivation set through forgetting) is not stated here.
* The node spans of `RespectsMarks` are read off the yield's positions from `0`, whatever the
  yield; the predicate is meaningful for the derivations yielding `w`, the only ones the marked
  span form's start admits.
* The copy bound `(|w| + 1)²` is for the span form and kept sets inside it; for a general checker
  the bound `|K|²` per rule is `Synchronizer.card_copies_le` at the state type `K × K`, not
  restated. The count of items with `i ≤ j`, `(|w| + 1)(|w| + 2) / 2`, is not stated.

## Tags

token checker, synchroniser, pair label, span, CKY item, marked constituents, partial bracketing
-/

@[expose] public section

namespace PricedGrammars

open Skeleton

namespace TokenChecker

variable {T : Type*} {K : Type} (𝒟 : TokenChecker T K)

/-! ### Chaining pairs of states along a body -/

section Chain

variable {V : Type*} [Fintype V] {G : Skeleton V} {R : V} {p : G.Production R}

/-- **Pairs of states chaining along body positions.** An assignment `c` of a pair of checker
states to every reference chains along the positions `L` from `k` to `q` when, reading `L` left to
right from `k`, a token steps the checker, a reference `x` starts where the reading stands
(`(c x).1`) and leaves it at `(c x).2`, and the reading ends at `q`. -/
def ChainsAlong (c : (Σ S : V, Fin (G.mult R p S)) → K × K) : List (G.BodyItem T p) → K → K → Prop
  | [], k, q => k = q
  | .token a :: L, k, q => ChainsAlong c L (𝒟.step k a) q
  | .ref x :: L, k, q => (c x).1 = k ∧ ChainsAlong c L (c x).2 q

/-- **A chaining assignment reads the effect.** If every reference's pair is consistent with the
reference's effect `e` (`(c x).2 = e x (c x).1`), a chain from `k` to `q` along `L` ends where the
effect of `L` at `e` sends `k`. -/
theorem ChainsAlong.foldr_eq {c : (Σ S : V, Fin (G.mult R p S)) → K × K}
    {e : (Σ S : V, Fin (G.mult R p S)) → K → K} (hc : ∀ x, (c x).2 = e x (c x).1) :
    ∀ {L : List (G.BodyItem T p)} {k q : K}, 𝒟.ChainsAlong c L k q →
      L.foldr (fun it f => f ∘ 𝒟.itemEffect e it) id k = q := by
  intro L
  induction L with
  | nil => intro k q h; exact h
  | cons it L ih =>
    intro k q h
    cases it with
    | token a => exact ih h
    | ref x =>
      obtain ⟨h1, h2⟩ := h
      have := ih h2
      rw [hc x, h1] at this
      exact this

/-- **Chaining assignments are unique on the references they read.** Two assignments consistent with
the same reference effects that both chain along `L` from `k` agree on every reference of `L`. -/
theorem ChainsAlong.eq_of_mem {c c' : (Σ S : V, Fin (G.mult R p S)) → K × K}
    {e : (Σ S : V, Fin (G.mult R p S)) → K → K} (hc : ∀ x, (c x).2 = e x (c x).1)
    (hc' : ∀ x, (c' x).2 = e x (c' x).1) :
    ∀ {L : List (G.BodyItem T p)} {k q q' : K}, 𝒟.ChainsAlong c L k q →
      𝒟.ChainsAlong c' L k q' → ∀ x ∈ L.filterMap BodyItem.ref?, c x = c' x := by
  intro L
  induction L with
  | nil => intro k q q' _ _ x hx; simp at hx
  | cons it L ih =>
    intro k q q' h h' x hx
    cases it with
    | token a => exact ih h h' x (by simpa [BodyItem.ref?] using hx)
    | ref y =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h1', h2'⟩ := h'
      have hy : c y = c' y := Prod.ext (h1.trans h1'.symm) (by rw [hc, hc', h1, h1'])
      simp only [List.filterMap_cons, BodyItem.ref?, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hy
      · rw [hy] at h2
        exact ih h2 h2' x hx

/-- Chaining depends only on the pairs at the references read. -/
theorem chainsAlong_congr {c c' : (Σ S : V, Fin (G.mult R p S)) → K × K} :
    ∀ {L : List (G.BodyItem T p)}, (∀ x ∈ L.filterMap BodyItem.ref?, c x = c' x) →
      ∀ k q : K, 𝒟.ChainsAlong c L k q ↔ 𝒟.ChainsAlong c' L k q := by
  intro L
  induction L with
  | nil => intro _ k q; rfl
  | cons it L ih =>
    intro h k q
    cases it with
    | token a => exact ih (fun x hx => h x (by simpa [BodyItem.ref?] using hx)) _ q
    | ref y =>
      have hy : c y = c' y := h y (by simp [BodyItem.ref?])
      have hL := ih (fun x hx => h x (by simp [BodyItem.ref?, hx]))
      simp only [ChainsAlong, hy, hL]

/-- **A chaining assignment exists** along positions whose references are distinct: from every `k`
some assignment consistent with the reference effects `e` chains along `L` from `k` to where the
effect of `L` sends `k`. -/
theorem exists_chainsAlong (e : (Σ S : V, Fin (G.mult R p S)) → K → K) :
    ∀ {L : List (G.BodyItem T p)}, (L.filterMap BodyItem.ref?).Nodup → ∀ k : K,
      ∃ c : (Σ S : V, Fin (G.mult R p S)) → K × K, (∀ x, (c x).2 = e x (c x).1) ∧
        𝒟.ChainsAlong c L k (L.foldr (fun it f => f ∘ 𝒟.itemEffect e it) id k) := by
  classical
  intro L
  induction L with
  | nil => intro _ k; exact ⟨fun x => (k, e x k), fun _ => rfl, rfl⟩
  | cons it L ih =>
    intro hnd k
    cases it with
    | token a =>
      exact ih (by simpa [List.filterMap_cons, BodyItem.ref?] using hnd) (𝒟.step k a)
    | ref y =>
      simp only [List.filterMap_cons, BodyItem.ref?, List.nodup_cons] at hnd
      obtain ⟨c, hc, h⟩ := ih hnd.2 (e y k)
      refine ⟨Function.update c y (k, e y k), fun x => ?_, ?_⟩
      · by_cases hx : x = y
        · subst hx; simp
        · simp [Function.update_of_ne hx, hc x]
      · refine ⟨by simp, ?_⟩
        simp only [Function.update_self]
        refine (𝒟.chainsAlong_congr (fun x hx => ?_) _ _).2 h
        exact Function.update_of_ne (by rintro rfl; exact hnd.1 hx) _ _

/-- The references in a body are distinct. -/
theorem _root_.PricedGrammars.Skeleton.Body.nodup_refs (b : G.Body T p) :
    (b.items.filterMap BodyItem.ref?).Nodup :=
  b.ordered.imp fun {x y} h hxy => by subst hxy; exact lt_irrefl _ (h rfl)

/-- **The word read before a reference**: along the positions `L`, given a word `g y` for every
reference `y`, the token word read before the first occurrence of the reference `x` (all of `L`
when `x` does not occur). -/
def prefixFill [DecidableEq V] (g : (Σ S : V, Fin (G.mult R p S)) → List T)
    (x : Σ S : V, Fin (G.mult R p S)) : List (G.BodyItem T p) → List T
  | [] => []
  | .token a :: L => a :: prefixFill g x L
  | .ref y :: L => if y = x then [] else g y ++ prefixFill g x L

/-- **A chain reads its references' starts off the prefixes.** If every reference's pair is
consistent with the effect of its word `g`, a chain from `k` along `L` starts every reference of
`L` where the word read before it takes `k`. -/
theorem ChainsAlong.fst_eq_effect_prefixFill [DecidableEq V]
    {c : (Σ S : V, Fin (G.mult R p S)) → K × K} {g : (Σ S : V, Fin (G.mult R p S)) → List T}
    (hc : ∀ x, (c x).2 = 𝒟.effect (g x) (c x).1) :
    ∀ {L : List (G.BodyItem T p)} {k q : K}, 𝒟.ChainsAlong c L k q →
      ∀ x ∈ L.filterMap BodyItem.ref?, (c x).1 = 𝒟.effect (prefixFill g x L) k := by
  intro L
  induction L with
  | nil => intro k q _ x hx; simp at hx
  | cons it L ih =>
    intro k q h x hx
    cases it with
    | token a =>
      rw [prefixFill, effect_cons, Function.comp_apply]
      exact ih h x (by simpa [BodyItem.ref?] using hx)
    | ref y =>
      obtain ⟨h1, h2⟩ := h
      rw [prefixFill]
      split_ifs with hyx
      · subst hyx; exact h1
      · simp only [List.filterMap_cons, BodyItem.ref?, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact (hyx rfl).elim
        · rw [ih h2 x hx, effect_append, Function.comp_apply, ← h1, ← hc]

end Chain

/-! ### The pair-label kept set -/

section PairLabel

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable [Fintype K] [DecidableEq K]

/-- **The pair-label kept set** of the checker on a grammar with bodies `β`, a kept set of the
state synchronizer by the pairs `K × K`. At the copy `⟨R, (k, q)⟩` — "this subtree takes the
checker from `k` to `q`" — the production `p` with the label `c` (a pair of states at every child
reference, as it occurs in the body of `p`) is kept when the pairs chain along
the body of `p` from `k` to `q` (`ChainsAlong`). -/
noncomputable def pairLabelMask (β : G.BodyAssignment T) (x : Σ _ : V, K × K) :
    Finset ((G.stateSynchronizer (K × K)).graph.Production x) :=
  open Classical in
  Finset.univ.filter fun e => 𝒟.ChainsAlong e.2 (β.body e.1).items x.2.1 x.2.2

/-- Membership in the pair-label kept set. -/
@[simp]
theorem mem_pairLabelMask (β : G.BodyAssignment T) (x : Σ _ : V, K × K)
    (e : (G.stateSynchronizer (K × K)).graph.Production x) :
    e ∈ 𝒟.pairLabelMask β x ↔ 𝒟.ChainsAlong e.2 (β.body e.1).items x.2.1 x.2.2 := by
  classical
  simp [pairLabelMask]

variable (β : G.BodyAssignment T)

/-- **A run inside the pair-label kept set reads the effect.** On a grammar, a run of
the state synchronizer by `K × K` at any kept set inside the pair-label kept set, on a derivation
`τ` from the pair `(k, q)`, has `q` the state the yield of `τ` takes `k` to. -/
theorem effect_yield_of_run
    {κ : ∀ x, Finset ((G.stateSynchronizer (K × K)).graph.Production x)}
    (hκ : ∀ x, κ x ⊆ 𝒟.pairLabelMask β x) :
    ∀ {R : V} (τ : G.Derivation R) (kq : K × K),
      (G.stateSynchronizer (K × K)).Run κ R τ kq → 𝒟.effect (β.yield τ) kq.1 = kq.2 := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    rintro ⟨k, q⟩ ⟨c, hc, rs⟩
    have hch := (𝒟.mem_pairLabelMask β _ _).1 (hκ _ hc)
    have hcons : ∀ x, (c x).2 = 𝒟.effect (β.yield (ch x.1 x.2)) (c x).1 :=
      fun x => (ih x.1 x.2 (c x) (rs x.1 x.2)).symm
    have := ChainsAlong.foldr_eq 𝒟 hcons hch
    simp only [BodyAssignment.yield]
    rw [← bodyEffect_effect_fill]
    exact this

/-- **Runs inside the pair-label kept set are unique.** On a grammar, at any kept set
inside the pair-label kept set, a derivation has at most one run from each pair of states: the
checker is deterministic, so from `k` the yield of each subtree fixes where it ends. -/
theorem run_subsingleton_of_subset_pairLabelMask
    {κ : ∀ x, Finset ((G.stateSynchronizer (K × K)).graph.Production x)}
    (hκ : ∀ x, κ x ⊆ 𝒟.pairLabelMask β x) :
    ∀ (R : V) (τ : G.Derivation R) (kq : K × K),
      Subsingleton ((G.stateSynchronizer (K × K)).Run κ R τ kq) := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro kq
    constructor
    rintro ⟨c, hc, rs⟩ ⟨c', hc', rs'⟩
    have hcons : ∀ x, (c x).2 = 𝒟.effect (β.yield (ch x.1 x.2)) (c x).1 :=
      fun x => (𝒟.effect_yield_of_run β hκ _ (c x) (rs x.1 x.2)).symm
    have hcons' : ∀ x, (c' x).2 = 𝒟.effect (β.yield (ch x.1 x.2)) (c' x).1 :=
      fun x => (𝒟.effect_yield_of_run β hκ _ (c' x) (rs' x.1 x.2)).symm
    obtain rfl : c = c' := funext fun x =>
      ChainsAlong.eq_of_mem 𝒟 hcons hcons' ((𝒟.mem_pairLabelMask β _ _).1 (hκ _ hc))
        ((𝒟.mem_pairLabelMask β _ _).1 (hκ _ hc')) x ((β.body p).mem_refs x)
    obtain rfl : rs = rs' := funext fun S => funext fun i => (ih S i _).elim _ _
    rfl

/-- **Runs of the pair-label kept set are unique**, on a grammar. -/
theorem run_pairLabelMask_subsingleton (R : V) (τ : G.Derivation R)
    (kq : K × K) : Subsingleton ((G.stateSynchronizer (K × K)).Run (𝒟.pairLabelMask β) R τ kq) :=
  𝒟.run_subsingleton_of_subset_pairLabelMask β (fun _ => subset_rfl) R τ kq

/-- **A run of the pair-label kept set exists exactly when the yield takes `k` to `q`.** On a
grammar, a derivation `τ` from `R` has a run from the pair `(k, q)` iff the checker,
reading the yield of `τ` from `k`, ends at `q`. -/
theorem run_pairLabelMask_nonempty_iff :
    ∀ {R : V} (τ : G.Derivation R) (k q : K),
      Nonempty ((G.stateSynchronizer (K × K)).Run (𝒟.pairLabelMask β) R τ (k, q)) ↔
        𝒟.effect (β.yield τ) k = q := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro k q
    refine ⟨fun ⟨r⟩ => 𝒟.effect_yield_of_run β (fun _ => subset_rfl) _ (k, q) r,
      fun he => ?_⟩
    obtain ⟨c, hc, hch⟩ := 𝒟.exists_chainsAlong (fun x => 𝒟.effect (β.yield (ch x.1 x.2)))
      (β.body p).nodup_refs k
    have hq : (β.body p).items.foldr
        (fun it f => f ∘ 𝒟.itemEffect (fun x => 𝒟.effect (β.yield (ch x.1 x.2))) it) id k = q := by
      rw [← he]
      simp only [BodyAssignment.yield]
      rw [← bodyEffect_effect_fill]
      rfl
    rw [hq] at hch
    refine ⟨⟨c, (𝒟.mem_pairLabelMask β _ _).2 hch, fun S i => ?_⟩⟩
    exact Classical.choice ((ih S i (c ⟨S, i⟩).1 (c ⟨S, i⟩).2).2 (hc ⟨S, i⟩).symm)

/-- **The start copies: a run exists exactly on the accepted derivations, at one accepting state.**
On a grammar, a derivation from `s` has a run of the pair-label kept set from
`(start, f)` for some accepting state `f` iff the checker accepts its yield, and the pairs
`(f, run)` with `f` accepting form a subsingleton: below a fresh start offering the start copies
`⟨s, (start, f)⟩`, `f` accepting, each accepted derivation has exactly one run. -/
theorem run_pairLabelMask_start_theory {s : V} (τ : G.Derivation s) :
    (Nonempty (Σ f : {f // f ∈ 𝒟.accepting},
        (G.stateSynchronizer (K × K)).Run (𝒟.pairLabelMask β) s τ (𝒟.start, f.1)) ↔
      𝒟.Accepts (β.yield τ)) ∧
    Subsingleton (Σ f : {f // f ∈ 𝒟.accepting},
        (G.stateSynchronizer (K × K)).Run (𝒟.pairLabelMask β) s τ (𝒟.start, f.1)) := by
  refine ⟨⟨fun ⟨⟨f, r⟩⟩ => ?_, fun h => ?_⟩, ⟨?_⟩⟩
  · have := (𝒟.run_pairLabelMask_nonempty_iff β τ _ _).1 ⟨r⟩
    rw [Accepts, this]
    exact f.2
  · obtain ⟨r⟩ := (𝒟.run_pairLabelMask_nonempty_iff β τ 𝒟.start _).2 rfl
    exact ⟨⟨⟨_, h⟩, r⟩⟩
  · rintro ⟨f, r⟩ ⟨f', r'⟩
    obtain rfl : f = f' := Subtype.ext
      (((𝒟.run_pairLabelMask_nonempty_iff β τ _ _).1 ⟨r⟩).symm.trans
        ((𝒟.run_pairLabelMask_nonempty_iff β τ _ _).1 ⟨r'⟩))
    obtain rfl : r = r' := (𝒟.run_pairLabelMask_subsingleton β _ τ _).elim _ _
    rfl

end PairLabel

/-! ### The span form of a sentence; marked constituents -/

section Span

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} [DecidableEq T]
variable (β : G.BodyAssignment T) (w : List T)

/-- **The span form** of the sentence `w`: the pair-label kept set of the sentence checker of `w`.
A copy `⟨R, (some i, some j)⟩` is the item "`R` spells the words `i + 1, …, j` of `w`", and a kept
label at it is a split of the positions `i, …, j` along the body; the copies with the dead state
`none` carry the words spelt nowhere from that position. -/
noncomputable def spanForm
    (x : Σ _ : V, Option (Fin (w.length + 1)) × Option (Fin (w.length + 1))) :
    Finset ((G.stateSynchronizer
      (Option (Fin (w.length + 1)) × Option (Fin (w.length + 1)))).graph.Production x) :=
  (sentenceChecker w).pairLabelMask β x

/-- **Runs of the span form are unique**, on a grammar. -/
theorem run_spanForm_subsingleton (R : V) (τ : G.Derivation R)
    (ij : Option (Fin (w.length + 1)) × Option (Fin (w.length + 1))) :
    Subsingleton ((G.stateSynchronizer _).Run (spanForm β w) R τ ij) :=
  (sentenceChecker w).run_pairLabelMask_subsingleton β R τ ij

/-- **The span form's runs read spans.** On a grammar, a derivation `τ` from `R` has
a run of the span form from the positions `(i, j)` iff its yield is spelt by `w` from position `i`
and `j = i + |yield τ|`: the subtree spells the words `i + 1, …, j`. In particular `i ≤ j`. -/
theorem run_spanForm_nonempty_iff {R : V} (τ : G.Derivation R)
    (i j : Fin (w.length + 1)) :
    Nonempty ((G.stateSynchronizer _).Run (spanForm β w) R τ (some i, some j)) ↔
      β.yield τ <+: w.drop i ∧ (j : ℕ) = i + (β.yield τ).length :=
  ((sentenceChecker w).run_pairLabelMask_nonempty_iff β τ _ _).trans
    (effect_sentenceChecker_some_eq_some_iff w _ i j)

/-- **The dead copies.** On a grammar, a derivation has a run of the span form from a
pair starting at the dead state exactly when the pair ends there too. -/
theorem run_spanForm_none_nonempty_iff {R : V} (τ : G.Derivation R)
    (q : Option (Fin (w.length + 1))) :
    Nonempty ((G.stateSynchronizer _).Run (spanForm β w) R τ (none, q)) ↔ q = none := by
  refine ((sentenceChecker w).run_pairLabelMask_nonempty_iff β τ _ _).trans ?_
  rw [effect_sentenceChecker_none, eq_comm]

/-- **The start copy of the span form.** On a grammar, a derivation `τ` from `s` has a
run of the span form from `(0, n)`, `n = |w|`, exactly when it yields `w`. -/
theorem run_spanForm_start_nonempty_iff {s : V} (τ : G.Derivation s) :
    Nonempty ((G.stateSynchronizer _).Run (spanForm β w) s τ (some 0, some (Fin.last _))) ↔
      β.yield τ = w := by
  refine ((sentenceChecker w).run_pairLabelMask_nonempty_iff β τ _ _).trans ?_
  rw [← sentenceChecker_accepts_iff w (β.yield τ), Accepts]
  simp [sentenceChecker]

omit [DecidableEq V] in
/-- **The dead state absorbs a chain** of the sentence checker: if every reference starting at the
dead state ends there, a chain from the dead state ends there. -/
theorem chainsAlong_sentenceChecker_none
    {R : V} {p : G.Production R}
    {c : (Σ S : V, Fin (G.mult R p S)) → Option (Fin (w.length + 1)) × Option (Fin (w.length + 1))}
    (hc : ∀ x, (c x).1 = none → (c x).2 = none) :
    ∀ {L : List (G.BodyItem T p)} {q : Option (Fin (w.length + 1))},
      (sentenceChecker w).ChainsAlong c L none q → q = none := by
  intro L
  induction L with
  | nil => intro q h; exact h.symm
  | cons it L ih =>
    intro q h
    cases it with
    | token a => exact ih h
    | ref y =>
      obtain ⟨h1, h2⟩ := h
      rw [hc y h1] at h2
      exact ih h2

omit [DecidableEq V] in
/-- A chain of the sentence checker ending at a position passes through positions only: if every
reference starting at the dead state ends there, every reference of a chain ending at a position
ends at a position. -/
theorem chainsAlong_sentenceChecker_ne_none
    {R : V} {p : G.Production R}
    {c : (Σ S : V, Fin (G.mult R p S)) → Option (Fin (w.length + 1)) × Option (Fin (w.length + 1))}
    (hc : ∀ x, (c x).1 = none → (c x).2 = none) :
    ∀ {L : List (G.BodyItem T p)} {k q : Option (Fin (w.length + 1))},
      (sentenceChecker w).ChainsAlong c L k q → q ≠ none →
        ∀ x ∈ L.filterMap BodyItem.ref?, (c x).2 ≠ none := by
  intro L
  induction L with
  | nil => intro k q _ _ x hx; simp at hx
  | cons it L ih =>
    intro k q h hq x hx
    cases it with
    | token a => exact ih h hq x (by simpa [BodyItem.ref?] using hx)
    | ref y =>
      obtain ⟨_, h2⟩ := h
      simp only [List.filterMap_cons, BodyItem.ref?, List.mem_cons] at hx
      rcases hx with rfl | hx
      · intro hn
        rw [hn] at h2
        exact hq (chainsAlong_sentenceChecker_none w hc h2)
      · exact ih h2 hq x hx

/-- The type of the kept sets of the span form's synchronizer for the sentence `w`: one finite set
of productions at every copy, whether or not it lies inside the span form. -/
abbrev SpanKept : Type :=
  ∀ x : Σ _ : V, Option (Fin (w.length + 1)) × Option (Fin (w.length + 1)),
    Finset ((G.stateSynchronizer
      (Option (Fin (w.length + 1)) × Option (Fin (w.length + 1)))).graph.Production x)

/-- **The copies of a span grammar are spans.** On a grammar, at any kept set inside the span form
of `w` (the span form itself, or the span form with marked constituents), every copy of the
synchronised grammar from a start copy that derives within the kept set, at positions `(i₀, j₀)`,
`i₀ ≤ j₀`, sits at positions `(i, j)` with `i ≤ j`: no copy at the dead state survives the
restriction along the kept set. -/
theorem exists_span_of_mem_reachSet {κ : SpanKept (G := G) w}
    (hκ : ∀ x, κ x ⊆ spanForm β w x)
    {x₀ x : Σ _ : V, Option (Fin (w.length + 1)) × Option (Fin (w.length + 1))}
    (h₀ : ∃ i j : Fin (w.length + 1), x₀.2 = (some i, some j) ∧ i ≤ j)
    {hs : (G.stateSynchronizer _).graph.IsMaskProductive κ x₀}
    (hx : x ∈ (G.stateSynchronizer _).graph.keptReachSet κ x₀ hs) :
    ∃ i j : Fin (w.length + 1), x.2 = (some i, some j) ∧ i ≤ j := by
  have heff : ∀ y : Σ _ : V, Option (Fin (w.length + 1)) × Option (Fin (w.length + 1)),
      (G.stateSynchronizer _).graph.IsMaskProductive κ y →
        ∃ τ : G.Derivation y.1, (sentenceChecker w).effect (β.yield τ) y.2.1 = y.2.2 := by
    intro y hy
    obtain ⟨⟨τ, r⟩⟩ := (G.stateSynchronizer _).nonempty_run_of_isMaskProductive κ hy
    exact ⟨τ, (sentenceChecker w).effect_yield_of_run β hκ τ y.2 r⟩
  have hspan : ∀ y : Σ _ : V, Option (Fin (w.length + 1)) × Option (Fin (w.length + 1)),
      (G.stateSynchronizer _).graph.IsMaskProductive κ y → y.2.2 ≠ none →
        ∃ i j : Fin (w.length + 1), y.2 = (some i, some j) ∧ i ≤ j := by
    rintro ⟨S, a, b⟩ hy hb
    obtain ⟨τ, he⟩ := heff _ hy
    cases a with
    | none => exact (hb (he.symm.trans (effect_sentenceChecker_none w _))).elim
    | some i =>
      cases b with
      | none => exact (hb rfl).elim
      | some j =>
        have := ((effect_sentenceChecker_some_eq_some_iff w _ i j).1 he).2
        exact ⟨i, j, rfl, Fin.le_iff_val_le_val.2 (by omega)⟩
  replace hx := ((G.stateSynchronizer _).graph.mem_keptReachSet κ hs).1 hx
  induction hx with
  | refl => exact h₀
  | @step U S _ q hq hm ih =>
    obtain ⟨i, j, hU, -⟩ := ih
    obtain ⟨p, c⟩ := q
    obtain ⟨hκU, hgen⟩ := ((G.stateSynchronizer _).graph.mem_keptProductiveMask κ).1 hq
    have hmS : (Finset.univ.filter fun i : Fin (G.mult U.1 p S.1) => c ⟨S.1, i⟩ = S.2).card ≠ 0 :=
      hm
    obtain ⟨k, hk⟩ := Finset.card_ne_zero.1 hmS
    replace hk := (Finset.mem_filter.1 hk).2
    have hgenS : ∀ y : Σ S : V, Fin (G.mult U.1 p S),
        (G.stateSynchronizer _).graph.IsMaskProductive κ ⟨y.1, c y⟩ := by
      intro y
      refine hgen ⟨y.1, c y⟩ ?_
      have : (Finset.univ.filter fun i : Fin (G.mult U.1 p y.1) => c ⟨y.1, i⟩ = c y).card ≠ 0 :=
        Finset.card_ne_zero.2 ⟨y.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
      exact this
    have hdead : ∀ y, (c y).1 = none → (c y).2 = none := by
      intro y hy
      obtain ⟨τ, he⟩ := heff _ (hgenS y)
      simp only at he
      rw [hy, effect_sentenceChecker_none] at he
      exact he.symm
    have hch := (mem_pairLabelMask _ β _ _).1 (hκ U hκU)
    rw [hU] at hch
    have hne := chainsAlong_sentenceChecker_ne_none w hdead hch (by simp) ⟨S.1, k⟩
      ((β.body p).mem_refs _)
    have hg := hgenS ⟨S.1, k⟩
    rw [hk] at hg hne
    exact hspan S hg hne

/-- **A span grammar has at most `(n + 1)²` copies of each rule**, `n = |w|`: at any kept set inside
the span form of `w`, from a start copy that derives within the kept set, at positions `(i₀, j₀)`,
`i₀ ≤ j₀`, the copies of a rule `R` in the synchronised grammar are among the items `(R, i, j)`. -/
theorem card_copies_le_sq_of_subset_spanForm {κ : SpanKept (G := G) w}
    (hκ : ∀ x, κ x ⊆ spanForm β w x)
    {x₀ : Σ _ : V, Option (Fin (w.length + 1)) × Option (Fin (w.length + 1))}
    (h₀ : ∃ i j : Fin (w.length + 1), x₀.2 = (some i, some j) ∧ i ≤ j)
    (hs : (G.stateSynchronizer _).graph.IsMaskProductive κ x₀) (R : V) :
    Nat.card {y : {x // x ∈ (G.stateSynchronizer _).graph.keptReachSet κ x₀ hs} //
      y.1.1 = R} ≤ (w.length + 1) ^ 2 := by
  classical
  have h := fun y : {y : {x // x ∈
      (G.stateSynchronizer _).graph.keptReachSet κ x₀ hs} //
        y.1.1 = R} => exists_span_of_mem_reachSet β w hκ h₀ y.1.2
  calc _ ≤ Nat.card (Fin (w.length + 1) × Fin (w.length + 1)) := by
        refine Nat.card_le_card_of_injective
          (fun y => (y.1.1.2.1.getD 0, y.1.1.2.2.getD 0)) fun y y' hyy => ?_
        obtain ⟨i, j, e, -⟩ := h y
        obtain ⟨i', j', e', -⟩ := h y'
        obtain ⟨⟨⟨R₁, q₁⟩, h₁⟩, rfl⟩ := y
        obtain ⟨⟨⟨R₂, q₂⟩, h₂⟩, hR⟩ := y'
        simp only at e e' hR hyy
        subst hR e e'
        simp only [Option.getD_some, Prod.mk.injEq] at hyy
        obtain ⟨rfl, rfl⟩ := hyy
        rfl
    _ = (w.length + 1) ^ 2 := by simp [sq]

/-- A span `(i, j)` **crosses** the mark `(a, b)` when the two intervals overlap without either
containing the other: `i < a < j < b` or `a < i < b < j`. -/
def SpanCrosses (m : ℕ × ℕ) (i j : ℕ) : Prop :=
  (i < m.1 ∧ m.1 < j ∧ j < m.2) ∨ (m.1 < i ∧ i < m.2 ∧ m.2 < j)

/-- A copy's pair of positions **crosses one of the marks**; a pair with a dead state crosses
none. -/
def CrossesMark (marks : Finset (ℕ × ℕ)) :
    Option (Fin (w.length + 1)) × Option (Fin (w.length + 1)) → Prop
  | (some i, some j) => ∃ m ∈ marks, SpanCrosses m i j
  | _ => False

/-- **The span form with marked constituents**: the span form with every copy whose span crosses a
mark dropped from the kept set. A mark `(a, b)` brackets the words `a + 1, …, b`, in the positions
of the span form. -/
noncomputable def markedSpanForm (marks : Finset (ℕ × ℕ))
    (x : Σ _ : V, Option (Fin (w.length + 1)) × Option (Fin (w.length + 1))) :
    Finset ((G.stateSynchronizer
      (Option (Fin (w.length + 1)) × Option (Fin (w.length + 1)))).graph.Production x) :=
  open Classical in
  if CrossesMark w marks x.2 then ∅ else spanForm β w x

/-- The marked span form keeps a subset of the span form's productions. -/
theorem markedSpanForm_subset (marks : Finset (ℕ × ℕ))
    (x : Σ _ : V, Option (Fin (w.length + 1)) × Option (Fin (w.length + 1))) :
    markedSpanForm β w marks x ⊆ spanForm β w x := by
  classical
  unfold markedSpanForm
  split_ifs
  · exact Finset.empty_subset _
  · exact subset_rfl

/-- **Marked constituents keep runs unique**, on a grammar. -/
theorem run_markedSpanForm_subsingleton (marks : Finset (ℕ × ℕ)) (R : V)
    (τ : G.Derivation R) (ij : Option (Fin (w.length + 1)) × Option (Fin (w.length + 1))) :
    Subsingleton ((G.stateSynchronizer _).Run (markedSpanForm β w marks) R τ ij) :=
  (sentenceChecker w).run_subsingleton_of_subset_pairLabelMask β
    (markedSpanForm_subset β w marks) R τ ij

/-- Membership in the marked span form: a production is kept at a copy whose span crosses no mark
and is kept by the span form. -/
theorem mem_markedSpanForm (marks : Finset (ℕ × ℕ))
    (x : Σ _ : V, Option (Fin (w.length + 1)) × Option (Fin (w.length + 1)))
    (e : (G.stateSynchronizer
      (Option (Fin (w.length + 1)) × Option (Fin (w.length + 1)))).graph.Production x) :
    e ∈ markedSpanForm β w marks x ↔ ¬ CrossesMark w marks x.2 ∧ e ∈ spanForm β w x := by
  classical
  unfold markedSpanForm
  split_ifs with h <;> simp [h]

/-- **A subtree respects the marks from the position `i`**: reading its yield as the words from
position `i` on, the span `(i, i + |yield|)` of every node crosses no mark, a child starting where
the word read before it in its parent's body ends. -/
def RespectsFrom (marks : Finset (ℕ × ℕ)) : ∀ {R : V}, G.Derivation R → ℕ → Prop
  | _, .node p ch, i =>
      (¬ ∃ m ∈ marks, SpanCrosses m i (i + (β.yield (.node p ch)).length)) ∧
        ∀ S k, RespectsFrom marks (ch S k)
          (i + (prefixFill (fun y => β.yield (ch y.1 y.2)) ⟨S, k⟩ (β.body p).items).length)

/-- **A derivation respects the marks**: every node's span, its yield read as the words of the
sentence from position `0` on, crosses no mark. -/
def RespectsMarks (marks : Finset (ℕ × ℕ)) {R : V} (τ : G.Derivation R) : Prop :=
  RespectsFrom β marks τ 0

/-- **Runs of the marked span form from positions.** On a grammar, a derivation `τ`
has a run of the marked span form from the positions `(i, j)` iff its yield is spelt by `w` from
`i`, `j = i + |yield τ|`, and it respects the marks from `i`. -/
theorem run_markedSpanForm_some_nonempty_iff (marks : Finset (ℕ × ℕ)) :
    ∀ {R : V} (τ : G.Derivation R) (i j : Fin (w.length + 1)),
      Nonempty ((G.stateSynchronizer _).Run (markedSpanForm β w marks) R τ (some i, some j)) ↔
        (β.yield τ <+: w.drop i ∧ (j : ℕ) = i + (β.yield τ).length) ∧
          RespectsFrom β marks τ i := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro i j
    have key : ∀ c : (Σ S : V, Fin (G.mult R p S)) →
        Option (Fin (w.length + 1)) × Option (Fin (w.length + 1)),
        (∀ x, (c x).2 = (sentenceChecker w).effect (β.yield (ch x.1 x.2)) (c x).1) →
        (sentenceChecker w).ChainsAlong c (β.body p).items (some i) (some j) →
        ∀ x, ∃ a b : Fin (w.length + 1), c x = (some a, some b) ∧
          (a : ℕ) = i + (prefixFill (fun y => β.yield (ch y.1 y.2)) x (β.body p).items).length ∧
          (β.yield (ch x.1 x.2) <+: w.drop a ∧ (b : ℕ) = a + (β.yield (ch x.1 x.2)).length) := by
      intro c hc hch x
      have hdead : ∀ y, (c y).1 = none → (c y).2 = none := fun y hy => by
        rw [hc y, hy, effect_sentenceChecker_none]
      have hmem := (β.body p).mem_refs x
      have hb := chainsAlong_sentenceChecker_ne_none w hdead hch (by simp) x hmem
      have ha : (c x).1 ≠ none := fun h => hb (hdead x h)
      obtain ⟨a, ha'⟩ := Option.ne_none_iff_exists'.1 ha
      obtain ⟨b, hb'⟩ := Option.ne_none_iff_exists'.1 hb
      have hpos := ChainsAlong.fst_eq_effect_prefixFill (sentenceChecker w) hc hch x hmem
      rw [ha'] at hpos
      have hsp := hc x
      rw [ha', hb'] at hsp
      refine ⟨a, b, Prod.ext ha' hb', ?_, (effect_sentenceChecker_some_eq_some_iff w _ a b).1
        hsp.symm⟩
      exact ((effect_sentenceChecker_some_eq_some_iff w _ i a).1 hpos.symm).2
    have hyield : ∀ k, (sentenceChecker w).effect (β.yield (.node p ch)) k =
        (β.body p).items.foldr (fun it f => f ∘ (sentenceChecker w).itemEffect
          (fun x => (sentenceChecker w).effect (β.yield (ch x.1 x.2))) it) id k := by
      intro k
      simp only [BodyAssignment.yield]
      rw [← bodyEffect_effect_fill]
      rfl
    constructor
    · rintro ⟨c, hc, rs⟩
      obtain ⟨hcross, hsp⟩ := (mem_markedSpanForm β w marks _ _).1 hc
      have hch := (mem_pairLabelMask _ β _ _).1 hsp
      have hcons : ∀ x, (c x).2 = (sentenceChecker w).effect (β.yield (ch x.1 x.2)) (c x).1 :=
        fun x => ((sentenceChecker w).effect_yield_of_run β
          (markedSpanForm_subset β w marks) _ (c x) (rs x.1 x.2)).symm
      have heff := (sentenceChecker w).effect_yield_of_run β
        (markedSpanForm_subset β w marks) (.node p ch) (some i, some j) ⟨c, hc, rs⟩
      have hspelt := (effect_sentenceChecker_some_eq_some_iff w _ i j).1 heff
      refine ⟨hspelt, ?_, fun S k => ?_⟩
      · rw [← hspelt.2]; exact hcross
      · obtain ⟨a, b, hab, ha, -⟩ := key c hcons hch ⟨S, k⟩
        have r := rs S k
        change (G.stateSynchronizer _).Run _ S (ch S k) (c ⟨S, k⟩) at r
        rw [hab] at r
        rw [← ha]
        exact ((ih S k a b).1 ⟨r⟩).2
    · rintro ⟨hspelt, hcross, hch⟩
      have he : (sentenceChecker w).effect (β.yield (.node p ch)) (some i) = some j :=
        (effect_sentenceChecker_some_eq_some_iff w _ i j).2 hspelt
      obtain ⟨c, hc, hchain⟩ := (sentenceChecker w).exists_chainsAlong
        (fun x => (sentenceChecker w).effect (β.yield (ch x.1 x.2))) (β.body p).nodup_refs
        (some i)
      rw [← hyield, he] at hchain
      refine ⟨⟨c, (mem_markedSpanForm β w marks _ _).2 ⟨?_, (mem_pairLabelMask _ β _ _).2 hchain⟩,
        fun S k => ?_⟩⟩
      · change ¬ ∃ m ∈ marks, SpanCrosses m i j
        rw [hspelt.2]; exact hcross
      · refine Classical.choice ?_
        obtain ⟨a, b, hab, ha, hsp⟩ := key c hc hchain ⟨S, k⟩
        change Nonempty ((G.stateSynchronizer _).Run _ S (ch S k) (c ⟨S, k⟩))
        rw [hab]
        refine (ih S k a b).2 ⟨hsp, ?_⟩
        rw [ha]
        exact hch S k

/-- **Marked constituents: the start.** On a grammar, a derivation `τ` from `s` has a
run of the marked span form from the positions `(0, |w|)` iff it yields `w` and respects the
marks. -/
theorem run_markedSpanForm_nonempty_iff (marks : Finset (ℕ × ℕ)) {s : V}
    (τ : G.Derivation s) :
    Nonempty ((G.stateSynchronizer _).Run (markedSpanForm β w marks) s τ
        (some 0, some (Fin.last _))) ↔
      β.yield τ = w ∧ RespectsMarks β marks τ := by
  rw [run_markedSpanForm_some_nonempty_iff β w marks τ 0 (Fin.last _)]
  simp only [Fin.val_zero, List.drop_zero, Fin.val_last, zero_add, RespectsMarks]
  constructor
  · rintro ⟨⟨hp, hl⟩, hr⟩
    exact ⟨hp.eq_of_length hl.symm, hr⟩
  · rintro ⟨rfl, hr⟩
    exact ⟨⟨List.prefix_refl _, rfl⟩, hr⟩

end Span

end TokenChecker

/-- **Filling a body whose other positions fill to the empty word**: if every position other than
the reference `a` fills to the empty word, the filled body is the word standing at `a`. -/
theorem Skeleton.Body.fill_eq_of_forall_ne {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {T : Type*} {R : V} {p : G.Production R} (b : G.Body T p)
    (f : (S : V) → Fin (G.mult R p S) → List T) (a : (S : V) × Fin (G.mult R p S))
    (hrest : ∀ x ∈ b.items, x ≠ PricedGrammars.Skeleton.BodyItem.ref a →
      PricedGrammars.Skeleton.BodyItem.fill f x = []) :
    b.fill f = f a.fst a.snd := by
  have key : ∀ L : List (G.BodyItem T p), (L.filterMap BodyItem.ref?).Nodup →
      a ∈ L.filterMap BodyItem.ref? → (∀ x ∈ L, x ≠ BodyItem.ref a → x.fill f = []) →
      L.flatMap (BodyItem.fill f) = f a.1 a.2 := by
    intro L
    induction L with
    | nil => intro _ ha; simp at ha
    | cons x L ih =>
      intro hnd ha hr
      cases x with
      | token t =>
        exact absurd (hr _ List.mem_cons_self (by simp)) (by simp [BodyItem.fill])
      | ref y =>
        simp only [List.filterMap_cons, BodyItem.ref?, List.nodup_cons, List.mem_cons] at hnd ha
        rw [List.flatMap_cons]
        by_cases hya : y = a
        · subst hya
          have hnil : L.flatMap (BodyItem.fill f) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro z hz
            refine hr z (List.mem_cons_of_mem _ hz) fun hza => hnd.1 ?_
            exact List.mem_filterMap.2 ⟨z, hz, by rw [hza]; rfl⟩
          rw [hnil, List.append_nil]
          rfl
        · have h1 : (BodyItem.ref y : G.BodyItem T p).fill f = [] :=
            hr _ List.mem_cons_self fun h => hya (BodyItem.ref.inj h)
          rw [h1, List.nil_append]
          exact ih hnd.2 (ha.resolve_left (Ne.symm hya)) fun z hz =>
            hr z (List.mem_cons_of_mem _ hz)
  exact key b.items b.nodup_refs (b.mem_refs a) hrest

end PricedGrammars
