/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.SynchronizedState

/-!
# Determinisation of a nondeterministic tree automaton by the subset construction

A nondeterministic bottom-up tree automaton over the productions of a grammar `G`, with finite
states `Q`, is given by a kept set `κ` of the state synchronizer by `Q` (its transitions: at the
copy `⟨R, q⟩`, the productions `⟨p, c⟩` it allows, `c` naming a state for every reference) and a
finite set `F` of accepting states. A derivation is accepted when it carries a run from some state
of `F`. The subset construction turns it into a deterministic tree automaton on the sets of states:
the state of a node is the set of states `q` for which some state tuple `c` drawn from the
children's sets has `⟨p, c⟩` kept at `⟨R, q⟩`, and a set is accepting when it meets `F`. This
automaton evaluates every derivation of `G` to the set of states carrying a run, and
accepts exactly the derivations on which some accepting state carries a run.

## Main definitions

* `Skeleton.subsetAutomaton` — the subset automaton of a kept set `κ` and accepting states
  `F`, a tree automaton on `Finset Q`.

## Main results

* `Skeleton.evalState_subsetAutomaton` — on `G`, the subset automaton evaluates
  every derivation from every rule to the set of states from which a run of `κ` exists.
* `Skeleton.isAcceptedBy_subsetAutomaton_iff` — on `G`, a derivation is accepted
  by the subset automaton iff some state of `F` carries a run of `κ` on it.
* `Skeleton.subsetAutomaton_theory` — the two together: on `G`, every set of
  derivations accepted by a nondeterministic automaton (a kept set of the state synchronizer and
  accepting states) is the accepted set of a tree automaton on `Finset Q`, which evaluates every
  derivation to the set of states carrying a run.

## Modeling decisions

* **Nondeterministic automata are kept sets.** The transitions of a nondeterministic bottom-up
  automaton are read as a kept set of the state synchronizer by `Q`, and its runs as the
  synchronizer's runs (`Synchronizer.Run`); the subset automaton is an ordinary `TreeAutomaton`, so
  every result about constraint automata applies to it.
* **Classical decidability.** Membership of a state in the subset step and the existence of a run
  are decided classically; the sets are read, not computed.

## Scope

* The number of states of the subset automaton is `2 ^ |Q|`; nothing here bounds it more tightly
  or minimises the automaton.
* Nothing here concerns laws, pricing or size-weighted totals.

## Tags

tree automaton, nondeterministic automaton, subset construction, determinisation, run
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q]

open scoped Classical in
/-- **The subset automaton** of a nondeterministic tree automaton with transitions the kept set `κ`
of the state synchronizer by `Q` and accepting states `F`: its states are the sets of states; the
state of a node by `p` from the children's sets `C` is the set of states `q` admitting a state
tuple `c` with `c x ∈ C x` at every reference and `⟨p, c⟩` kept at `⟨R, q⟩`; a set is accepting
when it meets `F`. -/
noncomputable def subsetAutomaton (κ : ∀ x, Finset ((G.stateSynchronizer Q).graph.Production x))
    (F : Finset Q) : G.TreeAutomaton (Finset Q) where
  step R p C := Finset.univ.filter fun q =>
    ∃ c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p,
      (∀ x, c x ∈ C x) ∧ (⟨p, c⟩ : (G.stateSynchronizer Q).graph.Production ⟨R, q⟩) ∈ κ ⟨R, q⟩
  accepting := Finset.univ.filter fun C => ∃ q ∈ F, q ∈ C

open scoped Classical in
/-- **The subset automaton evaluates to the states carrying a run.** On `G`, the subset
automaton of `κ` evaluates every derivation to the set of states from which `κ` has a run on it. -/
theorem evalState_subsetAutomaton
    (κ : ∀ x, Finset ((G.stateSynchronizer Q).graph.Production x)) (F : Finset Q) :
    ∀ {R : V} (τ : G.Derivation R),
      (subsetAutomaton κ F).evalState τ =
        some (Finset.univ.filter fun q => Nonempty ((G.stateSynchronizer Q).Run κ R τ q)) := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    have hs : ∀ y : Σ S : V, Fin (G.mult R p S),
        ((subsetAutomaton κ F).evalState (ch y.1 y.2)).isSome := fun y => by
      rw [ih y.1 y.2]; rfl
    have hg : ∀ y : Σ S : V, Fin (G.mult R p S), ∀ q : Q,
        q ∈ ((subsetAutomaton κ F).evalState (ch y.1 y.2)).get (hs y) ↔
          Nonempty ((G.stateSynchronizer Q).Run κ y.1 (ch y.1 y.2) q) := fun y q => by
      rw [Option.some_inj.1 ((Option.some_get _).trans (ih y.1 y.2))]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [TreeAutomaton.evalState, dif_pos hs]
    congr 1
    ext q
    simp only [subsetAutomaton, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, hk⟩
      exact ⟨⟨c, hk, fun S i => Classical.choice ((hg ⟨S, i⟩ _).1 (hc ⟨S, i⟩))⟩⟩
    · rintro ⟨⟨c, hk, rs⟩⟩
      exact ⟨c, fun y => (hg y _).2 ⟨rs y.1 y.2⟩, hk⟩

open scoped Classical in
/-- **The subset automaton accepts exactly the derivations with an accepting run.** A derivation of
`G` is accepted by the subset automaton of `κ` and `F` iff some state of `F` carries a
run of `κ` on it. -/
theorem isAcceptedBy_subsetAutomaton_iff
    (κ : ∀ x, Finset ((G.stateSynchronizer Q).graph.Production x)) (F : Finset Q) {R : V}
    (τ : G.Derivation R) :
    (subsetAutomaton κ F).IsAcceptedBy τ ↔
      ∃ q ∈ F, Nonempty ((G.stateSynchronizer Q).Run κ R τ q) := by
  simp only [TreeAutomaton.IsAcceptedBy, evalState_subsetAutomaton κ F τ, Option.some_inj,
    exists_eq_right']
  simp [subsetAutomaton]

open scoped Classical in
/-- **Determinisation by the subset construction.** On `G`, for every nondeterministic
automaton with transitions the kept set `κ` of the state synchronizer by `Q` and accepting states
`F`, some tree automaton on `Finset Q` evaluates every derivation from every rule to the set of
states carrying a run of `κ`, and accepts exactly the derivations on which some state of `F` carries
a run. -/
theorem subsetAutomaton_theory
    (κ : ∀ x, Finset ((G.stateSynchronizer Q).graph.Production x)) (F : Finset Q) :
    ∃ 𝒜 : G.TreeAutomaton (Finset Q),
      ∀ (R : V) (τ : G.Derivation R),
        𝒜.evalState τ =
          some (Finset.univ.filter fun q => Nonempty ((G.stateSynchronizer Q).Run κ R τ q)) ∧
        (𝒜.IsAcceptedBy τ ↔ ∃ q ∈ F, Nonempty ((G.stateSynchronizer Q).Run κ R τ q)) :=
  ⟨subsetAutomaton κ F, fun _ τ =>
    ⟨evalState_subsetAutomaton κ F τ, isAcceptedBy_subsetAutomaton_iff κ F τ⟩⟩

end Skeleton

end PricedGrammars
