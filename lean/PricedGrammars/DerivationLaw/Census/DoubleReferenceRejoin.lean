/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.RuleStrataLogRate
public import PricedGrammars.Skeleton.ReturnGraftClosure
import PricedGrammars.DerivationLaw.Census.ComponentStrataTransfer
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.Skeleton.FragmentCut

/-!
# A component re-entered twice by one production, and the growth rate of its rules

A cyclic component of the dependency graph is **re-entered twice** when some production of some
rule of the component carries two distinct child occurrences whose rules lie in the component. This
file turns that single combinatorial fact into a rejoining partial derivation at *every* rule of the
component, and hence into convergence of the normalised logarithms of the graded sums along the
occupied residues.

The construction is a two-step assembly. From the doubly re-entering production: apply it, put a
completed run from the first of the two re-entered rules back to the chosen rule at the first
occurrence, a completed run from the second back at the second occurrence, and a complete derivation
at every other reference. That is a partial derivation from the production's rule carrying two
distinct holes at the chosen rule, with no other hole. Then prepend the productions of a reference
path from the chosen rule to the production's rule, one at a time, finishing every other reference
off: the two holes are carried along, and the root walks back to the chosen rule.

Nothing in the assembly reads how many references a production carries beyond the two named ones, so
a component re-entered twice may branch arbitrarily, inside itself and into the components below.

## Main definitions

* `Skeleton.TwoHole` — a partial derivation from one rule carrying two distinct distinguished
  holes at another, with no other hole; `Skeleton.TwoHole.toRejoin` — such a thing read from its own
  rule is a rejoining fragment.
* `Skeleton.EntersTwice` — a set of rules is re-entered twice by a production of one of its
  rules.

## Main results

* `Skeleton.TwoHole.exists_cons` — **prepending one production** to a rejoining partial
  derivation, with every other reference finished off.
* `Skeleton.TwoHole.exists_of_production` — **the base**: a production with two distinct child
  occurrences and a completed run from each of the two rules back to the chosen rule.
* `Skeleton.exists_rejoin_of_entersTwice` — **a component re-entered twice carries a rejoining
  fragment at every one of its rules.**
* `Skeleton.strataLogRate_of_entersTwice` — the two-sided `o(n)` statement at every rule of
  such a component, at every nonnegative order where the growth rate there is finite.
* `Skeleton.strataConvergeAlong_of_entersTwice` — **the conclusion**: at a nonnegative order where
  the growth rate from the start is finite, convergence of the normalised logarithms of the graded
  sums from a start along the occupied residues of a rule of such a component, whenever the
  component realises the growth rate from the start.

## Modeling decisions

* **Pricing coordinates.** The construction is pure combinatorics of derivations; the only
  statements that mention a law read the caller's rows, whose sole hypothesis is strict positivity.
  No row is edited and no family of laws is indexed by the order.
* **Two distinct child occurrences, not two distinct rules.** "Re-entered twice" counts occurrences
  with multiplicity: one production may reference one and the same rule of the component twice, and
  that is enough. The two occurrences are compared as elements of the production's occurrence type.
* **Every rule of the component, not a chosen one.** Strong connectivity inside the component
  supplies a reference path from any rule of the component to the production's rule and back from
  the two re-entered rules, so the rejoining fragment is built at whichever rule the caller names.
* **Finishing off asks for a complete derivation at every rule.** The unnamed references of every
  production used are filled with complete derivations, which a productive skeleton supplies; the
  size of the result counts their nodes, as the size of a fragment does.
* **The prepending is an induction on the reference path.** The path is a chain of the
  in-component step relation, and the induction is from its head, so each step prepends one
  production to the partial derivation already built.

## Scope

Not proved here: anything about a component that is *not* re-entered twice — where every production
of every rule of the component carries at most one reference back into it; in particular, that no
rejoining partial derivation exists there is not stated in the library; that the two cases are
exhaustive (they are, by excluded middle, but no statement here uses it); that the growth rate at a
rule of the component is the growth rate from the start, which is a hypothesis. No witness
grammar is built.

## Tags

cyclic component, branching production, derivation fragment, hole, growth rate
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open Condensation BlockLift

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### A partial derivation with two holes at one rule -/

/-- **A rejoining partial derivation read from any rule**: a fragment rooted at `S` carrying two
distinct distinguished holes at `R` and no other hole — so every subtree hanging off it is already a
complete derivation. -/
structure TwoHole (G : Skeleton V) (S R : V) where
  /-- The fragment. -/
  toFragment : Fragment G S
  /-- The first distinguished hole, at the named rule. -/
  left : toFragment.Hole R
  /-- The second distinguished hole, at the named rule. -/
  right : toFragment.Hole R
  /-- The two distinguished holes are distinct. -/
  left_ne_right : left ≠ right
  /-- There is no other hole. -/
  holes_eq_left_or_right : ∀ (T : V) (t : toFragment.Hole T),
    (⟨T, t⟩ : Σ T, toFragment.Hole T) ≠ ⟨R, left⟩ →
    (⟨T, t⟩ : Σ T, toFragment.Hole T) ≠ ⟨R, right⟩ → False

/-- **A rejoining partial derivation read from its own rule is a rejoining fragment.** -/
def TwoHole.toRejoin {R : V} (θ : G.TwoHole R R) : G.Rejoin R where
  toFragment := θ.toFragment
  left := θ.left
  right := θ.right
  left_ne_right := θ.left_ne_right
  holes_eq_left_or_right := θ.holes_eq_left_or_right

/-- **Prepending one production.** A production of `S` with a named reference to `T`, a rejoining
partial derivation at `T` targeting `R`, and a complete derivation at every rule to finish the other
references off with, give a rejoining partial derivation at `S` targeting `R`. -/
theorem TwoHole.exists_cons (w : ∀ U : V, G.Derivation U) {S T R : V} (q : G.Production S)
    (k : Fin (G.mult S q T)) (θ : G.TwoHole T R) : Nonempty (G.TwoHole S R) := by
  classical
  obtain ⟨βT, uL, uR, hne, honly⟩ := θ
  obtain ⟨F, hFk, hFother⟩ :
      ∃ F : ∀ U, Fin (G.mult S q U) → Fragment G U,
        F T k = βT ∧
        ∀ (U : V) (l : Fin (G.mult S q U)),
          (⟨U, l⟩ : Σ W, Fin (G.mult S q W)) ≠ ⟨T, k⟩ → (F U l).IsFinished :=
    ⟨replaceChild (fun U _ => Fragment.ofDeriv (w U)) k βT,
      replaceChild_self _ k βT, fun U l h => by
        rw [replaceChild_of_ne _ k βT h]
        exact Fragment.isFinished_ofDeriv (w U)⟩
  subst hFk
  refine ⟨⟨Fragment.node q F, ⟨T, k, uL⟩, ⟨T, k, uR⟩, ?_, ?_⟩⟩
  · intro h
    exact hne (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
  · rintro U ⟨U', l, a⟩ h1 h2
    by_cases hUl : (⟨U', l⟩ : Σ W, Fin (G.mult S q W)) = ⟨T, k⟩
    · have hU : U' = T := congrArg Sigma.fst hUl
      subst hU
      have hl : l = k := eq_of_heq (Sigma.mk.inj hUl).2
      subst hl
      refine honly U a (fun hEq => h1 ?_) (fun hEq => h2 ?_)
      · exact congrArg (fun z : Σ W : V, (F U' l).Hole W =>
          (⟨z.1, ⟨U', l, z.2⟩⟩ : Σ W : V, (Fragment.node q F).Hole W)) hEq
      · exact congrArg (fun z : Σ W : V, (F U' l).Hole W =>
          (⟨z.1, ⟨U', l, z.2⟩⟩ : Σ W : V, (Fragment.node q F).Hole W)) hEq
    · exact (hFother U' l hUl U a).elim

/-- **The base of the assembly.** A production with two distinct child occurrences, a completed run
from the rule of the first back to `R` and one from the rule of the second back to `R`, and a
complete derivation at every rule to finish the other references off with, give a rejoining partial
derivation at the production's rule targeting `R`. -/
theorem TwoHole.exists_of_production (w : ∀ U : V, G.Derivation U) {C : Finset V} {X R Y Z : V}
    (q : G.Production X) (i : Fin (G.mult X q Y)) (j : Fin (G.mult X q Z))
    (hij : (⟨Y, i⟩ : Σ W, Fin (G.mult X q W)) ≠ ⟨Z, j⟩)
    (mY : G.CompletedRun C Y R) (mZ : G.CompletedRun C Z R) : Nonempty (G.TwoHole X R) := by
  classical
  obtain ⟨βY, uY, honlyY, -⟩ := mY
  obtain ⟨βZ, uZ, honlyZ, -⟩ := mZ
  obtain ⟨F, hFY, hFZ, hFother⟩ :
      ∃ F : ∀ U, Fin (G.mult X q U) → Fragment G U,
        F Y i = βY ∧ F Z j = βZ ∧
        ∀ (U : V) (l : Fin (G.mult X q U)),
          (⟨U, l⟩ : Σ W, Fin (G.mult X q W)) ≠ ⟨Y, i⟩ →
          (⟨U, l⟩ : Σ W, Fin (G.mult X q W)) ≠ ⟨Z, j⟩ → (F U l).IsFinished :=
    ⟨replaceChild (replaceChild (fun U _ => Fragment.ofDeriv (w U)) i βY) j βZ,
      by rw [replaceChild_of_ne _ j βZ hij, replaceChild_self],
      replaceChild_self _ j βZ, fun U l h1 h2 => by
        rw [replaceChild_of_ne _ j βZ h2, replaceChild_of_ne _ i βY h1]
        exact Fragment.isFinished_ofDeriv (w U)⟩
  subst hFY
  subst hFZ
  refine ⟨⟨Fragment.node q F, ⟨Y, i, uY⟩, ⟨Z, j, uZ⟩, ?_, ?_⟩⟩
  · intro h
    refine hij ?_
    have hYZ : Y = Z := congrArg Sigma.fst h
    subst hYZ
    have hpair : (⟨i, uY⟩ : Σ l : Fin (G.mult X q Y), (F Y l).Hole R) = ⟨j, uZ⟩ :=
      eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (fun l : Fin (G.mult X q Y) => (⟨Y, l⟩ : Σ W, Fin (G.mult X q W)))
      (congrArg Sigma.fst hpair)
  · rintro U ⟨U', l, a⟩ h1 h2
    by_cases hY : (⟨U', l⟩ : Σ W, Fin (G.mult X q W)) = ⟨Y, i⟩
    · have hU : U' = Y := congrArg Sigma.fst hY
      subst hU
      have hl : l = i := eq_of_heq (Sigma.mk.inj hY).2
      subst hl
      refine honlyY U a (fun hEq => h1 ?_)
      exact congrArg (fun z : Σ W : V, (F U' l).Hole W =>
        (⟨z.1, ⟨U', l, z.2⟩⟩ : Σ W : V, (Fragment.node q F).Hole W)) hEq
    · by_cases hZ : (⟨U', l⟩ : Σ W, Fin (G.mult X q W)) = ⟨Z, j⟩
      · have hU : U' = Z := congrArg Sigma.fst hZ
        subst hU
        have hl : l = j := eq_of_heq (Sigma.mk.inj hZ).2
        subst hl
        refine honlyZ U a (fun hEq => h2 ?_)
        exact congrArg (fun z : Σ W : V, (F U' l).Hole W =>
          (⟨z.1, ⟨U', l, z.2⟩⟩ : Σ W : V, (Fragment.node q F).Hole W)) hEq
      · exact (hFother U' l hY hZ U a).elim

section Reentry

variable [DecidableEq V]

/-! ### A component re-entered twice -/

/-- **A set of rules is re-entered twice** when some production of some rule of the set carries two
distinct child occurrences whose rules lie in the set. Occurrences are counted with multiplicity:
one production referencing one and the same rule of the set twice satisfies this. -/
def EntersTwice (G : Skeleton V) (C : Finset V) : Prop :=
  ∃ X ∈ C, ∃ (q : G.Production X) (Y : V) (i : Fin (G.mult X q Y)) (Z : V) (j : Fin (G.mult X q Z)),
    Y ∈ C ∧ Z ∈ C ∧ (⟨Y, i⟩ : Σ W, Fin (G.mult X q W)) ≠ ⟨Z, j⟩

/-- **A cyclic component re-entered twice carries a rejoining fragment at every one of its rules.**
Here every rule has a complete derivation. -/
theorem exists_rejoin_of_entersTwice (w : ∀ U : V, G.Derivation U) {C : Finset V}
    (hC : C ∈ cycComponents G) {R : V} (hR : R ∈ C) (h : G.EntersTwice C) : Nonempty (G.Rejoin R)
        := by
  classical
  obtain ⟨X, hX, q, Y, i, Z, j, hY, hZ, hij⟩ := h
  obtain ⟨mY, -⟩ := exists_completedRun_of_transGen w (transGen_stepsWithin hC hY hR)
  obtain ⟨mZ, -⟩ := exists_completedRun_of_transGen w (transGen_stepsWithin hC hZ hR)
  obtain ⟨θX⟩ := TwoHole.exists_of_production w q i j hij mY mZ
  have key : ∀ {A : V}, Relation.TransGen (G.StepsWithin C) A X → Nonempty (G.TwoHole A R) := by
    intro A hA
    induction hA using Relation.TransGen.head_induction_on with
    | single hAX =>
        obtain ⟨-, -, p, hp⟩ := hAX
        exact TwoHole.exists_cons w p ⟨0, hp⟩ θX
    | head hAB _ ihB =>
        obtain ⟨θB⟩ := ihB
        obtain ⟨-, -, p, hp⟩ := hAB
        exact TwoHole.exists_cons w p ⟨0, hp⟩ θB
  obtain ⟨θR⟩ := key (transGen_stepsWithin hC hR hX)
  exact ⟨θR.toRejoin⟩

/-! ### The growth rate at the rules of such a component -/

/-- **The two-sided `o(n)` statement at every rule of a cyclic component re-entered twice**, at
every nonnegative order at which the growth rate there is finite. Here `Q` is strictly positive and
every rule has a complete derivation. -/
theorem strataLogRate_of_entersTwice (w : ∀ U : V, G.Derivation U)
    {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V} (hC : C ∈ cycComponents G) {R : V}
    (hR : R ∈ C) (h : G.EntersTwice C) {β : ℝ} (hβ : 0 ≤ β) (hbot : G.pressure Q R β ≠ ⊥)
    (htop : G.pressure Q R β ≠ ⊤) : G.StrataLogRate Q R β := by
  obtain ⟨γ⟩ := exists_rejoin_of_entersTwice w hC hR h
  exact strataLogRate_of_rejoin hQ γ (w R) hβ hbot htop

/-- **The conclusion at a cyclic component re-entered twice.** At strictly positive rows on a
skeleton where every rule has a complete derivation, at a cyclic component re-entered twice whose
growth rate at one of its rules is the growth rate from the start, and at a nonnegative order where
that growth rate is finite: the normalised logarithms of the graded sums from the start converge to
it along the sizes whose residue modulo the span of the component at that rule is occupied. -/
theorem strataConvergeAlong_of_entersTwice (w : ∀ U : V, G.Derivation U)
    {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V} (hC : C ∈ cycComponents G) {s R : V}
    (hR : R ∈ C) (h : G.EntersTwice C) {β : ℝ} (hβ : 0 ≤ β) (hbot : G.pressure Q s β ≠ ⊥)
    (htop : G.pressure Q s β ≠ ⊤) (heq : G.pressure Q R β = G.pressure Q s β) :
    G.StrataConvergeAlong Q s (G.occupiedClasses C s R 0) β :=
  strataConvergeAlong_of_strataFloor w hQ hC hR hβ hbot htop heq
    (strataFloorAlongReturns_of_strataLogRate
      (strataLogRate_of_entersTwice w hQ hC hR h hβ (by rw [heq]; exact hbot)
        (by rw [heq]; exact htop)))

end Reentry

end Skeleton

end PricedGrammars
