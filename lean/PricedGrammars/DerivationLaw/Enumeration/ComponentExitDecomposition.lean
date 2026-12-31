/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ReturnGraftSupermul

/-!
# Every derivation from a rule of a set splits into a run inside the set and an exit from it

The nodes of a complete derivation whose rules lie in a given set of rules are met walking down from
the root; the last of them along the branch the walk follows carries a production that references no
rule of the set at all. Cutting the derivation there leaves, above the cut, a **completed run**
inside the set — a partial derivation from the root rule with one distinguished hole at the cut's
rule and no other hole, and every rule on the path inside the set — and, at the cut, the derivation
hanging there, whose root production leaves it.

This file proves that such a cut always exists. The construction is an induction on the derivation:
at a production that still references the set, one such reference is chosen, the run built below it
is prepended with that production, and the production's other references keep the derivation's own
subtrees; at a production that references the set no further, the cut is at the root itself and the
run is the bare hole.

## Main definitions

* `Skeleton.LeavesAtRoot` — the production applied at the root of a complete derivation
  references no rule of the set.
* `Skeleton.CompletedRun.bare` — the degenerate run: a bare hole at a rule of the set.

## Main results

* `Skeleton.CompletedRun.size_bare`, `Skeleton.CompletedRun.splice_bare` — the
  degenerate run applies no production and splicing into it returns what was spliced.
* `Skeleton.exists_exitCut` — **the decomposition at the exit**: every complete derivation
  from a rule of the set is a completed run inside the set spliced with a complete derivation whose
  root production leaves the set.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms, reads or modifies a law: the decomposition is pure
  combinatorics of derivations and fragments. No charge, expected charge, share or probability
  appears.
* **Branching into the rules outside the set is unrestricted, and no hypothesis is placed on the
  set.** A production of a rule of the set may reference the set any number of times; the
  construction chooses one such reference and says nothing about the others, so the statement holds
  at every set of rules. The uniqueness of the cut is a separate matter and is not claimed here.
* **The other references keep the derivation's own subtrees.** The run prepends a production with
  the derivation's actual children read as fragments, not with chosen complete derivations, which is
  what makes the splice reproduce the derivation it came from rather than some other one.
* **Existence only; no canonical choice.** The target rule, the run and the hanging derivation are
  produced by an existential statement. Splicing recovers the derivation, which is all a count over
  the pieces needs, so no canonical branch is selected and no uniqueness is asserted.

## Scope

Not proved here: that the cut is unique, or that the target rule, the run and the hanging derivation
are determined by the derivation — at a set of rules some production re-enters twice they are not;
that the nodes of the set form a chain, which is the statement that would make the cut canonical and
is not needed; any statement about sizes, likelihoods or growth rates. No witness grammar is built.

## Tags

derivation, completed run, cut, exit, set of rules
-/
@[expose] public section

namespace PricedGrammars

namespace Skeleton

open BlockLift

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A complete derivation leaves a set of rules at its root** when the production applied at its
root references no rule of the set. -/
def LeavesAtRoot (G : Skeleton V) (C : Finset V) : ∀ {T : V}, G.Derivation T → Prop
  | T, .node p _ => ∀ U ∈ C, G.mult T p U = 0

namespace CompletedRun

variable {C : Finset V}

/-- **The degenerate completed run**: a bare hole at a rule of the set, which runs from that rule
to itself without applying a production. -/
def bare {R : V} (hR : R ∈ C) : G.CompletedRun C R R :=
  (CompletedReturn.bare hR).toCompletedRun

/-- The degenerate run has size `0`. -/
@[simp]
theorem size_bare {R : V} (hR : R ∈ C) : (bare (G := G) hR).size = 0 := rfl

/-- Splicing into the degenerate run returns the derivation spliced in. -/
theorem splice_bare {R : V} (hR : R ∈ C) (τ : G.Derivation R) :
    (bare (G := G) hR).splice τ = τ :=
  Fragment.spliceFun_self (Fragment.hole R) (CompletedReturn.bare hR).targetHole
    (CompletedReturn.bare hR).unique_hole τ

end CompletedRun

/-- **The decomposition at the exit.** Every complete derivation from a rule of a set of rules is a
completed run inside the set, spliced with a complete derivation whose root production references no
rule of the set. The run is read off the chain of nodes whose rules lie in the set: each such node
whose production still references the set is prepended to the run built below it, the production's
other references being the derivation's own. -/
theorem exists_exitCut {C : Finset V} :
    ∀ {A : V} (τ : G.Derivation A), A ∈ C →
      ∃ (T : V) (l : G.CompletedRun C A T) (d : G.Derivation T),
        G.LeavesAtRoot C d ∧ l.splice d = τ := by
  classical
  intro A τ
  induction τ with
  | @node A p ch ih =>
      intro hA
      classical
      by_cases hav : ∀ U ∈ C, G.mult A p U = 0
      · exact ⟨A, CompletedRun.bare hA, Derivation.node p ch, hav,
          CompletedRun.splice_bare hA _⟩
      · obtain ⟨T', hT'C, hmult⟩ : ∃ U ∈ C, G.mult A p U ≠ 0 := by
          simpa using hav
        obtain ⟨i⟩ : Nonempty (Fin (G.mult A p T')) := ⟨⟨0, Nat.pos_of_ne_zero hmult⟩⟩
        obtain ⟨T, ⟨βl, ul, hsl, hpl⟩, d, hd, hsp⟩ := ih T' i hT'C
        obtain ⟨F, hFi, hFother⟩ :
            ∃ F : ∀ U, Fin (G.mult A p U) → Fragment G U,
              F T' i = βl ∧
              ∀ (U : V) (j : Fin (G.mult A p U)),
                (⟨U, j⟩ : Σ W, Fin (G.mult A p W)) ≠ ⟨T', i⟩ →
                  F U j = Fragment.ofDeriv (ch U j) :=
          ⟨replaceChild (fun U j => Fragment.ofDeriv (ch U j)) i βl,
            replaceChild_self _ i βl, fun U j h => replaceChild_of_ne _ i βl h⟩
        subst hFi
        have hsnk : ∀ (S : V) (z : (Fragment.node p F).Hole S),
            (⟨S, z⟩ : Σ W : V, (Fragment.node p F).Hole W)
              ≠ ⟨T, (⟨T', i, ul⟩ : (Fragment.node p F).Hole T)⟩ → False := by
          rintro S ⟨U, j, a⟩ hne
          by_cases hUj : (⟨U, j⟩ : Σ W, Fin (G.mult A p W)) = ⟨T', i⟩
          · obtain ⟨hU, hj⟩ := Sigma.mk.inj hUj
            subst hU
            have hj' : j = i := eq_of_heq hj
            subst hj'
            refine hsl S a fun hEq => hne ?_
            exact congrArg (fun z : Σ W : V, (F U j).Hole W =>
              (⟨z.1, ⟨U, j, z.2⟩⟩ : Σ W : V, (Fragment.node p F).Hole W)) hEq
          · rw [hFother U j hUj] at a
            exact (Fragment.isFinished_ofDeriv (ch U j) S a).elim
        refine ⟨T, ⟨Fragment.node p F, ⟨T', i, ul⟩, hsnk, ?_⟩, d, hd, ?_⟩
        · intro W hW
          rcases List.mem_cons.mp hW with h | h
          · exact h ▸ hA
          · exact hpl W h
        · refine congrArg (Derivation.node p) (funext fun U => funext fun j => ?_)
          by_cases hUj : (⟨U, j⟩ : Σ W, Fin (G.mult A p W)) = ⟨T', i⟩
          · obtain ⟨hU, hj⟩ := Sigma.mk.inj hUj
            subst hU
            have hj' : j = i := eq_of_heq hj
            subst hj'
            refine Eq.trans (congrArg (F U j).fill (funext fun S => funext fun a => ?_)) hsp
            by_cases ha : (⟨S, a⟩ : Σ W, (F U j).Hole W) = ⟨T, ul⟩
            · obtain ⟨hS, hau⟩ := Sigma.mk.inj ha
              subst hS
              have hau' : a = ul := eq_of_heq hau
              subst hau'
              rw [Fragment.spliceFun_self (F U j) a hsl]
              exact Fragment.spliceFun_self (Fragment.node p F) _ hsnk d
            · exact (hsl S a ha).elim
          · exact Fragment.fill_eq_of_eq_ofDeriv (hFother U j hUj) _

end Skeleton

end PricedGrammars
