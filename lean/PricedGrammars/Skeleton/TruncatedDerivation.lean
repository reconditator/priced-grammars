/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Basic
public import PricedGrammars.Skeleton.Derivations

/-!
# Derivations cut at a finite height

A derivation is generated top-down: every node labelled by a rule draws a
production, and the production's children are then expanded in turn. Cutting that
process at height `t` gives a finite object — the nodes at depth `< t` have drawn
their production, the nodes at depth `t` are left as unexpanded rule labels. This
file defines the type of such cut derivations, the cut of one at a lower height, and the cut of a
complete derivation.

## Main definitions

* `Skeleton.CutDerivation G t R` — the derivations from `R` cut at height `t`: a
  bare label at height `0`; at height `t + 1` a production together with a height-`t` cut
  derivation for every child occurrence.
* `Skeleton.CutDerivation.trim` — the cut of a height-`t'` cut derivation at a
  lower height `t ≤ t'`.
* `Skeleton.Derivation.cutAtHeight` — a complete derivation cut at height `k`.

## Main results

None: the file holds the three definitions only.

## Modeling decisions

* The cut type is an inductive family indexed by the height, with two
  constructors, so functions on it are written by pattern matching and proofs go by
  structural recursion.
* Children are indexed curried, `∀ S, Fin (mult R p S) → _`, matching
  `Derivation`.
* `trim` cuts by structural recursion on the target height; a bare label at height `0` is the
  only derivation of that height, so trimming to `0` forgets everything.

## Scope

* No finiteness of the cut type, no law on it, no expected node counts and no projectivity of
  the cuts is stated here.
* No statement here relates the cut of a complete derivation to `trim` or to the derivation's
  height.

## Tags

skeleton, derivation, truncation
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open Finset

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- A derivation from the rule `R` generated top-down and **cut at height `t`**. At height `0` it is
a bare, unexpanded rule label; at height `t + 1` it is a production `p` at `R` together with a
height-`t` cut derivation for every child occurrence. Nodes at depth `< t` have drawn their
production; nodes at depth `t` are unexpanded labels. -/
inductive CutDerivation : ℕ → V → Type _
  /-- The unexpanded rule label: the only derivation of height `0`. -/
  | pending {R : V} : CutDerivation 0 R
  /-- An expanded node: a production and a height-`t` cut derivation per child
  occurrence. -/
  | node {t : ℕ} {R : V} (p : G.Production R)
      (children : ∀ S, Fin (G.mult R p S) → CutDerivation t S) : CutDerivation (t + 1) R

namespace CutDerivation

variable {G}

/-- The cut at height `t` of a derivation already cut at height `t' ≥ t`. -/
def trim : ∀ (t : ℕ) {t' : ℕ} {R : V}, G.CutDerivation t' R → t ≤ t' → G.CutDerivation t R
  | 0, _, _, _, _ => .pending
  | _ + 1, _, _, .pending, h => absurd h (Nat.not_succ_le_zero _)
  | t + 1, _, _, .node p ch, h => .node p fun S i => trim t (ch S i) (Nat.le_of_succ_le_succ h)

end CutDerivation

variable {G}

variable [DecidableEq V]

end Skeleton

end PricedGrammars

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A derivation cut at height `k`**: the nodes at depth below `k` keep their productions, the
nodes at depth `k` are left as unexpanded rule labels. -/
def Derivation.cutAtHeight : ∀ (k : ℕ) {R : V}, G.Derivation R → G.CutDerivation k R
  | 0, _, _ => .pending
  | k + 1, _, .node p ch => .node p fun S i => Derivation.cutAtHeight k (ch S i)

end Skeleton

end PricedGrammars
