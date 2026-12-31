/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Census
public import PricedGrammars.Skeleton.Derivations

/-!
# Generation censuses of complete derivations

The generation-`k` census read off a *complete derivation* — a terminating rooted tree —
and its generation recursion.

## Main definitions

* `derivCensus` — the generation-`k` census of a complete derivation: how many
  individuals of each type sit at depth `k` in the tree.

## Main results

* `derivCensus_zero`, `derivCensus_node_succ` — generation `0` is
  the root; generation `k + 1` of a node is the sum of the
  generation-`k` censuses of its children.

## Modeling decisions

* `derivCensus` is deterministic: it is a function of the tree, with no probability
  involved. A complete derivation is a finite rooted tree (`G.Derivation R`), so every census
  is a finite count.

## Scope

* No law on complete derivations appears here: the file makes no probabilistic statement, no
  moment statement and no distributional statement about a random tree.

## Tags

branching process, complete derivation, generation census
-/

@[expose] public section

open scoped ENNReal
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The deterministic generation census of a tree -/

/-- The generation-`k` census of a complete derivation: how many individuals of each
type sit at depth `k` in the tree. Generation `0` is the root; a node whose
production references nothing has no later generations. -/
def derivCensus : ∀ {R : V}, G.Derivation R → ℕ → Census V
  | R, _, 0 => single R
  | R, .node p children, k + 1 =>
      ∑ S : V, ∑ i : Fin (G.mult R p S), derivCensus (children S i) k

/-- Generation `0` of a complete derivation is the singleton census of its root. -/
@[simp] lemma derivCensus_zero {R : V} (w : G.Derivation R) :
    derivCensus w 0 = single R := by
  cases w; rfl

/-- The depth-`k + 1` census of a node is the sum of the depth-`k` censuses of its
children. -/
lemma derivCensus_node_succ {R : V} (p : G.Production R)
    (children : ∀ S, Fin (G.mult R p S) → G.Derivation S) (k : ℕ) :
    derivCensus (.node p children) (k + 1)
      = ∑ S : V, ∑ i : Fin (G.mult R p S), derivCensus (children S i) k := rfl

end PricedGrammars.DerivationLaw
