/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarCoarsening
import PricedGrammars.StructureChange.SplitGrammar

/-!
# Reading a production off the labels of the children

A derivation read through a coarsening labels each node by a rule of the coarse grammar.
Reconstructing the coarse derivation from those labels needs two things: a correspondence between
the nodes of the two derivations — supplied by
`PricedGrammars.Skeleton.NodeTransport` — and a way to recover each node's
*production* from the labels its children carry. This file supplies the counting identity that
recovery rests on.

The mechanism is a count. An arrow's reference correspondence matches the references
of the image production with the references of the fine production, respecting
rules, so the image production's multiplicity at a coarse rule is exactly the
number of fine references whose rule maps there: **the image production's
profile is the counting function of the children's labels.** When the coarse
grammar is one in which a production is *determined* by its multiplicity function
— and a quotient grammar is one, since a quotient production is by construction
its own blockwise right-hand side — the production would then be a function of the
children's labels alone; that recovery is not stated here.

## Main results

* `mult_emap_eq_card_fiber` — **the image production's profile counts the
  children's labels**, for every coarsening arrow.

## Modeling decisions

* An arrow is a `GrammarCoarsening.Coarsening G' G` from a fine grammar `G'` to a
  coarse grammar `G`: a rule map `vmap`, a production map `emap`, and a reference
  correspondence matching references respecting rules. The counting statement uses
  only that correspondence, at one node, so no induction on derivations enters.
* A production's *profile* is its multiplicity function `G.mult R p`; the labels of
  the children are the coarse rules over which the fine references lie, and they
  are counted as the cardinality of a fiber.

## Scope

* The file proves only the counting identity `mult_emap_eq_card_fiber`. Recovering a
  node's production from its children's labels, and assembling a whole derivation from such
  recoveries, are not done here.

## Tags

skeleton, grammar, coarsening, production, multiplicity, quotient grammar
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ProductionProfileCount

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.GrammarCoarsening PricedGrammars.SplitGrammar

variable {V V' : Type*} [Fintype V] [Fintype V']
variable {G : Skeleton V} {G' : Skeleton V'}

/-! ### The image production's profile counts the children's labels -/

/-- **The image production's profile counts the children's labels.** The number of references the
image production under a coarsening arrow sends to a coarse rule is the number of the fine
production's references whose own rule lies over it. -/
theorem mult_emap_eq_card_fiber [DecidableEq V] (c : Coarsening G' G) {R' : V'}
    (p' : G'.Production R') (T : V) :
    G.mult (c.vmap R') (c.emap R' p') T
      = Fintype.card {y : Σ S' : V', Fin (G'.mult R' p' S') // c.vmap y.1 = T} := by
  classical
  have hequiv :
      {x : Σ S : V, Fin (G.mult (c.vmap R') (c.emap R' p') S) // x.1 = T}
        ≃ {y : Σ S' : V', Fin (G'.mult R' p' S') // c.vmap y.1 = T} :=
    Equiv.subtypeEquiv (c.ref R' p') fun x => by rw [c.ref_fst R' p' x]
  rw [← card_refAt G (c.emap R' p') T, Fintype.card_congr hequiv]

end ProductionProfileCount

end PricedGrammars
