/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Basic

/-!
# The one-reference class of skeletons

A skeleton is *one-reference* when every production references at most one distinct
rule: a production may reference one rule any
number of times, but never two different rules. This module names that class.

## Main definitions

* `OneReference` — the class hypothesis, named.

## Main results

The module states a definition only; it proves no theorem.

## Modeling decisions

* **References are counted by rule.** Two references count as one when they are to the
  same rule.
* **Multiplicity is not counted.** A production referencing one rule several times is
  in the class.

## Scope

No spectral, subcriticality or fixed-point statement about the class is made in this module.
A production that references two distinct rules — genuine branching — is outside the
class.

## Tags

one-reference, skeleton
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The one-reference class.** Every production references at most one
distinct rule. -/
def OneReference (G : Skeleton V) : Prop :=
  ∀ (R : V) (p : G.Production R) (S T : V),
    G.mult R p S ≠ 0 → G.mult R p T ≠ 0 → S = T

end Skeleton

end PricedGrammars
