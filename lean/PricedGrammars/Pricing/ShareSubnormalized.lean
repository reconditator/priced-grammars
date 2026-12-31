/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module
public import PricedGrammars.Pricing.ShareSlice


/-!
# The share-subnormalization condition

A share family `m` on the productions of a skeleton is *share-subnormalized* when at every
rule its entries sum to at most the production count, `Σ_p m_p ≤ n_R`; equality
at every rule is share-normalization (`Skeleton.IsShareNormalized`). This module
names the inequality and records that the equality case satisfies it.

## Main definitions

* `IsShareSubnormalized` — the share condition `Σ_p m_p ≤ n_R` at every rule.

## Main results

* `IsShareSubnormalized.of_isShareNormalized` — share-normalized share families are
  share-subnormalized.

## Modeling decisions

* **Real-valued shares.** `m` is any real function on productions; no sign is assumed by the
  definition.

## Scope

Only the definition and the implication from share-normalization are stated; no statement here
connects the condition to an assignment, an expected charge or subcriticality.

## Tags

skeleton, share vector, share normalization
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The share condition -/

section ShareCondition

variable (m : ∀ R, G.Production R → ℝ)

/-- **Share subnormalization**: the shares at every rule
sum to at most the out-degree, `Σ_{p ∈ out(R)} m_p ≤ n_R`. Share-normalization
is the equality case. -/
def IsShareSubnormalized : Prop :=
  ∀ R, ∑ p : G.Production R, m R p ≤ (G.n R : ℝ)

variable {G} {m}

/-- Share-normalized share families are share-subnormalized. -/
lemma IsShareSubnormalized.of_isShareNormalized (h : G.IsShareNormalized m) :
    G.IsShareSubnormalized m := fun R => le_of_eq (h R)


end ShareCondition

end Skeleton

end PricedGrammars
