/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleTruncationRescaled

/-!
# The productive rule truncation keeps no production at a rule it does not reach

At a rule of index at most `N` that is not productive within the first `N` rules, the kept
family of the productive rule truncation is empty: a kept production there would make the rule
productive within the first `N` rules.

## Main results

* `CountableSkeleton.notMem_truncationKept_of_not_isProductiveWithin` — at a rule of index at
  most `N` that is not productive within the first `N` rules, no production is kept.

## Modeling decisions

* **One step of the inductive definition.** The statement is the contrapositive of the
  constructor of `CountableSkeleton.IsProductiveWithin` at a kept production.

## Scope

* A rule of index above `N` may have kept productions; the truncation restriction has no such
  rule, and the statement does not speak of it.

## Tags

countable skeleton, rule truncation, kept productions
-/

@[expose] public section

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **No production is kept at a rule the truncation does not reach.** At a rule `R` of index at
most `N` that is not productive within the first `N` rules, no production of `R` lies in the
kept family of the productive rule truncation at level `N`. -/
theorem notMem_truncationKept_of_not_isProductiveWithin {e : V → ℕ} {N : ℕ} {R : V}
    (hR : e R ≤ N) (h : ¬ G.IsProductiveWithin e N R) (p : G.Production R) :
    p ∉ G.truncationKept e N R :=
  fun hp => h (IsProductiveWithin.step hR p hp)

end CountableSkeleton

end PricedGrammars
