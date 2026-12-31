/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Derivations
public import PricedGrammars.Skeleton.Masks

/-!
# Observed support is productive

In a finite family of COMPLETE derivations, each derivation certifies the productivity of its root
through the productions it uses: the root of a complete derivation that uses only the productions a
mask retains is productive using retained productions only. Each observed tree is a complete
derivation through observed productions only, so under the mask of the observed productions (a
support mask) the root of every observed tree is mask-productive. Standing assumptions: a skeleton
on a finite rule type.

## Main definitions

* `IsSupported A wlk` — the derivation uses only productions retained by the
  mask `A` (every chosen production at every node lies in `A`).

## Main results

* `isMaskProductive_of_isSupported` — the ROOT of an `A`-supported
  complete derivation is productive-using-`A`-edges-only (`IsMaskProductive A`).

## Modeling decisions

* A derivation is a `Derivation`: a finite rooted tree whose every branch ends at a production
  with no references, so completeness (no occurrence left unexpanded) is built into the type
  rather than assumed.
* The mask `A` is an arbitrary per-rule finset of productions; "the observed support" is the
  instance where `A R` is the set of productions used at `R` somewhere in the sample. The file
  does not construct that union; it states the result for any `A` that supports the derivation.
* Productivity is the inductive `IsMaskProductive A` of
  `PricedGrammars.Skeleton.Masks`: a retained production all of whose children are
  mask-productive.

## Scope

* The result is stated for the ROOT of one supported derivation; other rules of the derivation,
  and rules the sample never visits, are not claimed productive under the mask here.
* Nothing here is about probabilities, charges or convergence. Turning mask-productivity into
  productivity of the restricted subgraph, and from there into the convergence and uniqueness
  results for masked skeletons, is done elsewhere (see Implementation notes); this file proves only
  the combinatorial step.
* Incomplete (truncated) derivations are outside the statement: a derivation with an unexpanded
  occurrence is not a `Derivation`.

## Implementation notes

`PricedGrammars.Skeleton.Masks` then transports: `isProductive_maskSub_of_isMaskProductive` turns
the conclusion, when `A` is a kept set, into productivity of the restricted subgraph (`maskSub A`),
whose masked theory — convergence, the masked productivity test, uniqueness
(`PricedGrammars.ChargedOperator.ConcaveUniqueness`), slice results
(`PricedGrammars.Pricing.ShareSlice`) — applies under its own hypotheses.

## Tags

skeleton, productivity, support mask, complete derivation, estimation
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- The derivation uses only productions retained by the mask `A`. -/
inductive IsSupported (A : ∀ R, Finset (G.Production R)) :
    ∀ {R : V}, G.Derivation R → Prop
  | node {R : V} (p : G.Production R) (hp : p ∈ A R)
      (children : ∀ S, Fin (G.mult R p S) → G.Derivation S)
      (hc : ∀ S i, IsSupported A (children S i)) :
      IsSupported A (.node p children)

/-- The root of an `A`-supported complete derivation is productive using
unmasked (= observed) productions only: induction on the derivation. -/
lemma isMaskProductive_of_isSupported {A : ∀ R, Finset (G.Production R)} :
    ∀ {R : V} {wlk : G.Derivation R},
      G.IsSupported A wlk → G.IsMaskProductive A R := by
  intro R wlk hsup
  induction hsup with
  | node p hp children hc ih =>
      exact .step p hp fun S hS =>
        ih S ⟨0, Nat.pos_of_ne_zero hS⟩

end Skeleton

end PricedGrammars
