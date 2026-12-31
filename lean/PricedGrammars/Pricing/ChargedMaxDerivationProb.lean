/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ChargedCertificate
public import PricedGrammars.Skeleton.ChargedDerivation

/-!
# The maximal derivation probability of the minimal derivations

The base assignment of `ChargedCertificate` prices every complete derivation of a skeleton.
Among the complete derivations from a rule `R`, the *minimal derivations* of `ChargedDerivation` are
the ones that circulate as little as possible, all the way down. This file defines the largest
probability a minimal derivation from `R` can carry, as a supremum over the probabilities those
derivations carry.

Standing objects: a skeleton `G : Skeleton V` over a finite rule type, the base
assignment `baseAssign G pool` of `ChargedCertificate`, and the minimal-derivation predicate
`IsMinimalDeriv` and the derivation probability `derivProbAt` of `ChargedDerivation`.

## Main definitions

* `minimalDerivProbs G pool R` — the set of derivation probabilities carried by the minimal
  derivations from `R`.
* `maxDerivProb G pool R` — the **maximal derivation probability** of `R`: the supremum of
  `minimalDerivProbs G pool R`. It is a total supremum, not the value of a recursion.

## Main results

* `mult_ne_zero_of_fin` — an index into the reference occurrences of `S` in a production
  witnesses a nonzero multiplicity of `S`.

## Modeling decisions

* **The maximum is a total supremum, not a recursion.** The natural algorithm computes the
  largest minimal-derivation probability by a two-pass Bellman recursion over a component: first the
  circulation minimum, then the maximum over the minimising productions. The formalization does
  **not** build that recursion as an object. `maxDerivProb G pool R` is `sSup` of the set of
  probabilities actually carried by the minimal derivations from `R` — total, defined at every rule,
  and needing no well-foundedness argument to write down.
* **`minimalDerivProbs` is a set of values, not of derivations.** Two distinct minimal derivations
  with the same probability contribute one element, so the supremum is a supremum of reals with no
  quotient in sight.
* **The assignment is the base assignment** `baseAssign G pool`, the charged base's equal-share
  pricing output; minimality (`IsMinimalDeriv`) reads no probability at all.

## Scope

* This file proves no property of `maxDerivProb`: that the supremum is attained, that the set
  is nonempty or bounded, and any finite-maximum form over the root productions are not stated
  here. Since `sSup` on `ℝ` is total, `maxDerivProb` is a real number at every rule even where
  the set is empty or unbounded.
* The maximum is over **minimal** derivations only; the largest probability over all complete
  derivations from `R` is not defined here.
* Only the base assignment is treated; other assignments and other share vectors are not.

## Implementation notes

The skeleton is the first explicit argument of every definition here.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Reference occurrences -/

omit [DecidableEq V] in
/-- Every reference occurrence of a production witnesses a nonzero multiplicity. -/
lemma mult_ne_zero_of_fin (G : Skeleton V) {R S : V} {p : G.Production R}
    (i : Fin (G.mult R p S)) : G.mult R p S ≠ 0 :=
  Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)

/-! ### The maximal derivation probability -/

/-- The set of derivation probabilities carried by the minimal derivations from `R`. -/
def minimalDerivProbs (G : Skeleton V) (pool : V → ℝ) (R : V) : Set ℝ :=
  {x : ℝ | ∃ τ : G.Derivation R, IsMinimalDeriv G pool τ ∧ derivProbAt G (baseAssign G pool) τ = x}

/-- The **maximal derivation probability** of a rule. JUNK VALUE: `0` where the set of minimal
derivation probabilities is empty or unbounded. -/
noncomputable def maxDerivProb (G : Skeleton V) (pool : V → ℝ) (R : V) : ℝ :=
  sSup (minimalDerivProbs G pool R)

end Condensation

end PricedGrammars
