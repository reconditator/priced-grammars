/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SpineLaw
public import PricedGrammars.Countable.Visitation

/-!
# The fringe decomposition at a law that finishes

A statistic summed over the subtrees of a derivation has a mean that splits by the rules. Each rule
contributes its expected number of visits times the mean of the statistic over one derivation from
it.

## Main results

* `CountableSkeleton.tsum_derivMass_mul_nodeSum_eq_treeLawVisitation` — the mean of a sum over
  subtrees, split by rules.

## Modeling decisions

* The statistic is any function of a subtree with values in `[0, ∞]`; its sum over the nodes is
  `CountableSkeleton.Derivation.nodeSum`. The visits are counted under the tree law.

## Scope

* The law finishes from the start with probability one. For a law that need not finish the
  inequality `≤` is `CountableSkeleton.tsum_derivMass_mul_nodeSum_le`.

## Tags

fringe subtree, expected visits, derivation law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The fringe decomposition**: for a proper law that finishes from `s`, the mean over the
derivations from `s` of a statistic summed over all subtrees is the sum over the rules of the
expected visits to the rule times the mean of the statistic over the derivations from it. -/
theorem tsum_derivMass_mul_nodeSum_eq_treeLawVisitation (Q : G.ProperLaw)
    (r : ∀ R, G.Derivation R → ℝ≥0∞) {s : V} (hs : G.extinctionVector Q.rows s = 1) :
    ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.nodeSum r =
      ∑' R, G.treeLawVisitation Q.rows s R * ∑' σ : G.Derivation R, G.derivMass Q.rows σ * r R σ :=
  (tsum_derivMass_mul_nodeSum_eq Q r hs).trans (potential_eq_tsum_treeLawVisitation_mul Q.rows _ s)

end CountableSkeleton

end PricedGrammars
