/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleTruncationRescaled
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.ProductiveRestriction

/-!
# The rescaled rule truncation on a skeleton that need not be productive

On every countable skeleton, for every indexing of the rules: a productive rule is productive
within the first `N` rules from some `N` on; and at a rule that is not productive the rescaled cut
at the kept productions of the rule truncation is `∞` from its index on, so under a charge floor
at unnormalised shares of share scale at most one it converges to the least fixed point, which is
`∞` there.

## Main results

* `CountableSkeleton.IsProductive.eventually_isProductiveWithin` — a productive rule is
  productive within the first `N` rules for every `N` from some level on; no hypothesis on the
  skeleton.
* `CountableSkeleton.tendsto_chargedLfp_rescaled_truncationKept_of_not_isProductive` — at a rule
  that is not productive, under a charge floor at unnormalised shares of share scale at most one
  at every rule, the rescaled cut converges to the least fixed point (both are `∞`).

## Modeling decisions

* The rule truncation, its kept productions and the rescaling are those of
  `PricedGrammars.Countable.RuleTruncationRescaled`; the indexing is any map `e : V → ℕ`.
* The convergence is in `[0, ∞]`.

## Scope

* At a productive rule of a skeleton that is not productive the rescaled cut need not converge to
  the least fixed point: the productions referencing a rule that is not productive are never
  kept, and dividing by the kept share scale raises the shares of the kept ones. On
  `R → a | ⟨D⟩`, `D → ⟨D⟩` at the unit charge and the shares `(1/2, 1/2)` the rescaled cut is `1`
  at `R` at every level, while the least fixed point is `2`
  (`CountableSkeleton.RuleTruncationPhantomWitness.chargedLfp_rescaled_truncationKept_false`,
  `CountableSkeleton.RuleTruncationPhantomWitness.witness_phantomSkeleton_not_tendsto_rescaled`).
* No rate is stated.

## Tags

countable skeleton, rule truncation, productive rule, least fixed point
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {e : V → ℕ}

/-- **A productive rule is productive within the first `N` rules from some level on**, for every
indexing of the rules, on a skeleton that need not be productive. -/
theorem IsProductive.eventually_isProductiveWithin {R : V} (h : G.IsProductive R) :
    ∀ᶠ N in atTop, G.IsProductiveWithin e N R := by
  obtain ⟨N₀, hN₀⟩ := h.exists_isProductiveWithin (e := e)
  exact eventually_atTop.2 ⟨N₀, fun _ hN => hN₀.mono hN⟩

/-- **At a rule that is not productive the rescaled rule truncation converges to the least fixed
point**, on a skeleton that need not be productive: under a charge floor at unnormalised shares of
share scale at most one at every rule, both are `∞` from the rule's index on. -/
theorem tendsto_chargedLfp_rescaled_truncationKept_of_not_isProductive
    {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) {R : V} (hR : ¬ G.IsProductive R) :
    Tendsto (fun N => G.chargedLfp γ (fun R p => G.keptShares m (G.truncationKept e N) R p /
        G.shareScale (G.keptShares m (G.truncationKept e N)) R) R) atTop
      (𝓝 (G.chargedLfp γ m R)) := by
  rw [(chargedLfp_eq_top_iff_not_isProductive hm hfl hms).2 hR]
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨e R, fun N hN => ?_⟩)
  exact (chargedLfp_rescaled_truncationKept_eq_top γ m hN fun h => hR h.isProductive).symm

end CountableSkeleton

end PricedGrammars
