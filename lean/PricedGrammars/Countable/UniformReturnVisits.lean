/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Countable.HubFloorFinishing

/-!
# Under a uniform return, survival visits the returning set infinitely often

Let `Q` be a proper law on a countable skeleton with at most `bd` references per production, and
`V₀` a set of rules with a uniform return: from every rule, the expected number of `V₀`-labelled
nodes in the first `n₀` generations is at least `c > 0`. Then the probability of avoiding `V₀`
forever is at most `1 − c / Σ_{k<n₀} bd^k` from every rule
(`CountableSkeleton.div_add_avoidanceVector_le_one_of_uniformReturn`), a bound below one, and so,
under the tree law from every rule, almost surely the tree finishes or meets `V₀` at infinitely
many depths.

## Main results

* `CountableSkeleton.ae_mem_extinct_or_not_mem_locallyExtinct_of_uniformReturn` — boundedly many
  references per production, a uniform return to `V₀` with constant `c > 0`: almost surely finishing
  or infinitely many generations meeting `V₀`, from every rule.

## Modeling decisions

* The events and the tree law are those of
  `CountableSkeleton.ae_mem_extinct_or_not_mem_locallyExtinct_of_avoidanceVector_le`: the tree law
  is `CountableSkeleton.ProperLaw.productionArrayLaw`, finishing is `MarkedGaltonWatson.Extinct`,
  and meeting `V₀` at finitely many depths is `MarkedGaltonWatson.LocallyExtinct`.
* The uniform return counts generations `0, …, n₀ − 1`.

## Scope

* No finiteness of `V₀`, irreducibility or strict positivity is assumed; boundedly many references
  per production are.

## Tags

countable skeleton, uniform return, local extinction, survival, tree law
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

open MarkedGaltonWatson

/-- **Survival forces infinitely many visits under a uniform return.** With at most `bd` references
per production and, from every rule, an expected `V₀`-mass of at least `c > 0` within the first `n₀`
generations, the tree from every rule almost surely finishes or meets `V₀` at infinitely many
depths. -/
theorem ae_mem_extinct_or_not_mem_locallyExtinct_of_uniformReturn [Countable V]
    (Q : G.ProperLaw) (V₀ : Set V) {bd n₀ : ℕ} (hbd : G.RefsBoundedBy bd) {c : ENNReal}
    (hc : 0 < c)
    (hmass : ∀ R, c ≤ ∑ k ∈ Finset.range n₀, ∑' S, V₀.indicator ((G.meanMatrix Q.rows ^ k) R) S)
    (R : V) :
    ∀ᵐ ω ∂Q.productionArrayLaw, ω ∈ Extinct G.mult R ∨ ω ∉ LocallyExtinct G.mult V₀ R := by
  have hfloor := avoidanceVector_le_one_sub_of_hubFloor (A := V₀) (ENNReal.div_pos hc.ne'
    (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.pow_ne_top (ENNReal.natCast_ne_top bd)))
    (div_add_avoidanceVector_le_one_of_uniformReturn Q V₀ hbd hmass)
  exact ae_mem_extinct_or_not_mem_locallyExtinct_of_avoidanceVector_le Q V₀ hfloor.1 hfloor.2 R

end CountableSkeleton

end PricedGrammars
