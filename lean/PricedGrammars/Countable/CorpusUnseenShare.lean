/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Corpus

/-!
# An unseen production gets share zero under both estimates

At a rule a corpus visits, the two estimates of the corpus (the plug-in estimate and the pooled
estimate) are the share map at the corpus counts: a count times an expected charge over a
normalising series. A production of count zero therefore gets share zero under both, at every
charge and every base. With `CountableSkeleton.Corpus.exists_count_eq_zero` (at a rule with
infinitely many productions such a production exists) this is the reason neither estimate is then a
share profile (`CountableSkeleton.Corpus.not_isShareProfile_plugInEstimate`).

## Main results

* `CountableSkeleton.Corpus.plugInEstimate_eq_zero_and_pooledEstimate_eq_zero` — at a visited rule
  `R` and a production `p` of `R` of count zero, both estimates give `p` share zero; any charge,
  any base, any skeleton.

## Modeling decisions

* **Visited** is a nonzero rule count `CountableSkeleton.Corpus.ruleCount`; at an unvisited rule
  both estimates read the base, and nothing is stated there.
* The share is the value of the estimate at `(R, p)` in `[0, ∞]`.

## Scope

* Only the unseen productions of visited rules are treated; the shares of observed productions
  are not stated here.

## Tags

corpus, counts, unseen production, plug-in estimate, pooled estimate, share
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace Corpus

variable {V : Type*} {G : CountableSkeleton V} {s : V} (c : G.Corpus s)

/-- **An unseen production gets share zero under both estimates**: at a rule the corpus visits, a
production of count zero has share zero under the plug-in estimate and under the pooled estimate,
at every charge and every base. -/
theorem plugInEstimate_eq_zero_and_pooledEstimate_eq_zero (γ : ∀ R, G.Production R → ℝ≥0)
    (m0 : ∀ R, G.Production R → ℝ≥0∞) {R : V} (hR : c.ruleCount R ≠ 0) {p : G.Production R}
    (hp : c.count R p = 0) :
    c.plugInEstimate γ m0 R p = 0 ∧ c.pooledEstimate γ m0 R p = 0 := by
  have key : ∀ x, G.shareAtCounts γ m0 x c.count R p = 0 := fun x => by
    rw [shareAtCounts, if_neg (show G.ruleMass c.count R ≠ 0 from hR), hp, zero_mul,
      ENNReal.zero_div]
  exact ⟨key _, key _⟩

end Corpus

end CountableSkeleton

end PricedGrammars

end
