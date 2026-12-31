/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Calculus.LogitShare
public import PricedGrammars.Pricing.ShareSoftmax
import Mathlib.Algebra.Order.Star.Real

/-!
# The softmax of a logit vector, and the share chart it scales

The elementary facts about the softmax `σ_p = exp(x_p)/Σ_q exp(x_q)` of a logit vector over a
finite index type, and their reading on the share chart: the softmax share chart
`Skeleton.softmaxShare` is `n_R` times the softmax of the rule's logits, so it is bounded by
the rule's out-degree. The upper envelope `σ_p ≤ exp(x_p − x_q)` is the bound that ties a
production's share going to zero to its logit falling away from another production's.

The softmax `Real.logitShare` over an abstract finite index type and its bounds
(positivity, the bound by one, the upper envelope) are in
`PricedGrammars.Classical.Calculus.LogitShare`.

## Main results

* `softmaxShare_eq_mul`, `softmaxShare_le_n` — the share chart is `n_R` times the softmax, and is
  at most the rule's out-degree.

## Modeling decisions

* The softmax is first stated over an abstract finite index type, so a rule's production set is
  one instantiation; the share chart `softmaxShare` is `n_R` times it (`softmaxShare_eq_mul`,
  definitionally).
* In this file `σ = m/n_R` is the normalised share vector of the chart, a point of the simplex
  computed from the logits; the skeleton-layer statements are about the share chart `m`, not about
  production probabilities.

## Scope

* Only the upper envelope of a share by the exponential of a logit gap is given, in
  `PricedGrammars.Classical.Calculus.LogitShare`; no lower bound of that kind is stated here.
* Nothing here takes a limit, mentions the Jacobian block of the chart
  (`ChartBJacobian.shareBlock`), or asserts that a gradient vanishes along a ray.

## Tags

softmax, logit, share chart
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace Skeleton

open PricedGrammars PricedGrammars.Skeleton

/-! ### The abstract softmax layer -/

section Abstract

variable {ι : Type*} [Fintype ι]

variable {α : Type*} {l : Filter α}

end Abstract

/-! ### The skeleton layer: the share chart -/

section Graph

variable {V : Type*} [Fintype V]

/-- The share chart is `n_R` times the softmax. -/
theorem softmaxShare_eq_mul (G : Skeleton V) (θ : ∀ R, G.Production R → ℝ)
    (R : V) (p : G.Production R) :
    G.softmaxShare θ R p = (G.n R : ℝ) * Real.logitShare (θ R) p := rfl

/-- The share chart is bounded by the rule's out-degree. -/
theorem softmaxShare_le_n (G : Skeleton V) (θ : ∀ R, G.Production R → ℝ)
    (R : V) (p : G.Production R) : G.softmaxShare θ R p ≤ (G.n R : ℝ) := by
  rw [softmaxShare_eq_mul]
  have h := Real.logitShare_le_one (θ R) p
  nlinarith [Nat.cast_nonneg (α := ℝ) (G.n R), Real.logitShare_nonneg (θ R) p]

variable {α : Type*} {l : Filter α} {G : Skeleton V}

end Graph

end Skeleton

end PricedGrammars
