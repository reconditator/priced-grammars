/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Skeleton.Basic

/-!
# Shrinkage toward the uniform share

The shrunk share vector `(1−λ)·m + λ·𝟙` of a share vector `m` toward the uniform share vector
`𝟙`, and its consistency: a convex combination with a vanishing weight converges to what it
shrinks.

## Main definitions

* `PricedGrammars.ShrinkEstimator.shrink`: the shrunk share vector
  `(1−λ)·m + λ·𝟙`.

## Main results

* `tendsto_shrink` — **consistency**: `m̂_{λₙ} → m_true` whenever `m̂ₙ → m_true` and `λₙ → 0`.

## Modeling decisions

* **Share vectors, not probabilities.** The object shrunk is a share vector `m` on a
  `Skeleton` (one real multiplier per production) and the target is the uniform share
  vector `𝟙`. The convex combination is taken in share coordinates; a law is read off the shares
  by pricing and is never formed here.
* **Consistency is pointwise and model-free.** `tendsto_shrink` is stated one production at a
  time for an arbitrary convergent sequence of estimates; no probability model of the corpus
  enters.

## Scope

Nothing here bounds the error of the shrunk estimate at a finite sample size or says how `λ`
should be chosen: `tendsto_shrink` is consistency in the limit, given that the unshrunk estimator
converges. That the shrunk vector stays on the share-normalized slice is not stated in this file.
No law of large numbers is proved in this file; a weighted version under a rate condition on the
weights and a second moment is proved in `WeightedSLLN`
(`ProbabilityTheory.ae_tendsto_weightedAverage`).

## Tags

shrinkage, share vector, consistency
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace ShrinkEstimator

open PricedGrammars PricedGrammars.Skeleton

/-! ### Shrinkage toward the uniform share vector -/

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The shrunk share vector `(1−λ)·m + λ·𝟙` of shares `m` at a weight `λ`: the shrinkage toward the
uniform share vector `𝟙` (`Skeleton.shrinkToward`). -/
noncomputable def shrink (m : ∀ R, G.Production R → ℝ) (lam : ℝ) :
    ∀ R, G.Production R → ℝ :=
  G.shrinkToward (fun _ _ => 1) lam m

/-- **Consistency.** If the unshrunk estimator converges at a production and the shrinkage weights
tend to zero, the estimator shrunk toward the uniform share vector converges there to the same
limit. -/
theorem tendsto_shrink {mhat : ℕ → ∀ R, G.Production R → ℝ} {mstar : ∀ R, G.Production R → ℝ}
    {lam : ℕ → ℝ} {R : V} {p : G.Production R}
    (hm : Tendsto (fun n => mhat n R p) atTop (𝓝 (mstar R p)))
    (hlam : Tendsto lam atTop (𝓝 0)) :
    Tendsto (fun n => shrink (mhat n) (lam n) R p) atTop (𝓝 (mstar R p)) := by
  have h : Tendsto (fun n => (1 - lam n) * mhat n R p + lam n * 1) atTop
      (𝓝 ((1 - 0) * mstar R p + 0 * 1)) :=
    ((tendsto_const_nhds.sub hlam).mul hm).add (hlam.mul tendsto_const_nhds)
  simpa [shrink] using h

end ShrinkEstimator

end PricedGrammars
