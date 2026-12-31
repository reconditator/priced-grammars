/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.LocalExtinctionPowLimit
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Witness.CountableSurvivingLineWitness
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.LocalExtinctionEmpty
import PricedGrammars.Witness.CountableSurvivingLineSizeLimitWitness

/-!
# The surviving line: a continuum of fixed points, on the limit-count functional at `∅`

On the surviving line `CountableSkeleton.SurvivingLineWitness.lineSkeleton` with its law
`lineLaw`, the means `s_c` of the limit-count functional at the empty set,
`localExtinctionPowLimit lineSkeleton.mult ∅ c`, are fixed points of the tree system for every
`c ≤ 1` and strictly increasing in `c` at every rule: a continuum of fixed points. These are
`SurvivingLineWitness.isTreeSystemFixedPoint_sizeLimit` and `SurvivingLineWitness.sizeLimit_lt`
read through `MarkedGaltonWatson.localExtinctionPowLimit_empty`.

## Main results

* `CountableSkeleton.SurvivingLineWitness.localExtinctionPowLimit_empty_fixedPoints` — fixed
  points for every `c ≤ 1`, strictly increasing in `c` at every rule.

## Modeling decisions

* The functional is `MarkedGaltonWatson.localExtinctionPowLimit` at `A = ∅`, the one object of the
  fixed points `s_c`.

## Scope

* A witness: one law on one skeleton.

## Tags

witness, countable skeleton, line, fixed point, continuum
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SurvivingLineWitness

/-- **A continuum of fixed points on the surviving line**: the means of
`localExtinctionPowLimit lineSkeleton.mult ∅ c` are fixed points of the tree system for every
`c ≤ 1`, strictly increasing in `c ∈ [0, 1]` at every rule. -/
theorem localExtinctionPowLimit_empty_fixedPoints :
    (∀ c : ℝ≥0∞, c ≤ 1 → lineSkeleton.IsTreeSystemFixedPoint lineLaw.rows fun R =>
        ∫⁻ ω, localExtinctionPowLimit lineSkeleton.mult ∅ c R ω ∂lineLaw.productionArrayLaw) ∧
      ∀ (R : ℕ) (c c' : ℝ≥0∞), c < c' → c' ≤ 1 →
        ∫⁻ ω, localExtinctionPowLimit lineSkeleton.mult ∅ c R ω ∂lineLaw.productionArrayLaw <
          ∫⁻ ω, localExtinctionPowLimit lineSkeleton.mult ∅ c' R ω ∂lineLaw.productionArrayLaw := by
  simp only [localExtinctionPowLimit_empty]
  exact ⟨fun c hc => isTreeSystemFixedPoint_sizeLimit hc,
    fun R c c' hcc' hc' => sizeLimit_lt R hcc' hc'⟩

end SurvivingLineWitness

end CountableSkeleton

end PricedGrammars
