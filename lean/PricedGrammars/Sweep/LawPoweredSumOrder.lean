/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.StageDrawRepeats
import PricedGrammars.Classical.InformationTheory.DataProcessing

/-!
# The critical order of a finite law is at most one

The law-level critical order of a finite law on a countable set is at most one: at order one the
powered sum is the total mass. Two order facts about the powered sums of a proper law of a grammar
are proved in other modules and named below.

## Main results

* The antitone powered sum of a proper law is
  `PricedGrammars.DerivationLaw.Collision.PoweredSums`'s
  `Skeleton.poweredSum_antitone_of_isProperLaw`, and its finiteness above the discovery
  exponent is `PricedGrammars.Estimation.CountDivergenceProjection`'s
  `Skeleton.poweredSum_ne_top_of_discoveryExponent_lt`.
* `StageClock.lawCriticalOrder_le_one` — a finite measure on a countable set with measurable
  singletons has law-level critical order at most `1`.

## Modeling decisions

* The law-level critical order is `StageClock.lawCriticalOrder`, an infimum in `EReal`; the bound
  uses only that the singleton masses sum to the total mass.

## Scope

The bound is one-sided: `≤ 1` does not locate the critical order.

## Tags

powered sum, critical order, discovery exponent, proper law
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

end Skeleton

namespace StageClock

/-- **The critical order of a finite law on a countable set is at most one**: at order one the
powered sum is the total mass. -/
theorem lawCriticalOrder_le_one {T : Type*} [MeasurableSpace T] [Countable T]
    [MeasurableSingletonClass T] (μ : Measure T) [IsFiniteMeasure μ] :
    lawCriticalOrder μ ≤ 1 := by
  rw [lawCriticalOrder_eq]
  refine sInf_le ⟨1, ?_, by norm_num⟩
  simp only [Set.mem_ofPred_eq, ENNReal.rpow_one, InformationTheory.tsum_measure_singleton]
  exact measure_ne_top μ _

end StageClock

end PricedGrammars
