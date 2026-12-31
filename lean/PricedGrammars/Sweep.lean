/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module -- shake: keep-all

public import PricedGrammars.Sweep.CollisionRepeatMeasure
public import PricedGrammars.Sweep.CrossCollisionSystem
public import PricedGrammars.Sweep.CutSkeletonLaw
public import PricedGrammars.Sweep.DrawFamilyCollision
public import PricedGrammars.Sweep.ExactRepeatMeasure
public import PricedGrammars.Sweep.FinsetBrackets
public import PricedGrammars.Sweep.HeadExactGradient
public import PricedGrammars.Sweep.HeadExactSmallAtoms
public import PricedGrammars.Sweep.HeadExactStageSummable
public import PricedGrammars.Sweep.HeavyHeadFinite
public import PricedGrammars.Sweep.HeavyHeadMeasure
public import PricedGrammars.Sweep.KeptDrawRepeatMeasure
public import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass
public import PricedGrammars.Sweep.Laps.DecoratedLaw
public import PricedGrammars.Sweep.Laps.DecoratedSkeleton
public import PricedGrammars.Sweep.Laps.ForcedDrawLaw
public import PricedGrammars.Sweep.Laps.ForcedEntryDetour
public import PricedGrammars.Sweep.Laps.ForcedIdentification
public import PricedGrammars.Sweep.Laps.ForcedLawSearchInput
public import PricedGrammars.Sweep.Laps.ForcedLiveConditions
public import PricedGrammars.Sweep.Laps.ForcedStayBound
public import PricedGrammars.Sweep.Laps.ForcedStayDensity
public import PricedGrammars.Sweep.Laps.ForcedStayRounds
public import PricedGrammars.Sweep.Laps.ForcedStayRoundsAnyWidth
public import PricedGrammars.Sweep.Laps.ForcedStaySegments
public import PricedGrammars.Sweep.Laps.ForcedSupport
public import PricedGrammars.Sweep.Laps.LapsAtomBound
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
public import PricedGrammars.Sweep.Laps.LapsEntryCut
public import PricedGrammars.Sweep.Laps.LapsEntryCutLaw
public import PricedGrammars.Sweep.Laps.LapsInsidePath
public import PricedGrammars.Sweep.Laps.LapsNoChoiceLaw
public import PricedGrammars.Sweep.Laps.LapsSpentRows
public import PricedGrammars.Sweep.Laps.LapsSpine
public import PricedGrammars.Sweep.Laps.LapsSpineBound
public import PricedGrammars.Sweep.Laps.LapsSubcritical
public import PricedGrammars.Sweep.Laps.NoChoiceHeaviestMass
public import PricedGrammars.Sweep.Laps.PacedGreedySearch
public import PricedGrammars.Sweep.Laps.PairSkeletonCollision
public import PricedGrammars.Sweep.Laps.SettingStageLaws
public import PricedGrammars.Sweep.LawPoweredSumOrder
public import PricedGrammars.Sweep.NodeCostExponent
public import PricedGrammars.Sweep.PointBrackets
public import PricedGrammars.Sweep.Ramp.BoltzmannSweepBase
public import PricedGrammars.Sweep.Ramp.BudgetStageCounterPricing
public import PricedGrammars.Sweep.Ramp.BudgetedSweepNodeCount
public import PricedGrammars.Sweep.Ramp.ClassDensityCoordinates
public import PricedGrammars.Sweep.Ramp.ClassFamilyCollision
public import PricedGrammars.Sweep.Ramp.CounterLawDoors
public import PricedGrammars.Sweep.Ramp.CounterSkeleton
public import PricedGrammars.Sweep.Ramp.CounterSkeletonIdentification
public import PricedGrammars.Sweep.Ramp.CounterSkeletonTheory
public import PricedGrammars.Sweep.Ramp.ExactMeasureBridges
public import PricedGrammars.Sweep.Ramp.GeometricClockStages
public import PricedGrammars.Sweep.Ramp.IntervalCertificate
public import PricedGrammars.Sweep.Ramp.RampBudgetAttainability
public import PricedGrammars.Sweep.Ramp.RampBudgetStages
public import PricedGrammars.Sweep.Ramp.RampBudgetStrict
public import PricedGrammars.Sweep.Ramp.RampDensityRatio
public import PricedGrammars.Sweep.Ramp.RampFlatBaseObjective
public import PricedGrammars.Sweep.Ramp.RampLeastReadingFinite
public import PricedGrammars.Sweep.Ramp.RampNormalizerBound
public import PricedGrammars.Sweep.Ramp.RampProjectionPricing
public import PricedGrammars.Sweep.Ramp.RampRepeatConvexity
public import PricedGrammars.Sweep.Ramp.RampRepeatPenalty
public import PricedGrammars.Sweep.Ramp.RampRepeatPerturbation
public import PricedGrammars.Sweep.Ramp.RampRepeatStationaryPoint
public import PricedGrammars.Sweep.Ramp.RampRepeatStrength
public import PricedGrammars.Sweep.Ramp.RampStageLogBounds
public import PricedGrammars.Sweep.Ramp.RampStageSizeUniform
public import PricedGrammars.Sweep.Ramp.RampSweepBaseFacts
public import PricedGrammars.Sweep.Ramp.RatioReturnRate
public import PricedGrammars.Sweep.Ramp.RepeatDensityRatio
public import PricedGrammars.Sweep.Ramp.RepeatFrozenFactor
public import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
public import PricedGrammars.Sweep.Ramp.RepeatProjectionPumping
public import PricedGrammars.Sweep.Ramp.SizeCapCertificate
public import PricedGrammars.Sweep.Ramp.SizeCapCollisionSize
public import PricedGrammars.Sweep.Ramp.SizeCapContract
public import PricedGrammars.Sweep.Ramp.SizeCapCost
public import PricedGrammars.Sweep.Ramp.SizeCapCounterPricing
public import PricedGrammars.Sweep.Ramp.SizeCapEntropySlack
public import PricedGrammars.Sweep.Ramp.SizeCapExponent
public import PricedGrammars.Sweep.Ramp.SizeCapInvariant
public import PricedGrammars.Sweep.Ramp.SizeCapLogBounds
public import PricedGrammars.Sweep.Ramp.SizeCapNesting
public import PricedGrammars.Sweep.Ramp.SizeCapNestingFinite
public import PricedGrammars.Sweep.Ramp.SizeCapSizeFloor
public import PricedGrammars.Sweep.Ramp.SizeCapSpreadSize
public import PricedGrammars.Sweep.Ramp.SizeCapSpreadSizeAtBudget
public import PricedGrammars.Sweep.Ramp.SizeCapSpreadSizeCost
public import PricedGrammars.Sweep.Ramp.SizeCapStages
public import PricedGrammars.Sweep.Ramp.SizeCapTailFloor
public import PricedGrammars.Sweep.Ramp.SizeCapTruncationGap
public import PricedGrammars.Sweep.Ramp.SizeCapWindowBound
public import PricedGrammars.Sweep.Ramp.StageDrawLaw
public import PricedGrammars.Sweep.Ramp.StageLevelReadings
public import PricedGrammars.Sweep.Ramp.StageSizeFactorMonotone
public import PricedGrammars.Sweep.RepeatMeasure
public import PricedGrammars.Sweep.RunCollisionCount
public import PricedGrammars.Sweep.SizeCutDiscovery
public import PricedGrammars.Sweep.StageCheckpoints
public import PricedGrammars.Sweep.StageClock
public import PricedGrammars.Sweep.StageDiscoveryRate
public import PricedGrammars.Sweep.StageDrawCountBounds
public import PricedGrammars.Sweep.StageDrawRepeats
public import PricedGrammars.Sweep.StageImageRepeats
public import PricedGrammars.Sweep.StagePart
public import PricedGrammars.Sweep.StageReadingBounds
public import PricedGrammars.Sweep.StageTransfer
public import PricedGrammars.Sweep.SweepMeasureBasics

/-! # Sweep — drawing ever longer and more varied derivations

This folder proves the theory of the sweep: a run of independent draws, in stages indexed by a draw
count the caller holds, from a priced grammar, that aims to keep the expected repeat fraction of the
whole run under one budget `δ`. At every stage it draws from a draw law on the rooted labelled copy
of the grammar whose live part is the decorated skeleton (Laps) or the counter skeleton (the ramp),
and installs nothing:
the share vector at which that labelled copy prices the law, its door share vector, is a theorem,
never formed. Two sweeps are proved, to different extents, and neither is offered as the default:
the ramp is proved to keep the budget at every stage; for Laps, a stage search selects a setting
reading at most the budget when its outcome is marked met, and that the budget is ever met is not
proved. **Laps** draws the forced law on the decorated skeleton: each cyclic component carries a
minimum number of laps and a width, a node inside the component carries the count of laps still
owed, an *exit rule* (a rule of the component that offers an exit) met while laps are owed takes a
*forced stay*, and the caller's row keeps its ratios everywhere: it is restricted to the stays at a
forced stay and, when the switch is on, to the productions that reach a cyclic component at a node
carrying the reach bit, and is whole elsewhere — what moves is how long a cyclic component runs
and, with the switch on, whether one is entered. A *lap* is one forced stay and the caller's walk
from its continuation to the component's next exit rule: every entry into a cyclic component is
made to run a drawn number of laps. The **ramp** draws, at each stage, the law closest
in relative entropy to the base within the base's size-invariant family (a law whose likelihood
ratio to the base depends on the size alone) among those whose run-level expected repeat fraction is
at most `δ`, truncated at a frontier size; it keeps the base's law within every size, fades the
sizes the run has already drawn, and is drawn as the draw law of the counter skeleton's conditional
rows (the grammar constrained by a node counter that saturates at the frontier). Shared by both,
at the folder root, are the repeat measures that read a run's repeats, the stage clock, and
discovery: a run that reads at most `δ < 1` finds in expectation at least `(1 − δ)·N` distinct
derivations in its first `N` draws, and with that floor at every checkpoint its distinct count `U`
satisfies `ln U(N)/ln N → 1` almost surely. Neither sweep reads which cost family or base is in
force.

## Reading order

### The shared layer (folder root)

- `StageClock` — checkpoints with slack, stages, and the product law of a staged run.
- `StageCheckpoints` — growth of checkpoints with slack.
- `StageDrawCountBounds` — every stage draws at least twice.
- `SweepMeasureBasics` — the expected size of the first draws of a staged run.
- `StageDrawRepeats` — draw counts by stage, expected repeats and the cross collision mass.
- `DrawFamilyCollision` — the collision bound for a family of independent draws.
- `RunCollisionCount` — the expected collision count of a staged run.
- `CrossCollisionSystem` — the cross collision system of two laws and its subcritical tangent.
- `RepeatMeasure` — repeat measures: the readings of a run in stages.
- `ExactRepeatMeasure` — the expected repeat fraction as a repeat measure.
- `PointBrackets` — brackets for repeats concentrated at one outcome.
- `CutSkeletonLaw` — subcritical laws stay subcritical on the skeleton chosen by the cut flag.
- `CollisionRepeatMeasure` — the expected coinciding pairs as a repeat measure.
- `HeavyHeadMeasure` — the heavy head and the head-exact reading of a run.
- `HeadExactGradient` — the per-derivation gradient of the head-exact reading.
- `HeadExactSmallAtoms` — a candidate of small point masses keeps the head-exact reading in budget.
- `StageReadingBounds` — the floor of a stage's reading, over any repeat measure.
- `StagePart` — the stage part, the run totals and a stage's own discovery.
- `StageDiscoveryRate` — the density ratio, the floor `(1 − δ)·N` and the rate along checkpoints.
- `StageImageRepeats` — repeats of a staged run read through a map: the image repeats at least as
  often; a ceiling under bounded fibres.
- `StageTransfer` — from stage exponents to the discovery exponent of the run.
- `SizeCutDiscovery` — few derivations per size: discovery is paid for in size.
- `NodeCostExponent` — total nodes and nodes per distinct derivation of a run.
- `LawPoweredSumOrder` — the critical order of a finite law is at most one.

### `Laps/` — the decorated skeleton and the forced law

- `DecoratedSkeleton` — the decorated skeleton: minimum, width, switch, count labels.
- `DecoratedLaw` — the decorated rows, their door share vector, the forced law as an image.
- `ForcedDrawLaw` — the forced law of a setting is the draw law of the decorated rows.
- `ForcedLiveConditions` — the decorated rows with the start law meet the labelled-copy door's
  entry conditions.
- `LapsSpentRows` — spent copies fall back to the caller's row; the kept ratios.
- `LapsSubcritical` — subcriticality, finite expected size, the counting ceiling.
- `LapsDecorationSum` — the decoration sums that give the forced law's point masses.
- `ForcedSupport` — the support of the forced law.
- `LapsEntryCut` — cutting a derivation at its entries into cyclic components.
- `LapsEntryCutLaw` — below a spent node: down to the next entries the derivation follows the
  caller's law, and the pieces at the entries follow the forced law, independently.
- `LapsInsidePath` — a derivation's part inside a component and its passes of exit rules.
- `CyclicComponentSubtreeMass` — the largest subtree mass of a cyclic component; the forced-stay
  factor.
- `ForcedStaySegments` — segments (a forced stay and the walk on to the next exit rule), the
  forced-stay factor and no-choice components.
- `ForcedStayRounds` — bounds on the forced masses by rounds of the exit rules and by runs of forced
  stays.
- `ForcedStayRoundsAnyWidth` — the same bounds at every width of the component, and at every setting
  with the largest spent mass in place of the largest subtree mass.
- `LapsSpine` — forced stays along the paths below a node.
- `LapsSpineBound` — a bound, geometric in the minimum, on the forced masses of the derivations that
  enter the component.
- `LapsAtomBound` — with the switch on and a cyclic component below the start, every forced point
  mass is at most `1/((1 − ρ)·W)`, with `ρ < 1` a bound on the rows of the exit rules' stays and `W`
  a lower bound on the widths.
- `LapsNoChoiceLaw` — passes of exit rules of a no-choice component under the forced law.
- `PairSkeletonCollision` — the cross collision mass of two forced laws on the pair skeleton.
- `ForcedStayBound` — forced components, entries, pass loops (cycles of exit-free
  rules) and forced-stay counts.
- `ForcedStayDensity` — under a bounded forced-stay count: density, finite-horizon exponent,
  critical order.
- `ForcedEntryDetour` — with bounded entries, forcing never lowers the critical order.
- `PacedGreedySearch` — a greedy search with a pace rule and a hold over settings.
- `SettingStageLaws` — stage settings and stage laws from the search, stage by stage.
- `ForcedLawSearchInput` — the search over decorated settings; a stage reads the clock only up to
  the checkpoint that ends it.
- `ForcedIdentification` — the live part of the forced table agrees with the decorated skeleton
  below every copy the root reaches; its named law is the masked rows there, and its door share
  vector is the installed shares copy by copy.

### `Ramp/` — the size-invariant family and the projection

- `ClassFamilyCollision` — the collision mass of laws that agree with a base within size classes.
- `RatioReturnRate` — likelihood ratios depending on size alone: propagation and return rates.
- `ClassDensityCoordinates` — class densities of the family's closure on a finite set.
- `RepeatFrozenFactor` — freezing a size factor beyond a level.
- `RepeatDensityRatio` — the largest density ratio of a law against a base.
- `RepeatProjectionPumping` — pumping ingredients for the projection through a cyclic
  component.

### `Ramp/` — over every repeat measure

- `RepeatMeasureCommon` — the distinct count of an extended run, class masses in `ℝ`, convexity
  of relative entropy along mixtures, and elementary bounds on members and stages.
- `ExactMeasureBridges` — the exact measure's per-draw reading and gradient in the run's terms.
- `RampRepeatPenalty` — the penalised projection over a repeat measure.
- `RampRepeatConvexity` — convexity and the sufficiency of the stationarity form.
- `RampRepeatStrength` — the ramp: minimiser, stationarity form and strength.
- `RampRepeatStationaryPoint` — a stationary member exists and moves continuously with the strength.
- `RampRepeatPerturbation` — moving away from the ramp.
- `RampLeastReadingFinite` — the least-reading projection on a finite set.
- `RampDensityRatio` — density ratios and the staleness of sizes beyond a level.
- `RampNormalizerBound` — the frontier certificate: bounds on the untruncated ramp's inverse
  normaliser.
- `RampProjectionPricing` — at positive strength the untruncated ramp is no pricing of the grammar
  once the start reaches a cyclic component.
- `RampFlatBaseObjective` — the flat base's relative entropy and the penalised objective; at a base
  not uniform within a size the ramp is not the law of greatest entropy.

### `Ramp/` — stage laws under a budget

- `RampBudgetStages` — the repeat budget of a stage and the ingredients of its certificate.
- `RampBudgetAttainability` — nesting, attainability, frontier and strength of a stage.
- `RampStageLogBounds` — the normaliser of a stage law and its frontier ingredients.
- `RampSweepBaseFacts` — the base hypotheses of the cost bounds, on derivations.

### `Ramp/` — the sweep at a ratio cap

- `SizeCapStages` — stage laws at any ratio cap, truncated at the stage's frontier; the `Ramp`
  stage laws among them.
- `SizeCapTruncationGap` — the truncation gap, with and without a ratio cap.
- `SizeCapWindowBound` — the expected size of the stage laws from above, at a base spread over a
  window of sizes; a linear cost where the derivations of each size are boundedly many.
- `SizeCapCertificate` — the size bound on the inverse normaliser; the certificate.
- `SizeCapInvariant` — the repeat budget holds along the sweep.
- `SizeCapNesting` — the budget only gets harder to meet from stage to stage.
- `SizeCapNestingFinite` — the same on every grammar, one with finitely many derivations included.
- `SizeCapContract` — the sweep at every ratio cap is a budgeted sweep.
- `BudgetedSweepNodeCount` — with at most one derivation of each size and a budget below one, some
  stage law used so far has expected size linear in the draws; over the collision measure, a floor
  from the collision mass within sizes.
- `SizeCapEntropySlack` — from a stage to the next, relative entropy falls by at most the truncation
  tolerance.
- `SizeCapExponent` — density bounds, the discovery rate and the stage exponent.
- `SizeCapLogBounds` — logarithmic bounds on strength, relative entropy, size and frontier.
- `SizeCapSizeFloor` — floors on the expected size of the stage laws: logarithmic at every base,
  linear below a heavy mass, a power of the count where the derivations are few.
- `SizeCapTailFloor` — the stage laws beyond the short derivations and beyond the frontier.
- `StageSizeFactorMonotone` — a history no staler at a larger size keeps one stage's size factor
  nondecreasing.
- `SizeCapCost` — the cost of the sweep at a spread base, and at one spread outside a heavy set.

### `Ramp/` — the counter skeleton, the base and certificates

- `CounterSkeleton` — the counter skeleton and the share vector of a size factor.
- `CounterSkeletonTheory` — its admissibility, derivations, pricing and rows.
- `StageDrawLaw` — the law of a positive size-class factor is the draw law of the counter skeleton's
  conditional rows.
- `CounterLawDoors` — the chart's entry conditions for a size factor's law on the counter skeleton.
- `BudgetStageCounterPricing` — a stage law of a size factor priced on the counter skeleton.
- `SizeCapCounterPricing` — the stage laws at any ratio cap priced on the counter skeleton.
- `BoltzmannSweepBase` — the Boltzmann base as a sweep base: point masses, spread, moments.
- `IntervalCertificate` — the certificate read from lower and upper strata.
- `CounterSkeletonIdentification` — at a positive class factor the live part of the stage table is
  the counter skeleton, by an isomorphism of skeletons with starts carrying the named law to the law
  of the class factor.

### Also in this folder

The lines below are the titles of the modules, not statements: a title leaves hypotheses out, and
they stand in the module.

* `FinsetBrackets` — Brackets for repeats concentrated on finitely many outcomes
* `HeadExactStageSummable` — The stage part of the head-exact reading is a convergent series
* `HeavyHeadFinite` — The heavy head of a probability law at a threshold t > 0 has at most 1/t
  members
* `KeptDrawRepeatMeasure` — The kept-draw measure: a repeat measure of gradient bound `Λ`
* `NoChoiceHeaviestMass` — The heaviest forced mass on a cyclic component whose stays leave no
  choice
* `GeometricClockStages` — The first three stages on the geometric clock
* `RampBudgetStrict` — Strict attainability of the repeat budget
* `RampStageSizeUniform` — A base uniform within every size makes every stage law of the ramp
  uniform within every size
* `SizeCapCollisionSize` — The cost of the sweep at every base, at the collision measure
* `SizeCapSpreadSize` — The cost of the sweep at every base
* `SizeCapSpreadSizeAtBudget` — The cost of the sweep at the budget itself
* `SizeCapSpreadSizeCost` — The cost of the sweep at every base of a grammar
* `StageLevelReadings` — Reading a stage of the sweep level by level

## Main results

Names are full; the hypotheses listed are those a reader would otherwise assume away.

- `PricedGrammars.StageClock.mul_le_integral_distinctCountUpto_of_runReading_le` — a run
  whose first `M ≥ 1` draws read at most `δ` under any repeat measure has `𝔼 U(M) ≥ (1 − δ)·M`.
- `PricedGrammars.StageClock.ae_tendsto_log_distinctCountUpto_of_floor` — on checkpoints
  with slack, a linear floor on `𝔼 U` at every checkpoint gives `ln U(N)/ln N → 1` almost surely.
- `PricedGrammars.Laps.DecoratedSkeleton.isSubcriticalLaw_maskedRows` — for a proper
  subcritical caller's law, the decorated rows are subcritical at every setting.
- `PricedGrammars.Laps.DecoratedSkeleton.chart_installedShares` — the chart at the lifted charge
  maps `installedShares`, the door share vector of the decorated rows, back to them; positive
  charge, strictly positive law, and the decorated rows subcritical (a hypothesis, which
  `isSubcriticalLaw_maskedRows` above supplies for a proper subcritical law).
- `PricedGrammars.Laps.DecoratedSkeleton.lintegral_nodeCount_forcedLaw_lt_top` — the
  forced law has finite expected size at every setting; proper subcritical law.
- `PricedGrammars.Laps.DecoratedSkeleton.forcedLaw_singleton_le_of_le_width` — every
  atom is at most `1/((1 − ρ)·W)` when the stays of exit rules are priced at most `ρ < 1`, every
  width is at least `W ≥ 1` and a cyclic component is reachable from the start; proper subcritical
  law, the switch on.
- `PricedGrammars.Laps.DecoratedSkeleton.lawCountingFunction_forcedLaw_le` — the
  counting ceiling of the forced law at every setting, through the decorated powered sum.
- `PricedGrammars.Laps.lawCriticalOrder_derivationMeasure_le_forcedLaw` — under a bound
  on the entries into the forced cyclic components, the critical order of the forced law (the
  infimum of the orders at which its powered sum is finite) is never below the caller's;
  proper, strictly positive, subcritical law.
- `PricedGrammars.Laps.DecoratedSkeleton.lawCriticalOrder_forcedLaw_eq_derivationMeasure`
  — for the same laws, the two critical orders are equal under bounded entries when no component on
  which more than one lap can be owed has a fresh reference (a second child inside the component) on
  a pass loop (a cycle of exit-free rules).
- `PricedGrammars.StageSearch.SearchInput.read_installed_le_of_met` — a search outcome
  marked met selects a setting whose reading is at most the budget.
- `PricedGrammars.CappedRamp.isBudgetedSweep_stageLaws` — at every ratio cap and every
  repeat measure the ramp is a budgeted sweep, against a base charging every outcome with
  unbounded sizes of positive mass, on checkpoints with slack, `δ > 0`, `η > 0`.
- `PricedGrammars.Skeleton.ratioCap_isBudgetedSweep_of_derivations` — the same on
  the derivations of a productive grammar with a proper, strictly positive, subcritical base,
  when a cyclic component is reachable from the start.
- `PricedGrammars.Skeleton.ratioCap_stageLaws_counter_pricing` — every stage law, read
  through the counter, is a pricing output on the counter skeleton at the stage's frontier, or on
  that skeleton masked to the size classes of positive factor; productive grammar, proper, strictly
  positive, subcritical base, checkpoints with slack, `δ > 0`, `η > 0`.
- `PricedGrammars.Skeleton.derivationMeasure_ne_rampTruncatedProjection_top` —
  untruncated, the ramp at positive strength is the law of no proper, strictly positive,
  subcritical rows; productive, proper, strictly positive, subcritical base, a history of
  probability laws, a stage of at least two draws, the start reaching a cyclic component.
- `PricedGrammars.CappedRamp.stageLaws_discovery_rate_of_derivations` — the ramp's run
  has `ln U(N)/ln N → 1` almost surely; productive, proper, strictly positive, subcritical base,
  a cyclic component reachable, checkpoints with slack, `0 < δ < 1`, `η > 0`.
- `PricedGrammars.Skeleton.ratioCap_sweep_log_upper_of_heavySpread` — logarithmic
  stage laws at a base spread outside a heavy set of share `h` at most; productive,
  proper, strictly positive, subcritical base, a cyclic component reachable, a gradient bound `Λ`
  with `h·Λ < δ`, `η > 0`, checkpoints with slack.

## Modeling decisions

- **A run is indexed by its draw count.** Checkpoints with slack cut the draws into stages; the
  run's law is the product of its stage laws, so a stage's law depends only on the clock up to
  the checkpoint ending it.
- **Repeat measures.** The budget is read by an abstract repeat measure; the exact measure (the
  expected repeat fraction `1 − 𝔼 U(N)/N`), the collision measure (expected coinciding pairs) and
  the head-exact reading are instances, and the ramp's theory is proved over every one of them.
- **Pricing coordinates only.** Neither sweep installs shares: Laps draws from the draw law of the
  decorated rows, the ramp from the draw law of the counter skeleton's conditional rows. The
  share vector at which each labelled copy prices its law, its door share vector (for Laps the
  shares the chart reads off at a lifted charge, for the ramp the shares the chart reads off on the
  counter skeleton), is a theorem about the law, never formed by the run. A law is named by a
  property (the forced law, the closest size-invariant law) and proved a proper, strictly positive,
  subcritical pricing output on its labelled copy; no row is edited.
- **Size is the node count**, and the ramp's family is the size-invariant family truncated at a
  frontier `J`: sizes at or beyond `J` share one factor. A stage's frontier is the least level
  that qualifies under a ratio cap, a certified bound (at most `e^{λΛ}`) on the density ratio of
  the ramp against the base; the results hold at every ratio cap, the ramp's own among them.
- **Settings of Laps** are a minimum and a positive width per cyclic component and a switch;
  the forced law is the image of the decorated law under forgetting the labels.
- **No comparison.** The two sweeps are proved on their own terms; nothing here ranks them.

## Scope

- Most ramp statements on derivations assume a cyclic component reachable from the start; with an
  acyclic reach a level may fail to qualify, and nothing is said about the cost or the size of the
  fallback law. The nesting of the budgets and the monotone least relative entropy ask for none and
  cover the stages that use it, and the relative entropies of two consecutive stages are compared
  wherever the later strength is finite (`SizeCapNestingFinite`).
- The untruncated ramp at positive strength is the law of no pricing. The truncated ramp is proved a
  pricing output on the counter skeleton; it can be one on the grammar itself only if its ratio to
  the base is one constant over the derivations that visit a cyclic component
  (`Skeleton.ratio_eq_of_derivationMeasure_eq_rampTruncatedProjection`).
- The ramp's cost is proved logarithmic at a spread base (the flat base with a non-rigid cyclic
  component reachable, a base with a positive order-one gap, some bases with a zero gap) and at a
  base spread outside a heavy set whose share times the gradient bound is below the budget. It is
  proved at least linear at every budget below a heavy mass kept at every size, and where the
  derivations of each size are boundedly many; at least a power of the count where the derivations
  below each size are polynomially many; and at most the sizes needed for a window that spreads its
  mass over as many derivations as draws. Neither the order-one gap nor a rigid reach decides it:
  `ZeroGapCostWitness` has a zero gap with a logarithmic cost, and a zero gap on a rigid reach with
  a cost of the order of the square root of the count. With a cyclic component reachable, let the
  spread size be the least expected size of a size-invariant law that puts at most a given share on
  its heavy derivations (`CappedRamp.spreadSize`): at every base a stage law's expected size is at
  least the spread size at a share above the budget, and at most a constant times one plus the
  spread size at a share whose product with the gradient bound is at most the budget
  (`SizeCapSpreadSizeCost`); between the regimes above no closed form of that size is given. At an
  exact tie between a rigid and a non-rigid component the cost at the exact measure is proved linear
  at every budget below the rigid component's share `π_A` (`TiedBranchThresholdWitness`) and of
  logarithmic order at every budget from `π_A` on, below one (`TiedBranchEdgeWitness`).
- The floor on a stage law's expected size beyond the short derivations is proved at or beyond the
  frontier, and below it under a rising size factor; whether the survival ratio
  `μ_j(|τ| ≥ n)/P(|τ| ≥ n)` is nondecreasing in the size at the flat base, with a cyclic component
  reachable, which would give the floor there with no further hypothesis, is OPEN.
- The ramp's strength is not monotone along the stages: `SelfLoopTailStrengthDipWitness` shows a
  certified dip. Whether it is eventually nondecreasing along them, with a cyclic component
  reachable, is OPEN.
- Laps: the counting ceiling holds at every setting and the critical order is never lowered under
  bounded entries; it is kept exactly under bounded entries with no fresh reference on a pass
  loop. With bounded entries but a fresh reference on a pass loop the exponent lies between the
  caller's and one, and it is raised on `PassLoopForcedOrderWitness`; which such settings raise it,
  and by how much, is OPEN.
- Laps carries no size statement, and its density bound against the caller's law needs a bounded
  forced-stay count: without one the ratio can grow with the number of entries
  (`ForcedDensityWitness`).
- The search proves only what its outcome selects; that a budget is ever met at a stage of Laps
  is not proved here, and the readings are inputs. No statement bounds the run-level repeat
  fraction of Laps.
- The ramp's statements along the sweep, and others, take checkpoints with slack,
  `IsSlackCheckpoints N σ`; the one clock proved to
  have slack is `StageClock.isSlackCheckpoints_geometricCheckpoints_one`, the geometric clock
  from `1` at slack `1`, in `Sweep/StageClock`.

## Tags

sweep, Laps, ramp, repeat budget, repeat measure, stage clock, discovery, decorated skeleton,
forced law, counter skeleton, size-invariant family
-/
