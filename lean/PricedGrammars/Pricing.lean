/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module -- shake: keep-all

public import PricedGrammars.Pricing.ChargeCeiling
public import PricedGrammars.Pricing.ChargeCeilingBound
public import PricedGrammars.Pricing.ChargeCeilingInvariance
public import PricedGrammars.Pricing.ChargeDepthTail
public import PricedGrammars.Pricing.ChargeDepthTailChart
public import PricedGrammars.Pricing.ChargeDepthTailPerron
public import PricedGrammars.Pricing.ChargeReadoutRecharge
public import PricedGrammars.Pricing.ChargeReciprocalConcave
public import PricedGrammars.Pricing.ChargeRescale
public import PricedGrammars.Pricing.ChargeSelfCompensation
public import PricedGrammars.Pricing.ChargeTiltLimitShare
public import PricedGrammars.Pricing.ChargedCertificate
public import PricedGrammars.Pricing.ChargedChartBijection
public import PricedGrammars.Pricing.ChargedDerivationClosedForm
public import PricedGrammars.Pricing.ChargedGauge
public import PricedGrammars.Pricing.ChargedLocality
public import PricedGrammars.Pricing.ChargedMagnitudes
public import PricedGrammars.Pricing.ChargedMaxDerivationProb
public import PricedGrammars.Pricing.ChargedSolveAnalytic
public import PricedGrammars.Pricing.ChargedSolveFaceAnalytic
public import PricedGrammars.Pricing.ChartBJacobian
public import PricedGrammars.Pricing.ChartCoordinates
public import PricedGrammars.Pricing.CheapestShares
public import PricedGrammars.Pricing.ClosedFaceExpectedCharge
public import PricedGrammars.Pricing.ClosedFaceGrowthBound
public import PricedGrammars.Pricing.ClosedFaceLimits
public import PricedGrammars.Pricing.ClosedFacePricing
public import PricedGrammars.Pricing.ClosedShareProductiveSupport
public import PricedGrammars.Pricing.ClosedShareProductiveSupportAlgebraic
public import PricedGrammars.Pricing.ClosedShareProductiveSupportLimit
public import PricedGrammars.Pricing.ComponentPassSolve
public import PricedGrammars.Pricing.ComponentSystems
public import PricedGrammars.Pricing.Condensation
public import PricedGrammars.Pricing.ConditionedImport
public import PricedGrammars.Pricing.ConditionedKeptLaw
public import PricedGrammars.Pricing.ConditionedKeptTransport
public import PricedGrammars.Pricing.ConditionedSkeleton
public import PricedGrammars.Pricing.ConditionedSubcritical
public import PricedGrammars.Pricing.ConditionedSupportRestriction
public import PricedGrammars.Pricing.CountSystem
public import PricedGrammars.Pricing.CriticalClassDecidable
public import PricedGrammars.Pricing.CriticalClassWallDecidable
public import PricedGrammars.Pricing.CriticalClassWallRational
public import PricedGrammars.Pricing.CriticalTiltWall
public import PricedGrammars.Pricing.CutSkeletonChartRadius
public import PricedGrammars.Pricing.CyclicBlockRadius
public import PricedGrammars.Pricing.CyclicBlockRadiusClass
public import PricedGrammars.Pricing.DerivationRecharge
public import PricedGrammars.Pricing.DirichletConductance
public import PricedGrammars.Pricing.DoubleStayExitWitness
public import PricedGrammars.Pricing.DrawnChartSafety
public import PricedGrammars.Pricing.EnergyExpectation
public import PricedGrammars.Pricing.EnergyGap
public import PricedGrammars.Pricing.EqualBill
public import PricedGrammars.Pricing.EscortAdmission
public import PricedGrammars.Pricing.EscortRows
public import PricedGrammars.Pricing.ExchangeRateAtWall
public import PricedGrammars.Pricing.ExchangeRateAtWallClasses
public import PricedGrammars.Pricing.ExchangeRateAtWallRange
public import PricedGrammars.Pricing.ExpectedChargeResolvent
public import PricedGrammars.Pricing.ExpectedChargeSupersolutions
public import PricedGrammars.Pricing.ExpectedSizeChargeBound
public import PricedGrammars.Pricing.FamilyBaseReadout
public import PricedGrammars.Pricing.FinishingFrontier
public import PricedGrammars.Pricing.FinishingLawDecidable
public import PricedGrammars.Pricing.FinishingProbabilityAlgebraic
public import PricedGrammars.Pricing.FinishingWallCoordinate
public import PricedGrammars.Pricing.FlatBaseLaws
public import PricedGrammars.Pricing.FlatBaseMaxEntropy
public import PricedGrammars.Pricing.GatePass
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.Pricing.GeometricMixture
public import PricedGrammars.Pricing.GeometricMixtureBeyondUnit
public import PricedGrammars.Pricing.GeometricMixtureDrawnRows
public import PricedGrammars.Pricing.GeometricMixtureRows
public import PricedGrammars.Pricing.HeightStartRowGraphWitness
public import PricedGrammars.Pricing.ImportedLawChart
public import PricedGrammars.Pricing.ImportedLawSupport
public import PricedGrammars.Pricing.KeptRestrictionMeanMatrix
public import PricedGrammars.Pricing.LawCodeRenaming
public import PricedGrammars.Pricing.LawDialDenominator
public import PricedGrammars.Pricing.LawDialRational
public import PricedGrammars.Pricing.LawFamilyShares
public import PricedGrammars.Pricing.LinearComponentLimit
public import PricedGrammars.Pricing.LinearWallLimits
public import PricedGrammars.Pricing.LocalReadOffLimits
public import PricedGrammars.Pricing.MaskChargeLimit
public import PricedGrammars.Pricing.MaskChargeRadius
public import PricedGrammars.Pricing.MaskGatePricing
public import PricedGrammars.Pricing.MaskLimitOperator
public import PricedGrammars.Pricing.MaskPricingFrom
public import PricedGrammars.Pricing.MaskShares
public import PricedGrammars.Pricing.MaximalCriticalComponent
public import PricedGrammars.Pricing.MeanShape
public import PricedGrammars.Pricing.MeanShapeFixedPoints
public import PricedGrammars.Pricing.MeanShapeForcing
public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.Pricing.NamedLawInstancesBase
public import PricedGrammars.Pricing.NamedLawSupport
public import PricedGrammars.Pricing.NamedTargetDivergence
public import PricedGrammars.Pricing.NaturalDomain
public import PricedGrammars.Pricing.NaturalDomainComponents
public import PricedGrammars.Pricing.NaturalDomainFace
public import PricedGrammars.Pricing.NaturalDomainGauge
public import PricedGrammars.Pricing.NaturalDomainInterior
public import PricedGrammars.Pricing.NaturalDomainLines
public import PricedGrammars.Pricing.NonnegFunPricing
public import PricedGrammars.Pricing.OneReferenceCeiling
public import PricedGrammars.Pricing.OneRowShares
public import PricedGrammars.Pricing.OneRuleSolvedCharge
public import PricedGrammars.Pricing.OneRuleSolvedChargeConjugates
public import PricedGrammars.Pricing.OneRuleTotallyRealCleared
public import PricedGrammars.Pricing.OutputLowerBound
public import PricedGrammars.Pricing.OutputPowerOfTwoBound
public import PricedGrammars.Pricing.PathClassSafety
public import PricedGrammars.Pricing.PivotCoordinates
public import PricedGrammars.Pricing.PoleLimit
public import PricedGrammars.Pricing.PoleOrder
public import PricedGrammars.Pricing.PreconditionPricing
public import PricedGrammars.Pricing.PricedDepthTail
public import PricedGrammars.Pricing.PricedOutputCharacterization
public import PricedGrammars.Pricing.PricedRadiusMargin
public import PricedGrammars.Pricing.PricingCode
public import PricedGrammars.Pricing.PricingComparisonDecidable
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Pricing.PricingOutputLipschitz
public import PricedGrammars.Pricing.PricingOutputStopRate
public import PricedGrammars.Pricing.ProductionChargeMonotonicity
public import PricedGrammars.Pricing.ProductiveSupport
public import PricedGrammars.Pricing.RadiusZeroLimit
public import PricedGrammars.Pricing.RationalChartReadOff
public import PricedGrammars.Pricing.ReachAgreementSolve
public import PricedGrammars.Pricing.ReducibleWallCone
public import PricedGrammars.Pricing.ReducibleWallHull
public import PricedGrammars.Pricing.ReducibleWallHullApproach
public import PricedGrammars.Pricing.ReducibleWallPositiveApproach
public import PricedGrammars.Pricing.ReferencelessRulePricing
public import PricedGrammars.Pricing.RowEntropySolvedChargeForm
public import PricedGrammars.Pricing.RungAxisForcing
public import PricedGrammars.Pricing.RungFixedPointBelowHarmonic
public import PricedGrammars.Pricing.RungFixedPointExistence
public import PricedGrammars.Pricing.RungForcing
public import PricedGrammars.Pricing.RungMonotone
public import PricedGrammars.Pricing.SafeTiltWall
public import PricedGrammars.Pricing.ShareBox
public import PricedGrammars.Pricing.ShareGauge
public import PricedGrammars.Pricing.ShareIdentifiability
public import PricedGrammars.Pricing.ShareMixing
public import PricedGrammars.Pricing.ShareRatioBound
public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.Pricing.ShareScalePath
public import PricedGrammars.Pricing.ShareShrinkFloor
public import PricedGrammars.Pricing.ShareSlice
public import PricedGrammars.Pricing.ShareSoftmax
public import PricedGrammars.Pricing.ShareSubnormalized
public import PricedGrammars.Pricing.ShareTransferMonotonicity
public import PricedGrammars.Pricing.SizeBiasedClosedShare
public import PricedGrammars.Pricing.SizeBiasedIrreducible
public import PricedGrammars.Pricing.SizeBiasedShares
public import PricedGrammars.Pricing.SizeBiasedSupport
public import PricedGrammars.Pricing.SizeTargetClosest
public import PricedGrammars.Pricing.SizeTargetImport
public import PricedGrammars.Pricing.SizeTargetLiveSupport
public import PricedGrammars.Pricing.SizeTargetParameter
public import PricedGrammars.Pricing.SizeTargetPositiveBase
public import PricedGrammars.Pricing.SizeTargetReading
public import PricedGrammars.Pricing.SizeTiltAlgebraic
public import PricedGrammars.Pricing.SizeTiltLimitAmplitude
public import PricedGrammars.Pricing.SizeTiltLimitBelow
public import PricedGrammars.Pricing.SizeTiltLimitCritical
public import PricedGrammars.Pricing.SizeTiltLimitCutSkeleton
public import PricedGrammars.Pricing.SizeTiltLimitCutSkeletonSupport
public import PricedGrammars.Pricing.SizeTiltLimitCutSkeletonValue
public import PricedGrammars.Pricing.SizeTiltLimitExistence
public import PricedGrammars.Pricing.SizeTiltLimitGeneric
public import PricedGrammars.Pricing.SizeTiltLimitMiddle
public import PricedGrammars.Pricing.SizeTiltLimitPerronData
public import PricedGrammars.Pricing.SizeTiltLimitSupport
public import PricedGrammars.Pricing.SizeTiltLimitValue
public import PricedGrammars.Pricing.SizeTiltWallFiniteNormaliserValue
public import PricedGrammars.Pricing.SizeTiltWallRadius
public import PricedGrammars.Pricing.SoftmaxBounds
public import PricedGrammars.Pricing.SoftmaxChartSmooth
public import PricedGrammars.Pricing.SolvedChargeAlgebraic
public import PricedGrammars.Pricing.SolvedChargeDegree
public import PricedGrammars.Pricing.SolvedChargeDyadicMonomial
public import PricedGrammars.Pricing.SolvedChargeExponent
public import PricedGrammars.Pricing.SolvedChargeExponentFloor
public import PricedGrammars.Pricing.SolvedChargeExponentOutput
public import PricedGrammars.Pricing.SolvedChargeExponentPositive
public import PricedGrammars.Pricing.SolvedChargeExponentRules
public import PricedGrammars.Pricing.SolvedChargeLoop
public import PricedGrammars.Pricing.SolvedChargeParityCone
public import PricedGrammars.Pricing.SolvedChargeParityConjugates
public import PricedGrammars.Pricing.SolvedChargeParityEmbedding
public import PricedGrammars.Pricing.SolvedChargeParityRealRoots
public import PricedGrammars.Pricing.SolvedChargeParityTower
public import PricedGrammars.Pricing.StoppedPathLogPrice
public import PricedGrammars.Pricing.StoppedPathPrice
public import PricedGrammars.Pricing.StoppedPaths
public import PricedGrammars.Pricing.SubcriticalLawDecidable
public import PricedGrammars.Pricing.SubfieldChartReadOff
public import PricedGrammars.Pricing.TargetChargeShares
public import PricedGrammars.Pricing.ThinnedChart
public import PricedGrammars.Pricing.ThinnedSkeleton
public import PricedGrammars.Pricing.ThomsonEnergy
public import PricedGrammars.Pricing.ThomsonEquality
public import PricedGrammars.Pricing.ThomsonMatrices
public import PricedGrammars.Pricing.TotallyRealSolvedChargeConstruction
public import PricedGrammars.Pricing.TotallyRealSolvedChargeFractions
public import PricedGrammars.Pricing.UnitChargePositive
public import PricedGrammars.Pricing.UnnormalizedSharePricing
public import PricedGrammars.Pricing.WallAnyApproach
public import PricedGrammars.Pricing.WallApproachPaths
public import PricedGrammars.Pricing.WallDirectionLimits
public import PricedGrammars.Pricing.WallDirections
public import PricedGrammars.Pricing.WallEndSharesAlgebraic
public import PricedGrammars.Pricing.WallShareSizeBiased
public import PricedGrammars.Pricing.WithinSizeConditional
public import PricedGrammars.Pricing.WitnessPivotCoordinates
public import PricedGrammars.Pricing.ZeroChargeChart
public import PricedGrammars.Pricing.ZeroChargeChartInverse
public import PricedGrammars.Pricing.ZeroChargePositivity

/-! # Pricing — share vectors, the chart and the pricing output

Pricing turns a skeleton, a positive charge `γ` and a share vector `m` into probabilities.
From the solved charges `Γ̄`, the fixed point of the charged operator, each production of a
rule `R` receives `P(p|R) = m_p·Γ̄(R) / (n_R·Γ̄(p))`, with `Γ̄(p) = γ_p + Σ_S c_p(S)·Γ̄(S)` the
solved charge through the production. Probabilities are only ever this output, never an input.
This folder proves that output proper, strictly positive and subcritical at every share vector
and every positive charge, on a productive skeleton; that
the chart `m ↦ P` is a bijection from share vectors onto the proper, strictly positive,
subcritical laws; and that the chart and the solve are analytic. It treats the share coordinates
(the slice, mixing, identifiability, the softmax chart), the closed faces of the share simplex
read through their support masks, and masks at the pricing. An external law enters only by
the chart, which reads off it, through its accumulated charge, the unique share vector that prices
to it, and for a law named by a weight table the same reading gives the share vector that is
installed. Also here: the re-charge `γ ↦ γ·e^h`; how the output answers a change of charge
(monotonicity in a production's charge: lowering one production's charge raises its output and
lowers its rivals'; self-compensation: a production gains probability exactly when the solved
charge through it grows less than its rule's); the charge ceiling (at fixed shares, one constant
strictly below one bounds the spectral radius of the mean matrix at every positive charge); the
component-by-component solve on the condensation; the named bases (the flat base, the base of a cost
family); and the mean-shape operators (other weighted means of the production charges), among which
equal contributions at every fixed point, or monotonicity with the bound `n_R·min_p γ_x(p)`, single
out the harmonic one.

## Reading order

### The pricing output and the chart

* `PricingOutput` — the pricing output, priced grammars, external laws, and the chart in both
  directions (it prices share vectors and reads share vectors off laws).
* `UnnormalizedSharePricing` — the operator at unnormalised shares, which need not sum to the
  production count.
* `ChargedChartBijection` — the chart at a positive charge is a bijection onto the subcritical
  positive laws.
* `PricedOutputCharacterization` — the output among external laws; the expected charge as a
  centroid.
* `PricedRadiusMargin` — the safety of a priced grammar in one statement: proper, strictly
  positive output, the affine identity, a radius margin below one, floors on the rows.
* `DrawnChartSafety` — the drawn rows of a share vector are safe, and their law is the derivation
  law.
* `ChargedSolveAnalytic` — the solve and the chart are analytic in the charge and the shares.
* `PreconditionPricing` — the preconditioned skeleton carries the pricing of the reachable rules.
* `ReachAgreementSolve` — skeletons agreeing on a reach price it alike.
* `ReferencelessRulePricing` — the priced row of a rule whose productions reference nothing.
* `RowEntropySolvedChargeForm` — the row entropy written in solved charges is the Shannon
  entropy of the row.
* `CountSystem` — the count matrix and the count system of a count vector, and its Neumann solve.

### Share vectors and the softmax chart

* `ShareSlice` — the share-normalised slice and the closed faces of the share simplex.
* `ShareSubnormalized` — share vectors summing to at most the production count.
* `ShareShrinkFloor` — the floor of a shrink toward equal shares.
* `ShareMixing` — share vectors mix and assemble rule by rule, and price safely.
* `ShareIdentifiability` — the derivation law identifies the shares exactly at the visited rules.
* `ShareSoftmax` — the softmax chart onto the open share simplex; fibres are per-rule shifts.
* `SizeTargetReading` — the size-tilted reading of a weight table: its live preconditioned support
  and the named law of the scaled table below the radius of convergence of its size series, proper,
  strictly positive, subcritical, priced at one share vector; its rows are the recast table.
* `SizeTargetParameter` — the parameter rule of the size-tilted reading: the expected size
  continuous and strictly increasing in the scale, its limits, one scale per target; the default
  target; the recast table at the target, imported exactly, installs the share vector the chart
  reads off it.
* `SizeTargetImport` — the recast of a proper law at scale one, imported exactly: the exact cases
  at scale one (a subcritical law; a supercritical law conditioned on finishing), the odds kept
  within a size and what no subcritical law can keep.
* `SizeTargetClosest` — the size-tilted reading is the law of its expected size closest to the
  table in relative entropy, and the only one at that distance (the Gibbs variational principle
  for the size tilt), with only `ω ≥ 0` assumed.
* `SizeTargetLiveSupport` — forgetting the live preconditioned support is an injective map onto
  the derivations of positive weight keeping size and weight; sums, the size transform at every real
  value of the size variable and the size-tilt rows agree on the support and on the grammar, with no
  live-start assumption.
* `SoftmaxBounds` — elementary softmax bounds, read on the share chart.
* `SoftmaxChartSmooth` — the share chart is analytic, with the softmax block as differential.
* `ChartBJacobian` — the softmax Jacobian block along a logit ray.
* `ShareGauge` — the moment map of share logits and the gauge of per-rule logit shifts.
* `ShareBox` — the share box, and the compactness of the closed share vectors.
* `ChartCoordinates` — local share coordinates, the drawn rows and their differential.

### Closed faces and masks at the pricing

* `GatedShare` — the points of the closed share simplex whose support keeps every rule productive.
* `ClosedFacePricing` — pricing a closed share vector by its support mask.
* `ClosedFaceLimits` — approaching a closed face: continuity on a productive face, blow-up off it.
* `ChargedSolveFaceAnalytic` — the solve and the chart extend analytically across a productive
  face.
* `MaskShares` — masks at a general charge and shares: the restriction and the count-kept operator.
* `MaskGatePricing` — the gate, the from-zero solve and the production-count-kept convention.
* `ProductiveSupport` — shares that may vanish: the solved charge as the one solution of the pricing
  equation when the productions of positive share form a productive grammar.
* `MaskChargeLimit` — a charge family blowing up off a kept set.
* `MaskLimitOperator` — the limit operator when the kept set does not derive everywhere.
* `MaskChargeRadius` — the radius when every terminal production is priced away.

### Charges at the pricing

* `ChargeRescale` — rescaling a charge, and the normal form of a positive charge.
* `ChargeReadoutRecharge` — the readout of a priced grammar, and the re-charge `γ·exp h`.
* `ProductionChargeMonotonicity` — lowering one production's charge raises its output and lowers its
  rivals'.
* `ChargeSelfCompensation` — how the chart answers a change of charge, from a ratio of outputs.
* `DerivationRecharge` — cheapening the productions a derivation uses never lowers it.
* `ChargeCeiling` — the charge ceiling at general shares and its non-uniformity.
* `ChargeCeilingBound` — no charge brings the mean matrix near criticality at fixed shares.
* `ChargeCeilingInvariance` — what the ceiling reads: invariance under relabelling productions.
* `OneReferenceCeiling` — the ceiling when each production references at most one rule.
* `NonnegFunPricing` — a nonnegative function in place of the charge: the pricing output at the
  fixed point is proper, strictly positive and subcritical, as it is at any fixed point where
  every production charge is positive.
* `ExpectedSizeChargeBound` — at a positive charge the expected number of nodes is finite and at
  most the expected charge over the least charge.

### Pricing by components

* `ComponentSystems` — component systems, effective charges, cut pricings, component radii.
* `ComponentPassSolve` — solving component by component, bottom up, returns the fixed point.
* `CutSkeletonChartRadius` — the cut skeleton keeps the spectral radius and carries the chart.
* `Condensation` — the charged base: exits priced by the export vector behind them, as the
  equal-share solve on the cut skeleton (components, stays and exits are in
  `PricedGrammars.Skeleton.ReferenceComponents`).
* `ChargedCertificate` — subcriticality of the charged base.
* `ChargedGauge` — how the charged base answers a rescaling of its export vector.
* `ChargedLocality` — the derivation-count recursion and its locality.
* `ChargedMagnitudes` — sibling stays: the in-component continuation and the base production
  charge.
* `ChargedMaxDerivationProb` — the largest likelihood among the minimal derivations.
* `ChargedDerivationClosedForm` — the rules with a stay (`IsOnCycle`) and the closed form of a
  derivation's likelihood.

### The chart's entries: external and named laws

* `ExpectedChargeResolvent` — the expected charge of an external law as a resolvent.
* `ExpectedChargeSupersolutions` — supersolutions of a law's accumulated-charge operator bound its
  expected charge.
* `ImportedLawSupport` — the preconditioned support skeleton of an external law.
* `ImportedLawChart` — reading an external law as a share vector, and refusing the unreadable.
* `ConditionedSkeleton` — the skeleton of a law conditioned on finishing.
* `ConditionedSubcritical` — when the conditioned law is subcritical.
* `ConditionedImport` — importing a law conditioned on finishing.
* `ConditionedKeptLaw` — a law conditioned on a kept set or a height bound.
* `NamedLawDoor` — a law named by a weight table, and the chart theorem that installs its
  shares.
* `NamedLawSupport` — tree totals on a mask; the named law of a weight table with zeros.
* `NamedLawInstancesBase` — the flat, conditioned, maximum-entropy, escort and mixture laws through
  the chart.
* `EscortRows` — the escort rows of order `β`.
* `EscortAdmission` — a one-epoch certificate admitting an escort order.
* `DoubleStayExitWitness` — the branching grammar `A → ⟨A⟩⟨A⟩ | a` of the named-law and escort
  witnesses.
* `GeometricMixture` — the geometric mixture of two row assignments.
* `GeometricMixtureRows` — its rows on `[0, 1]`: proper, generating, subcritical, chart-defined.
* `GeometricMixtureBeyondUnit` — the geometric mixture outside the unit interval.
* `GeometricMixtureDrawnRows` — its readings when both rows are drawn, or one is the rows of a
  mask pricing.

### The named bases

* `FlatBaseLaws` — the flat base's pricing output is a proper, positive, subcritical law.
* `FlatBaseMaxEntropy` — the flat base is the maximum-entropy law at the unit base's expected
  size.
* `FamilyBaseReadout` — the base readout of a cost family.

### Mean shapes

* `MeanShape` — mean-shape operators on states, of which the harmonic is one.
* `MeanShapeFixedPoints` — their fixed points: coherence, equal shares, the share chart.
* `MeanShapeForcing` — which mean shapes are harmonic.
* `RungMonotone` — monotonicity of the Lehmer rung average.
* `RungForcing` — what forces the rung: monotonicity and boundedness cut at `r = −1`.
* `RungAxisForcing` — the harmonic dividing line, and branching against the arithmetic rung.
* `HeightStartRowGraphWitness` — the one-rule grammar `s → a | ⟨s⟩^r` of the rung witness.
* `RungFixedPointExistence` — fixed points of the rung operator between the harmonic and
  arithmetic rungs.
* `RungFixedPointBelowHarmonic` — fixed points below the harmonic rung, by Brouwer's theorem, and at
  every negative rung for any positive shares.

## Safety of the output, outside this folder

That the output rows of a priced grammar are subcritical is
`Skeleton.PricedGrammar.isSubcriticalLaw_output` (`DerivationLaw/Moments/PricedAccumulatedCharge`);
that their derivation law is a probability measure is
`Skeleton.PricedGrammar.isProbabilityMeasure_derivationMeasure`
(`DerivationLaw/Moments/SizeExponentialMoment`). At a positive charge and a closed share vector
(zeros allowed) whose support, kept as a mask, leaves every rule productive, the output is
subcritical by `Skeleton.isSubcriticalLaw_chart_of_isClosedShare` (`ClosedFaceExpectedCharge`, in
this folder).

## The wall

For a proper law `Q` with mean matrix `M_Q`, and a share scale `𝔰 > 0`: `Q` is *inside the wall at
`𝔰`* when the spectral radius `ρ(M_Q)` is below `𝔰`, and *on the wall at `𝔰`* when it equals `𝔰`.
The wall at `𝔰` is the set of proper laws on it.

* **At every share scale.** At a positive charge the expected-charge equation `𝔰·y = d_γ + M_Q·y`
  has a solution `y ≥ 0` exactly when `Q` is inside the wall at `𝔰`
  (`Skeleton.exists_nonneg_smul_eq_add_mulVec_iff`). Along proper laws `Q_t → Q` and share scales
  `𝔰_t → 𝔰 > 0`, each `Q_t` inside the wall at `𝔰_t`, the sum over the rules of the discounted
  expected charge leaves every bound exactly when `Q` is on the wall at `𝔰`
  (`Skeleton.tendsto_sum_discountedExpectedCharge_atTop_iff`). At a strictly positive `Q` it does so
  exactly at the rules `R` for which the block of `M_Q` on the rules reached from `R` has radius
  `𝔰`, and converges at the others (`Skeleton.discountedExpectedCharge_wall_dichotomy`). All three
  are in `WallAnyApproach`.
* **At share scale one.** The proper laws inside are the subcritical ones. On a productive skeleton,
  among the proper, strictly positive laws, the laws under which derivations finish with probability
  one are those inside or on the wall, and the laws on the wall are their frontier. Some such law is
  on the wall exactly when some rule lies in a branching component
  (`Skeleton.finishing_positiveLaws_frontier`, `FinishingFrontier`); where none does, every proper,
  strictly positive law is safe
  (`NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent`, `NaturalDomainInterior`).
* **At a component.** `Skeleton.SitsOnWallAt Q C` says that the block of `M_Q` on the cyclic
  component `C` has radius one, that the size tilts of `Q` at scales `0 < x < 1` are safe, and that
  the share vectors read off along the share scale from above one, and along these tilts as `x`
  rises to one, tend at the rules of `C` to one closed share vector, at every positive charge; the
  support of that vector on `C`, with every production kept elsewhere, fails the productivity test.
  On a productive skeleton, at a proper, strictly positive law of radius at most one, it holds at
  some `C` exactly when the radius is one (`Skeleton.exists_sitsOnWallAt_iff`,
  `CriticalClassWallDecidable`).

The *size wall* is another quantity. `Skeleton.sizeWall Q s` is the radius of convergence of the
size series from `s` (`DerivationLaw/Census/SizeTilt`), and `Skeleton.tiltWall Q` is the least of
these over the rules. It bounds the scale `x` of the size tilts of `Q`, not the laws: at a proper,
strictly positive law on a productive skeleton every tilt at `0 < x < tiltWall Q` is safe
(`Skeleton.sizeTiltRows_safe_of_lt_tiltWall`, `SizeTiltLimitExistence`). When every rule is
reachable from `s`, the two agree at a strictly positive law on a productive skeleton
(`Skeleton.tiltWall_eq_sizeWall`, `SizeTiltWallRadius`). At a subcritical proper law the size wall
is above one (`Skeleton.one_lt_sizeWall`).

A *wall point* is a third object, a closed share vector: one that share vectors approach while the
largest solved charge leaves every bound. On a productive skeleton, at a positive charge, this
happens along all unnormalised shares tending to a closed share vector whose support fails the
productivity test
(`Skeleton.tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub`, `ClosedFaceLimits`).

On countable skeletons the dial limit set and the limit set along safe laws are
`CountableSkeleton.dialLimitSet` and `CountableSkeleton.safeLawLimitSet` (`Countable/WallLimitSet`).

### Also in this folder

The lines below are the titles of the modules, not statements: a title leaves hypotheses out, and
they stand in the module.

* `ChargeReciprocalConcave` — Concavity of the reciprocal solved charge in the reciprocal charges on
  a productive skeleton
* `ChargeTiltLimitShare` — The limit share along the tilt by a charge
* `ChargeDepthTail` — The tail of the dearest chain of calls at a general charge
* `ChargeDepthTailChart` — The charge-depth tail at every safe law and at unnormalised shares
* `ChargeDepthTailPerron` — The charge-depth tail at a Perron vector and through the chart
* `CheapestShares` — The cheapest and the dearest shares when every rule chooses its row from a
  compact set
* `ClosedFaceGrowthBound` — A lower bound for the growth of the solved charge on every approach to
  the wall
* `ClosedShareProductiveSupport` — The solve at a closed share vector and the productive part of its
  support
* `ClosedShareProductiveSupportAlgebraic` — Algebraic solved charges at a closed share vector, on
  its productive support
* `ClosedShareProductiveSupportLimit` — The limit of the iterates at a closed share vector, on the
  productive support
* `ConditionedKeptTransport` — The conditioned law read on the restriction along the support: the
  pricing transport
* `ConditionedSupportRestriction` — The rules and productions of a conditioned proper law, and the
  restriction along its support
* `CriticalClassDecidable` — Which classes are critical is decidable on codes
* `CriticalClassWallRational` — The wall of a law code at a cyclic component, and rational
  size-biased shares
* `CriticalTiltWall` — Critical tables on the wall: the size tilts from below
* `CyclicBlockRadius` — Cyclic block radii: which component attains the radius, and criticality by
  linear feasibility
* `CyclicBlockRadiusClass` — At a strictly positive law the cyclic components are the classes of the
  mean matrix
* `DirichletConductance` — Dirichlet's principle for the solved charge
* `EnergyExpectation` — The energy of a law as an expectation over its derivations
* `EnergyGap` — The energy gap, the conductance gap, and the only optimal policy
* `EqualBill` — The equal bill: under the pricing output every derivation pays the solved charge
* `ExchangeRateAtWall` — The exchange rate between two charges at the wall
* `ExchangeRateAtWallClasses` — Two critical classes of height one: every exchange rate between
  their limits occurs
* `ExchangeRateAtWallRange` — The limits of the exchange rate at the wall fill one closed range
* `FinishingLawDecidable` — "The law is finishing" and "the law is critical" are decidable on codes
* `FinishingProbabilityAlgebraic` — Algebraic finishing probabilities at a strictly positive
  rational law on a productive skeleton
* `FinishingWallCoordinate` — Coordinates of the finishing laws and the wall: invariance of domain
* `GatePass` — The gate as one pass over the references
* `KeptRestrictionMeanMatrix` — The mean matrix of a restriction along a family of productions
* `LawCodeRenaming` — One law code reproduces a rational law up to renaming, and reads its safety
* `LawDialDenominator` — The reduced denominator of the dial at a rule
* `LawDialRational` — Above the wall the read-off along the law dial is rational in the share scale
* `LawFamilyShares` — The family of a law: the unnormalised shares that price it
* `LinearComponentLimit` — The limit constant of a linear component whose productions off the
  component lose their shares
* `LinearWallLimits` — A divergent normaliser at the radius: the linear component and its exitless
  wall point
* `LocalReadOffLimits` — Read-off share vectors near a critical block, along any approach
* `MaskPricingFrom` — Mask pricings read from a start rule
* `MaximalCriticalComponent` — Maximal critical components, wall directions and wall shares
* `NamedTargetDivergence` — The derivation divergence of a law's size tilt and of its conditioned
  law from the law
* `NaturalDomainComponents` — The natural domain read component by component
* `NaturalDomainFace` — Faces of the natural domain at minus infinity
* `NaturalDomainGauge` — The gauge of the natural domain
* `NaturalDomainLines` — Lines through the natural domain
* `OneRowShares` — One row at a time: monotone segments and optimal shares over a product of rows
* `OneRuleSolvedCharge` — One rule: comparisons with the solved charge, and the real roots of its
  pricing polynomial
* `OneRuleSolvedChargeConjugates` — One productive rule: the nonnegative root of the pricing
  polynomial and its conjugates over ℚ
* `OneRuleTotallyRealCleared` — One rule: the cleared equation's roots, and d productions for a
  solved charge of degree d
* `OutputLowerBound` — A lower bound on the pricing output in the skeleton's structural quantities
* `OutputPowerOfTwoBound` — A power-of-two lower bound on the output probabilities of a productive
  priced grammar
* `PathClassSafety` — On a productive path class with every rule reachable, every proper strictly
  positive law is safe
* `PivotCoordinates` — Pivot coordinates at an arbitrary choice of pivots
* `PoleLimit` — The near end of the share-scale path: the pole of the discounted expected charge
* `PoleOrder` — The pole order and the leading coefficient of the discounted expected charge
* `PricedDepthTail` — The depth tail of a priced grammar
* `PricingCode` — Codes of finite grammars with a rational charge and rational shares
* `PricingComparisonDecidable` — Comparisons of solved charges and output probabilities are decided
  at rational data
* `PricingOutputLipschitz` — The pricing output under a change of charge: bounds by the spread of
  the charge ratio
* `PricingOutputStopRate` — The stop rate, and bounds on the spectral radius by one minus its
  extremes
* `RadiusZeroLimit` — The near end of the share-scale path at spectral radius zero
* `RationalChartReadOff` — The read-off shares of a safe law at rational data, and rational safe
  laws
* `ReducibleWallCone` — Nonnegative invariant vectors below a rule and the wall directions, at
  spectral radius at most one
* `ReducibleWallHull` — Wall limits at a rule with several maximal critical components: the hull of
  the vertex rows
* `ReducibleWallHullApproach` — Safe approaches to the points of the hull at several maximal
  critical components
* `ReducibleWallPositiveApproach` — Strictly positive approaching laws for the wall limits at
  several maximal critical components
* `SafeTiltWall` — The size tilt of a safe table at its radius of convergence
* `ShareRatioBound` — How far two share vectors can move the solved charge
* `ShareScaleChart` — The share scale, the discounted expected charge and the chart at a share scale
* `ShareScalePath` — The path of share vectors along the share scale: the gap, analyticity and the
  far end
* `ShareTransferMonotonicity` — Monotonicity in a production's share, and a change of any number of
  shares
* `SizeBiasedClosedShare` — The closed share vector of the size-biased family at a positive fixed
  vector of the mean matrix
* `SizeBiasedIrreducible` — An irreducible mean matrix: one cyclic component, and the read-off at
  the low end of the dial
* `SizeBiasedShares` — Perron vectors of a component and the size-biased production law
* `SizeBiasedSupport` — The support of the size-biased production law
* `SizeTargetPositiveBase` — The parameter rule of the size-tilted reading at a strictly positive
  base
* `SizeTiltAlgebraic` — At rational data the size tilt below a size of finite transforms at every
  rule is algebraic
* `SizeTiltLimitAmplitude` — The square-root amplitude of the size transform on a critical component
* `SizeTiltLimitBelow` — The limit of the expected charge at a rule whose reachable blocks are all
  subcritical
* `SizeTiltLimitCritical` — The expected charge of the size tilt on a critical component
* `SizeTiltLimitCutSkeleton` — The limit at the wall of the size tilt's share vectors, on either
  arm, at radius at most one
* `SizeTiltLimitCutSkeletonSupport` — Zero entries on the cut arm
* `SizeTiltLimitCutSkeletonValue` — The value of the wall limit on the cut arm
* `SizeTiltLimitGeneric` — The generic tilt limit, with the solved-charge amplitudes and second
  moments positive
* `SizeTiltLimitMiddle` — Critical components, critical rules and the middle rules of a skeleton
* `SizeTiltLimitPerronData` — Perron vectors and solved-charge amplitudes for the generic tilt limit
* `SizeTiltLimitSupport` — The limit at the wall of the size tilt's share vectors, at proper rows
  with productive support
* `SizeTiltLimitValue` — The limit of the size tilt's shares at a critical law, by charge amplitudes
* `SizeTiltWallFiniteNormaliserValue` — The value of the wall limit at a rule whose normaliser stays
  finite
* `SolvedChargeAlgebraic` — Algebraicity of the solved charge over its data on a finite productive
  skeleton
* `SolvedChargeDegree` — The degree of the solved charge over its data
* `SolvedChargeDyadicMonomial` — Up to a constant factor the solved charge is a monomial in the
  shares
* `SolvedChargeExponent` — The exponent of the solved charge in the powers of the shares
* `SolvedChargeExponentFloor` — The greatest solved charge when every share is at least `ε`
* `SolvedChargeExponentOutput` — The exponents of the pricing output and of the expected size
* `SolvedChargeExponentPositive` — When the exponent of the solved charge is positive
* `SolvedChargeExponentRules` — The exponent of the solved charge, rule by rule
* `SolvedChargeLoop` — The solved charge at a loop
* `SolvedChargeParityCone` — Complex solutions of a component's pricing equations when one rule lies
  on every cycle
* `SolvedChargeParityConjugates` — Real embeddings of a component's solved-charge field
* `SolvedChargeParityEmbedding` — Embeddings of the solved-charge field when one rule lies on every
  cycle of a component
* `SolvedChargeParityRealRoots` — Parity of the number of real roots, and the solved charge
* `SolvedChargeParityTower` — Two real conjugates in the field of solved charges
* `StoppedPathLogPrice` — The expected logarithm of the price of a stopped path
* `StoppedPathPrice` — The solved charge read along one stopped path
* `StoppedPaths` — Stopped paths: one descent through a derivation, and where it stops
* `SubcriticalLawDecidable` — "This law is safe" is decidable on codes of finite grammars with
  rational rows
* `SubfieldChartReadOff` — The read-off of a subcritical law, and at a share scale, in the field of
  the data
* `TargetChargeShares` — The shares of a law at a target's expected charges: the move and the excess
* `ThinnedChart` — The chart of the thinned grammar
* `ThinnedSkeleton` — The thinned skeleton and the thinned law
* `ThomsonEnergy` — Thomson's inequality between the solved charge and the energy of a proper law
* `ThomsonEquality` — Thomson's principle: the value and the equality case
* `ThomsonMatrices` — The matrices of Thomson's and Dirichlet's systems
* `TotallyRealSolvedChargeConstruction` — The one-rule solved charges at rational data, and the
  skeleton of a two-rule family
* `TotallyRealSolvedChargeFractions` — Every positive totally real algebraic number is a solved
  charge at a rational share vector
* `UnitChargePositive` — The unit charge is a positive charge
* `WallApproachPaths` — The wall along the dial and along the size tilt
* `WallDirectionLimits` — Approaching a critical table: diverging expected charges and their
  direction
* `WallDirections` — Wall directions and critical components at a rule
* `WallEndSharesAlgebraic` — Algebraicity of the end shares at the wall of a strictly positive
  rational law
* `WallShareSizeBiased` — The wall share in a Perron direction at eigenvalue one, and the
  size-biased shares
* `WithinSizeConditional` — The conditional law given the size, under the size tilt below the wall
  and the extinction dual
* `WitnessPivotCoordinates` — Witness-pivot coordinates
* `ZeroChargeChart` — The chart at a charge that may be zero on referencing productions
* `ZeroChargeChartInverse` — The inverse of the chart at a terminal-positive charge
* `ZeroChargePositivity` — When the charged operator is positive, and the Jacobi first-positive
  round

## Main results

* `Skeleton.PricedGrammar.safe_pricing` — the safety of pricing: at a priced grammar
  on a skeleton with a production, in which every rule has one, the output is proper and strictly
  positive with contributions in the ratios of the shares, the solved charges satisfy the affine
  identity `Γ̄ = d + M·Γ̄` (`d` the charge per node), the mean matrix has real radius at most
  `1 − min_R d(R)/Γ̄(R) < 1` (the predicate `IsSubcriticalLaw` is
  `Skeleton.PricedGrammar.isSubcriticalLaw_output`, in `DerivationLaw/`), every row
  entry has an explicit positive floor, and the solved charge `Γ̄(R)` is the expected charge
  of the derivation law from `R`.
* `UnnormalizedSharePricing.isProperLaw_pricingOutput` — at a positive charge, positive unnormalised
  shares and a nonnegative fixed point, the pricing output is a proper law.
* `ChargedChartBijection.chart_bijection` — on a productive skeleton at a positive
  charge, the chart is a bijection from share vectors onto the proper, strictly positive,
  subcritical laws; the share vector it reads off each such law prices to that law, with the law's
  accumulated charge as the fixed point.
* `Skeleton.drawnChart_safe` — on an admissible grammar, on either the grammar or its cut
  skeleton, the drawn rows of every share vector are proper, strictly positive and subcritical.
* `PricedOutputCharacterization.ratio_iff_eq_output` — on a skeleton, a law is the output
  of a priced grammar iff it is proper, subcritical, and its contributions stand in the ratios of
  the shares.
* `ChargedSolveAnalytic.analyticAt_chargedLfp`, `ChargedSolveAnalytic.analyticAt_chart`
  — productive, at a positive charge and positive unnormalised shares: the solve and
  the chart are jointly analytic.
* `Skeleton.exists_softmaxShare_eq_iff`, `Skeleton.softmaxShare_eq_iff_exists_const` —
  the softmax chart covers exactly the open share simplex, and its fibres are per-rule shifts.
* `Skeleton.repricedOutput_pricing` — positive charge, a closed share vector whose
  support mask is productive: the re-priced output is proper, positive on the support and
  subcritical.
* `Skeleton.tendsto_chargedLfp_and_chart_of_productive_maskSub`,
  `Skeleton.tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub` — approaching
  a closed face along positive unnormalised shares on a skeleton at a positive charge, the
  solve and the chart converge to the face's when its support is productive, and, the skeleton also
  productive, the largest solved charge diverges when it is not.
* `Skeleton.shareLaw_identifiability` — on an admissible grammar, on the grammar or its cut
  skeleton, at gated closed share vectors: the derivation law determines the shares exactly at the
  rules it visits.
* `Recharge.isAdmissibleGrammar_rechargedCharge` — admissibility passes to every re-charge
  `γ·exp h`, for every real `h` on the productions.
* `Skeleton.recharge_chargedLfp_lt_iff` — productive, positive charge,
  share vector: lowering one production's charge lowers the solved charge exactly at the rules
  that reach it.
* `ChargeCeilingBound.chargeCeiling` — productive, at a share vector: the radius of the
  mean matrix at every positive charge is at most a constant strictly below one.
* `Skeleton.componentPassStage_eq_of_componentRank_lt`,
  `Skeleton.componentPassChargedLfp_eq_of_isNonnegFixedPoint` — positive charge
  and unnormalised shares, at a fixed point: the component-by-component solve is exact from stage
  `rank + 1` on and assembles the fixed point.
* `Skeleton.isSubcriticalLaw_iff_summable_chargePerNode`,
  `Skeleton.affine_iff_eq_expectedCharge` — positive charge, a proper law:
  subcriticality read as the convergence of the accumulated charge, and, at a subcritical
  assignment, the accumulated charge as the unique solution of the affine system.
* `ImportedLaw.eq_chartInv_of_chart_eq`, `ChargedChartBijection.chart_chartInv` —
  positive charge, a proper, strictly positive, subcritical external law: the share vector the chart
  reads off it (`chartInv`) is the unique one pricing to it.
* `NamedLaw.door` — productive, strictly positive weights with a finite size-weighted
  total: the named law is proper, strictly positive and subcritical, and at every positive charge
  exactly one share vector prices to it, on the grammar and on its cut skeleton.
* `Skeleton.chart_boltzmannShares_laws`, `Skeleton.flatBase_maxEntropy` —
  productive, preconditioned: the flat base is a proper, strictly positive, subcritical pricing
  output, and the maximum-entropy law at the unit base's expected size.

## Modeling decisions

* **Probabilities are output.** Every law here is either the pricing output of a charge and a
  share vector, or an external law entering as the share vector the chart reads off it; no
  probability row is stored on a skeleton or edited. A law named by a property (escort, geometric
  mixture, conditioned law, flat law) is proved proper, strictly positive and subcritical, and only
  the share vector the chart reads off it is installed.
* **A share vector** is positive and sums to `n_R` at every rule; a closed share vector may
  vanish, and is priced on the grammar restricted to its support mask. Unnormalised shares
  (`IsUnnormalizedShares`) ask only positivity; where a statement reads shares unnormalised it says
  so.
* **The grammar or its cut skeleton.** A pricing is read either on the grammar or on its cut
  skeleton (every reference leaving a component deleted), selected by the flag `cut : Bool`
  (`Skeleton.cutIf`); the two share productions and production counts, so properness and
  subcriticality read the same on both. The drawn rows `Skeleton.drawnChart` are the chart
  of the skeleton so chosen.
* **Charges are arbitrary positive production functions**, not normalised; proportional charges
  are shown to give the same shares rather than identified by convention. The re-charge multiplies
  a charge by `exp h` production by production.
* **Lean's conventions.** Division by zero is `0`, the from-zero solve takes a junk value off the
  productive set, and statements reading a quotient carry the positivity they need. Tree totals
  live in `ℝ≥0∞`; rows, charges, solved charges and expected charges in `ℝ`.

## Scope

* The chart bijection is onto strictly positive laws; a law with zeros is read only on its support
  skeleton, and closed faces only through their support masks, with no value where the support is
  not productive.
* The analyticity results are local, with no radius, and no closed form of a derivative is given.
  No convergence rate of the face limits or of the charge limits at a mask is proved.
* The mean-shape and rung results establish existence of fixed points only in the stated rung
  ranges, with no uniqueness or convergence; non-existence for `r ≥ 0` rests on one witness.
* Some named laws are defined here before they are shown safe: the escort rows and the geometric
  mixture are proved proper, positive and subcritical only in the modules and order ranges named
  above. The general-charge maximum-entropy law is in `DerivationLaw/`.
* The fixed point itself is solved in `ChargedOperator/`; Newton and policy steps are in
  `Solver/`; the derivation law the output induces, its entropy and divergence are in
  `DerivationLaw/`; mask and unmask as structure changes are in `StructureChange/`.

## Tags

pricing output, share vector, chart, softmax, closed face, mask, external law, named law,
flat base, re-charge, charge ceiling, condensation, mean shape
-/
