/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module -- shake: keep-all

public import PricedGrammars.DerivationLaw.BranchingProcess.Acyclic
public import PricedGrammars.DerivationLaw.BranchingProcess.AutomatonRow
public import PricedGrammars.DerivationLaw.BranchingProcess.BranchingComponentSupercritical
public import PricedGrammars.DerivationLaw.BranchingProcess.BranchingPerronPair
public import PricedGrammars.DerivationLaw.BranchingProcess.Census
public import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassWalks
public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalChainDepthMass
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalClassPowerResidues
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainComparison
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainFin2
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainFinishing
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainGeneral
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainSteps
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainTaylor
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClosing
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClosingLaw
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailDeepGeneration
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailDiagRecursion
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailEntrance
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailEntrancePos
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailPerturbedOrbit
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedAssembly
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedBelow
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedClass
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedCore
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedDiagonal
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedDirection
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightPowers
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalLawExistence
public import PricedGrammars.DerivationLaw.BranchingProcess.CutDrawnPiece
public import PricedGrammars.DerivationLaw.BranchingProcess.Derivation
public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMass
public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMoment
public import PricedGrammars.DerivationLaw.BranchingProcess.DiscountedGenerations
public import PricedGrammars.DerivationLaw.BranchingProcess.DualWeights
public import PricedGrammars.DerivationLaw.BranchingProcess.Extinction
public import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
public import PricedGrammars.DerivationLaw.BranchingProcess.FinishingGenerations
public import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
public import PricedGrammars.DerivationLaw.BranchingProcess.FragmentFillLikelihood
public import PricedGrammars.DerivationLaw.BranchingProcess.Fringe
public import PricedGrammars.DerivationLaw.BranchingProcess.GenerationLawTransfer
public import PricedGrammars.DerivationLaw.BranchingProcess.GradedStrata
public import PricedGrammars.DerivationLaw.BranchingProcess.HelperCount
public import PricedGrammars.DerivationLaw.BranchingProcess.HelperCountReach
public import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeCutAtDepth
public import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeOnGrammar
public import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeTotalVariation
public import PricedGrammars.DerivationLaw.BranchingProcess.LawRestriction
public import PricedGrammars.DerivationLaw.BranchingProcess.LawVisitsFinishing
public import PricedGrammars.DerivationLaw.BranchingProcess.MixtureContextFree
public import PricedGrammars.DerivationLaw.BranchingProcess.MixtureMasses
public import PricedGrammars.DerivationLaw.BranchingProcess.MixtureSiblingDependence
public import PricedGrammars.DerivationLaw.BranchingProcess.NeumannVisits
public import PricedGrammars.DerivationLaw.BranchingProcess.NoBranchingFinishing
public import PricedGrammars.DerivationLaw.BranchingProcess.OffspringExchange
public import PricedGrammars.DerivationLaw.BranchingProcess.OffspringMeasureDecomposition
public import PricedGrammars.DerivationLaw.BranchingProcess.OffspringProduct
public import PricedGrammars.DerivationLaw.BranchingProcess.OffspringProductPairGraph
public import PricedGrammars.DerivationLaw.BranchingProcess.PairGraphWitness
public import PricedGrammars.DerivationLaw.BranchingProcess.PeriodMultiple
public import PricedGrammars.DerivationLaw.BranchingProcess.PointFloor
public import PricedGrammars.DerivationLaw.BranchingProcess.PointwiseDerivationLaw
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.BranchingProcess.ProgenyAnalytic
public import PricedGrammars.DerivationLaw.BranchingProcess.ProperLawRadius
public import PricedGrammars.DerivationLaw.BranchingProcess.RealTransfer
public import PricedGrammars.DerivationLaw.BranchingProcess.ReducibleSurvival
public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.DerivationLaw.BranchingProcess.RowLawUnfinished
public import PricedGrammars.DerivationLaw.BranchingProcess.ScoreRaySubcritical
public import PricedGrammars.DerivationLaw.BranchingProcess.SiblingIndependenceMasses
public import PricedGrammars.DerivationLaw.BranchingProcess.SubcriticalExpectedSize
public import PricedGrammars.DerivationLaw.BranchingProcess.SubtreeConditionalLaw
public import PricedGrammars.DerivationLaw.BranchingProcess.SupercriticalGrowth
public import PricedGrammars.DerivationLaw.BranchingProcess.SurvivalCertificate
public import PricedGrammars.DerivationLaw.BranchingProcess.SurvivalLawOnGrammar
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.DerivationLaw.BranchingProcess.TiltOperator
public import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalGaugeInstances
public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalReal
public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalSystem
public import PricedGrammars.DerivationLaw.BranchingProcess.YaglomOnGrammar
public import PricedGrammars.DerivationLaw.Census.BottleneckBounds
public import PricedGrammars.DerivationLaw.Census.BottleneckCharge
public import PricedGrammars.DerivationLaw.Census.BranchingCeiling
public import PricedGrammars.DerivationLaw.Census.BranchingComponentRadius
public import PricedGrammars.DerivationLaw.Census.BranchingPressureGap
public import PricedGrammars.DerivationLaw.Census.BranchingRulePressure
public import PricedGrammars.DerivationLaw.Census.CensusCountingRegular
public import PricedGrammars.DerivationLaw.Census.CensusJacobian
public import PricedGrammars.DerivationLaw.Census.CensusJacobianRay
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Census.CensusRegularityBelow
public import PricedGrammars.DerivationLaw.Census.CensusShapeTheory
public import PricedGrammars.DerivationLaw.Census.CensusTangentBounds
public import PricedGrammars.DerivationLaw.Census.CertificateFloor
public import PricedGrammars.DerivationLaw.Census.CertificateLimit
public import PricedGrammars.DerivationLaw.Census.CertificateRounding
public import PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero
public import PricedGrammars.DerivationLaw.Census.ChargeCensusWall
public import PricedGrammars.DerivationLaw.Census.ChargeGradedPressureBounds
public import PricedGrammars.DerivationLaw.Census.ChargedCensus
public import PricedGrammars.DerivationLaw.Census.ChargedPoweredSystem
public import PricedGrammars.DerivationLaw.Census.CheapestDerivations
public import PricedGrammars.DerivationLaw.Census.ClosedRuleSetCensus
public import PricedGrammars.DerivationLaw.Census.ComponentExitStrataBound
public import PricedGrammars.DerivationLaw.Census.ComponentGrowthAssembly
public import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
public import PricedGrammars.DerivationLaw.Census.ComponentPressureRuleFree
public import PricedGrammars.DerivationLaw.Census.ComponentStrataTransfer
public import PricedGrammars.DerivationLaw.Census.CountingExponentFromDrawnRows
public import PricedGrammars.DerivationLaw.Census.CountingExponentLimsup
public import PricedGrammars.DerivationLaw.Census.CriticalDistinctCount
public import PricedGrammars.DerivationLaw.Census.CriticalLawPressure
public import PricedGrammars.DerivationLaw.Census.CriticalOrder
public import PricedGrammars.DerivationLaw.Census.CriticalSizeSeries
public import PricedGrammars.DerivationLaw.Census.CriticalSizeWall
public import PricedGrammars.DerivationLaw.Census.DerivationDoubling
public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
public import PricedGrammars.DerivationLaw.Census.DiscoveryExponentRoot
public import PricedGrammars.DerivationLaw.Census.DistinctCountOffCriticalClasses
public import PricedGrammars.DerivationLaw.Census.DominantComponentPressure
public import PricedGrammars.DerivationLaw.Census.DoubleReferenceRejoin
public import PricedGrammars.DerivationLaw.Census.DressedCensusRadius
public import PricedGrammars.DerivationLaw.Census.ExtremalDerivationGrowthRate
public import PricedGrammars.DerivationLaw.Census.FlatFamilyOrderOneGap
public import PricedGrammars.DerivationLaw.Census.FlooredCertificateFromDrawnRows
public import PricedGrammars.DerivationLaw.Census.FlowPolytopePressure
public import PricedGrammars.DerivationLaw.Census.FlowPolytopeReadings
public import PricedGrammars.DerivationLaw.Census.FlowTableLaw
public import PricedGrammars.DerivationLaw.Census.GradedCensusStratum
public import PricedGrammars.DerivationLaw.Census.GradedMass
public import PricedGrammars.DerivationLaw.Census.GradedStratumFamily
public import PricedGrammars.DerivationLaw.Census.LargestDerivation
public import PricedGrammars.DerivationLaw.Census.LinearComponentPressure
public import PricedGrammars.DerivationLaw.Census.LinearComponentReturnFloor
public import PricedGrammars.DerivationLaw.Census.LowerComponentRateGap
public import PricedGrammars.DerivationLaw.Census.MultitypeSizeLaw
public import PricedGrammars.DerivationLaw.Census.MultitypeSizeLawForms
public import PricedGrammars.DerivationLaw.Census.NonRigidReturnStrict
public import PricedGrammars.DerivationLaw.Census.OneRuleSizeLaw
public import PricedGrammars.DerivationLaw.Census.OrderOneGap
public import PricedGrammars.DerivationLaw.Census.PaddedSelfLoopCensus
public import PricedGrammars.DerivationLaw.Census.PathClassIdentity
public import PricedGrammars.DerivationLaw.Census.PathClassStrata
public import PricedGrammars.DerivationLaw.Census.PerNodeRateFloor
public import PricedGrammars.DerivationLaw.Census.PressureFiniteness
public import PricedGrammars.DerivationLaw.Census.PressureRenewalStrict
public import PricedGrammars.DerivationLaw.Census.PressureSlopeRatio
public import PricedGrammars.DerivationLaw.Census.PressureWallIdentity
public import PricedGrammars.DerivationLaw.Census.PressureWeightForm
public import PricedGrammars.DerivationLaw.Census.PricedDiscoveryLaw
public import PricedGrammars.DerivationLaw.Census.ReturnGraftSupermul
public import PricedGrammars.DerivationLaw.Census.ReturnRateCeiling
public import PricedGrammars.DerivationLaw.Census.ReturnSpliceInjective
public import PricedGrammars.DerivationLaw.Census.RigidCensusPolynomial
public import PricedGrammars.DerivationLaw.Census.RigidDiscoveryExponent
public import PricedGrammars.DerivationLaw.Census.RigidOrderOneGap
public import PricedGrammars.DerivationLaw.Census.RuleStrataLogRate
public import PricedGrammars.DerivationLaw.Census.SelfLoopCensus
public import PricedGrammars.DerivationLaw.Census.SizeAperiodic
public import PricedGrammars.DerivationLaw.Census.SizeDecayComponentBound
public import PricedGrammars.DerivationLaw.Census.SizeLawReducible
public import PricedGrammars.DerivationLaw.Census.SizeLawResidueClasses
public import PricedGrammars.DerivationLaw.Census.SizeStrataLaw
public import PricedGrammars.DerivationLaw.Census.SizeTailReducible
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
public import PricedGrammars.DerivationLaw.Census.StayBoundExponent
public import PricedGrammars.DerivationLaw.Census.StayMassPressureBounds
public import PricedGrammars.DerivationLaw.Census.StrataConvolution
public import PricedGrammars.DerivationLaw.Census.StratumRecursion
public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.DerivationLaw.Census.TreeTotalPoweredInstances
public import PricedGrammars.DerivationLaw.Census.WideningCertificate
public import PricedGrammars.DerivationLaw.Census.WideningGrid
public import PricedGrammars.DerivationLaw.Collision.BatchCollision
public import PricedGrammars.DerivationLaw.Collision.DiversityLadder
public import PricedGrammars.DerivationLaw.Collision.DiversityLadderMonotone
public import PricedGrammars.DerivationLaw.Collision.DiversityLadderRows
public import PricedGrammars.DerivationLaw.Collision.DiversityRenyiOrder
public import PricedGrammars.DerivationLaw.Collision.InferenceLawWitness
public import PricedGrammars.DerivationLaw.Collision.PoweredComponentRadius
public import PricedGrammars.DerivationLaw.Collision.PoweredDivergenceRoot
public import PricedGrammars.DerivationLaw.Collision.PoweredEscort
public import PricedGrammars.DerivationLaw.Collision.PoweredRowsLikelihood
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor
public import PricedGrammars.DerivationLaw.Collision.PoweredSystemReal
public import PricedGrammars.DerivationLaw.Collision.ProgenyTail
public import PricedGrammars.DerivationLaw.Collision.SelfLoopPoweredSumsWitness
public import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem
public import PricedGrammars.DerivationLaw.DepthTail.BranchingPerronPairSegments
public import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationAnyLaw
public import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationDirection
public import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationDirectionAnyLaw
public import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationJointLaw
public import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationLaw
public import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationMixture
public import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationReadings
public import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationResidues
public import PricedGrammars.DerivationLaw.DepthTail.CriticalChainConstants
public import PricedGrammars.DerivationLaw.DepthTail.CriticalClassStep
public import PricedGrammars.DerivationLaw.DepthTail.CriticalHeightChains
public import PricedGrammars.DerivationLaw.DepthTail.CutDerivationGivenDepth
public import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyClasses
public import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyLaw
public import PricedGrammars.DerivationLaw.DepthTail.DepthTailOrderAnyLaw
public import PricedGrammars.DerivationLaw.DepthTail.DepthTailSubOrbit
public import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledClassWalks
public import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledClasses
public import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledCriticalClasses
public import PricedGrammars.DerivationLaw.DepthTail.DistinguishedLineAnyLaw
public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.HeightOneSystem
public import PricedGrammars.DerivationLaw.DepthTail.HeightOneUnrolledClasses
public import PricedGrammars.DerivationLaw.DepthTail.NearLinearOrbitLimits
public import PricedGrammars.DerivationLaw.DepthTail.NearOrbitLimits
public import PricedGrammars.DerivationLaw.DepthTail.NearOrbitStep
public import PricedGrammars.DerivationLaw.DepthTail.NearRootAnyLaw
public import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
public import PricedGrammars.DerivationLaw.DepthTail.ReachedCriticalClasses
public import PricedGrammars.DerivationLaw.DepthTail.ShiftedDepthTail
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalAllDepths
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalDistinguishedLine
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalGeneration
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalLimitVectors
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalNearRoot
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalOwnRate
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalSurvivalRates
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrder
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalUniqueClass
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
public import PricedGrammars.DerivationLaw.DepthTail.TailVectorFamily
public import PricedGrammars.DerivationLaw.DepthTail.TailVectorReadings
public import PricedGrammars.DerivationLaw.DepthTail.TailVectorRecursion
public import PricedGrammars.DerivationLaw.DepthTail.TransformLimit
public import PricedGrammars.DerivationLaw.DepthTail.TransformLimitOneClass
public import PricedGrammars.DerivationLaw.DepthTail.TransformLimitResidues
public import PricedGrammars.DerivationLaw.DepthTail.TransformRecursion
public import PricedGrammars.DerivationLaw.DepthTail.TransformRecursionAnyLaw
public import PricedGrammars.DerivationLaw.DepthTail.YaglomResidueReadings
public import PricedGrammars.DerivationLaw.DepthTail.YaglomResidues
public import PricedGrammars.DerivationLaw.Divergence.DivergenceTransport
public import PricedGrammars.DerivationLaw.Divergence.RowKL
public import PricedGrammars.DerivationLaw.Divergence.TreeSystemNewton
public import PricedGrammars.DerivationLaw.Divergence.TreeTailDivergence
public import PricedGrammars.DerivationLaw.Divergence.TreeTotalJacobian
public import PricedGrammars.DerivationLaw.Divergence.TreeTotalJacobianInstances
public import PricedGrammars.DerivationLaw.Divergence.TwoLawBranchingStrict
public import PricedGrammars.DerivationLaw.Divergence.TwoLawComponentOrder
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredMask
public import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredSystem
public import PricedGrammars.DerivationLaw.Divergence.TwoLawRadiusCriterion
public import PricedGrammars.DerivationLaw.Divergence.TwoLawReachAgreement
public import PricedGrammars.DerivationLaw.Divergence.TwoPricingLedger
public import PricedGrammars.DerivationLaw.Divergence.TwoPricingLedgerFamily
public import PricedGrammars.DerivationLaw.Divergence.VisitWeightedKL
public import PricedGrammars.DerivationLaw.Divergence.VisitWeightedLedger
public import PricedGrammars.DerivationLaw.Entropy.ChargeMaxEntropy
public import PricedGrammars.DerivationLaw.Entropy.CountableResidual
public import PricedGrammars.DerivationLaw.Entropy.DerivationEntropy
public import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
public import PricedGrammars.DerivationLaw.Entropy.DiversityGlobal
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.DerivationLaw.Entropy.DrawnLawEntropyLedger
public import PricedGrammars.DerivationLaw.Entropy.EntropyPerCharge
public import PricedGrammars.DerivationLaw.Entropy.LadderVarentropy
public import PricedGrammars.DerivationLaw.Entropy.MaxEntropyEnds
public import PricedGrammars.DerivationLaw.Entropy.MostProbableDerivation
public import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
public import PricedGrammars.DerivationLaw.Entropy.RadiusZeroLostProduction
public import PricedGrammars.DerivationLaw.Entropy.ResidualLedger
public import PricedGrammars.DerivationLaw.Entropy.RootProductionDiversity
public import PricedGrammars.DerivationLaw.Entropy.SiblingInformation
public import PricedGrammars.DerivationLaw.Entropy.SiblingPlugInInformation
public import PricedGrammars.DerivationLaw.Entropy.SizeConditionedEquipartition
public import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
public import PricedGrammars.DerivationLaw.Enumeration.BoltzmannTuning
public import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
public import PricedGrammars.DerivationLaw.Enumeration.ComponentExitDecomposition
public import PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan
public import PricedGrammars.DerivationLaw.Enumeration.DerivationCardinals
public import PricedGrammars.DerivationLaw.Enumeration.DerivationCount
public import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
public import PricedGrammars.DerivationLaw.Enumeration.FiniteDerivationSets
public import PricedGrammars.DerivationLaw.Enumeration.GlobalIndexRange
public import PricedGrammars.DerivationLaw.Enumeration.OffspringProfile
public import PricedGrammars.DerivationLaw.Enumeration.ProbabilityOrderRank
public import PricedGrammars.DerivationLaw.Enumeration.RankRecursion
public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
public import PricedGrammars.DerivationLaw.Enumeration.SizeEnumeration
public import PricedGrammars.DerivationLaw.Growth.CountsOverRate
public import PricedGrammars.DerivationLaw.Growth.CyclicClassLimits
public import PricedGrammars.DerivationLaw.Growth.CyclicClassVectors
public import PricedGrammars.DerivationLaw.Growth.DirectionPeriodic
public import PricedGrammars.DerivationLaw.Growth.GrowthAtEveryRule
public import PricedGrammars.DerivationLaw.Growth.GrowthInsideClass
public import PricedGrammars.DerivationLaw.Growth.GrowthLimit
public import PricedGrammars.DerivationLaw.Growth.GrowthLimitMeans
public import PricedGrammars.DerivationLaw.Growth.GrowthLimitZeroSet
public import PricedGrammars.DerivationLaw.Growth.GrowthOneDirection
public import PricedGrammars.DerivationLaw.Growth.GrowthOrderOnSurvival
public import PricedGrammars.DerivationLaw.Growth.GrowthOwnRate
public import PricedGrammars.DerivationLaw.Growth.GrowthPeriodMultiple
public import PricedGrammars.DerivationLaw.Growth.LeadingClassChains
public import PricedGrammars.DerivationLaw.Growth.LeadingClasses
public import PricedGrammars.DerivationLaw.Growth.LeadingVectors
public import PricedGrammars.DerivationLaw.Growth.LimitZeroSetOneRate
public import PricedGrammars.DerivationLaw.Growth.LimitsByFirstProduction
public import PricedGrammars.DerivationLaw.Growth.OwnOrder
public import PricedGrammars.DerivationLaw.Growth.PerronProjectionLimit
public import PricedGrammars.DerivationLaw.Growth.PowerLimitDecomposition
public import PricedGrammars.DerivationLaw.Growth.PowerLimitDecompositionPeriodic
public import PricedGrammars.DerivationLaw.Growth.PowerLimitSupport
public import PricedGrammars.DerivationLaw.Growth.PowerLimits
public import PricedGrammars.DerivationLaw.Growth.RuleCountGreatest
public import PricedGrammars.DerivationLaw.Growth.RuleCountOrder
public import PricedGrammars.DerivationLaw.Growth.RunGrowthDichotomy
public import PricedGrammars.DerivationLaw.Growth.SlowRunBound
public import PricedGrammars.DerivationLaw.Moments.AccumulatedRewardMoments
public import PricedGrammars.DerivationLaw.Moments.CardinalMomentCumulants
public import PricedGrammars.DerivationLaw.Moments.ChargeCensus
public import PricedGrammars.DerivationLaw.Moments.ChargeCumulantVariance
public import PricedGrammars.DerivationLaw.Moments.ChargedDerivationReward
public import PricedGrammars.DerivationLaw.Moments.ConsistentFirstMoment
public import PricedGrammars.DerivationLaw.Moments.Covariance
public import PricedGrammars.DerivationLaw.Moments.CrossReading
public import PricedGrammars.DerivationLaw.Moments.CrossReadingAgreement
public import PricedGrammars.DerivationLaw.Moments.CumulantExactGap
public import PricedGrammars.DerivationLaw.Moments.CumulantRecursion
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
public import PricedGrammars.DerivationLaw.Moments.CumulantVectorGrammar
public import PricedGrammars.DerivationLaw.Moments.CutDrawnComparison
public import PricedGrammars.DerivationLaw.Moments.CutDrawnRechart
public import PricedGrammars.DerivationLaw.Moments.DerivationCountSums
public import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds
public import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
public import PricedGrammars.DerivationLaw.Moments.FifthPartitionSource
public import PricedGrammars.DerivationLaw.Moments.FirstDifferencePartitionSource
public import PricedGrammars.DerivationLaw.Moments.GenerationCensusMean
public import PricedGrammars.DerivationLaw.Moments.JointMomentsAndCodeLength
public import PricedGrammars.DerivationLaw.Moments.LawExpectedSize
public import PricedGrammars.DerivationLaw.Moments.LowOrderPartitionSources
public import PricedGrammars.DerivationLaw.Moments.PartitionSourceReads
public import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
public import PricedGrammars.DerivationLaw.Moments.PricedChargeVariance
public import PricedGrammars.DerivationLaw.Moments.PricedCumulantSystem
public import PricedGrammars.DerivationLaw.Moments.PricedStatisticMean
public import PricedGrammars.DerivationLaw.Moments.ProductionAverages
public import PricedGrammars.DerivationLaw.Moments.ProductionVarianceBound
public import PricedGrammars.DerivationLaw.Moments.ProgenyMoments
public import PricedGrammars.DerivationLaw.Moments.RewardFirstMoment
public import PricedGrammars.DerivationLaw.Moments.RowVariance
public import PricedGrammars.DerivationLaw.Moments.ScoreTransform
public import PricedGrammars.DerivationLaw.Moments.SecondMomentSources
public import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
public import PricedGrammars.DerivationLaw.Moments.SizeMomentOffCriticalClasses
public import PricedGrammars.DerivationLaw.Moments.StatMomentDerivative
public import PricedGrammars.DerivationLaw.Moments.StatisticMeanSystem
public import PricedGrammars.DerivationLaw.Moments.StatisticVarianceSystem
public import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
public import PricedGrammars.DerivationLaw.Moments.Variance
public import PricedGrammars.DerivationLaw.Moments.VarianceReal
public import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
public import PricedGrammars.DerivationLaw.SizeLaw.ConditionedSystem
public import PricedGrammars.DerivationLaw.SizeLaw.ContextSizes
public import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching
public import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassesMatrixComparison
public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeightOnDerivations
public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
public import PricedGrammars.DerivationLaw.SizeLaw.LargestDerivationAnyCriticalClasses
public import PricedGrammars.DerivationLaw.SizeLaw.OneResidueSizeLaw
public import PricedGrammars.DerivationLaw.SizeLaw.PolynomialSystemAtOne
public import PricedGrammars.DerivationLaw.SizeLaw.PolynomialSystemSizeLaw
public import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyClasses
public import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyCritical
public import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyHeight
public import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyPerron
public import PricedGrammars.DerivationLaw.SizeLaw.ResidueSizeConstants
public import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOne
public import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOneClass
public import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOneHeightZero
public import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOneNoncriticalLevel
public import PricedGrammars.DerivationLaw.SizeLaw.SizeConstant
public import PricedGrammars.DerivationLaw.SizeLaw.SizeConstantOnLaw
public import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses
public import PricedGrammars.DerivationLaw.SizeLaw.SizeLawHeightOne
public import PricedGrammars.DerivationLaw.SizeLaw.SizeLawIrreducible
public import PricedGrammars.DerivationLaw.SizeLaw.SizePeriodReturnSpan
public import PricedGrammars.DerivationLaw.SizeLaw.TreeSystemCircleContinuation
public import PricedGrammars.DerivationLaw.SizeLaw.TreeSystemSizeTail
public import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantAtHeightOne
public import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantOnLaw
public import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantRecursion
public import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantRecursionUnique
public import PricedGrammars.DerivationLaw.TotalCharge.ChargeTransform
public import PricedGrammars.DerivationLaw.TotalCharge.CriticalHeightRecursion
public import PricedGrammars.DerivationLaw.TotalCharge.DistinctImagesOfDraws
public import PricedGrammars.DerivationLaw.TotalCharge.DrawsAtPositiveCriticalHeight
public import PricedGrammars.DerivationLaw.TotalCharge.ExactSizeCost
public import PricedGrammars.DerivationLaw.TotalCharge.SizeWindowCost
public import PricedGrammars.DerivationLaw.TotalCharge.SolvedChargeAmplitude
public import PricedGrammars.DerivationLaw.TotalCharge.TotalChargeTail
public import PricedGrammars.DerivationLaw.TotalCharge.TransformDeficitLimit
public import PricedGrammars.DerivationLaw.TotalCharge.WeightedTransformLimit
public import PricedGrammars.DerivationLaw.Visitation.AdditiveInstances
public import PricedGrammars.DerivationLaw.Visitation.ChargePointedMeasure
public import PricedGrammars.DerivationLaw.Visitation.ChargePointedSpine
public import PricedGrammars.DerivationLaw.Visitation.ComponentOccupancyClosedForm
public import PricedGrammars.DerivationLaw.Visitation.CountFlow
public import PricedGrammars.DerivationLaw.Visitation.CriticalVisits
public import PricedGrammars.DerivationLaw.Visitation.DiscountedChargePointed
public import PricedGrammars.DerivationLaw.Visitation.ExpectedCounts
public import PricedGrammars.DerivationLaw.Visitation.FringeDerivationLaw
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.DerivationLaw.Visitation.LawVisitsBridges
public import PricedGrammars.DerivationLaw.Visitation.MarkedDerivation
public import PricedGrammars.DerivationLaw.Visitation.PointedDerivations
public import PricedGrammars.DerivationLaw.Visitation.ProductionCoverage
public import PricedGrammars.DerivationLaw.Visitation.SoftmaxVisitation
public import PricedGrammars.DerivationLaw.Visitation.SpinalDecomposition
public import PricedGrammars.DerivationLaw.Visitation.SpineStoppingSummable
public import PricedGrammars.DerivationLaw.Visitation.TreeLawVisitationSupport
public import PricedGrammars.DerivationLaw.Visitation.VisitCountReward
public import PricedGrammars.DerivationLaw.Visitation.VisitExpMoment
public import PricedGrammars.DerivationLaw.Visitation.VisitationIteration
public import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann

/-! # DerivationLaw — the law on derivations and what is measured on it

This folder proves the theory of the derivation law as one object: the probability law on the
complete derivations from a start that a row assignment draws, each node choosing a production by
its rule's row independently of its siblings. It is built first as a multitype branching process
(`BranchingProcess/`): the law, its root split into independent offspring, finishing and extinction,
and the equivalence of subcriticality with finite expected size. Then come its measurements:
visitation (expected visits as the Neumann series of the mean matrix), moments and cumulants of
accumulated statistics, entropy and diversity, the divergence between two laws on one skeleton,
powered sums and collisions, the size census with its pressure and the discovery exponent, and the
enumeration of derivations by size. The standing assumptions are a finite skeleton and a proper row
assignment; most measurements also assume a subcritical one, and the rows of a priced grammar (the
pricing output) or the rows a cut pricing draws are the instances the folder reads most, where
subcriticality is a theorem.

## Reading order

Each line says what its module is about; the full hypotheses are in the module's own Main results.

### `BranchingProcess/` — the law, constructed

- `PricedGrammars.DerivationLaw.BranchingProcess.Census` — multitype branching
  processes: censuses, offspring laws and the mean matrix (named in full: `Census/` is also a
  sibling folder).
- `Derivation` — generation censuses of complete derivations.
- `DerivationMass` — the law of a complete derivation drawn from an offspring law.
- `PricedLaw` — the derivation law read off a row assignment or a priced grammar.
- `OffspringMeasureDecomposition` — the law splits at the root into independent offspring.
- `OffspringExchange` — exchanging the offspring of a selected node.
- `SiblingIndependenceMasses` — siblings are independent under every proper law, each with the law
  of its rule given that its derivation finishes.
- `SubtreeConditionalLaw` — the law of the sub-derivation below a node, given the node.
- `CutDrawnPiece` — the law of the piece of a derivation inside the root's component.
- `MixtureSiblingDependence` — mixing two pricings makes two siblings dependent when each can reach
  a rule where the pricings differ.
- `MixtureMasses` — which mixtures of two pricings are the law of proper rows, subcritical or not.
- `FinishingProbability` — the finishing probabilities of a law.
- `Extinction` — extinction within finitely many generations.
- `LawVisitsFinishing` — when a derivation finishes almost surely, including critical laws
  whose rules all can finish.
- `SubcriticalExpectedSize` — subcritical exactly when the expected size is finite at every rule.
- `RealTransfer` — the mean matrix over the reals.
- `NeumannVisits` — real Neumann series carried to `ℝ≥0∞`.
- `DerivationMoment` — first moments of the random derivation.
- `Tail` — the generating function of size: subinvariance and finiteness.
- `ProgenyAnalytic` — the size's generating function as an integral against the law.
- `TiltOperator` — the tilt operator.
- `TiltSupersolution` — subcriticality buys a finite tilt past `1`.
- `ScoreRaySubcritical` — the joint transform of the score-tilt ray, and the law of a row
  assignment: subcritical when its spectral radius is below one.
- `TreeTotalSystem` — tree totals, closure, least solution and supersolutions.
- `TreeTotalReal` — the tree system in real arithmetic.
- `TreeTotalInstancesBase` — instances of the tree total.
- `TreeTotalGaugeInstances` — the score gauge of an offspring law as a tree total.
- `DualWeights` — the dual weights of an offspring law, and one inequality per production for their
  certificate vector.
- `ResidualRefit` — total derivation likelihood at most one, through a dominating law.
- `Acyclic` — acyclic skeletons: rank certificates and the size bound.
- `Fringe` — the fringe decomposition of a subtree statistic.
- `FragmentFillLikelihood` — filling a fragment: its size and likelihood.
- `GradedStrata` — graded strata of an offspring law and their growth rate.
- `Corpus` — the derivation type is countable, with the discrete σ-algebra, and the per-derivation
  statistics a share estimator is built from.
- `SurvivalCertificate` — a positive chance of never dying out.
- `ReducibleSurvival` — survival above criticality without irreducibility.
- `BranchingComponentSupercritical` — a branching component carries a supercritical law.
- `OffspringProductPairGraph` — the empty reference sets of the pair witness grammar.
- `PairGraphWitness` — the pair witness grammar.
- `OffspringProduct` — the product over the rules of a vector raised to a production's
  multiplicities, regrouped as one factor per reference.
- `LawRestriction` — a law read on the rules reachable from a start keeps the chart's entry
  conditions.
- `PointFloor` — the point floor `p_min^{|τ|}` of a derivation law.
- `ProperLawRadius` — a proper law of total mass one from every rule has spectral radius at most
  one.
- `RowLawUnfinished` — when the start reaches a branching component, a law that charges every
  open set of rows charges the rows that do not finish.
- `NoBranchingFinishing` — on a productive skeleton without a branching component every strictly
  positive proper law finishes.
- `ClassHeight` — the height of a critical class and of a rule: the greatest number of critical
  classes on a chain going down.
- `CriticalHeightSteps` — the critical height falls when a critical class is left and never grows
  along a reference.
- `CriticalHeightPowers` — the critical classes and the critical heights of a power of a matrix.
- `PeriodMultiple` — powers of a nonnegative matrix along a common multiple of the periods.
- `ClassWalks` — walks that meet critical classes, and the critical height they attain.
- `BranchingPerronPair` — the Perron data of a critical class with a branching production.
- `CriticalClassPowerResidues` — the powers of the mean matrix on critical classes along residues.

### `Visitation/`

- `LawVisits` — the one visitation of a proper law; where the start finishes with probability one,
  uses are visits times the row.
- `LawVisitsBridges` — that visitation against the library's other visitation objects.
- `VisitationNeumann` — expected visits and applications as Neumann series.
- `VisitationIteration` — the visitation calculus of any subcritical assignment.
- `ExpectedCounts` — expected counts of a tree law.
- `TreeLawVisitationSupport` — where the tree-law visitation of a row assignment lives.
- `CountFlow` — count flow along a derivation, and finite-sample subcriticality.
- `VisitExpMoment` — the visit count of a rule has an exponential moment.
- `CriticalVisits` — along subcritical laws, a diverging score total forces divergent visits on
  a block of rules whose spectral radius tends to one.
- `PointedDerivations` — counting marked nodes is tree-law visitation.
- `VisitCountReward` — size and visit counts as accumulated per-production statistics.
- `AdditiveInstances` — the expected charge, the entropy and the divergence as sums over the rules
  of the visits times a row average.
- `ComponentOccupancyClosedForm` — the row sums inside a component, and its occupancy: a linear
  equation, solved in closed form at a one-rule component.
- `FringeDerivationLaw` — the fringe decomposition under the derivation law.
- `SoftmaxVisitation` — the softmax chart of a skeleton and its derivative along a logit ray.

### `Moments/`

- `StatisticMeanSystem` — the mean of a statistic of a derivation.
- `DerivationStatisticMean` — the mean of a signed statistic under a subcritical law.
- `DerivationStatisticBounds` — pathwise bounds on derivation statistics.
- `DerivationCountSums` — counts on derivations summed against the law.
- `RewardFirstMoment` — finite first moments from an exponential size moment.
- `ProgenyMoments` — all moments of per-derivation statistics from one exponential moment.
- `SizeExponentialMoment` — the exponential moment of the size and its abscissa.
- `LawExpectedSize` — the expected size of a law, and its change from one law to another.
- `UnitChargeExpectedSize` — at the unit charge the expected charge is the expected size.
- `PricedAccumulatedCharge` — the fixed point is the expected charge.
- `PricedStatisticMean` — the same through the expectation of every signed statistic.
- `ChargedDerivationReward` — a charge read as an accumulated statistic: the mean charge per
  node.
- `ChargeCensus` — the census of a charge at a subcritical assignment.
- `ConsistentFirstMoment` — first moments under total mass one.
- `SecondMomentSources` — the variance source and its nonnegativity.
- `AccumulatedRewardMoments` — production counts and the moments of accumulated statistics.
- `Variance` — second moments of the random derivation.
- `VarianceReal` — the moment systems over `ℝ`.
- `RowVariance` — per-rule central moments, and the row variance.
- `ProductionAverages` — per-rule averages and covariances under an assignment.
- `ProductionVarianceBound` — the variance of a bounded per-rule statistic.
- `StatisticVarianceSystem` — variance and covariance of a signed statistic.
- `Covariance` — the covariance of two accumulated statistics.
- `PricedChargeVariance` — the accumulated charge's variance at a priced grammar.
- `JointMomentsAndCodeLength` — joint moments and the code-length charge.
- `ScoreTransform` — the score gauge and the joint transform.
- `StatMomentDerivative` — the derivative of a statistic's mean in the share logits.
- `CumulantSources` — cumulants of a statistic and their row sources, at every order.
- `CumulantVectorGrammar` — moments and cumulants at a rule without references.
- `CumulantRecursion` — the cumulant system at every order.
- `PricedCumulantSystem` — the cumulant system at a priced grammar and at a cut law.
- `CardinalMomentCumulants` — moments and cumulants depending only on the number of copies.
- `PartitionSourceReads` — which row data a term of the partition source reads.
- `LowOrderPartitionSources` — the partition sources of orders two, three and four.
- `FirstDifferencePartitionSource` — the partition sources at the first order where the offspring
  aggregates vary.
- `FifthPartitionSource` — the order-five source at a constant singleton quantity.
- `CutDrawnComparison` — cut solved charges against those the drawn rows carry.
- `CutDrawnRechart` — the rows a cut pricing draws: visitation and re-charting.
- `CrossReading` — reading one law in a second accounting; the agreement residual.
- `CrossReadingAgreement` — reading one law at a second charge with one solve.
- `CumulantExactGap` — at every order, the Perron-weighted total of a cumulant times one minus the
  spectral radius is the Perron-weighted total of its source.
- `ChargeCumulantVariance` — the second cumulant of the accumulated charge is its variance.

### `Entropy/`

- `DerivationEntropy` — the entropy of the derivation law.
- `CountableResidual` — the entropy of a countable derivation law.
- `ResidualLedger` — derivation counts and likelihoods behind the entropy.
- `DerivationEntropyLedger` — entropy as visit-weighted row entropies; the diversity.
- `DiversityLedger` — the log-diversity vector and its visit identity.
- `DrawnLawEntropyLedger` — the entropy of the law a cut pricing draws.
- `DiversityGlobal` — the walk count against the diversity where nothing returns.
- `RootProductionDiversity` — the law conditioned on the root production.
- `SiblingInformation` — sibling mutual information.
- `LadderVarentropy` — the varentropy and the slope at the order-one rung.
- `SizeConditionedEquipartition` — code length per node under the size-conditioned law.
- `MostProbableDerivation` — the largest probability of a derivation, as a supremum, and its Bellman
  recursion.
- `ChargeMaxEntropy` — maximum entropy at a fixed expected charge.
- `RadiusTargetEntropy` — a law of greatest entropy under a radius target.
- `EntropyPerCharge` — the best entropy per unit of expected charge, and when a law attains it.
- `RadiusZeroLostProduction` — spectral radius zero: nilpotency and lost productions.

### `Divergence/`

- `TwoLawDivergence` — two row assignments: code lengths, log-ratios, divergences.
- `VisitWeightedKL` — the visit-weighted divergence decomposition.
- `RowKL` — the row divergence of two proper rows: Gibbs' inequality and rigidity.
- `VisitWeightedLedger` — the derivation divergence as visit-weighted row divergences.
- `TwoPricingLedger` — the divergence between two pricings, in pricing form.
- `DivergenceTransport` — divergences through a bijection of derivations.
- `TreeTailDivergence` — the divergence in `ℝ≥0∞` and the size-marginal route to `+∞`.
- `TreeTotalJacobian` — the tree Jacobian and the divergence bridge.
- `TreeSystemNewton` — Newton's method on the tree system rises to the tree total.
- `TreeTotalJacobianInstances` — the tree Jacobian of the powered tables.
- `TwoLawPoweredSystem` — the two-law powered system.
- `TwoLawPoweredMask` — the two-law system at two priced laws and at a mask.
- `TwoLawRadiusCriterion` — the divergence criterion read on two-law radii.
- `TwoLawComponentOrder` — the component orders of two laws.
- `TwoLawBranchingStrict` — for two laws given by drawn rows, the divergence order is strictly
  below a branching component's order, where that order is finite.
- `TwoLawReachAgreement` — laws agreeing on a start's reach: every two-law powered sum is one, and
  the divergence and component orders are infinite.

### `Collision/`

- `PoweredSums` — powered sums, the diversity ladder and collisions in a batch.
- `PoweredRowsLikelihood` — the likelihood of transformed rows; powered sums as series.
- `PoweredSystemReal` — the powered system's recursion at a real order.
- `PoweredSystemFloor` — least solution, orders at least one, the critical order's floor.
- `WeightedTreeSystem` — the tree system at a general coefficient.
- `PoweredComponentRadius` — the powered transfer matrix's radius on a cyclic component.
- `PoweredDivergenceRoot` — the divergence criterion of powered sums on a component.
- `ProgenyTail` — at strictly positive subcritical rows the critical order is below one.
- `SelfLoopPoweredSumsWitness` — powered sums on the one-rule cyclic component in closed form.
- `PoweredEscort` — the escort of a priced law, as a pricing.
- `InferenceLawWitness` — the stay-and-exit law on the one-rule cyclic component.
- `BatchCollision` — coinciding derivations in a batch drawn from a priced law.
- `DiversityRenyiOrder` — the order-`α` diversities and the row facts behind compounding.
- `DiversityLadder` — collisions and the ends of the diversity ladder.
- `DiversityLadderMonotone` — the ladder of effective counts does not rise with the order, from
  order one upwards.
- `DiversityLadderRows` — the ladder from order one upwards at drawn rows.

### `Census/` — strata, pressure and the discovery exponent

The claims on growth rates, returns and the order-one gap are read at a strictly positive, proper
and subcritical law on a productive skeleton; those on discovery, the counting exponents, the
certificate and `BranchingPressureGap` at drawn rows (the pricing output, or the rows a cut pricing
draws), on a productive skeleton too.

- `StratumRecursion` — stratum sums split at the root of a derivation.
- `StrataConvolution` — the stratum recursion in convolution form, and its cost.
- `GradedCensusStratum` — the stratum of one size is a finite type.
- `GradedStratumFamily` — the graded stratum as a finite family.
- `GradedMass` — total mass against the growth rate of the strata.
- `SizeStrataLaw` — the number of derivations of a size is the stratum sum of order zero.
- `DerivationSizeCount` — counting derivations of a bounded size.
- `CensusPressure` — the census by size, its pressure and the discovery exponent.
- `PressureFiniteness` — the pressure as a finite convex exponent.
- `PressureWeightForm` — the pressure of a priced law: bounds, convexity, continuity.
- `PressureSlopeRatio` — the pressure per unit grade and its slope.
- `PressureWallIdentity` — the census growth rate fixes where the size gauge is finite.
- `TreeTotalPoweredInstances` — the powered systems as tree systems.
- `ChargedPoweredSystem` — the charged powered system and its rate.
- `DressedCensusRadius` — the dressed matrix of the powered census system.
- `CensusJacobian` — the Jacobian of a positive monomial fixed-point system.
- `CensusJacobianRay` — the census Jacobian is the tilt iteration's Jacobian.
- `CensusTangentBounds` — the tangent intercept of the pressure and its bounds.
- `TangentInterceptWitnesses` — skeletons where the tangent intercept degenerates.
- `ComponentPressureMaximum` — the growth rate from a start is the largest component rate reached.
- `ComponentPressureRuleFree` — the growth rate is the same at every rule of a cyclic component.
- `ComponentStrataTransfer` — moving a component's growth rate to the start.
- `ComponentExitStrataBound` — strata at a set of rules against runs inside it and exits.
- `ComponentGrowthAssembly` — span, occupied sizes and growth at a lowest dominant component.
- `DominantComponentPressure` — the pressure of a component and the dominant one.
- `LowerComponentRateGap` — a uniform gap below a lowest dominant component.
- `LinearComponentReturnFloor` — returns carry the growth rate when no production re-enters
  twice.
- `NonRigidReturnStrict` — below a non-rigid component every return is strictly slower.
- `PerNodeRateFloor` — a completed return's per-node rate floors the pressure.
- `ReturnRateCeiling` — the short returns cap the per-node rates of all returns.
- `ReturnGraftSupermul` — splicing into a graft is splicing twice, and the weighted return sums
  are supermultiplicative when no production re-enters twice.
- `ReturnSpliceInjective` — in a component no production re-enters twice, a cut of a given depth is
  unique.
- `PressureRenewalStrict` — renewal inequalities pushing the pressure above a rate.
- `DoubleReferenceRejoin` — a component re-entered twice by one production.
- `RuleStrataLogRate` — two holes at one rule.
- `BranchingPressureGap` — on a strongly connected reach, a production with two references puts the
  growth rate strictly above the logarithm of the spectral radius.
- `PathClassStrata` — stratum sums where every production carries at most one reference.
- `PathClassIdentity` — the growth rate there is the logarithm of the spectral radius of the
  powered transfer matrix on the reach.
- `SelfLoopCensus` — the census of a rule whose productions repeat it once or end.
- `PaddedSelfLoopCensus` — the census of a rule that repeats itself with one padded reference.
- `ClosedRuleSetCensus` — the stratum sums and the pressure read on a set of rules closed under
  references.
- `BranchingRulePressure` — the pressure of one branching rule that references only itself: the
  slope of the tangent through the origin.
- `LinearComponentPressure` — the pressure of a closed set of linear rules, its derivative, and its
  entropy as an entropy rate.
- `StayMassPressureBounds` — the pressure between two powered stay masses, where every production
  carries at most one reference.
- `DerivationDoubling` — two ways round a cycle make the census grow exponentially.
- `CensusShapeTheory` — exponential growth off rigid components, logarithmic discovery on a rigid
  reach.
- `RigidCensusPolynomial` — a rigid reach counts derivations polynomially.
- `RigidDiscoveryExponent` — on a rigid reach every positive order converges.
- `BranchingCeiling` — on a branching component the discovery exponent is strictly above the
  component order.
- `SizeDecayComponentBound` — the size decay rate against every reachable component radius.
- `CriticalOrder` — the critical order: the floor of the ladder of effective counts.
- `PricedDiscoveryLaw` — the counting ceiling and the batch sandwich of drawn derivations.
- `StayBoundExponent` — a lower bound for the discovery exponent, from a bound on the stays.
- `CensusCountingRegular` — the window count of a regular census.
- `CensusRegularityBelow` — regularity read only below the discovery exponent.
- `CountingExponentLimsup` — the upper counting exponent is the discovery exponent.
- `CountingExponentFromDrawnRows` — at drawn rows the counting ratio converges to the discovery
  exponent.
- `WideningGrid` — a widening parameter grid and its raw exponent reading.
- `WideningCertificate` — the raw reading is a counting floor.
- `CertificateFloor` — the grid reading floored at zero.
- `CertificateRounding` — the certificate is a finite computation, sound under rounding.
- `FlooredCertificateFromDrawnRows` — the floored certificate is tight at drawn rows.
- `SizeTilt` — the size tilt, the Boltzmann law and its tuned parameter.
- `SizeTiltAtWall` — the size tilt at the radius of convergence: critical where the size
  transform is finite there.
- `ChargedCensus` — the census graded by a charge and the entropy rate per unit charge.
- `ChargeGradedPressureBounds` — the charge-graded pressure against the size-graded one.
- `ChargeCensusOrderZero` — the charge census at order zero and maximum-entropy rows.
- `ChargeCensusWall` — the abscissa of convergence of the charge census.
- `CheapestDerivations` — the cheapest derivations and the uniform law on them; the mask of the
  dearest.
- `OrderOneGap` — the order-one gap, the heavy mass of a size, and spread.
- `RigidOrderOneGap` — the order-one gap fails only through rigid cyclic components.
- `FlatFamilyOrderOneGap` — the order-one gap of the flat family is the census growth.

### `SizeLaw/` — the size law with any number of critical classes

The systems first, then the grammar; `SizeLawAnyCriticalClasses` holds the theorem.

- `CriticalClassBranching` — critical classes of a polynomial system: branching and finishing.
- `ContextSizes` — the sizes of contexts, and the size period of a class.
- `PolynomialSystemAtOne` — a polynomial system near `𝟙`: Taylor expansion and comparison.
- `SeriesAtOne` — the form of the tree function at `z = 1`; how a lower series enters a higher one.
- `SeriesAtOneHeightZero` — that form at height zero.
- `SeriesAtOneClass` — that form on a critical class.
- `SeriesAtOneNoncriticalLevel` — that form at a rule of positive height in no critical class.
- `SizeConstant` — the size constant of a rule: a recursion along the heights.
- `CriticalClassesMatrixComparison` — a matrix comparison at any number of critical classes.
- `TreeSystemCircleContinuation` — the unit circle off the roots of unity.
- `TreeSystemSizeTail` — the tree function at `z = 1` and the tail of the sizes.
- `ResidueCopyClasses` — the classes of the residue copy, one variable per rule and residue.
- `ResidueCopyPerron` — its mean matrix and its Perron vectors.
- `ResidueCopyCritical` — its critical classes.
- `ResidueCopyHeight` — the heights in it.
- `ResidueSizeConstants` — its size constants against those of the system.
- `OneResidueSizeLaw` — the size law on one residue, for a polynomial system.
- `PolynomialSystemSizeLaw` — the size law of a polynomial system that finishes.
- `ConditionedSystem` — the law conditioned on finishing, as a polynomial system.
- `ConditionedCriticalClasses` — the critical classes that survive the conditioning.
- `CriticalHeights` — critical heights, size periods and size constants of a proper law.
- `CriticalHeightOnDerivations` — the critical height, read on the derivations.
- `SizeConstantOnLaw` — the recursion of the size constant on the law itself.
- `SizeLawAnyCriticalClasses` — the size law of a proper law at a rule and a residue of the size,
  and the size tail, for any critical classes and any size periods.
- `SizeLawIrreducible` — the case of an irreducible critical law.
- `SizeLawHeightOne` — the size constant when no critical class reaches another.
- `SizePeriodReturnSpan` — the size period of a critical class that finishes surely is its return
  span, at a law positive at every production.
- `LargestDerivationAnyCriticalClasses` — the largest of `N` independent derivations.

### `TotalCharge/` — the total charge of a derivation, with any number of critical classes

The transform of the total charge first, then its tail, the tilts and the draws.

- `CriticalHeightRecursion` — recursions along the critical heights of a polynomial system: the
  charge constant and the solved-charge amplitude.
- `ChargeTransform` — the charge transform, the charge tilt weights and the expected charges of the
  law they name.
- `TransformDeficitLimit` — one minus the transform near zero, for a polynomial system.
- `WeightedTransformLimit` — the transform weighted by a second charge near zero, for a polynomial
  system.
- `ChargeConstantOnLaw` — the charge constant of a proper law, the first order of its charge
  transform.
- `SolvedChargeAmplitude` — the order of the expected charges along the tilt by a charge.
- `ChargeConstantRecursion` — the recursions of the charge constant and of the solved-charge
  amplitude, on the law itself.
- `ChargeConstantRecursionUnique` — each recursion has one solution at the rules that may finish.
- `ChargeConstantAtHeightOne` — both in closed form at critical heights zero and one.
- `TotalChargeTail` — the tail of the total charge.
- `DrawsAtPositiveCriticalHeight` — many draws from a rule of positive critical height: the largest,
  the distinct ones, the next one.
- `DistinctImagesOfDraws` — bounds on the number of distinct images of many draws.
- `ExactSizeCost` — the expected total charge of the draws until one has a given size.
- `SizeWindowCost` — the same until the size lies in a window.

### `DepthTail/` — Depth tails at any number of critical classes

The depth tail at every rule first; then, given a node at depth `n`, the start of the derivation and
generation `n`, where derivations finish; then every proper law; last, critical height zero.

- `BranchingPerronPairSegments` — lower bounds on a critical class for a sequence above its
  complement-map step.
- `NearOrbitStep` — a near-orbit of the complement map on one critical class: the square root.
- `CriticalClassStep` — the depth tail on a critical class above a forcing of the order of the
  square of the scale.
- `DepthTailSubOrbit` — sub-orbits of the complement map above a negligible forcing.
- `NearLinearOrbitLimits` — the limits of a near-linear orbit at every critical height.
- `NearOrbitLimits` — the limits of a near-orbit of the complement map at every critical height.
- `CriticalHeightChains` — the critical height of a rule as the greatest number of critical classes
  on a chain.
- `DepthTailAnyClasses` — the depth tail at every rule of a system of spectral radius at most one.
- `CriticalChainConstants` — the depth tail along a chain of critical classes, with its constants.
- `HeightOneSystem` — the system of the rules of critical height at most one.
- `ReachedCriticalClasses` — the critical classes and critical heights of the system of the rules
  reached from a rule.
- `TailVector` — the tail vector at a critical height: the constants of the depth tail.
- `TailVectorFamily` — the tail vectors at all critical heights, compared with the limits of a
  transform.
- `TailVectorRecursion` — these vectors from the grammar, by recursion on the critical height.
- `ShiftedDepthTail` — the depth tail along a shifted depth, and generation `n` given a node at
  depth `n`.
- `NearRootGivenDepth` — the root and the first generations given a node at depth `n`, where
  derivations finish.
- `CutDerivationGivenDepth` — the derivation cut at a fixed depth, given a node at depth `n`, and
  its distinguished line.
- `DepthUnrolledClassWalks` — walks through critical classes in the system unrolled by depth.
- `DepthUnrolledClasses` — the critical classes of the unrolled system.
- `DepthUnrolledCriticalClasses` — its critical heights, which are those of the system.
- `HeightOneUnrolledClasses` — how many critical classes of the unrolled system lie over one of
  height one.
- `TransformLimit` — the limit of the transform of a deep generation along the critical heights.
- `TransformLimitOneClass` — that limit above one critical class of height one.
- `TransformLimitResidues` — that limit along the residue classes of the generation.
- `ConditionedGenerationResidues` — a deep generation along residue classes where no critical class
  reaches another.
- `ConditionedGenerationLaw` — the limit law of a deep generation at every critical height.
- `TransformRecursion` — its transform, by recursion on the critical height.
- `ConditionedGenerationMixture` — its mixture law for one weighting where no critical class reaches
  another.
- `ConditionedGenerationJointLaw` — the joint law at critical height one: one random multiple of one
  vector per class.
- `ConditionedGenerationDirection` — the direction of a deep generation above one critical class of
  height one.
- `ConditionedGenerationReadings` — these limit laws read on the grammar.
- `YaglomResidues` — Yaglom's theorem on a grammar with an irreducible periodic mean matrix.
- `YaglomResidueReadings` — the same for every weighting of the rules.
- `FinishingLaw` — the law of the finite derivations, as a law on a grammar whose derivations
  finish.
- `DepthTailAnyLaw` — the depth tail at every proper law.
- `TailVectorReadings` — the tail vectors read on the grammar.
- `NearRootAnyLaw` — the start of a derivation given that it finishes and reaches depth `n`, at
  every proper law.
- `DistinguishedLineAnyLaw` — the distinguished line of that limit.
- `ConditionedGenerationAnyLaw` — the limit law of a deep generation at every proper law.
- `TransformRecursionAnyLaw` — its transform, by recursion on the critical height.
- `ConditionedGenerationDirectionAnyLaw` — its mixture at critical height one, and its direction
  above one critical class of height one.
- `SubcriticalTailOrder` — two estimates for the order of the depth tail at a subcritical law.
- `SubcriticalTailOrderResidues` — the order of the depth tail at every rule of a subcritical
  system.
- `SubcriticalSurvivalRates` — the exact survival rate of a subcritical law: along residue classes
  at an irreducible mean matrix, along all depths at one leading primitive class.
- `SubcriticalUniqueClass` — the depth tail when one aperiodic class alone carries the radius.
- `DepthTailOrderAnyLaw` — the exact order of the depth tail at critical height zero, at every
  proper law.
- `SubcriticalLimitVectors` — the limit vectors of a subcritical depth tail along the residue
  classes.
- `SubcriticalNearRoot` — the start of a derivation given a node at depth `n`, at critical height
  zero.
- `SubcriticalDistinguishedLine` — its distinguished line.
- `SubcriticalGeneration` — a deep generation at critical height zero, which stays bounded in law.
- `SubcriticalOwnRate` — the same limits at a rule of own rate below one under the law itself.
- `SubcriticalAllDepths` — all these limits along all depths, at aperiodic classes.

### `Growth/` — Growth above radius one

The powers of the mean matrix first, then the generations of a run; no irreducibility is assumed
unless a line says so.

- `PowerLimits` — the limits of the powers of a nonnegative matrix at the scale `(n + 1) ^ j`.
- `PowerLimitDecomposition` — that limit as a sum over the critical classes of greatest height.
- `GrowthInsideClass` — walks from a rule of a critical class that keep the critical height.
- `PowerLimitDecompositionPeriodic` — the sum over cyclic classes, at periodic critical classes.
- `PowerLimitSupport` — which entries of the powers carry the leading order.
- `GrowthOneDirection` — critical classes of a transposed block, and the columns no critical class
  reaches.
- `CyclicClassVectors` — the vectors of the cyclic classes: fixed vectors, support, uniqueness.
- `GrowthLimit` — the limit of the generations at the order `n ^ j ρ ^ n`.
- `GrowthLimitMeans` — the means of the generations and of their limit.
- `GrowthLimitZeroSet` — where the limit of the generations vanishes.
- `LimitZeroSetOneRate` — the same at one rate, with zeros in the eigenvector.
- `CyclicClassLimits` — generations along residue classes, over cyclic classes.
- `LimitsByFirstProduction` — the limits along a residue class, read through the first production,
  at critical height at most one.
- `GrowthAtEveryRule` — the growth statement at every rule.
- `CountsOverRate` — the counts over `ρ ^ n` alone have no limit where the order has a power of `n`.
- `OwnOrder` — the own height of a rule, and its own order: rate and height.
- `LeadingClasses` — the leading classes of a rule and their cyclic classes.
- `LeadingClassChains` — chains of leading classes, and the orders along all depths at aperiodic
  ones.
- `LeadingVectors` — the vectors and the limits of a rule at its own rate, stated.
- `GrowthPeriodMultiple` — the growth statements along every common multiple of the periods.
- `GrowthOwnRate` — the growth of the generations of a rule at its own rate.
- `DirectionPeriodic` — the direction of the generations: fixed when the powers converge, turning
  through the cyclic classes at an irreducible mean matrix.
- `PerronProjectionLimit` — the limit of a growing projection on a grammar, and where it is
  positive.
- `RuleCountOrder` — the count of one rule at the order the walks to it give.
- `RuleCountGreatest` — that order, by the greatest rate on a walk that arrives.
- `SlowRunBound` — the bound of a run on rules of own rate at most one.
- `GrowthOrderOnSurvival` — the growth of a run that may lose its fastest rules.
- `RunGrowthDichotomy` — every run is slow or grows at the order of a rule, and never both.

### `Enumeration/`

- `DerivationCount` — finitely or infinitely many derivations, by size.
- `DerivationCountAcyclic` — nothing cyclic below a rule: finitely many derivations.
- `DerivationCardinals` — the derivation count recursion.
- `OffspringProfile` — size profiles of an offspring tuple.
- `FiniteDerivationSets` — finitely many derivations: the radius of convergence of the size
  series is infinite.
- `ComponentExitDecomposition` — a derivation from a set splits into a run inside and an exit.
- `ComponentReturnSpan` — returns inside a set of rules and the span of their sizes.
- `ComponentCycleSpan` — a cyclic component's cycles, its span and its occupied sizes.
- `SingleChildDerivation` — derivations built one reference at a time.
- `SizeEnumeration` — listing the derivations of a size; exact-size uniform sampling.
- `RankRecursion` — rank by cumulative counts and mixed radix.
- `GlobalIndexRange` — the range of the global index of the derivations.
- `ProbabilityOrderRank` — derivations in order of probability, with a finite certificate.
- `BoltzmannSizeLaw` — the Boltzmann law below the counting series' singular point.
- `BoltzmannTuning` — tuning the Boltzmann parameter.

### Also in this folder

The lines below are the titles of the modules, not statements: a title leaves hypotheses out, and
they stand in the module.

* `AutomatonRow` — Automaton rows: rows that are finite grammars in disguise
* `CensusGenFun` — The depth-census generating function of a derivation
* `CriticalChainDepthMass` — The mass of the deep derivations on a chain of two critical rules
* `CriticalDepthTail` — The depth tail of a derivation at a critical irreducible law
* `CriticalDepthTailChainComparison` — The square-root decay of a one-step recursion driven by a
  sequence of order 1/n
* `CriticalDepthTailChainFin2` — Survival probabilities along a critical chain of two rules
* `CriticalDepthTailChainFinishing` — Finishing of the top rule of a two-rule critical chain, given
  that the bottom rule finishes
* `CriticalDepthTailChainGeneral` — The critical chain of a closed pair of rules inside a general
  finite system
* `CriticalDepthTailChainSteps` — One-step sub- and supersolutions of order 1/√n for the critical
  chain recursion
* `CriticalDepthTailChainTaylor` — The Taylor expansion of the chain step
* `CriticalDepthTailClassBlock` — The block system of a class
* `CriticalDepthTailClosing` — The depth tail at a reducible critical law: root production and
  convergence in law
* `CriticalDepthTailClosingLaw` — Convergence in law of `⟨Z_n, w⟩ / n` with the conditioned law
  defined
* `CriticalDepthTailDeepGeneration` — Deep generation at a critical law with a reducible mean matrix
* `CriticalDepthTailDiagRecursion` — The double-indexed linear recursion above the critical classes
* `CriticalDepthTailEntrance` — The entrance vectors of a critical class
* `CriticalDepthTailEntrancePos` — Where the right entrance vector is positive
* `CriticalDepthTailPerturbedOrbit` — The perturbed Kolmogorov orbit
* `CriticalDepthTailReducible` — The depth tail of a critical law with a reducible mean matrix
* `CriticalDepthTailShiftedAssembly` — The shifted-start depth tail at a reducible critical law
* `CriticalDepthTailShiftedBelow` — The rules reaching no critical class: geometric decay from a
  shifted start
* `CriticalDepthTailShiftedClass` — The class block at a shifted start
* `CriticalDepthTailShiftedCore` — The shifted perturbed orbit
* `CriticalDepthTailShiftedDiagonal` — The diagonal limit of a doubly indexed critical recursion,
  split along a block
* `CriticalDepthTailShiftedDirection` — The direction of `M^k w` on a critical class
* `CriticalLawExistence` — Critical and supercritical strictly positive laws on a skeleton with a
  branching component
* `DiscountedGenerations` — The discounted expected charge read depth by depth
* `FinishingCriterion` — The finishing criterion at a strictly positive law
* `FinishingGenerations` — The rows law of a law that finishes, and its mean-matrix powers
* `GenerationLawTransfer` — The law of the generations: derivations and the branching process
* `HelperCount` — Poisson and logarithmic counts against finite helper grammars that finish almost
  surely
* `HelperCountReach` — Counts of a helper grammar read on the rules its start reaches
* `KestenTreeCutAtDepth` — Kesten's tree on the grammar, cut at a finite depth
* `KestenTreeOnGrammar` — Kesten's tree on the grammar, at the level of generations
* `KestenTreeTotalVariation` — Kesten's limit on a grammar, with the total-variation series summable
* `MixtureContextFree` — Which arithmetic mixtures of two pricings are derivation laws of proper
  rows
* `PointwiseDerivationLaw` — A law on derivations given pointwise
* `SupercriticalGrowth` — Supercritical growth of the branching process of a grammar
* `SurvivalLawOnGrammar` — The subcritical survival law on the derivations of a grammar
* `YaglomOnGrammar` — Yaglom's theorem on the grammar
* `BottleneckBounds` — Bottleneck bounds: the min–max iteration, the solved charge, steep charges,
  maximum entropy
* `BottleneckCharge` — The bottleneck charge
* `BranchingComponentRadius` — At a branching component the size transform is finite at its radius
  of convergence
* `CertificateLimit` — The widening certificate has a limit
* `CriticalDistinctCount` — The number of distinct derivations among `N` draws at a critical law
* `CriticalLawPressure` — The pressure under the size tilt, at a critical law, and at a law
  conditioned on finishing
* `CriticalSizeSeries` — The size series of a critical system at one, for any period and several
  critical classes
* `CriticalSizeWall` — The size transform of a critical law, and its tilts below one
* `DiscoveryExponentRoot` — The discovery exponent as the root of the census pressure at a strictly
  positive proper law
* `DistinctCountOffCriticalClasses` — The number of distinct derivations from a rule that reaches no
  critical class
* `ExtremalDerivationGrowthRate` — The growth rate of the most and the least probable derivations
* `FlowPolytopePressure` — The census pressure at strictly positive rows and its maximum over the
  flow polytope
* `FlowPolytopeReadings` — The census pressure as a function of the order: shape, root and extreme
  slopes
* `FlowTableLaw` — The rows of a flow table have spectral radius one
* `LargestDerivation` — The largest of `N` independent derivations
* `MultitypeSizeLaw` — The size law of a grammar at a critical irreducible law
* `MultitypeSizeLawForms` — The conditioned mean matrix entry by entry, and the size law with the
  depth-tail constant
* `OneRuleSizeLaw` — The size law of a one-rule grammar
* `SizeAperiodic` — Aperiodic rows: two consecutive sizes from every rule
* `SizeLawReducible` — The size law on a reducible grammar with one critical class
* `SizeLawResidueClasses` — The size law on residue classes: period, residues, and the continuation
* `SizeTailReducible` — The size tail of a critical law on a reducible grammar
* `TwoPricingLedgerFamily` — The divergence from the production-count-kept law of a family, along
  the family's reach
* `MaxEntropyEnds` — The two ends of the maximum-entropy family
* `SiblingPlugInInformation` — The sibling mutual information of a finite corpus is biased upward
* `GenerationCensusMean` — At a subcritical law the expected generation census of a derivation is a
  power of the mean matrix
* `SizeMomentOffCriticalClasses` — The size of a derivation from a rule that reaches no critical
  class
* `ChargePointedMeasure` — The charge-pointed measure on marked derivations
* `ChargePointedSpine` — Charge-pointed derivations and the spine
* `DiscountedChargePointed` — Charge-pointed derivations discounted by depth
* `MarkedDerivation` — Marked derivations and their split along the path to the mark
* `ProductionCoverage` — Production coverage: avoiding productions, using them, and collecting them
  all
* `SpinalDecomposition` — The spinal decomposition of the charge-pointed law
* `SpineStoppingSummable` — The spine's stopping series are convergent

## Main results

Names are full; the hypotheses listed are those a reader would otherwise assume away.

- `PricedGrammars.Skeleton.isProbabilityMeasure_derivationMeasure` — the
  derivation law of a proper subcritical row assignment is a probability law from every rule.
- `PricedGrammars.Skeleton.map_selectedOffspring_cond_of_singleton_eq_prob` — given that a selected
  node applies a production, its offspring is distributed as the product of the derivation laws from
  the rules it references, one per reference, each given that its derivation finishes; any proper
  law, subcritical or not.
- `PricedGrammars.DerivationLaw.spectralRadius_lt_one_iff_tsum_ne_top` — a proper
  assignment is subcritical exactly when the expected size is finite at every rule; stated on the
  generation series.
- `PricedGrammars.LawVisitation.visits_eq_tsum_pow` — the visitation is the Neumann
  series of the mean matrix, in `[0, ∞]`, whenever a derivation from the start finishes almost
  surely.
- `PricedGrammars.Skeleton.expectedCharge_eq_integral_pathStat` — the expected
  accumulated value of any production function is its solve; proper subcritical law.
- `PricedGrammars.Skeleton.PricedGrammar.statMean_charge_eq_solvedCharge_apply`
  — at a priced grammar the solved charge is the expected charge.
- `PricedGrammars.EntropyLedger.derivationEntropy_eq_sum_visits_mul` — the entropy of the
  derivation law is the visit-weighted sum of the row entropies; proper subcritical law.
- `PricedGrammars.Skeleton.treeDivergence_eq_sum_treeLawVisitation` — the divergence between two
  laws is the visit-weighted sum of row divergences; the first law proper and subcritical, the
  second strictly positive.
- `PricedGrammars.BatchCollision.lintegral_collisionCount_eq_div` — among `N` independent
  draws at drawn rows forming a proper law, the expected number of coinciding pairs is
  `C(N, 2)/D₂`, `D₂` the order-two diversity.
- `PricedGrammars.BatchCollision.criticalOrder_eq_discoveryExponent` — at drawn rows the
  critical order of the powered sums is the discovery exponent, from a rule with a cyclic
  component below.
- `PricedGrammars.PricedDiscoveryLaw.countingFunction_le_rpow_mul_poweredSum` — the counting ceiling
  `ν(x) ≤ x^β·Y_β` at every positive horizon and every order `β ≥ 0`, at priced rows.
- `PricedGrammars.Skeleton.ae_tendsto_log_distinctCountUpto_of_isDrawnRows` —
  drawing independently at drawn rows, `ln U(N)/ln N` tends almost surely to the discovery
  exponent; productive; any start and any shape.
- `PricedGrammars.Skeleton.pressure_le_iSup_componentPressure` — the pressure from a
  start is at most the largest component pressure it reaches; strictly positive law.
- `PricedGrammars.Skeleton.maxEntropy_existsUnique` — at an admissible grammar,
  for each expected charge strictly between the cheapest derivation's and some derivation's, one
  parameter of the maximum-entropy rows meets it.
- `PricedGrammars.SizeEnumeration.unrank_bijection` — unranking is a bijection onto the
  derivations of each size; every finite skeleton.

## Modeling decisions

- **The law is read off rows.** A row assignment is any production-indexed table; the derivation
  law is built from it, and the instances read most are the pricing output of a priced grammar and
  the rows a cut pricing draws. Nothing here edits a row: every row is an input, and a law named by
  a property (an escort, a size tilt, a maximum-entropy law) is shown to be a pricing output.
- **Size is the node count** (the number of productions applied); censuses, strata and pressure
  are graded by it unless a charge grading is named.
- **Values in `ℝ≥0∞`.** Visits, expected counts, powered sums and divergences of series are taken
  in `[0, ∞]`, so that a divergent quantity is `∞` rather than a junk real; the real forms are
  stated where finiteness is proved. At a critical or supercritical assignment the derivation
  measure is the junk zero measure, and statements needing a probability law assume
  subcriticality.
- **One visitation.** Expected visits are one object, `LawVisitation.visits` (module
  `LawVisits`), in `[0, ∞]` at every proper law; `LawVisitsBridges` identifies it with the other
  visitation readings (`Skeleton.expectedVisits`, `Skeleton.treeLawVisitation`,
  `Skeleton.drawnTreeLawVisitation`) under subcriticality, where their junk values are inactive.
  The real reading at any row assignment, `CriticalVisits.visits` (module `CriticalVisits`, read
  by the entropy identity), equals `Skeleton.expectedVisits` at a proper subcritical law by
  `DivergenceRigidity.visits_eq_expectedVisits` (module `VisitationNeumann`).
- **Two forms of the row entropy.** `DerivationLaw.ruleEntropy` is the Shannon entropy of a row;
  `Skeleton.rowEntropy` writes it in pricing coordinates (charges, shares, solved charges), and the
  two agree at every priced grammar (`SolvedChargeEntropy.rowEntropy_eq_ruleEntropy`, in
  `Pricing/`).
- **The discovery exponent** is the infimum of the orders `β ≥ 0` at which the powered sum of the
  derivation probabilities is finite; at drawn rows the critical order, the counting exponent and
  the almost-sure exponent of the distinct count are proved equal to it, under the hypotheses listed
  in `## Main results`.
- **Witnesses** (`PairGraphWitness`, `OffspringProductPairGraph`, `InferenceLawWitness`,
  `TangentInterceptWitnesses`) are witness grammars and laws guarding a
  hypothesis of a theorem here; others are in `PricedGrammars.Witness`.

## Scope

- Ambiguity is out of scope: every statement is about derivations, never strings.
- The derivation measure is used under subcriticality. Critical and supercritical laws are read
  through the masses of the derivations or the branching process: survival and finishing, visits,
  sibling independence, first moments under total mass one (a consistent law, in Booth and
  Thompson's sense, which admits critical laws), and the limit theorems of the modules listed last
  (depth tail, size law, Yaglom, Kesten's tree).
- The subcriticality equivalence is stated on the generation series, not on the law of the complete
  derivations: a supercritical law can give them a finite total of sizes
  (`Witness/SizeTargetWitness`).
- Divergences assume a strictly positive second law; an infinite divergence from a law with zeros
  is not recorded.
- The counting exponent's convergence carries no rate and concerns the ratio
  `ln ν(x)/ln x`, not the count; a rigid reach is bounded above by a polynomial only.
- The growth rate from a start is bounded by the largest reachable component rate; uniqueness of a
  lowest dominant component is not claimed.
- Entropy, divergence and moment statements are identities and bounds at a given law; no rate for
  their series and no bound in terms of the grammar's size.
- Enumeration defines unranking through the canonical list; the arithmetic unranking recursion is
  a separate statement, and probability-order ranking is certified for finitely many derivations.
- Nothing here computes these quantities to a tolerance: their enclosures from a bracket of the
  pricing equation are in `Solver/`.

## Tags

derivation law, branching process, visitation, moments, cumulants, entropy, diversity, divergence,
powered sum, collision, census, pressure, discovery exponent, enumeration
-/
