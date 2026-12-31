/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module -- shake: keep-all

public import PricedGrammars.Estimation.AnchoredCountSystem
public import PricedGrammars.Estimation.AnchoredFlowInstances
public import PricedGrammars.Estimation.AnnealedRound
public import PricedGrammars.Estimation.ArmijoLMDescent
public import PricedGrammars.Estimation.AveragedShareLaw
public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Estimation.CappedSampler
public import PricedGrammars.Estimation.CappedTransfer
public import PricedGrammars.Estimation.CertifiedDecisions
public import PricedGrammars.Estimation.CertifiedFlag
public import PricedGrammars.Estimation.ChargeFibre
public import PricedGrammars.Estimation.ChargeFibreDimension
public import PricedGrammars.Estimation.ChargeInference
public import PricedGrammars.Estimation.ChargeInferenceCone
public import PricedGrammars.Estimation.ChargeInferenceRegion
public import PricedGrammars.Estimation.ChargeInferenceSelection
public import PricedGrammars.Estimation.ChargeInferenceSupport
public import PricedGrammars.Estimation.ChoiceMatrixSubcritical
public import PricedGrammars.Estimation.ClassicalRegularity
public import PricedGrammars.Estimation.CoercivityDichotomy
public import PricedGrammars.Estimation.ConditionedLawSafe
public import PricedGrammars.Estimation.ConstantRankTuning
public import PricedGrammars.Estimation.ConvexityByCoordinate
public import PricedGrammars.Estimation.CornerTransfer
public import PricedGrammars.Estimation.CorpusCodelength
public import PricedGrammars.Estimation.CorpusCounts
public import PricedGrammars.Estimation.CorpusStrongLaw
public import PricedGrammars.Estimation.CorpusTotalNormalBound
public import PricedGrammars.Estimation.CorpusTotalShareLaw
public import PricedGrammars.Estimation.CountConditions
public import PricedGrammars.Estimation.CountConditionsClosest
public import PricedGrammars.Estimation.CountConditionsExponential
public import PricedGrammars.Estimation.CountConditionsPeelFace
public import PricedGrammars.Estimation.CountConditionsRefusal
public import PricedGrammars.Estimation.CountConditionsTargetsArm
public import PricedGrammars.Estimation.CountDivergenceProjection
public import PricedGrammars.Estimation.CountShareDifferentiability
public import PricedGrammars.Estimation.CountTargetAttainment
public import PricedGrammars.Estimation.CountTest
public import PricedGrammars.Estimation.CountingBridgeForget
public import PricedGrammars.Estimation.CriticalChargeTail
public import PricedGrammars.Estimation.CriticalRecordPlugIn
public import PricedGrammars.Estimation.DerivStatStrongLaw
public import PricedGrammars.Estimation.DrawnUsesFlow
public import PricedGrammars.Estimation.EmphasisFisherInformation
public import PricedGrammars.Estimation.EmphasisStatisticGradient
public import PricedGrammars.Estimation.EstimatorConsistencyInstances
public import PricedGrammars.Estimation.ExchangeRateCodeLength
public import PricedGrammars.Estimation.ExpectedChargeCornerTransfer
public import PricedGrammars.Estimation.FiberLimitDependence
public import PricedGrammars.Estimation.FinishedRecords
public import PricedGrammars.Estimation.GaugeFixedIteration
public import PricedGrammars.Estimation.GaussNewtonLocalConvergence
public import PricedGrammars.Estimation.GeneralizedEMRounds
public import PricedGrammars.Estimation.JointStatisticIndex
public import PricedGrammars.Estimation.LinearObjectiveUses
public import PricedGrammars.Estimation.LogitChartAnalytic
public import PricedGrammars.Estimation.LogitCountGradient
public import PricedGrammars.Estimation.LogitModelChain
public import PricedGrammars.Estimation.MapEMConvergence
public import PricedGrammars.Estimation.MapEMRounds
public import PricedGrammars.Estimation.MergeBack
public import PricedGrammars.Estimation.MinimumNormSolve
public import PricedGrammars.Estimation.MomentMapDerivative
public import PricedGrammars.Estimation.MomentMatchingProjection
public import PricedGrammars.Estimation.NoisyTuningBound
public import PricedGrammars.Estimation.OutputLawFisherBlock
public import PricedGrammars.Estimation.PerTreeRatioWitness
public import PricedGrammars.Estimation.PivotChartJacobian
public import PricedGrammars.Estimation.PivotJacobianFactors
public import PricedGrammars.Estimation.PivotUsesJacobian
public import PricedGrammars.Estimation.PlugInEfficiency
public import PricedGrammars.Estimation.PlugInEstimator
public import PricedGrammars.Estimation.PooledEfficiency
public import PricedGrammars.Estimation.PooledEstimateConsistency
public import PricedGrammars.Estimation.PrefixDeviation
public import PricedGrammars.Estimation.PricedSkeletonRounds
public import PricedGrammars.Estimation.PriorMapEstimate
public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Estimation.ProductionBodies
public import PricedGrammars.Estimation.ProtocolBox
public import PricedGrammars.Estimation.PseudoShareConsistency
public import PricedGrammars.Estimation.PseudoShareSafety
public import PricedGrammars.Estimation.RankDeficientTuning
public import PricedGrammars.Estimation.RecencyWeightWitness
public import PricedGrammars.Estimation.ReferencelessTemperBase
public import PricedGrammars.Estimation.RepricedLawCounts
public import PricedGrammars.Estimation.ResidualJacobianFactors
public import PricedGrammars.Estimation.ResidualJacobianRangeFactors
public import PricedGrammars.Estimation.ResidualJacobianRank
public import PricedGrammars.Estimation.RuleCountStrongLaw
public import PricedGrammars.Estimation.SafePricing
public import PricedGrammars.Estimation.ShareAtCountsClosed
public import PricedGrammars.Estimation.ShareClassicalEfficiency
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Estimation.ShareEMCandidateAscent
public import PricedGrammars.Estimation.ShareEMConvergence
public import PricedGrammars.Estimation.ShareEMFaceStationarity
public import PricedGrammars.Estimation.ShareEMFit
public import PricedGrammars.Estimation.ShareEMRounds
public import PricedGrammars.Estimation.ShareEMWitnesses
public import PricedGrammars.Estimation.ShareEfficiencyBound
public import PricedGrammars.Estimation.ShareEstimatorNormality
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Estimation.ShareFisherInformation
public import PricedGrammars.Estimation.ShareLocalAsymptoticNormality
public import PricedGrammars.Estimation.ShareRunBoundary
public import PricedGrammars.Estimation.ShareRunGradient
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Estimation.ShareScoreIdentity
public import PricedGrammars.Estimation.ShareTemperature
public import PricedGrammars.Estimation.ShareTuning
public import PricedGrammars.Estimation.ShrinkBaseMargins
public import PricedGrammars.Estimation.ShrinkEstimator
public import PricedGrammars.Estimation.ShrinkMarginBounds
public import PricedGrammars.Estimation.ShrinkMargins
public import PricedGrammars.Estimation.SizeTargetFit
public import PricedGrammars.Estimation.SizeTargetSupport
public import PricedGrammars.Estimation.SolvedChargeFiber
public import PricedGrammars.Estimation.SolvedChargeFiberChart
public import PricedGrammars.Estimation.SolvedChargeObjectiveGradient
public import PricedGrammars.Estimation.SolvedChargeTargets
public import PricedGrammars.Estimation.SourceLawPlugIn
public import PricedGrammars.Estimation.SupportPreconditionEntropy
public import PricedGrammars.Estimation.TreeSampleBox
public import PricedGrammars.Estimation.TreeSystemComponentFixedPoints
public import PricedGrammars.Estimation.TreeSystemDeadFamilies
public import PricedGrammars.Estimation.TreeSystemFixedPoints
public import PricedGrammars.Estimation.TreeSystemZeroEntries
public import PricedGrammars.Estimation.TreeSystemZeroEntriesSafety
public import PricedGrammars.Estimation.UnvisitedRuleMStep
public import PricedGrammars.Estimation.ViterbiRound
public import PricedGrammars.Estimation.WallCriticalLimit
public import PricedGrammars.Estimation.WallLimitPairs
public import PricedGrammars.Estimation.WeightedPlugInConsistency
public import PricedGrammars.Estimation.WeightedPooledConsistency
public import PricedGrammars.Estimation.WeightedSqrtMomentLaw

/-! # Estimation — reading shares off data

This folder reads a grammar's share vector off data and steers it toward targets, always in
pricing coordinates: every estimate, prior, safe move and tuning step produces a share vector, the
pricing equation is solved again from zero at it, and the rows a derivation is drawn from are the
pricing output. It covers corpora and their counts, the plug-in and pooled estimators with their
consistency, limit laws and efficiency, expectation-maximisation in shares for partial
observations, priors read as counts and the safe moves (pseudo-shares, shrinkage, temperature),
certified decisions on a confidence box, charge inference, tuning in share logits toward
solved-charge targets, and count targets and count conditions. The standing assumptions are an
admissible grammar at a general charge (preconditioned at the start, productive, the charge
positive on every active production), read on the grammar itself or on its cut skeleton, chosen
by a flag (`cut : Bool`, the priced skeleton `G.cutIf cut`, unrelated to the sweep); the drawn
rows are `G.drawnChart cut γ m`, their derivation law from `s` is `G.shareLaw cut γ m s`, and
the expected production uses are `G.drawnUses cut γ m s`. Statistical statements add a data model:
independent derivations drawn from the law at a share vector of that grammar.

## Reading order

### Corpora and counts
* `CorpusCounts` — corpora, count vectors, the count system and the share map at counts.
* `AnchoredCountSystem` — an anchored flow has a count matrix of radius below one; the solve.
* `AnchoredFlowInstances` — anchored flows: corpus counts, expected counts of a law of finite
  mean size, sums of anchored flows.
* `DrawnUsesFlow` — the expected uses of the law at a share vector are an anchored flow.
* `CountTest` — the count test: the data support of a corpus passes the productivity gate on either
  skeleton.
* `ShareAtCountsClosed` — the share map at counts returns a closed share vector.
* `CorpusStrongLaw` — the strong law for corpus statistics, with their means identified.
* `CorpusCodelength` — the data term of a corpus and the estimate it is read at.
* `ProductionBodies` — production bodies, the ordered yield and string observations.
* `JointStatisticIndex` — the fully observed statistics as one indexed family.
* `CorpusTotalNormalBound` — a bound on the distance of a standardised corpus total from the normal
  law; at every law that finishes with probability one, when the third absolute central moment is
  finite.
* `CorpusTotalShareLaw` — the normal bound on a corpus total drawn from a share law.

### Estimators and their consistency
* `ShareEstimators` — the estimates as share vectors; pseudo-shares, shrinkage, temperature.
* `SafePricing` — pricing safely, and pricing by the support mask of a closed share vector.
* `PlugInEstimator` — the plug-in estimate: solve, count ratios, likelihood, consistency.
* `PooledEstimateConsistency` — the pooled estimate: safe at every corpus, strongly consistent.
* `EstimatorConsistencyInstances` — consistency of the share estimates read at counts: the plug-in,
  the MAP estimate, one EM step; the limit of the shares where the limit counts have zeros.
* `PerTreeRatioWitness` — a grammar on which the average of per-derivation ratios has a wrong limit.
* `WeightedSqrtMomentLaw` — a weighted strong law under a stretched-exponential moment.
* `WeightedPlugInConsistency` — the plug-in estimate on weighted corpora.
* `WeightedPooledConsistency` — the pooled estimate on weighted corpora.
* `RecencyWeightWitness` — weights with a fixed half-life bound the effective sample size; on one
  grammar neither the pooled estimate nor the plug-in estimate under them is consistent.
* `CountShareDifferentiability` — the share maps are differentiable at the mean per-derivation
  totals.
* `ShareEstimatorNormality` — asymptotic normality of both estimators by the delta method.
* `AveragedShareLaw` — laws on share vectors: the mean of the shares; the averaged derivation law.
* `SourceLawPlugIn` — the plug-in estimate at draws of any law of finite mean size on derivations.

### Efficiency
* `ShareScore` — local share coordinates, the score, Fisher information, regular estimators.
* `ShareScoreIdentity` — derivatives of expectations in the shares are covariances with the score.
* `OutputLawFisherBlock` — the Fisher information in output coordinates is block-diagonal on the
  directions that sum to zero at every rule.
* `ShareFisherInformation` — the share Fisher information is the output one pulled back.
* `ClassicalRegularity` — local alternatives and classical regularity of share estimators.
* `ShareLocalAsymptoticNormality` — the derivation sample is locally asymptotically normal.
* `ShareEfficiencyBound` — the information bound for regular asymptotically linear estimators.
* `ShareClassicalEfficiency` — the convolution theorem and classical regularity.
* `PlugInEfficiency` — the plug-in estimate attains the bound.
* `PooledEfficiency` — the pooled estimate is regular; its excess covariance in closed form.
* `EmphasisFisherInformation` — the Fisher information in emphasis coordinates.
* `EmphasisStatisticGradient` — gradients of a statistic's mean and of the entropy in emphasis.

### Expectation-maximisation in shares
* `ShareEM` — partial observations and the objects of one round.
* `ShareEMRounds` — what one round does: the maximisation step, the fed set, fixed points.
* `ShareEMFit` — the fit never falls across a plain round; the reading on token strings.
* `ShareEMConvergence` — stationary fixed points, limit points and convergence of the rounds.
* `ShareEMFaceStationarity` — a closed fixed point of the round is a stationary point of the fit
  among the closed share vectors that vanish wherever it does.
* `ShareEMCandidateAscent` — the ascent inequality at any candidate share vector: the gain in
  log fit from `m` to any gated closed candidate positive on the counted productions is at least
  the expected complete-data gain.
* `GeneralizedEMRounds` — generalised rounds: with `Q_m` the expected complete-data fit at the
  posterior counts of `m`, a candidate that does not lower `Q_m` does not lower the fit, and the
  plain round maximises `Q_m`; checked share mixtures ascend; every proper subcritical law is the
  re-priced output of a gated closed share vector; partial rounds.
* `PricedSkeletonRounds` — the plug-in estimate along the records, the fed set and the MAP rounds on
  the skeleton chosen by the cut flag.
* `MapEMRounds` — the MAP round in shares: the augmented counts (posterior counts plus the prior's
  pseudo-counts) and the round as their count-system shares; the augmented fit never falls, and the
  round is the unique maximiser of the augmented `Q_m`.
* `MapEMConvergence` — when the observed derivations have bounded size, the MAP rounds after the
  start stay in one compact set of share vectors; every limit point is fixed and
  stationary for the augmented fit; a limit point isolated among the fixed points is the limit.
* `CountingBridgeForget` — the counting bridge through an injective forgetting: the expected count
  of a production under a measure carried along a forgetting is a weighted sum of expected uses
  at the share vector of the carried law, one linear solve.
* `MergeBack` — the merge back of a refinement: the forgotten law is a probability law of finite
  mean size with the fiber totals as expected uses; the M-step at it is the closest pricing in
  relative entropy, exact when the visited copies agree, bounded by the spread of the copies, never
  beaten by a share mixture of the copies; the M-step from the data.
* `AnnealedRound` — TARGET at the tempered counts (the annealed round, the caller's call) is a gated
  closed share vector that never lowers the tempered fit; at exponent one it is the plain round.
* `ViterbiRound` — after the plug-in at chosen derivations of the observations, the best parses
  score no lower than the chosen derivations did at the start; when those are the best parses (the
  Viterbi round), the best-parse fit never falls.
* `ShareEMWitnesses` — non-isolated fixed points, mask iterates, a damped round that lowers the fit,
  a local maximisation step that lowers it.
* `UnvisitedRuleMStep` — the maximisation step keeps the base shares at a rule the law never
  visits.

### Priors and safe moves
* `PriorPseudoCounts` — a base share vector read as pseudo-counts; the MAP estimate.
* `PriorMapEstimate` — the MAP estimate, its output, and its limit as the prior strength vanishes.
* `PseudoShareSafety` — pseudo-shares are strictly positive share vectors that price safely.
* `PseudoShareConsistency` — the pseudo-share estimate: consistency and limit law.
* `ShrinkEstimator` — shrinkage toward equal shares and its consistency.
* `ShrinkMargins` — a-priori margins of a shrink toward a base share vector.
* `ShrinkBaseMargins` — the margins assembled at a general base.
* `ShrinkMarginBounds` — explicit margins of the shrink toward equal shares.
* `ShareTemperature` — shares at a temperature and what the drawn rows do along the path.
* `ReferencelessTemperBase` — at a rule referencing no rule, tempering is row tempering.

### Confidence boxes and certified decisions
* `CappedSampler` — the capped sampling protocol and its two properties.
* `CappedTransfer` — likelihood, sufficiency and consistency under the capped protocol.
* `PrefixDeviation` — the capped-protocol confidence box, uniform in the prefix length.
* `TreeSampleBox` — the confidence box for a batch of complete derivations.
* `ProtocolBox` — the visit-level box under both protocols.
* `CornerTransfer` — the corner matrices of a box and the monotone transfer.
* `CertifiedFlag` — the certified margin and flag from two spectral facts.
* `ExpectedChargeCornerTransfer` — the corner transfer in expected charges and shares.
* `CertifiedDecisions` — margin, flag, abstention and sizing on the box event.

### Charge inference
* `ChargeInference` — the candidate charge of a state.
* `ChargeInferenceCone` — the charges at which a law is the equal-share pricing.
* `ChargeInferenceRegion` — the inference region is an open convex cone.
* `ChargeInferenceSelection` — emptiness of the region as a selection problem.
* `ChargeInferenceSupport` — charge inference as minimum description length on the support.
* `ExchangeRateCodeLength` — the surprisal shift, the exchange rate, code length as a charge.

### Tuning in share logits
* `ShareTuning` — logits, the gauge, solved-charge targets, the moment-fit objective.
* `LogitChartAnalytic` — the drawn rows and solved charges are real-analytic in the logits.
* `MomentMapDerivative` — the derivative of the solved charges in the logits.
* `SolvedChargeObjectiveGradient` — the gradient is one adjoint solve; the Hessian.
* `SolvedChargeFiber` — the solution fiber of the solved charges, rule by rule.
* `SolvedChargeFiberChart` — a smooth chart of the fiber on the gauge quotient.
* `ResidualJacobianRank` — the rank of the residual Jacobian.
* `ResidualJacobianFactors` — the condition number on grounded binary skeletons.
* `ResidualJacobianRangeFactors` — the gains of the residual Jacobian away from its kernel.
* `MinimumNormSolve` — the pseudo-inverse and the minimum-norm Gauss–Newton step.
* `GaugeFixedIteration` — gauge-fixed solves and the linearised iteration.
* `GaussNewtonLocalConvergence` — local convergence under full rank on the gauge quotient.
* `RankDeficientTuning` — without full rank: one step, and the limit of the steps.
* `ConstantRankTuning` — the fiber, local convergence and the gain under constant rank, or under the
  kind hypothesis of the rules (at each rule the productions either all have the same charge and
  references, or have production charges that differ at the target).
* `FiberLimitDependence` — on a fiber of positive dimension the limit depends on the start.
* `NoisyTuningBound` — the linearised iteration under evaluation noise.
* `ArmijoLMDescent` — the Armijo-searched iteration: descent and the two-way outcome.
* `CoercivityDichotomy` — a run is bounded modulo the gauge or has a masked production.
* `ShareRunBoundary` — where the shares go when the logits run away.
* `ShareRunGradient` — along a run of bounded objective, the gradient entry of a production tends to
  zero with its share.
* `LogitModelChain` — logits smooth in parameters: the pricing output and its gradient; a short
  enough gradient step in the logits raises the log-likelihood.

### Count targets and count conditions
* `SolvedChargeTargets` — which solved-charge targets a share vector attains, rule by rule.
* `CountTargetAttainment` — expected production counts as a target, met by installing shares.
* `CountConditions` — count conditions, the count function and the refusal certificate.
* `CountDivergenceProjection` — the count function is the divergence of derivation laws.
* `CountConditionsClosest` — where some share vector meets the count conditions, the closest pricing
  under them exists and is unique.
* `CountConditionsExponential` — the exponential form of the closest pricing under count conditions,
  and the duality of the problem.
* `CountConditionsRefusal` — no share vector meets the conditions iff a certificate exists.
* `CountConditionsPeelFace` — the peel as a complete refusal; the closest law on a face.
* `CountConditionsTargetsArm` — solved-charge targets as count conditions on either skeleton.

### A witness skeleton
* `BranchingDivergenceWitness` — the branching one-rule skeleton where the powered sums still
  diverge above the order at which the component's block radius is one.

### Also in this folder

The lines below are the titles of the modules, not statements: a title leaves hypotheses out, and
they stand in the module.

* `ChargeFibre` — The charge fibre of a law at every share vector
* `ChargeFibreDimension` — A nonempty charge fibre has one dimension per rule
* `ChoiceMatrixSubcritical` — Choice matrices of radius below one make a strictly positive law
  subcritical
* `ConditionedLawSafe` — The law given finishing at a supercritical irreducible law: the subcritical
  dual rows
* `ConvexityByCoordinate` — Convexity by coordinate
* `CriticalChargeTail` — The accumulated charge entering a critical rule has a tail of index one
  half
* `CriticalRecordPlugIn` — The plug-in estimate along the records of a law given finishing
* `DerivStatStrongLaw` — The corpus average of a statistic, read from the strong law on a countable
  space
* `FinishedRecords` — Records of a law given that its derivations finish
* `LinearObjectiveUses` — A linear objective on the expected uses
* `LogitCountGradient` — The logit gradient of a count log-likelihood
* `MomentMatchingProjection` — Moment matching and the Pythagorean identity of the maximisation step
* `PivotChartJacobian` — The Jacobian determinant of the chart in pivot coordinates
* `PivotJacobianFactors` — The factors of the pivot-coordinate Jacobian determinants
* `PivotUsesJacobian` — The Jacobian determinants of the expected uses and of the composite in pivot
  coordinates
* `RepricedLawCounts` — The uses of the law at the count-system shares of an anchored flow
* `RuleCountStrongLaw` — The strong law of the count ratios at a used rule, for records that finish
* `SizeTargetFit` — Fitting at a size target: the size-tilted reading of a fit
* `SizeTargetSupport` — Fitting at a size target on the observed support
* `SupportPreconditionEntropy` — The entropy of a proper law on its masked, preconditioned support
* `TreeSystemComponentFixedPoints` — Fixed points of one component's tree system with the values
  below frozen
* `TreeSystemDeadFamilies` — The fixed points of the tree system as the dead families of components
* `TreeSystemFixedPoints` — Fixed points of the tree system on a finite grammar, and which
  conditioned laws are safe
* `TreeSystemZeroEntries` — The fixed points of the tree system at a proper law with zero entries
* `TreeSystemZeroEntriesSafety` — Which conditioned laws are safe, at a proper law with zero entries
* `WallCriticalLimit` — Limit points of the drawn rows at an unproductive face of an admissible
  grammar
* `WallLimitPairs` — Wall limit pairs: what a limit table and its charge direction satisfy at a wall
  point

## Main results

* `PricedGrammars.Skeleton.countSystem_of_anchored` — a count vector that conserves
  flow and is anchored has a count matrix of spectral radius below one; at a charge positive on
  every production the count system has a solution, unique and positive on the rules of positive
  mass (the junk value elsewhere).
* `PricedGrammars.Skeleton.Corpus.plugIn_isClosedShare_supportMask` and
  `PricedGrammars.Skeleton.Corpus.pooled_safety` — at a positive charge (the pooled
  estimate: an admissible grammar), on either skeleton, for EVERY corpus and a base share vector:
  each estimate is a closed share vector whose support is the data support; no sample-size
  hypothesis.
* `PricedGrammars.Skeleton.ae_tendsto_plugIn` — independent draws from the law at a
  share vector: the plug-in estimate converges to it almost surely (unweighted corpora);
  `PricedGrammars.Skeleton.plugIn_weighted_consistency` — deterministic positive
  provenance weights: convergence in probability when the squared weights are negligible against the
  squared total, almost surely when no weight's share of the first `n` exceeds `C/n`.
* `PricedGrammars.Skeleton.limitCovariance_information_bound` — a regular
  asymptotically linear estimator has limit covariance at least the inverse Fisher information,
  with equality exactly at the efficient influence.
* `PricedGrammars.Skeleton.plugIn_isRAL` and
  `PricedGrammars.Skeleton.plugIn_isClassicallyRegular` — the plug-in estimate is
  efficient, at a share vector of an admissible grammar under the data model;
  `PricedGrammars.Skeleton.pooled_efficiency_gap` — the pooled one is regular, and
  its excess covariance is positive semidefinite, in closed form.
* `PricedGrammars.Skeleton.arm_emLikelihood_le_emStep` and
  `PricedGrammars.Skeleton.arm_emLikelihood_le_one` — for any observation data and
  a fed share vector, the fit never falls across a plain round and is bounded by one;
  `PricedGrammars.Skeleton.tendsto_emIterate_of_mapClusterPt_of_isolated` — the
  rounds converge to a strictly positive cluster point that is an isolated fixed point.
* `PricedGrammars.Skeleton.Corpus.mapEstimate_zero_limit` — at a base share vector
  and every corpus, the MAP estimate tends, as the prior strength tends to `0⁺`, to the shares of
  the corpus counts completed by the base's expected uses at unvisited rules.
* `PricedGrammars.ShrinkMargins.shrinkToward_base_margins` — the shrink of a closed share
  vector toward a base share vector with `λ ∈ (0, 1]` is a share vector that prices safely, with
  margins that do not depend on the shrunk vector.
* `PricedGrammars.CertifiedDecisions.flag_certificate` — ON THE BOX EVENT (an external
  proper law known through rows and radii), the certified flag shows that no share vector at any
  positive charge prices to that law, and that the law finishes with probability below one from
  every rule that reaches, through productions of positive probability, a rule where the flag's
  vector is positive (a nonnegative vector, not zero).
* `PricedGrammars.Skeleton.chart_equalShares_eq_iff` and
  `PricedGrammars.Skeleton.inferenceRegion_nonempty_iff` — for a proper, strictly
  positive law on a skeleton: the positive charges at which it is the EQUAL-SHARE
  pricing are the candidate charges of the inference region (the law subcritical), and the region
  is empty exactly when some selection matrix (one production chosen at every rule) has radius at
  least one.
* `PricedGrammars.Skeleton.cutIf_lmIter_localConvergence` — near logits
  where the residual Jacobian has full column rank on the gauge quotient, at the EXACT target they
  price to: quadratic, superlinear and linear local convergence, every iterate pricing safely.
* `PricedGrammars.Skeleton.cutIf_lmArmijoIter_descent_xor_safe` — from any
  start, with damping in a positive window: the objective does not rise, and either the run is
  bounded modulo the gauge with stationary limit points, or shares vanish along a subsequence.
* `PricedGrammars.Skeleton.countTarget_closedForm` — which expected-count targets a
  share vector attains, by which (unique) shares, in closed form.
* `PricedGrammars.Skeleton.countConditions_closest_theory` and
  `PricedGrammars.Skeleton.countConditions_refusal_theory` — when some share vector
  meets linear count conditions, the closest one in relative entropy to a base law exists and is
  unique; when none does, a refusal certificate exists, and conversely.

## Modeling decisions

* A corpus is data: a finite family of complete derivations from a start rule, each with a positive
  provenance weight. An estimate is read from its counts through the count system and the share map
  at counts; it is a share vector (or a closed share vector), never a row built from counts. The
  drawn rows at an estimate are the pricing output after the pricing equation is solved again from
  zero.
* The estimators and their consistency results take the charge as an argument and read the priced
  skeleton as `G.cutIf cut`, whose productions are those of the grammar. The witnesses fix their
  skeleton and, except where the charge is what is inferred, take the unit charge; the sampler and
  flag modules read no charge.
* The data model is `IsDataSample`: independent derivations from the law at a share vector of the
  same grammar and charge. Efficiency is stated in local coordinates of the open share simplex, and
  the share Fisher information is the output Fisher information pulled back by the chart.
* Expectation-maximisation treats an observation as a set of complete derivations; a round takes the
  count-system shares of the posterior expected counts. A prior is read as counts: `ω₀` derivations'
  worth of a base share vector's expected uses.
* Tuning moves share logits, meaningful only modulo the per-rule gauge; targets are solved-charge
  vectors, and the run compares solved charges with solved charges.
* Count conditions are linear inequalities on expected production uses; closeness is the relative
  entropy of derivation laws, read as the count function.
* An external law enters only through a confidence box; the certified decisions are conditional on
  the box event, whose probability is bounded separately.
* Where a solve has no meaning (a rule of zero mass), the declarations take a junk value and the
  statements restrict to the rules where they mean something.

## Scope

* Statistical results hold under the data model at a share vector of an admissible grammar; nothing
  is claimed off the model. Limit laws and efficiency are for unweighted corpora; weighted
  consistency is for deterministic weights under sufficient (not necessary) rate conditions, and
  recency weights at a fixed half-life are shown NOT consistent (`RecencyWeightWitness`).
* Tuning convergence is local, near one logit vector, at the exact target, under a rank hypothesis
  (full, or constant); inexact targets are not treated, and on a fiber of positive dimension the
  limit depends on the start. The global run is described only by the two-way outcome.
* Expectation-maximisation: the fit is monotone; the rounds are shown to converge to a strictly
  positive cluster point only when it is an isolated fixed point or the strictly positive fixed
  points are finitely many; a limit point may lie on a face, where convergence is not proved and a
  fixed point is shown to be stationary only within the face; damped rounds and the local
  maximisation step can lower the fit (`ShareEMWitnesses`). Nothing is said about ambiguity of
  string observations.
* Charge inference is at the equal shares. The certified flag and margin are sufficient tests only;
  when neither fires nothing is decided.
* Count conditions are characterised for share vectors (positive shares); closed share vectors on a
  face are reached through the peel, whose rounds are chosen, not computed, and number at most the
  productions.
* The witness modules of this folder (`PerTreeRatioWitness`, `RecencyWeightWitness`,
  `ShareEMWitnesses`, `BranchingDivergenceWitness`) settle the small
  grammars they name and prove nothing beyond them.

## Tags

estimation, corpus, share vector, plug-in, pooled, consistency, efficiency, Fisher information,
expectation-maximisation, prior, shrinkage, confidence box, charge inference, tuning, count
conditions
-/
