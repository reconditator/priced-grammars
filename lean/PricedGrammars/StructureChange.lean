/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module -- shake: keep-all

public import PricedGrammars.StructureChange.AddedProductions
public import PricedGrammars.StructureChange.Annotation
public import PricedGrammars.StructureChange.AnnotationLocalKeepLaw
public import PricedGrammars.StructureChange.AutomatonDeterminisation
public import PricedGrammars.StructureChange.AutomatonDrawLaws
public import PricedGrammars.StructureChange.AutomatonDrawTables
public import PricedGrammars.StructureChange.BestParse
public import PricedGrammars.StructureChange.BisimulationMergeComponents
public import PricedGrammars.StructureChange.BisimulationMergePricing
public import PricedGrammars.StructureChange.BisimulationMergeTransport
public import PricedGrammars.StructureChange.BlockLift
public import PricedGrammars.StructureChange.CarriedTriple
public import PricedGrammars.StructureChange.CertainImpossible
public import PricedGrammars.StructureChange.ChangeCorrespondences
public import PricedGrammars.StructureChange.ChangeCorrespondencesMore
public import PricedGrammars.StructureChange.ChangeDivergenceReading
public import PricedGrammars.StructureChange.ChangeEmphasis
public import PricedGrammars.StructureChange.ChangeEmphasisVanishing
public import PricedGrammars.StructureChange.ChangeRecord
public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.StructureChange.ChargeConsistent
public import PricedGrammars.StructureChange.ChargedSplit
public import PricedGrammars.StructureChange.ClosestImageLaw
public import PricedGrammars.StructureChange.CoarseningPricing
public import PricedGrammars.StructureChange.CoarsestMerge
public import PricedGrammars.StructureChange.CoarsestMergeFactoring
public import PricedGrammars.StructureChange.CoarsestMergeUniversal
public import PricedGrammars.StructureChange.ComposeContextLaws
public import PricedGrammars.StructureChange.ConditionedKeptLikelihood
public import PricedGrammars.StructureChange.ConditioningCost
public import PricedGrammars.StructureChange.ConstrainRefusal
public import PricedGrammars.StructureChange.ConstrainYieldWitness
public import PricedGrammars.StructureChange.ConstrainedConditionalLaw
public import PricedGrammars.StructureChange.ConstrainedCountingBridge
public import PricedGrammars.StructureChange.ConstrainedForget
public import PricedGrammars.StructureChange.ConstrainedForgetBijection
public import PricedGrammars.StructureChange.ConstrainedForgetStages
public import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible
public import PricedGrammars.StructureChange.ConstrainedGrammarSize
public import PricedGrammars.StructureChange.ConstrainedRejectionLaw
public import PricedGrammars.StructureChange.ConstrainedStartRow
public import PricedGrammars.StructureChange.ConstraintProduct
public import PricedGrammars.StructureChange.CounterAutomata
public import PricedGrammars.StructureChange.CoverageConditioning
public import PricedGrammars.StructureChange.CriticalYieldCount
public import PricedGrammars.StructureChange.CutPreservingCoarsening
public import PricedGrammars.StructureChange.DepthEnvelope
public import PricedGrammars.StructureChange.DepthLimit
public import PricedGrammars.StructureChange.DepthLimitConvergence
public import PricedGrammars.StructureChange.DepthLimitDerivations
public import PricedGrammars.StructureChange.DepthLimitKeep
public import PricedGrammars.StructureChange.DepthLimitRate
public import PricedGrammars.StructureChange.DepthLimitReachIn
public import PricedGrammars.StructureChange.DepthLimitWitness
public import PricedGrammars.StructureChange.DerivationCollisionImage
public import PricedGrammars.StructureChange.DrawLawInstances
public import PricedGrammars.StructureChange.DrawLawReadings
public import PricedGrammars.StructureChange.Duplication
public import PricedGrammars.StructureChange.DuplicationAcyclicCut
public import PricedGrammars.StructureChange.DuplicationCutPreserving
public import PricedGrammars.StructureChange.DuplicationCutWitness
public import PricedGrammars.StructureChange.DuplicationDerivationCounts
public import PricedGrammars.StructureChange.DuplicationMergeBase
public import PricedGrammars.StructureChange.DuplicationPricing
public import PricedGrammars.StructureChange.ExactDepthLimit
public import PricedGrammars.StructureChange.Factoring
public import PricedGrammars.StructureChange.FactoringDerivations
public import PricedGrammars.StructureChange.FactoringInlining
public import PricedGrammars.StructureChange.FactoringRefCountCharge
public import PricedGrammars.StructureChange.FiberMassDecay
public import PricedGrammars.StructureChange.FiniteMachineWeighting
public import PricedGrammars.StructureChange.FiniteMachineWeightingCorollaries
public import PricedGrammars.StructureChange.FiniteMachineWeightingDoorCriterion
public import PricedGrammars.StructureChange.FiniteMachineWeightingImage
public import PricedGrammars.StructureChange.FiniteMachineWeightingInstances
public import PricedGrammars.StructureChange.ForbiddenChildren
public import PricedGrammars.StructureChange.ForestTempering
public import PricedGrammars.StructureChange.ForgetShares
public import PricedGrammars.StructureChange.FullDepthLimitLaw
public import PricedGrammars.StructureChange.GrammarOps
public import PricedGrammars.StructureChange.GrammarProduct
public import PricedGrammars.StructureChange.GrammarProductCharge
public import PricedGrammars.StructureChange.GrammarProductDerivations
public import PricedGrammars.StructureChange.GrammarProductRecord
public import PricedGrammars.StructureChange.GroupingCarriedLaw
public import PricedGrammars.StructureChange.GroupingChargedPricing
public import PricedGrammars.StructureChange.GroupingDiversityBase
public import PricedGrammars.StructureChange.GroupingInlineIso
public import PricedGrammars.StructureChange.HandOnSafety
public import PricedGrammars.StructureChange.HeightAutomatonProductionCharges
public import PricedGrammars.StructureChange.ImageDiscovery
public import PricedGrammars.StructureChange.ImageLaw
public import PricedGrammars.StructureChange.ImagePressure
public import PricedGrammars.StructureChange.InlineCarriedLaw
public import PricedGrammars.StructureChange.InlineUndoKeepShares
public import PricedGrammars.StructureChange.IteratedConstraint
public import PricedGrammars.StructureChange.IteratedConstraintIso
public import PricedGrammars.StructureChange.IteratedConstraintLaw
public import PricedGrammars.StructureChange.IteratedConstraintRefusal
public import PricedGrammars.StructureChange.IteratedConstraintShares
public import PricedGrammars.StructureChange.JointDuplicationPricing
public import PricedGrammars.StructureChange.KeepLawAgreement
public import PricedGrammars.StructureChange.KeepRoundTripPricing
public import PricedGrammars.StructureChange.KeptFamilyReadings
public import PricedGrammars.StructureChange.KeptPresentation
public import PricedGrammars.StructureChange.KeptRestriction
public import PricedGrammars.StructureChange.KeptRestrictionRecord
public import PricedGrammars.StructureChange.KeptSupport
public import PricedGrammars.StructureChange.LabeledCopy
public import PricedGrammars.StructureChange.LabeledCopyDoor
public import PricedGrammars.StructureChange.LabeledCopyEntry
public import PricedGrammars.StructureChange.LabeledCopyIdentification
public import PricedGrammars.StructureChange.LabeledCopyMixture
public import PricedGrammars.StructureChange.LabeledCopyTotals
public import PricedGrammars.StructureChange.LawRoundTripPricing
public import PricedGrammars.StructureChange.LawVectorKeepsLaw
public import PricedGrammars.StructureChange.LiftBaseLawDivergence
public import PricedGrammars.StructureChange.LiftBaseLawWitness
public import PricedGrammars.StructureChange.LiftBudgetCeiling
public import PricedGrammars.StructureChange.LiftChainReduction
public import PricedGrammars.StructureChange.LiftCharge
public import PricedGrammars.StructureChange.LiftExpandedDivergence
public import PricedGrammars.StructureChange.LiftExpandedDivergenceSandwich
public import PricedGrammars.StructureChange.LiftExportAgreement
public import PricedGrammars.StructureChange.LiftKeepBudgetCeiling
public import PricedGrammars.StructureChange.LiftKeepsStructure
public import PricedGrammars.StructureChange.LiftLaw
public import PricedGrammars.StructureChange.LiftStayOutputLimit
public import PricedGrammars.StructureChange.LiftUnfoldCharge
public import PricedGrammars.StructureChange.MaskOrphanKeptRecord
public import PricedGrammars.StructureChange.MaskOrphanRecord
public import PricedGrammars.StructureChange.MaskOrphanTheory
public import PricedGrammars.StructureChange.Merge
public import PricedGrammars.StructureChange.MergeDuplicationInverse
public import PricedGrammars.StructureChange.MergeLocalKeepLaw
public import PricedGrammars.StructureChange.NamedLawInstancesConditional
public import PricedGrammars.StructureChange.NamedLawInstancesProduct
public import PricedGrammars.StructureChange.PairLabelSynchronizer
public import PricedGrammars.StructureChange.PosteriorAverageMasses
public import PricedGrammars.StructureChange.PosteriorForest
public import PricedGrammars.StructureChange.PrimitiveChanges
public import PricedGrammars.StructureChange.ProductOfExperts
public import PricedGrammars.StructureChange.ProductSumCharge
public import PricedGrammars.StructureChange.ProductionGrouping
public import PricedGrammars.StructureChange.ProductionProfileCount
public import PricedGrammars.StructureChange.ProductiveRestrictionAdmissible
public import PricedGrammars.StructureChange.QuotaLaw
public import PricedGrammars.StructureChange.QuotientGrammar
public import PricedGrammars.StructureChange.QuotientRoundTrip
public import PricedGrammars.StructureChange.ReachLabelLaw
public import PricedGrammars.StructureChange.ReachSetLabelLaw
public import PricedGrammars.StructureChange.RecordShares
public import PricedGrammars.StructureChange.RecordedChange
public import PricedGrammars.StructureChange.RecordedChangeCompLaw
public import PricedGrammars.StructureChange.RecordedChangeInstances
public import PricedGrammars.StructureChange.RecordedChangeInstancesSync
public import PricedGrammars.StructureChange.RecordedChangeTheory
public import PricedGrammars.StructureChange.RecordedInverseData
public import PricedGrammars.StructureChange.RecordedKeepUndo
public import PricedGrammars.StructureChange.ReferenceInlining
public import PricedGrammars.StructureChange.ReferenceInliningDiversity
public import PricedGrammars.StructureChange.ReferenceInliningTheory
public import PricedGrammars.StructureChange.ReferenceInliningWitnesses
public import PricedGrammars.StructureChange.Refinement
public import PricedGrammars.StructureChange.RefinementCarriedCharge
public import PricedGrammars.StructureChange.RefinementForgetting
public import PricedGrammars.StructureChange.RefinementSplit
public import PricedGrammars.StructureChange.RegularMixture
public import PricedGrammars.StructureChange.RegularMixtureTheory
public import PricedGrammars.StructureChange.ReplicatingAnnotation
public import PricedGrammars.StructureChange.ReplicatingDerivationCount
public import PricedGrammars.StructureChange.ReplicatingDuplication
public import PricedGrammars.StructureChange.ReplicatingLaw
public import PricedGrammars.StructureChange.ReplicatingMeasure
public import PricedGrammars.StructureChange.ReplicatingPricing
public import PricedGrammars.StructureChange.ReplicatingWitnesses
public import PricedGrammars.StructureChange.ResolveAfterChange
public import PricedGrammars.StructureChange.RestrictionShareLaw
public import PricedGrammars.StructureChange.SelectionDuplicationRoundTrip
public import PricedGrammars.StructureChange.SelfLoopWitnessDerivations
public import PricedGrammars.StructureChange.SentenceParsing
public import PricedGrammars.StructureChange.SharePolicy
public import PricedGrammars.StructureChange.ShareRowWitnesses
public import PricedGrammars.StructureChange.SkeletonIsoPricing
public import PricedGrammars.StructureChange.SpanFormConditional
public import PricedGrammars.StructureChange.SpanFormConstituents
public import PricedGrammars.StructureChange.SplitGrammar
public import PricedGrammars.StructureChange.StructureChangeAdmissibility
public import PricedGrammars.StructureChange.StructureChangeInverses
public import PricedGrammars.StructureChange.SupportRestriction
public import PricedGrammars.StructureChange.Synchronized
public import PricedGrammars.StructureChange.SynchronizedLaw
public import PricedGrammars.StructureChange.SynchronizedProduct
public import PricedGrammars.StructureChange.SynchronizedState
public import PricedGrammars.StructureChange.TemperedCounts
public import PricedGrammars.StructureChange.TreeAutomatonEvaluation
public import PricedGrammars.StructureChange.TwinMergeSplitWitness
public import PricedGrammars.StructureChange.UnionComposeAdmissibility
public import PricedGrammars.StructureChange.UnionComposeFamilies
public import PricedGrammars.StructureChange.UnionEmbedDerivations
public import PricedGrammars.StructureChange.UnionMixtureLaw
public import PricedGrammars.StructureChange.UnionPricing
public import PricedGrammars.StructureChange.UniqueRunConditional
public import PricedGrammars.StructureChange.UniqueRunDrawLaw
public import PricedGrammars.StructureChange.UnitElimination
public import PricedGrammars.StructureChange.UnitEliminationChainRun
public import PricedGrammars.StructureChange.UnitEliminationChains
public import PricedGrammars.StructureChange.UnitEliminationOrder
public import PricedGrammars.StructureChange.WindowAtOwnOdds
public import PricedGrammars.StructureChange.WindowLiveSupport
public import PricedGrammars.StructureChange.WindowRun
public import PricedGrammars.StructureChange.YieldAutomaton
public import PricedGrammars.StructureChange.YieldAutomatonBounds
public import PricedGrammars.StructureChange.YieldAutomatonInstances
public import PricedGrammars.StructureChange.YieldAutomatonProduct
public import PricedGrammars.StructureChange.YieldCollision
public import PricedGrammars.StructureChange.YieldConditioning
public import PricedGrammars.StructureChange.YieldImageStrata
public import PricedGrammars.StructureChange.YieldImages
public import PricedGrammars.StructureChange.YieldInformation
public import PricedGrammars.StructureChange.YieldLengthExponent
public import PricedGrammars.StructureChange.YieldParseCount
public import PricedGrammars.StructureChange.YieldStringLaws
public import PricedGrammars.StructureChange.YieldWeighting

/-! # StructureChange — acting on the skeleton

This folder changes the structure of a grammar: duplication of a rule, merge of rules, a lift of
blocks, union, composition, constraint by a tree automaton, depth limits, factoring a production,
grouping productions, inlining a reference, the product of two grammars, masks and unmasking. Every
change is an act on the skeleton: it produces a new skeleton, a charge on it and a share vector
handed on by a policy, and the pricing equation is then solved again from zero; it never edits a
probability. For each change the folder proves what it keeps (admissibility, derivations through a
tree map, the pricing, the component structure, the Diversity base where it is kept), what share
vectors it offers and that they price safely, the law it carries, and how it is undone: each change
by its own skeleton operations (a duplication after a merge, unmasking, inlining after factoring,
…), and, for every recorded change at once, the transport of the priced grammar along the record's
isomorphism once a round trip has returned the shares. The standing assumption is an admissible
grammar (preconditioned at the start, productive, the charge positive on every active
production); a change that can empty the grammar has a refusal criterion, and its results are stated
when it is not refused.

## Reading order

### What a change carries
* `CarriedTriple` — a change carries a tree map, a charge and shares, never rows.
* `ChargeConsistent` — charges that descend along a coarsening.
* `CoarseningPricing` — the pricing pulled back along a coarsening with onto production maps.
* `SkeletonIsoPricing` — the pricing is read off the isomorphism class of the skeleton.
* `StructureChangeAdmissibility` — which changes keep the grammar admissible.
* `SharePolicy` — the policies that hand on shares: keep, law, equal shares, a given vector.
* `ChangeShares` — what each change offers: its keep vector and its law vector.
* `HandOnSafety` — with a keep vector that is a share vector, whatever a policy other than LAW hands
  on prices safely.
* `KeepLawAgreement` — where the keep vector and the law vector agree.
* `LawVectorKeepsLaw` — the law vector prices exactly the carried law.
* `ResolveAfterChange` — re-solving after a change; the row tests after adding any productions.
* `ChangeCorrespondences` — the production correspondence of each change but the three that follow.
* `ChangeCorrespondencesMore` — the correspondence of a grouping, an inlining and a product.
* `ChangeEmphasis` — the emphasis of a change, read through its correspondence.
* `ChangeEmphasisVanishing` — where the emphasis vanishes; what it is at a re-charge and at a lift.
* `ChangeDivergenceReading` — a change that is a bijection on derivations and carries the pricing
  leaves the divergence zero; a replication, a lift and a union read against the old law.
* `ProductionProfileCount` — along a coarsening, the multiplicities of an image production count
  the labels of the children.

### Adding productions and lifting blocks
* `AddedProductions` — what adding productions keeps.
* `PrimitiveChanges` — adding, grafting and re-rooting applied alone: never refused; undone.
* `BlockLift` — fragments, blocks, the lifted skeleton, its charge and the unfold.
* `LiftCharge` — the base charge of a lifted skeleton.
* `LiftLaw` — one-block sets, locality, and emphases over the lifted charge.
* `LiftExportAgreement` — where a lift leaves the Diversity exports and a lifted production's value.
* `LiftKeepsStructure` — what a lift keeps: shape and the unfold.
* `LiftUnfoldCharge` — the accumulated charge under the unfold.
* `LiftChainReduction` — chains of lifts reduce to base blocks.
* `LiftBudgetCeiling` — the charge ceiling of a lift at equal shares, with and without a budget.
* `LiftStayOutputLimit` — the total stay output of a chain lift tends to its ceiling as the exit's
  charge grows.
* `LiftKeepBudgetCeiling` — the ceiling at every share vector and at the keep vector.
* `LiftBaseLawDivergence` — the base law on a lift: data processing and the chain-rule gap.
* `LiftExpandedDivergence` — the expanded lifted law against the base law.
* `LiftBaseLawWitness` — a witness: the two directions of the lift divergence differ, and the
  expanded lifted law is the law of no proper rows on the base.

### Duplication, split and annotation
* `Duplication` — duplicating one rule by a copy-aware assignment of its occurrences.
* `DuplicationPricing` — the pricing is carried exactly onto the duplicated grammar.
* `DuplicationDerivationCounts` — duplications read on derivations.
* `DuplicationCutPreserving` — cut-preserving duplications carry the Diversity base.
* `DuplicationCutWitness` — one split that is not cut-preserving and moves the Diversity pricing;
  two copies that reference each other.
* `DuplicationMergeBase` — a duplication whose reached copies share one component carries a
  merge-invariant family base.
* `SplitGrammar` — refining a grammar by annotating references; the split of one rule.
* `QuotientRoundTrip` — the production clause of the split-then-merge round trip.
* `ChargedSplit` — splitting a rule into copies: the charged base at the tied field.
* `CutPreservingCoarsening` — cut-preserving coarsenings with bijective production maps carry the
  cut pricing and the base.
* `ReplicatingDuplication` — the replicating duplication of rules by value sets.
* `ReplicatingDerivationCount` — its shape and derivation counts.
* `ReplicatingPricing` — the pricing carried onto the replicating duplication.
* `ReplicatingLaw` — the law of the replicating duplication.
* `ReplicatingMeasure` — the share vector reproducing the base law; the annotation divergence.
* `ReplicatingAnnotation` — annotating derivations into the replicating duplication.
* `LabeledCopy` — the rooted labelled copy with a start law, a weight table on it, forgetting, and
  the draw law (the drawing layer's objects).
* `LabeledCopyTotals` — the tree totals of the rooted labelled copy: the root's tree total as the
  start mixture, the totals below a copy.
* `LabeledCopyDoor` — the labelled-copy door: where the size-weighted total at the root is finite,
  the table's named law on the live part is proper, strictly positive and subcritical, with one
  share vector for each positive charge (the door share vector); the draw law, its fibre-sum mass
  and expected size.
* `LabeledCopyMixture` — the draw law of a completed table is the mixture over the start values,
  where the tree total is one at every start copy of positive mass.
* `LabeledCopyEntry` — the labelled-copy door's entry conditions hold for an automaton's
  conditional table with its start law: every copy the root reaches has positive weight below it,
  and the size total is finite.
* `AutomatonDrawTables` — the masked and conditional weight tables of a tree automaton on the
  replicating duplication, and its start law over the accepting states.
* `AutomatonDrawLaws` — the draw law of an automaton's conditional table, with the start law at the
  factor `1`, is the base given acceptance.
* `DrawLawInstances` — the definitions of three more draw laws: the reach label with a depth budget,
  the production counter and height windows, the quota start law on the counter skeleton; the
  witness grammar.
* `ReachLabelLaw` — the reach-label law: the labelled-copy door applies, the law is proper of finite
  expected size, the plain draw at budget zero, the target occurs at least as often as under the
  base, and the law charges every derivation in which the target occurs.
* `ReachSetLabelLaw` — the reach label with a set of target rules; with the rules in cyclic
  components as the target it is Laps' reach-a-component label.
* `QuotaLaw` — the quota law: the stage law at the quota start law; class masses, the base's odds
  within a class, its divergence from the base.
* `DrawLawReadings` — the coverage automaton of a rule and of a set (on a grammar,
  acceptance is occurrence), the regular mixture by an automaton at a positive factor, the density
  of a draw law against the base (a fibre sum divided by the root's total and by the base's mass;
  the Radon–Nikodym derivative) and the importance estimate.
* `YieldAutomaton` — a token checker (a deterministic finite automaton on tokens, bridged to
  Mathlib's DFA; every regular language is a checker's), the effect of a word, and the yield
  automaton: the constraint automaton whose state is the effect of a derivation's ordered yield,
  accepting exactly the derivations whose yield the checker accepts (on a grammar).
* `YieldAutomatonInstances` — the sentence, prefix and token-length-window checkers, with their
  acceptance lemmas; the sentence instance's accepted set is the string observation.
* `YieldAutomatonProduct` — the product of two token checkers: its effect is the pair of effects, it
  accepts exactly when both do, and its yield automaton accepts exactly when both yield automata do.
* `YieldConditioning` — every regular condition on the words through the yield automaton: CONSTRAIN
  refused exactly when no derivation's yield is accepted, the conditional share vector and the
  conditional draw law given acceptance (for a sentence, the posterior over its parses), the
  conditioning cost (the surprisal), the product of two checkers and with any structure automaton,
  the window at the yield automaton.
* `YieldAutomatonBounds` — how many effects are reachable: for the sentence and prefix checkers at
  most the number of factors, counted by position (nonempty ones for the sentence, the empty ones
  included for the prefix), plus two; for the window `[a, b]` at most `b + 2`; for any checker at
  most the number of maps of its states to themselves.
* `FiberMassDecay` — where a table's tree totals are finite, the total likelihood of the annotations
  of one derivation decays exponentially in its number of nodes.
* `FiniteMachineWeightingDoorCriterion` — a finite-machine weighting has a door share
  vector exactly when the total is nonzero and the size-weighted total is finite, exactly when it is
  the image of a subcritical law under some map.
* `YieldWeighting` — a grammar times a weighted automaton on its words, as a finite-machine
  weighting over the pairs of states; when it has a door share vector.
* `PairLabelSynchronizer` — the pair-label kept set of a token checker as a kept set of the state
  synchroniser over pairs of checker states (labels chaining along the body); a run exists iff the
  yield takes the first state to the second, and is unique; the span form of a sentence (the CKY
  items), the span form with marked constituents, and the copy count, at most `(n + 1)²` for each
  rule.
* `AutomatonDeterminisation` — the subset construction: a nondeterministic bottom-up automaton (a
  kept set of the state synchroniser with accepting states) is checked by a deterministic tree
  automaton on the sets of states, accepting exactly the derivations some accepting state runs on.
* `LabeledCopyIdentification` — the rooted labelled copy at the states is the state synchroniser's
  skeleton under a fresh root; the live part of an automaton's conditional table is isomorphic to
  the preconditioned constrained grammar, with the conditional share vector read through it.
* `WindowLiveSupport` — the window at the caller's own odds on the live support, pushed forward to
  the grammar: the mass `Π ω / W` on the window, `0` elsewhere.
* `ConstrainedCountingBridge` — the counting bridge of a constraint automaton: expected uses given
  acceptance as the sum over the production's copies of their expected uses at the conditional
  share vector.
* `PosteriorForest` — the posterior on the constrained forest: its enumeration (the canonical order,
  the probability order with no gaps, the certificate of the k best), the forest forgotten onto the
  accepted set as one injective map, and the bookkeeping of powered sums through preconditioning.
* `PosteriorAverageMasses` — the arithmetic average of two posteriors whose rows differ below two
  references of one reachable production is the law of no proper rows.
* `ForestTempering` — the escort, at an order above the base's abscissa of convergence, and the
  geometric mixture commute with conditioning on acceptance.
* `SentenceParsing` — parsing by theorem: the parses of a sentence at their posterior masses,
  recognition, surprisal and perplexity, token windows, prefixes (viable iff not refused, the
  next-token odds, completions).
* `UniqueRunConditional` — at a synchroniser kept set with unique runs from the start copy, the
  named law of the carried pricing is the law given "admits a run"; CONSTRAIN state by state and
  the depth masks are instances.
* `UniqueRunDrawLaw` — the same conditional as a draw law through the labelled-copy door: the
  kept-label table's fibre masses, the labelled-copy door's hypotheses, the draw law given a run.
* `SpanFormConditional` — the span grammars draw the event the yield automaton accepts, with one
  derivation set through forgetting; at a sentence, the conditional law given its parses is the
  span form's named law; marks keep runs unique.
* `SpanFormConstituents` — where a constituent sits: the expected number of constituents of a rule
  on a span under the posterior is the expected visits of the copy, a pricing output of the span
  grammar.
* `Refinement` — a refinement of a grammar (the forgetting arrow with onto maps and a single copy of
  the start): forgetting derivations onto, fibres and fibre observations, the total over copies, and
  the uniform refinement of a law (proper, strictly positive on the support, subcritical exactly
  when the law is, its copies agreeing); the annotation by values, forgetting some of the values and
  the duplication of a rule as instances.
* `RefinementForgetting` — forgetting a law whose copies agree is exact: the forgotten rows are a
  proper law, subcritical exactly when the fine law is, and the fine law pushes forward onto the
  law of the forgotten rows, every fibre carrying the product of the forgotten rows.
* `RefinementSplit` — a split loses no fit: the uniform refinement of a pricing output is the output
  of exactly one gated closed share vector of the refinement (the refined shares; at the carried
  charge, the closed form `GrammarCoarsening.Coarsening.tiedShareLift`), fibre observations carry
  the same masses, a share vector is fed exactly when its refined shares are, the fits are equal,
  the best fit does not fall, and EM from the refined shares of a fed share vector never falls
  below its fit.
* `RefinementCarriedCharge` — at the charge carried along forgetting, copies with the same row of
  shares price alike (the annotation by values on the grammar and on its cut skeleton, the copy of a
  rule made whole on the grammar itself), and the refined shares at the carried charge price to the
  uniform refinement along the annotation.
* `TemperedCounts` — the counting bridge at the escort of the posterior: for an automaton
  observation and an order above the forest's abscissa of convergence, the escort's expected uses
  read at its share vector are a flow-conserving count vector of root mass one — the tempered counts
  handed back to the caller.
* `BestParse` — the first derivation of the probability order on the constrained forest exists and
  forgets to a most probable derivation of the accepted set.
* `WindowAtOwnOdds` — a window at the caller's own odds: the regular mixture of the pricing of a
  recast table (the reading's rows, imported exactly) by the node counter cut to the window, at the
  factor that undoes the tilt; the same law at every scale; one size is the conditional; any
  automaton event through the product.
* `WindowRun` — a run on a window: the strong law for every statistic, the importance identity with
  the window law, and the importance-weighted sample mean of a statistic vanishing off the window,
  which converges to its mean under the grammar's own pricing.
* `CoverageConditioning` — conditioning on the occurrence of a rule, never refused on an admissible
  grammar, or of every rule of a set, when some derivation uses them all: the conditional law and
  its cost; one rule's occurrence has probability one under it and at least the base's under the
  reach-label law.
* `RegularMixtureTheory` — the regular mixture by an automaton at a positive factor on its accepting
  states is a draw law: the labelled-copy door's conditions, the mass formula, finite expected size;
  at a factor that may vanish, the mass formula and the mixture of the laws given each state.
* `RegularMixture` — the stage law, the quota law and the conditional law given acceptance are
  regular mixtures.
* `ConditioningCost` — the cost of conditioning on acceptance: the divergence of the conditional law
  given acceptance is `−ln P(A)`, and rejection costs its exponential.
* `Annotation` — forgetting an annotation of the references (`SplitGrammar`) is a bijection on the
  derivations from each annotated copy of a rule.
* `AnnotationLocalKeepLaw` — keep and law of an annotation agree at a rule that reaches only
  single-valued rules.
* `ForgetShares` — the shares handed down when the fine structure is forgotten.
* `ShareRowWitnesses` — two witnesses: the shares that keep a law under a re-based charge are not
  the old ones, after an annotation and after a lift.
* `ReplicatingWitnesses` — two witnesses: an annotated grammar priced afresh, at equal shares or at
  the Diversity base, prices differently above the annotated rule.

### Merge
* `Merge` — the merge of a grammar and what it carries.
* `QuotientGrammar` — the quotient of a grammar by a class map on rules.
* `BisimulationMergeTransport` — what a coarsening carries on derivations, and back.
* `BisimulationMergePricing` — the pricing across a bisimulation merge; the lumping equation.
* `BisimulationMergeComponents` — a merge fusing no components: stays, skeletons chosen by the cut
  flag, the base.
* `MergeLocalKeepLaw` — keep and law of a merge agree at a rule that reaches only classes of one
  member.
* `CoarsestMerge` — twin rules, the coarsest merge, the merged grammar.
* `CoarsestMergeFactoring` — kernels and factoring of merges of skeletons.
* `CoarsestMergeUniversal` — the coarsest merge is the universal merge.
* `MergeDuplicationInverse` — a bisimulation merge of one class and a duplication are mutual
  inverses on skeletons.
* `JointDuplicationPricing` — a merge of several classes, undone from its record; the duplication's
  KEEP and LAW are one vector when it is charged as the grammar is.
* `TwinMergeSplitWitness` — the inverse duplication of a twin merge must read the copy.

### Factoring, grouping and inlining
* `Factoring` — factoring a production through a fresh rule.
* `FactoringDerivations` — admissibility, derivations and the accumulated charge.
* `FactoringRefCountCharge` — the charges read off the content of a factored production.
* `FactoringInlining` — undoing a factoring: lift the two-node block, mask the production.
* `ProductionGrouping` — gathering productions of a rule under a fresh rule.
* `GroupingCarriedLaw` — the carried law of a grouping is safe, with the same likelihoods.
* `GroupingChargedPricing` — charges, accumulated charges and the pricing of the carried law.
* `GroupingDiversityBase` — grouping the productions of an all-exit rule (one whose productions
  reference no rule of its own component) keeps the base.
* `GroupingInlineIso` — inlining the fresh rule of a grouping returns the grammar up to renaming.
* `ReferenceInlining` — inlining a reference: lift the two-node blocks, mask the production.
* `ReferenceInliningTheory` — admissibility, derivations, the carried law, the round trip.
* `InlineCarriedLaw` — the carried law is safe; under a charge read off surcharge and reference
  count, the accumulated charge changes by a constant per use of each lifted production; the
  discounted expected charge is carried at share scale one only.
* `ReferenceInliningDiversity` — inlining between two all-exit rules keeps the base.
* `ReferenceInliningWitnesses` — what inlining does and does not keep.
* `InlineUndoKeepShares` — an inlining undone at the keep vector returns the pricing.
* `UnitElimination` — unit-production elimination: termination, the end skeleton, the law.
* `UnitEliminationChains` — the chain of productions each production contracts.
* `UnitEliminationChainRun` — what each production holds; the charge along the chains.

### Restriction, masks, union and composition
* `GrammarOps` — restriction, union, composition and constraint in pricing coordinates.
* `ProductiveRestrictionAdmissible` — the restriction to the productive part, at a productive start,
  is admissible.
* `MaskOrphanTheory` — masks and restrictions: cycles, shapes and orphans.
* `ConditionedKeptLikelihood` — conditioned rows give every kept derivation its probability divided
  by the kept mass at its root.
* `UnionComposeAdmissibility` — the skeleton clauses of a union and a composition.
* `UnionPricing` — each component keeps its pricing inside the union.
* `UnionEmbedDerivations` — the derivations of a union from its fresh start.
* `UnionMixtureLaw` — the law of the model average is the mixture of component laws.
* `UnionComposeFamilies` — the union and the composition under a cost family.
* `ComposeContextLaws` — the composition read on the contexts above the substituted rule.

### Constraint by a tree automaton
* `TreeAutomatonEvaluation` — the evaluation probabilities of a tree automaton.
* `ConstrainRefusal` — when constraining by an automaton is refused.
* `CertainImpossible` — the accepted derivations have probability zero, or one, at every pricing or
  at none.
* `ConstrainedGrammarAdmissible` — an unrefused constrained grammar is admissible.
* `ConstrainedGrammarSize` — bounds on the size of the constrained grammar.
* `ConstrainedForget` — forgetting the states of a constrained derivation.
* `ConstrainedForgetBijection` — forgetting is a bijection onto the accepted derivations.
* `ConstrainedForgetStages` — the stages of forgetting, from the fresh start and below every copy.
* `ConstrainedConditionalLaw` — the conditional law given acceptance on the constrained grammar.
* `ConstrainedStartRow` — conditional rows below a fresh start with a supplied start row.
* `ConstrainedRejectionLaw` — constraining by rejection draws the conditional law.
* `ConstrainYieldWitness` — a grammar constrained by its yield and priced at equal shares does not
  draw the conditional law; the production counts of that witness, in `ℕ`.
* `ConstraintProduct` — products of automata; an automaton read on a constrained grammar.
* `IteratedConstraint` — constraining twice against constraining by the product.
* `IteratedConstraintIso` — the iterated and the product constraint agree below their fresh starts.
* `IteratedConstraintLaw` — the law of the iterated constraint.
* `IteratedConstraintShares` — share vectors and local charges of the iterated constraint.
* `CounterAutomata` — the node counter and the height automaton.
* `ForbiddenChildren` — forbidden children: one constraint automaton.
* `YieldCollision` — two draws share a sentence at least as often as a derivation.
* `DerivationCollisionImage` — images of two independent derivations collide at least as often as
  the derivations.
* `YieldStringLaws` — the string laws of the pricing outputs, and repeats read on words.

### Depth limits
* `DepthLimit` — the depth-indexed unrolling: grow, full and ramped skeletons.
* `DepthEnvelope` — the scalar envelope and the grounding-depth ladder.
* `DepthLimitDerivations` — admissibility of the depth-limited skeletons and their derivations.
* `DepthLimitConvergence` — at equal shares, the grow skeletons are exact as the bound grows.
* `DepthLimitRate` — the geometric rate of exactness.
* `DepthLimitKeep` — exactness at the keep vector of every share vector.
* `FullDepthLimitLaw` — the full depth limit and the law conditioned on every leaf at depth `K`.
* `SelfLoopWitnessDerivations` — the derivations of the one-rule cyclic grammar `s → a | ⟨s⟩`.
* `DepthLimitWitness` — a depth limit is not a conditioning.
* `ExactDepthLimit` — the exact depth limit through the height automaton.
* `HeightAutomatonProductionCharges` — exact heights; solved charges through the productions that
  grow at least linearly with the height.

### Products and synchronised grammars
* `GrammarProduct` — the product of two grammars along a synchronisation.
* `GrammarProductDerivations` — the derivations of a product are the synchronised pairs.
* `GrammarProductCharge` — the charge of a product, and the product of a grammar with itself.
* `ProductSumCharge` — the sum charge of a product.
* `ProductOfExperts` — the product of experts is a safe law on the product.
* `Synchronized` — synchronised grammars: copies, labels, runs and refusal.
* `SynchronizedLaw` — the size-weighted total of a synchronised grammar.
* `SynchronizedProduct` — the product grammar as a synchronised grammar.
* `SynchronizedState` — the state synchroniser: the constraint and the depth limits.
* `NamedLawInstancesProduct` — the product of experts as a named law.
* `NamedLawInstancesConditional` — conditioned laws as named laws.
* `GrammarProductRecord` — undoing a product: reinstating a factor.

### The change record and the round trips
* `ChangeRecord` — records that make a deletion of skeleton reversible.
* `MaskOrphanRecord` — undoing a mask whose preconditioning prunes rules.
* `RecordShares` — the shares a record holds; the duplication from a merge's record.
* `RecordedInverseData` — recorded inverses as isomorphisms of skeletons with starts.
* `StructureChangeInverses` — inverses of a lift and of a union.
* `RecordedChange` — one contract for the structure changes and what it guarantees.
* `RecordedChangeCompLaw` — the composite of two recorded changes at the law vector.
* `RecordedChangeInstances` — the changes, masks, restrictions, unions and compositions recorded.
* `RecordedChangeInstancesSync` — products, constraints and depth limits as recorded changes.
* `RecordedChangeTheory` — composite round trips; runs and refusal of synchronised grammars.
* `RecordedKeepUndo` — recorded inverses at the keep vector return the pricing.
* `KeepRoundTripPricing` — round trips at the keep vector return the priced grammar.
* `LawRoundTripPricing` — round trips at the law vector; annotation followed by forgetting.
* `SelectionDuplicationRoundTrip` — a union and a selection, a merge and a duplication.

### Also in this folder

The lines below are the titles of the modules, not statements: a title leaves hypotheses out, and
they stand in the module.

* `ClosestImageLaw` — The regular mixture as the closest law to a pricing output with a given image
  law
* `CriticalYieldCount` — The number of distinct words among `N` draws over a one-token alphabet, at
  a critical law
* `DepthLimitReachIn` — A kept copy of a depth-limited skeleton sits at the number of steps it took
* `DuplicationAcyclicCut` — Duplicating an acyclic rule is cut-preserving
* `FiniteMachineWeighting` — A weighting by a finite machine, its run weight, and its product table
* `FiniteMachineWeightingCorollaries` — The draw laws of a grammar as images of finite-machine
  weightings
* `FiniteMachineWeightingImage` — The image of a finite-machine weighting: the named law on the trim
  part, forgotten
* `FiniteMachineWeightingInstances` — Finite-machine weightings of the labelled copies
* `ImageDiscovery` — Discovery through a map of the derivations
* `ImageLaw` — The image law of a law on derivations under a constraint automaton
* `ImagePressure` — The pressure of an image of the derivations under a size-keeping map
* `IteratedConstraintRefusal` — Refusal of the iterated constraint, at every skeleton
* `KeptFamilyReadings` — Readings along a family of productions, without forming a masked grammar
* `KeptPresentation` — Presenting a kept family: the restriction along it and the library's
  restrictions
* `KeptRestriction` — The restriction along a kept family
* `KeptRestrictionRecord` — The record of a restriction along a kept family
* `KeptSupport` — The support grammar's productive part as the productive support
* `LiftExpandedDivergenceSandwich` — The expected log-number of segmentations of a block lift as a
  sum over fibres
* `MaskOrphanKeptRecord` — Undoing a mask whose pruning deletes rules, at every family within which
  the start derives
* `RestrictionShareLaw` — The law vector and the keep vector of the restriction to the productive
  part
* `SupportRestriction` — The restriction along the support of a weight table
* `UnitEliminationOrder` — Unit-production elimination: the order of the inlinings does not matter
* `YieldImageStrata` — Size strata of a derivation law and size-keeping maps
* `YieldImages` — The yield as a forgetting map: exponents, unambiguity, yield-neutral cycles, parse
  counts
* `YieldInformation` — What the yield keeps of a priced law
* `YieldLengthExponent` — The string exponent at drawn proper rows: a yield fixed by its length, and
  few parses to a word
* `YieldParseCount` — When a word has finitely many parses

## Main results

* `PricedGrammars.Skeleton.RecordedChange.offer_safe` — an unrefused recorded change
  of a preconditioned, productive skeleton, at a positive charge on the new skeleton and
  under the change's standing hypotheses at a share vector: every policy that hands on a vector
  hands on a share vector at which the new skeleton prices safely.
* `PricedGrammars.Skeleton.RecordedChange.roundTrip_pricing` — under a
  naming-invariant family, at a grammar admissible at the family's charge: if the shares return
  (a round trip is defined to return them along the isomorphism `G ≅ G''`), the solved charges
  and the pricing output return. It is a transport along an isomorphism, not an undo theorem.
* `PricedGrammars.Skeleton.handOn_safe_of_ne_law` — on a productive skeleton at a positive charge,
  where the keep vector offered is a share vector: whatever a policy other than LAW hands on is a
  share vector that prices safely.
* `PricedGrammars.Merge.eq_comp_vmap_of_isNonnegFixedPoint`,
  `PricedGrammars.Merge.pricingOutput_pullProdFun_eq` and
  `PricedGrammars.Merge.componentRadius_meanMat_of_isNonnegFixedPoint` — a
  BISIMULATION merge, the coarse grammar at a positive charge and a share vector: the fixed
  points and the pricing output are carried, and the radius of a coarse component is the largest
  among the fine components with a rule over it.
* `PricedGrammars.Skeleton.duplicate_pricing_carried` and
  `PricedGrammars.ReplicatingPricing.replicate_pricing` — a duplication of a rule other
  than the start, and the replicating duplication, carry every fixed point at the pulled-back charge
  and the refined shares.
* `PricedGrammars.BlockLift.liftGraph_isAdmissibleGrammar_liftFamilyCharge` — a lift of
  blocks of an admissible grammar, charged by a cost family holding the ticket, is admissible at
  the lifted family charge.
* `PricedGrammars.ChangeRecord.unmask_maskSub_pricing` — under a naming-invariant family
  at a grammar admissible at its charge, unmasking a mask from its record returns the skeleton up
  to isomorphism, the family's charge and, at equal shares, the solved charges and the pricing;
  `PricedGrammars.ChangeRecord.unmask_maskSub_pricing_rebased` adds the base readout.
* `PricedGrammars.Skeleton.le_coarsestMerge_of_twins` — the coarsest merge contains every
  equivalence keeping the start alone in which related rules are twins; it is one itself
  (`PricedGrammars.Skeleton.coarsestMerge_start_iff`,
  `PricedGrammars.Skeleton.Twins.of_coarsestMerge`), so it is the greatest.
* `PricedGrammars.Merge.merge_duplication_inverse` — a bisimulation merge fusing one fibre
  is undone by a duplication, up to isomorphism.
* `PricedGrammars.Skeleton.InlineSite.nonempty_iso_maskSub_reinstate` — an
  inlining is undone, up to isomorphism, by reinstating the mask's orphan record and masking the
  lifted productions; `PricedGrammars.Skeleton.Factoring.inline_iso` —
  inlining the fresh rule of a factoring of a preconditioned grammar undoes the factoring.
* `PricedGrammars.Skeleton.unionGraph_modelAverage_law` — at share vectors of
  admissible components, positive start charges and mixture weights in the open simplex, the law of
  the union from its fresh start, at the model-average shares, is the mixture of the component laws.
* `PricedGrammars.Skeleton.TreeAutomaton.constrained_admissible` and
  `PricedGrammars.Skeleton.TreeAutomaton.conditional_law_theory` — the constraint is
  refused exactly when no derivation is accepted; otherwise the constrained grammar is admissible
  and the conditional law given acceptance is the pricing output of exactly one share vector at
  every positive charge.
* `PricedGrammars.Skeleton.TreeAutomaton.rejection_law_theory` — drawing until
  acceptance draws that conditional law, with the expected number of draws and of nodes.
* `PricedGrammars.Skeleton.tendsto_growGrammar_chart`,
  `PricedGrammars.Skeleton.tendsto_growGrammar_prob` and
  `PricedGrammars.Skeleton.exists_rowRate_growGrammar` — at an admissible grammar,
  the copied charge and EQUAL SHARES, as the bound grows the rows of the grow skeletons converge to
  the grammar's, at a geometric rate, and the probability of every derivation converges to its
  probability under the grammar's law.
* `PricedGrammars.Skeleton.heightAutomaton_exact_depth_limit` — when some derivation
  has height at most `K`, the height automaton's constraint prices the law conditioned on height at
  most `K`.
* `PricedGrammars.Skeleton.Synchronization.product_admissible` —
  the product is refused exactly when no synchronised pair exists, and is otherwise
  admissible with the synchronised pairs as its derivations.

## Modeling decisions

* A change is a construction on `Skeleton`: a new skeleton with a start, a tree map (or a
  coarsening, or a forgetting map) between derivations, a charge on the new skeleton read from the
  production data, and shares handed on by a `SharePolicy` (keep, law, equal shares, a given
  vector). Rows are never carried; where a law is carried, the law vector is the chart's read-off of
  that law and the rows are its pricing output.
* Merges are coarsenings; a bisimulation merge has bijective production maps. Duplications,
  annotations and splits are coarsenings onto the old grammar by forgetting copies or values.
* Depth limits and constraints are built from the replicating duplication at a finite set of labels
  (depths, states), a constraint adding a fresh start, and a product from the pairs of rules and
  productions; each is then masked and restricted to its productive part. All three are synchronised
  grammars, the product up to isomorphism (`SynchronizedState`, `SynchronizedProduct`).
* A change that deletes skeleton writes a record (and a share record); its inverse reads the
  record. `RecordedChange` packages a change with its record, inverse, offers, refusal criterion and
  locality data; the named changes are its instances.
* Isomorphisms of skeletons with starts identify grammars up to renaming; a naming-invariant cost
  family prices isomorphic skeletons alike.
* **Carry or re-base.** A data charge is carried: each new production is charged as the
  production it comes from (`Coarsening.carriedCharge`, in `CarriedTriple`). A component-supplied
  family is not carried: it re-bases, pricing the changed skeleton through its own charge on it;
  after a mask and its undo the base read off again is the original's
  (`ChangeRecord.unmask_maskSub_pricing_rebased`).

## Scope

* Results are stated for unrefused changes of admissible grammars; a refused change produces no
  grammar and is excluded by hypothesis.
* The Diversity base is kept only under the stated structural hypotheses (cut-preserving
  duplications, merges fusing no components, all-exit rules for grouping and inlining); witness
  modules here and in `PricedGrammars.Witness` show it moves otherwise. A charge counting
  references need not be kept by a factoring.
* The depth-limit convergence statements are at the copied charge and equal shares, or at the keep
  vector of a share vector; a depth limit is not a conditioning (`DepthLimitWitness`), and the exact
  depth limit is obtained through the height automaton instead.
* A constrained grammar prices the conditional law given acceptance at one share vector for each
  positive charge, which need not be the equal shares (`ConstrainYieldWitness`).
* The contract's inverse is any function of the record whose value at the change's own record is
  isomorphic to `G`; it need not read the new skeleton (for a duplication, an annotation, a depth
  limit and a constraint it is the constant `(G, s)`). That a change is undone is proved change by
  change, by the named operations under Main results, not by the contract.
* Round trips return the pricing under the stated policies and families; the law vector exists
  only where the carried law is a pricing output, and its round trips are proved for duplication,
  factoring and grouping.
* The witness modules here (`LiftBaseLawWitness`, `DuplicationCutWitness`, `ReplicatingWitnesses`,
  `TwinMergeSplitWitness`, `ReferenceInliningWitnesses`,
  `ConstrainYieldWitness`, `DepthLimitWitness`,
  `HeightStartRowWitness`) settle the small grammars they name and prove nothing beyond them.

## Tags

structure change, duplication, merge, bisimulation, block lift, union, composition, tree automaton,
constraint, depth limit, factoring, grouping, inlining, product, mask, change record, round trip
-/
