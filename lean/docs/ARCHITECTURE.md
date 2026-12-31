# Architecture

The library is one Lean package with two library targets: `PricedGrammars`, the library, and `Book`, the
statement layer (one theorem per clause of the book, proved from the library; `README.md`). Its modules live in
thirteen folders under `PricedGrammars/`, listed below in reading order (not import order: the import picture
follows the list). Each folder has a hub, `PricedGrammars/<Folder>.lean`,
which imports the folder's modules and defines nothing; its module docstring is the folder's map (what the
folder establishes, its reading order, its entry declarations with their hypotheses, what it does not claim).
The roll-up `PricedGrammars.lean` imports the thirteen hubs. A user imports a hub, a single module, or
the roll-up; `lake build PricedGrammars.<Folder>` builds one folder.

This document gives the folders in reading order, the import picture between them, the engines the library
states once and reads everywhere, and the conventions every module follows. Names below are relative to the
namespace `PricedGrammars` unless they live in mathlib's namespaces; module paths are relative to
`PricedGrammars/`.

## The folders, in reading order

**1. `Skeleton/` — the grammar as its skeleton** (38 modules). A grammar is read as its skeleton: a finite type of
rules, at each rule a finite nonempty type of productions, for each production the number of times it references each
rule, and a surcharge `cost` on every production. The folder builds what every later folder reads off that skeleton,
solving no pricing (a few statements read an arbitrary row assignment, and 21 of its 38 modules import a later folder,
see the import picture): complete derivations as trees (`Skeleton.Derivation`), their nodes, cuts and splices;
productivity; the reach of a start rule and preconditioning to it; masks; the condensation of the dependency graph
into components, with their shape, order and depth, and the stays and exits of their productions; coarsenings and
isomorphisms of grammars. Entry module: `Skeleton/Basic` (the structure `Skeleton`, its production counts and the
step-charge operator `Skeleton.Φ`), then `Skeleton/GrammarSkeleton` (reach, `Skeleton.precondition`, active charges,
`CostFamily`) and `Skeleton/PositiveCharge`.

**2. `ChargedOperator/` — the charged operator and its fixed point** (40 modules). The solved charges `Γ̄` of a
priced grammar are the fixed point of `Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹`, with production charge
`γ_x(p) = γ_p + Σ_S c_p(S)·x(S)`. The folder solves that operator at every positive charge `γ` and every share vector
`m`: a nonnegative fixed point exists exactly when the skeleton is productive, it is unique, it is the least
supersolution and the limit of every fair scheduled iteration from every nonnegative start, with two-sided geometric
envelopes; off the productive set every such iteration diverges. It also carries the affine identity `Γ̄ = d_γ + M·Γ̄`
(`d_γ(R) = Σ_p P(p|R)·γ_p` the charge per node, `M` the mean matrix), certificates that the mean matrix has spectral
radius below one, and the bridge from that condition to extinction of the branching. Entry modules:
`ChargedOperator/Convergence` (the step charge, where the theory starts), then `ChargedOperator/ChargedAtShares` and
`ChargedOperator/ChargedSolve` (the general charge and shares).

**3. `Charge/` — charges, cost families and admissibility** (16 modules). A charge is a real function on productions;
a pricing is read at a positive charge. The folder reads the step, export-vector and code-length charges, the
accumulated charge of a derivation, defines the admissible grammar (preconditioned at the start, productive, charge
positive on every active production) and the contract a cost family is registered against: the positivity condition (a
positive charge on every active production; "ticket" in identifiers), locality, naming
invariance and merge invariance. `Charge/ComponentSupplied/` holds the route for families whose charge on a component
is computed from the priced grammar strictly below it. Entry module: `Charge/AdmissibleGrammar`
(`Skeleton.IsAdmissibleGrammar`, `CostFamily.HasSkeletonTicket`).

**4. `Pricing/` — share vectors, the chart and the pricing output** (223 modules). From the solved charges, each
production of a rule `R` receives `P(p|R) = m_p·Γ̄(R) / (n_R·Γ̄(p))`, with `Γ̄(p)` the solved charge through the
production; probabilities are only ever this output. The folder proves the output proper, strictly positive and
subcritical at every share vector and positive charge (proper and strictly positive in one statement,
`Skeleton.PricedGrammar.safe_pricing` in `Pricing/PricedRadiusMargin`, with the affine identity, a bound below one on
the real spectral radius of the mean matrix and floors on the rows; subcritical is
`Skeleton.PricedGrammar.isSubcriticalLaw_output` in `DerivationLaw/Moments/PricedAccumulatedCharge`, and a conjunct of
the chart bijection), that the chart, pricing `m ↦ P`, is a bijection onto the proper, strictly positive, subcritical
laws, and that the solve and the chart are analytic. It treats the share coordinates (softmax chart and the logits
`Skeleton.shareLogits`, in `Pricing/ShareSoftmax`; identifiability; mixing), closed faces and masks at the pricing,
re-charging, the component-by-component solve, the chart's reading of a safe table or a named law as a share vector, the
named bases, the mean shapes, the bill of a derivation, the cheapest and the dearest shares of a family of rows, the
exponent of the solved charge as shares vanish, and the exchange rate at the wall. Six modules read a caller's table at
a size target (size is a derivation's number of nodes): `Pricing/SizeTargetReading` (the size-tilted reading of a weight
table on its live support, its radius of convergence positive, and below it a proper, strictly positive, subcritical law
priced at one share vector that keeps every odds within a size, `Skeleton.sizeTiltRows_liveTable_door`),
`Pricing/SizeTargetParameter` (one scale per size target, the default target, and the recast table read by the chart at
every positive charge, `Skeleton.sizeTiltRows_liveTable_install`) and `Pricing/SizeTargetImport` (the recast at scale
one of a proper law, and no subcritical law keeping every odds when its law conditioned on finishing is not subcritical,
`Skeleton.not_exists_isSubcriticalLaw_odds`), `Pricing/SizeTargetPositiveBase` (at a strictly positive table the sizes
of positive weight are the sizes of the derivations from the start,
`Skeleton.setOf_strataSum_ne_zero_eq_attainableSizes`), `Pricing/SizeTargetClosest` (the reading is the law of its
expected size closest to the table in relative entropy, and the only one: the Gibbs variational principle,
`Skeleton.sizeTiltRows_closest`, `Skeleton.sizeTiltRows_closest_unique`) and `Pricing/SizeTargetLiveSupport` (forgetting
the live support is injective onto the derivations of positive weight, `Skeleton.liveTable_forget_theory`): RECAST
returns the recast table and IMPORT reads it exactly, as it reads every safe table. Five modules treat the natural
domain in log-weights, the tables `θ` whose tree total `Z_s(θ)` from the start is finite, on a productive skeleton whose
every rule the start reaches (convexity and the faces need neither): `Pricing/NaturalDomain` (the domain is convex and
`log Z_s` convex on it, `NaturalDomain.convex_natDomain`, `NaturalDomain.convexOn_logTreeTotal`),
`Pricing/NaturalDomainInterior` (a table in its interior names a safe law, any other table of the domain a strictly
positive critical law, `NaturalDomain.interior_natDomain_eq_safe`), `Pricing/NaturalDomainGauge` (two tables name one
law exactly when they differ by a rule potential, `NaturalDomain.logLinearLaw_eq_iff_differByPotential`),
`Pricing/NaturalDomainLines` (the geometric mixture, the escort, the size tilt and the maximum-entropy rows as lines,
`NaturalDomain.natDomain_line`) and `Pricing/NaturalDomainFace` (rows vanishing on some productions as limits of
interior tables, `NaturalDomain.faceTable_limit`). Entry module: `Pricing/PricingOutput`, then
`Pricing/ChargedChartBijection`.

**5. `DerivationLaw/` — the law on derivations and what is measured on it** (440 modules). The probability law on the
complete derivations from a start that a row assignment draws. It is built first as a multitype branching process
(`BranchingProcess/`: the law, the root split into independent offspring, finishing and extinction, subcriticality as
finite expected size), then measured: `Visitation/` (expected visits as the Neumann series of the mean matrix;
production coverage, the chance a draw uses a production and the mean number of draws until every production of a set is
used, `DerivationLaw/Visitation/ProductionCoverage`; the charge-pointed law and the spine, a unit of charge traced to
its root, in `DerivationLaw/Visitation/MarkedDerivation`, `DerivationLaw/Visitation/ChargePointedMeasure`,
`DerivationLaw/Visitation/ChargePointedSpine` and `DerivationLaw/Visitation/SpinalDecomposition`), `Moments/` (moments
and cumulants of accumulated statistics, the fixed point as the expected accumulated charge), `Entropy/`, `Divergence/`
(two laws on one skeleton), `Collision/` (powered sums and collisions), `Census/` (strata, pressure, the discovery
exponent), `SizeLaw/` (the size law of a proper law at any number of critical classes), `TotalCharge/` (the total charge
of a derivation: its transform, its tail, the expected charges along a tilt, and what many draws show), `DepthTail/`
(the depth tail, the start of a deep derivation and its deep generations, at any number of critical classes), `Growth/`
(the generations of a run above radius one) and `Enumeration/` (derivations by size). Entry module:
`DerivationLaw/BranchingProcess/PricedLaw` (`Skeleton.rowsLaw`, `Skeleton.derivationMeasure`,
`Skeleton.PricedGrammar.law`); the construction underneath is described in `docs/DERIVATION_LAW.md`.

**6. `Solver/` — computing and certifying the solved charges** (48 modules). The Newton–policy step and its schedule,
Newton's step from below in the reciprocal of the solved charge, the tangent calculus at a trial state, the
bounded-depth certificate frame, brackets of `Γ̄` and the enclosures of the pricing output and its measurements that a
bracket gives, sensitivity, layered solves and re-solving after a change. Most statements take a nonnegative fixed point
as a hypothesis; existence and uniqueness are in `ChargedOperator/`. Entry modules: `Solver/SolverCalculus`,
`Solver/ChargedNewton`, `Solver/ChargedBracketEnclosure`.

**7. `Diversity/` — one component-supplied cost family** (36 modules). The Diversity family charges a
production the reciprocal of the variety it commits to below its own component; its charge on a component
reads the priced grammar strictly below it. The folder proves its positivity condition, locality, naming and merge
invariance, its pricing and certificates, what its base draws, and that no share vector maximises diversity
on a cyclic component. It is one family registered against the contract of `Charge/`, not a special case of
the theory. Entry modules: `Diversity/DiversityPricing`, `Diversity/DiversityTicket`
(`diversityFamily_hasSkeletonTicket`), `Diversity/DiversityComponentSupply` (`diversityComponentSupply`).

**8. `Sweep/` — drawing ever longer and more varied derivations** (111 modules). A run of independent draws in stages
that aims to keep the run's expected repeat fraction under one budget `δ`. Both sweeps belong to the drawing layer
(see *The drawing layer* below): at every stage they draw derivations of the caller's grammar from a draw law built on
the base's pricing output, and they build no grammar and install no shares. Two sweeps are proved, to different
extents: the ramp is proved to keep the budget (`CappedRamp.isBudgetedSweep_stageLaws`); for Laps a stage search
adopts a setting reading at most the budget when its outcome is marked met
(`StageSearch.SearchInput.read_installed_le_of_met`), and that a budget is ever met at a stage of Laps is not proved.
**Laps** (`Sweep/Laps/`) draws the forced law: each cyclic component owes a minimum number of laps, and at an exit
rule with laps owed the draw comes from the stay row (`Laps.stayRow`: the caller's row restricted to the stays and
renormalised), elsewhere from the caller's row. `Sweep/Laps/ForcedDrawLaw` proves the forced law is the draw law of
the setting's rows completed by its start law (`Laps.DecoratedSkeleton.forced_drawLaw_theory`), and
`Sweep/Laps/ForcedLiveConditions` that those rows meet the entry conditions of the labelled-copy door
(`Laps.DecoratedSkeleton.forced_liveConditions`). The **ramp** (`Sweep/Ramp/`) draws, at each stage, the law closest
in relative entropy to the base within its size-invariant family, cut at the stage's frontier size, whose run-level
repeat fraction is at most `δ`: a mixture, over size classes, of the base conditioned on the class.
`Sweep/Ramp/StageDrawLaw` proves the law of a size-class factor is the draw law of the node counter's conditional
table (`Skeleton.stage_drawLaw_theory`). The counter skeleton (`Skeleton.counterSkeleton`) carries the stage law and the decorated skeleton
(`Laps.DecoratedSkeleton.skeleton`) the forced law, and both are identified with the live parts of the tables: the
counter skeleton is the live part of the stage table (`Skeleton.stage_liveRows_skeletonIso` in
`Sweep/Ramp/CounterSkeletonIdentification`), and the decorated skeleton agrees with the live part of the forced table
copy by copy below the root (`Laps.DecoratedSkeleton.forced_liveRows_reachAgreement` in
`Sweep/Laps/ForcedIdentification`); their share vectors (`Skeleton.counterShares`,
`Laps.DecoratedSkeleton.installedShares`, with `Laps.DecoratedSkeleton.chart_installedShares`) are the door share
vectors there; no draw reads them and nothing installs them, whatever the name
`installedShares` says. The folder root holds what both share: repeat measures, the stage clock and
discovery. Entry modules: `Sweep/StageClock`, `Sweep/RepeatMeasure`, `Sweep/StageDiscoveryRate`.

**9. `Estimation/` — reading shares off data** (137 modules). Corpora and counts, the plug-in and pooled estimators
with consistency, limit laws and efficiency, expectation-maximisation in shares, priors read as counts and the safe
moves, certified decisions, charge inference, tuning in share logits, and count targets. Every estimate of a law is a
share vector, closed (zero on some productions) where counts vanish; the rows a derivation is drawn from are the
pricing output at it. Entry module: `Estimation/CorpusCounts`, then `Estimation/ShareEstimators` and
`Estimation/PlugInEstimator`. Expectation-maximisation in shares has three forms: the plain round
(`Estimation/ShareEM`); the MAP round, the count-system shares of the posterior counts plus a base pricing's expected
uses read as pseudo-counts, with its ascent and limit points (`Estimation/MapEMRounds`,
`Estimation/MapEMConvergence`); and the generalised rounds, a check that any candidate share vector passes or fails,
with partial rounds (`Estimation/ShareEMCandidateAscent`, `Estimation/GeneralizedEMRounds`).
`Estimation/CountingBridgeForget` carries expected counts through an injective forgetting as one linear solve on the
second skeleton (`Skeleton.expectedCountsUnder_eq_sum_drawnUses_of_injective`), the bridge the E-step on sentences
reads. `Estimation/MergeBack` closes split–merge training in shares. It measures the law that forgetting carries a
refinement's pricing to, and takes the M-step at it, the *merge back*: the pricing closest to that law in relative
entropy, equal to it when the visited copies agree, in every case at most the spread of the copies away, and never
farther from it than a share mixture of the copies. `Estimation/AnnealedRound` and `Estimation/ViterbiRound` are
rounds that enter by the share map: TARGET at the tempered counts the library hands back never lowers the tempered fit
(at `θ = 1` it is the plain round), and TARGET at the uses of the best parses (the plug-in's share vector at that
corpus, the form the theorem is stated in) never lowers the best-parse fit. The plain round reads no tempered count.

**10. `StructureChange/` — acting on the skeleton** (224 modules). Duplication, merge, lift, union, composition,
constraint by a tree automaton, depth limits, factoring, grouping, inlining, products, masks and unmasking. Every
change produces a new skeleton, a charge and a share vector handed on by a policy, and the solved charges are
found again; for each change the folder proves what it keeps, what share vectors it offers and that they price safely,
the law it carries, and how it is undone. The folder also holds the drawing layer's general object, the rooted
labelled copy and its draw law (see *The drawing layer* below), built on the replicating duplication, and the
conditions on the words: a token checker's yield automaton, a constraint automaton whose state is the effect of a
derivation's ordered yield on the checker. Entry modules: `StructureChange/CarriedTriple`,
`StructureChange/SharePolicy`, `StructureChange/RecordedChange`; for the drawing layer, `StructureChange/LabeledCopy`;
for the conditions on the words, `StructureChange/YieldAutomaton`. The span form of a sentence, the pair-label kept
set of its checker (a kept set of the state synchroniser, not a new automaton), and its run lemmas are in
`StructureChange/PairLabelSynchronizer`; what it prices, the posterior over the parses and where a constituent sits,
in `StructureChange/SpanFormConditional` and `StructureChange/SpanFormConstituents`, on the general conditional law of
a kept set with unique runs (`StructureChange/UniqueRunConditional`, `StructureChange/UniqueRunDrawLaw`). Parsing by
theorem is `StructureChange/SentenceParsing` (parses, recognition, surprisal and perplexity, token windows, prefixes
and the next token), `StructureChange/PosteriorForest` (the enumeration of the posterior),
`StructureChange/PosteriorAverageMasses` (the arithmetic average of two posteriors that differ below two sibling references
is the law of no proper rows of the constrained grammar), `StructureChange/ForestTempering` (the escort and the
geometric mixture commute with conditioning), `StructureChange/ConstrainedCountingBridge` (the counting bridge of a
constraint automaton), `StructureChange/TemperedCounts` (the counting bridge at the escort of the posterior: the
tempered counts, a flow-conserving, anchored count table) and `StructureChange/BestParse` (the first derivation of the
probability order, a most probable parse). The subset construction is `StructureChange/AutomatonDeterminisation`.
Refinements (a coarsening with onto maps and one copy of the start), forgetting, fibres and fibre observations, and
the uniform refinement are `StructureChange/Refinement`; forgetting a law whose copies agree is exact,
`StructureChange/RefinementForgetting`; a split loses no fit (the refined shares are fed exactly when the coarse ones
are, with equal fit, and EM from them never falls below that fit), `StructureChange/RefinementSplit`; copies given the
same row of shares price alike at the carried charge, for an annotation by values and, on the full arm, for a rule
copied whole, `StructureChange/RefinementCarriedCharge`. Reading the derivations through a map is in
`StructureChange/YieldImages` (the yield as a forgetting map: unambiguity, parse counts, the parse forest,
yield-neutral cycles), `StructureChange/YieldImageStrata` (size strata and maps that keep the size),
`StructureChange/ImageDiscovery` (at drawn rows, the image exponent is at most the discovery exponent, and equal to it
at bounded fibres, `ImageDiscovery.lawExponent_map_eq_discoveryExponent`), `StructureChange/ImagePressure` (the
pressure under a map that keeps the size), `StructureChange/YieldLengthExponent` (at drawn rows, a yield fixed by its
length has string exponent `0`),
`StructureChange/YieldInformation` (what the yield keeps of entropy, divergence and the shares,
`Skeleton.BodyAssignment.tsum_negMulLog_stringObs_eq_iff`) and `StructureChange/YieldParseCount` (finitely many parses
exactly off the yield-neutral cycles, `Skeleton.BodyAssignment.parseCount_ne_top_iff`). The finite-machine weightings
are `StructureChange/FiniteMachineWeighting`, `StructureChange/FiniteMachineWeightingImage`,
`StructureChange/FiniteMachineWeightingInstances` and `StructureChange/FiniteMachineWeightingCorollaries` (see *The
drawing layer* below).

**11. `Countable/` — pricing on a countable skeleton** (703 modules). Rules of any type, at each rule a countable
nonempty type of productions, for each production a finitely supported multiset of references (`CountableSkeleton`).
Shares and vectors on the rules take values in `[0, ∞]`. The folder carries the charged operator and its
least fixed point, the solved charges (fixed points finite and positive at every rule,
`CountableSkeleton.IsSolvedCharge`, of which there may be none, one or many), their uniqueness under named hypotheses,
the pricing output, the chart on exact share profiles, rule truncations and rule cuts with their brackets, the laws at
the wall and the dial limit sets, recursive Markov chains priced on their vertices and on their returnable pairs, the
estimates from corpora, and computable presentations. A finite skeleton is read as a countable one by
`Skeleton.toCountableSkeleton` (`Countable/FiniteSkeleton`). Entry modules: `Countable/Skeleton`,
`Countable/PricingSystem`, `Countable/Chart`.

**12. `Witness/` — the grammars that guard the hypotheses** (748 modules). Witness grammars and objects, each settling
one fact on one small grammar: a theorem elsewhere fails without one of its hypotheses, a bound it states is attained
or approached, or a case it allows is inhabited. No library module imports this folder; only its hub and the roll-up
do. A witness module's first paragraph gives the grammar, the charge and shares or law it is read at, and the fact it
settles, in most modules with a pointer to the theorem it guards. `Witness/MapEMWitness` and
`Witness/GeneralizedEMWitness` guard expectation-maximisation in shares: a large enough uniform pseudo-count read as
frequencies tips a one-rule branching grammar while the flow-conserving prior never does, one damped round fails the
check, and one splice of two subcritical laws is not subcritical. `Witness/SentenceParsingWitness` (two parses at the
odds `1/2 : 1/4`, posterior `2/3 : 1/3`, surprisal `ln (4/3)`) and `Witness/SpanFormWitness` (the six copies of the
span grammar of `a a a` and a mark that keeps one of its two parses) illustrate parsing by theorem.
`Witness/SplitMergeWitness` shows that copies that disagree can forget to no pricing (on `s → ⟨A⟩⟨A⟩`, `A → a | a′`, every
pricing gives `P(aa)·P(a′a′) = P(aa′)·P(a′a)`, and the forgotten masses, `173/500` where the children agree and
`77/500` where they do not, break it) and measures the merge back there; `Witness/WholeCopyCutWitness` shows that the copies of a rule copied
whole, given the same row of shares, agree on the full arm and not on the cut arm. `Witness/AnnealedRoundWitness`
tempers the two parses of the sentence `a` at `θ = 2` (powered mass `5/16`, tempered masses `4/5` and `1/5`) and names
the best parse. `Witness/ChargePointedSpineWitness` separates the spine's occupation from its stopping law;
`Witness/NaturalDomainWitness` puts boundary points of the natural domain inside and outside it and shows the safe
laws are not convex in probability coordinates; `Witness/FiniteMachineWeightingWitness` shows what the image of a
finite-machine weighting needs; `Witness/StringExponentGapWitness` gives a string exponent strictly below the
discovery exponent; `Witness/ParseCountWitness`, `Witness/ParsePosteriorWitness` and
`Witness/StringIdentificationWitness` read strings: infinitely many parses on a yield-neutral cycle, equality in data
processing on an ambiguous grammar, and what strings identify.

**13. `Classical/` — general mathematics, proved here** (700 modules). Nonnegative matrices and
Perron–Frobenius theory, nonnegative kernels on an arbitrary index set, monotone polynomial systems, series in `[0, ∞]`,
contour integration and singularity analysis, probability (occupancy, the exponent of a law and its image under a map,
size strata and pressure of a law, covering times, concentration, limit theorems, local asymptotic normality,
Berry–Esseen, Galton–Watson trees), fixed points, information theory (with chain rules along a map), calculus,
convexity (Hölder's inequality for sums of exponentials), combinatorics, number theory, field theory, order and linear
algebra. Statements are for mathlib's objects, mostly in mathlib's namespaces. Named theorems are the literature's:
the sources are in the modules' `## References`, a variant of a named theorem says that it is one, and a module without
references states elementary or auxiliary facts or follows a module that has them. Every proof is this library's own.
The folder imports only mathlib and itself, so it sits below every other folder in the import graph and can be read
first or consulted as needed. Entry modules:
`Classical/NonnegMatrix/Basic`, `Classical/SingularityAnalysis/StandardScale`.

## The import picture

The order above is a reading order, not a strict layering. Counting the `import` lines of every module under
`PricedGrammars/` (hubs excluded) gives **16470 internal import edges**. Calling an edge *upward* when a module
imports a module of a later folder in the order (with `Classical/` read first), **499 edges (3.0%) point
upward**; the rest point to the same folder or an earlier one.

The graph below draws the downward (non-upward) edges between the grammar folders that carry at least five
imports, with the count on each arrow. Two families of edges are left out to keep it legible: every folder
imports `Classical/`, and `Witness/` imports every other folder.

```mermaid
graph BT
  SK[Skeleton]
  HO[ChargedOperator]
  CH[Charge]
  PR[Pricing]
  DL[DerivationLaw]
  SO[Solver]
  DI[Diversity]
  SW[Sweep]
  ES[Estimation]
  SC[StructureChange]
  CO[Countable]
  HO -->|34| SK
  CH -->|12| SK
  PR -->|68| SK
  PR -->|181| HO
  PR -->|45| CH
  DL -->|97| SK
  DL -->|46| HO
  DL -->|13| CH
  DL -->|134| PR
  SO -->|5| SK
  SO -->|60| HO
  SO -->|43| PR
  SO -->|34| DL
  DI -->|16| SK
  DI -->|17| HO
  DI -->|13| CH
  DI -->|39| PR
  DI -->|43| DL
  SW -->|28| SK
  SW -->|7| CH
  SW -->|22| PR
  SW -->|105| DL
  ES -->|11| SK
  ES -->|46| HO
  ES -->|74| CH
  ES -->|253| PR
  ES -->|156| DL
  ES -->|16| SO
  ES -->|11| SW
  SC -->|66| SK
  SC -->|41| HO
  SC -->|65| CH
  SC -->|168| PR
  SC -->|150| DL
  SC -->|29| DI
  SC -->|18| SW
  SC -->|37| ES
  CO -->|12| SK
  CO -->|12| HO
  CO -->|37| PR
  CO -->|40| DL
  CO -->|7| SO
  CO -->|5| SW
  CO -->|7| ES
  CO -->|30| SC
```

The upward edges concentrate in a few folder pairs:

| importing folder → imported (later) folder | upward edges |
|---|---:|
| `Pricing` → `DerivationLaw` | 225 |
| `Sweep` → `StructureChange` | 41 |
| `DerivationLaw` → `Estimation` | 35 |
| `Pricing` → `StructureChange` | 23 |
| `Pricing` → `Solver` | 22 |
| `Skeleton` → `DerivationLaw` | 16 |
| `Pricing` → `Estimation` | 16 |
| `ChargedOperator` → `Pricing` | 14 |
| `Estimation` → `StructureChange` | 14 |
| `Diversity` → `StructureChange` | 11 |
| `DerivationLaw` → `Solver` | 10 |
| `Pricing` → `Diversity` | 9 |
| `Solver` → `Estimation` | 9 |
| `DerivationLaw` → `StructureChange` | 8 |
| `Skeleton` → `ChargedOperator` | 7 |
| `ChargedOperator` → `DerivationLaw` | 7 |

The modules with the most upward imports are `Pricing/NamedLawInstancesBase` (11), `Pricing/EscortAdmission`
(9), `Pricing/NamedLawDoor` (9), `Pricing/SafeTiltWall` (9), `Pricing/FlatBaseMaxEntropy` (8). The folders with
no upward edges are `StructureChange/`, `Countable/`, `Witness/`; `Classical/` imports nothing outside itself
(the `fence` check enforces this). Of the 38 modules of `Skeleton/`, 21 import a later folder (16 into
`DerivationLaw/`, 7 into `ChargedOperator/`, 1 into `Charge/`, 1 into `Pricing/`, 1 into `Solver/`, 1 into
`StructureChange/`).

The names `Census` and `Moments` each stand for a module in one folder and for a folder in another:
`DerivationLaw/BranchingProcess/Census` is the offspring law of the branching process, while
`DerivationLaw/Census/` counts derivations by size; `ChargedOperator/Moments` owns the production charge, the
mean matrix and the Neumann mean and covariance systems, while `DerivationLaw/Moments/` measures moments of
accumulated statistics under the derivation law.

## Shared engines

Each engine below is stated once, in the module named, and the rest of the library uses its declarations
rather than copies.

### The charged operator and its fixed point

`Skeleton/Basic` defines the step-charge operator `Skeleton.Φ` (production charge `1 + cost` plus the children's
values, equal shares); `ChargedOperator/StepAtShares` adds unnormalised shares (`Skeleton.PhiAtShares`);
`ChargedOperator/ProductionCharge` makes the charge a parameter (`Skeleton.chargedPhi`, the affine identity
`Skeleton.eq_chargePerNode_add_mulVec`); `ChargedOperator/ChargedAtShares` carries both
(`Skeleton.chargedPhiAtShares`, with the assignment `Skeleton.chargedPAtShares`). The production charge `γ_x(p)` is
`Skeleton.prodCharge` in `ChargedOperator/Moments`, which also owns the mean matrix of an arbitrary assignment
(`Skeleton.meanMatrix`) and the Neumann solutions of the mean and covariance systems (`Skeleton.meanVector`,
`Skeleton.covVector`).

`ChargedOperator/ChargedSolve` owns the solve objects: `Skeleton.IsShareVector`,
`Skeleton.IsNonnegFixedPoint`, the scheduled iteration `Skeleton.chargedIter`, super- and
subsolutions, the structural bound and the from-zero solve `Skeleton.chargedLfp`, which names
the fixed point with no existence hypothesis. `ChargedOperator/ChargedSolveDynamics` proves existence iff
productive and uniqueness (`ChargedSolveDynamics.exists_isNonnegFixedPoint_iff_and_unique`), bounds and
fair convergence; `ChargedOperator/ChargedLfp` identifies the fixed point with the
from-zero solve.

### The chart and the pricing output

`Pricing/PricingOutput` owns the pricing output `Skeleton.pricingOutput`, the production charge at a state
`Skeleton.prodChargeFun` (at the fixed point, the solved charge through the production), the bundled priced grammar
`Skeleton.PricedGrammar` (charge, shares, solved charges; its `output` and `meanMat`), the chart, pricing
(`Skeleton.chart`) and reading off (`Skeleton.chartInv`), and the objects through which the chart reads a law's
accumulated charge (`Skeleton.expectedCharge`, `Skeleton.prodChargeAtExpected`). `Pricing/ChargedChartBijection`
proves the chart a bijection onto the proper, strictly positive, subcritical laws
(`ChargedChartBijection.chart_bijection`), and `Pricing/PricedRadiusMargin` states the safety of a priced grammar in
one bundle (`Skeleton.PricedGrammar.safe_pricing`); the softmax chart is `Skeleton.softmaxShare` in
`Pricing/ShareSoftmax`.

### The derivation law

`DerivationLaw/BranchingProcess/Census` owns the offspring law `DerivationLaw.ProperLaw` and its mean matrix
`DerivationLaw.lawMeanMatrix`; `DerivationLaw/BranchingProcess/DerivationMass` the mass of a derivation
(`DerivationLaw.derivMass`, `DerivationLaw.mass`); `DerivationLaw/BranchingProcess/Extinction` subcriticality
`DerivationLaw.IsSubcritical` and the law as a `PMF` (`DerivationLaw.derivPMF`).
`DerivationLaw/BranchingProcess/PricedLaw` reads it off a row assignment or a priced grammar:
`Skeleton.rowsLaw`, the measure `Skeleton.derivationMeasure`, and `Skeleton.PricedGrammar.law`.
Visitation is `LawVisitation.visits` in `DerivationLaw/Visitation/LawVisits`, defined at every proper law in
`[0, ∞]`; `DerivationLaw/Visitation/LawVisitsBridges` identifies it, under subcriticality, with
`Skeleton.expectedVisits`, `Skeleton.treeLawVisitation` and `Skeleton.drawnTreeLawVisitation`. The real
reading at any row assignment, `CriticalVisits.visits` (`DerivationLaw/Visitation/CriticalVisits`, used by the
entropy identity), equals `Skeleton.expectedVisits` at a proper subcritical law
(`DivergenceRigidity.visits_eq_expectedVisits`, in `DerivationLaw/Visitation/VisitationNeumann`).

### The census and the pressure

`DerivationLaw/Census/CensusPressure` owns the stratum sums `Skeleton.strataSum` (`Σ_{|τ| = n} P(τ)^β`),
the census, or counting sequence, `Skeleton.census` (the stratum sum at order zero: how many derivations each size
has), the pressure `Skeleton.pressure`
(the exponential growth rate of the strata, in `EReal`), the discovery exponent
`Skeleton.discoveryExponent`, and their readings at a priced grammar (`Skeleton.PricedGrammar.pressure`
and its siblings). The powered sums the discovery exponent is defined through are `Skeleton.poweredSum`
in `DerivationLaw/Collision/PoweredSums`.

### The size law

`DerivationLaw/SizeLaw/SizeLawAnyCriticalClasses` holds the size law of a proper law at a rule and a residue of the size
(`Skeleton.exists_sizeLaw_residue`) and the size tail (`Skeleton.tendsto_rpow_mul_tail_nodeCount`), for any number of
critical classes. They read the critical height (`Skeleton.criticalHeight`, `Skeleton.criticalHeightAt`) and the size
constants (`Skeleton.sizeConstant`, `Skeleton.residueSizeConstant`), owned by `DerivationLaw/SizeLaw/CriticalHeights`. The
height of a class on a matrix is `DepthTail.classHeight`, in `DerivationLaw/BranchingProcess/ClassHeight`.

### The total charge

`DerivationLaw/TotalCharge/ChargeTransform` owns the charge transform (`Skeleton.chargeTransform`) and the weights of the
tilt by a charge (`Skeleton.chargeTiltWeights`). `DerivationLaw/TotalCharge/ChargeConstantOnLaw` owns the charge constant
of a proper law (`Skeleton.chargeConstant`), the first order of that transform, and
`DerivationLaw/TotalCharge/SolvedChargeAmplitude` the solved-charge amplitude (`Skeleton.solvedChargeAmplitude`), the order
of the expected charges along the tilt. The limit share along the tilt is in `Pricing/ChargeTiltLimitShare`
(`Skeleton.tendsto_chartInv_namedRows_chargeTiltWeights`).

### The depth tail

`DerivationLaw/DepthTail/TailVector` owns the tail vectors (`DepthTail.IsTailVector`), the constants of the depth tail
at a critical height, and `DerivationLaw/DepthTail/TailVectorRecursion` computes them from the grammar.
`DerivationLaw/DepthTail/TransformRecursion` owns the recursion of the transform of a deep generation
(`DepthTail.SolvesTransformRecursion`) and `DerivationLaw/DepthTail/ConditionedGenerationJointLaw` its joint limit law
at critical height one (`DepthTail.classMixVectorLaw`). `DerivationLaw/DepthTail/FinishingLaw` owns the law of the
finite derivations as a law on a grammar (`Skeleton.finishingLaw`), its system (`Skeleton.finishingSystem`) and the
measure of the finite derivations (`Skeleton.finiteDerivationMeasure`), by which the statements reach every proper law.
`DerivationLaw/DepthTail/SubcriticalLimitVectors` owns the limit vectors at critical height zero
(`DepthTail.IsResidueTailFamily`).

### Growth above radius one

`Classical/NonnegMatrix/OwnRate` owns the own rate of a rule (`Matrix.ownRate`) and `DerivationLaw/Growth/OwnOrder` its
own height (`DepthTail.ownHeight`); `DerivationLaw/Growth/LeadingClasses` owns the leading classes of a rule
(`DepthTail.IsLeadingClass`) and `DerivationLaw/Growth/LeadingVectors` their vectors and the limits of the generations
from the rule (`DepthTail.IsLeadingVectorFamily`, `MultitypeGaltonWatson.HasLeadingLimits`).
`DerivationLaw/Growth/PowerLimits` owns the limits of the powers of a nonnegative matrix (`DepthTail.powerLimit`), and
`DerivationLaw/Growth/GrowthOrderOnSurvival` the order at which a run grows (`MultitypeGaltonWatson.GrowsAtOrder`).

### The bill and the stopped paths

`Pricing/EqualBill` owns the use ratio of a law at shares (`Skeleton.useRatio`) and the bill of a derivation
(`Skeleton.bill`), equal to the solved charge on every derivation under the pricing output
(`Skeleton.bill_pricingOutput_chargedLfp`). `Countable/FiniteSkeletonBillExpectation` owns the bill of a drawn tree,
finite or not (`Skeleton.treeBill`), whose expectation is the energy (`Skeleton.lintegral_treeBill`).
`Pricing/EnergyGap` owns the two gaps of Thomson's and Dirichlet's inequalities (`Skeleton.energyGap`,
`Skeleton.conductanceGap`), `Pricing/StoppedPaths` the stopped paths and their probability (`Skeleton.StoppedPath`,
`Skeleton.pathMass`), and `Pricing/StoppedPathPrice` the price of a stopped path (`Skeleton.pathPrice`).

### Optimal shares and the exponent of the solved charge

`Pricing/ShareRatioBound` owns the spread of two rows of shares (`Skeleton.shareSpread`) and `Pricing/CheapestShares`
the operators whose fixed points are the cheapest and the dearest solved charges over a family of rows
(`Skeleton.chargedPhiMinOver`, `Skeleton.chargedPhiMaxOver`). `Pricing/SolvedChargeExponent` owns the exponent of the
solved charge in the powers of the shares (`Skeleton.solvedChargeExponent`), `Pricing/SolvedChargeExponentFloor` the
exponent under a floor on the shares (`Skeleton.floorExponent`), and `Pricing/SolvedChargeLoop` the rest of a row and
the charge of a loop (`Skeleton.restShare`, `Skeleton.restCharge`, `Skeleton.loopCharge`).

### Rates at the wall and readings of the solved charge

`Pricing/ExchangeRateAtWallRange` owns the critical components of height one for a start
(`Skeleton.IsHeightOneCriticalComponent`), which decide the limits of an exchange rate (`Skeleton.exchangeRate`, in
`DerivationLaw/Census/ChargedCensus`) at the wall. `DerivationLaw/Entropy/EntropyPerCharge` owns the rates of entropy
per unit of expected charge (`Skeleton.entropyPerChargeRates`), and `Countable/GoalProcess` the branching process that
reaches a goal with a probability read off the solved charge (`CountableSkeleton.goalLaw`,
`CountableSkeleton.ReachesGoal`). `Solver/StateLaw` owns the law read at a state (`Skeleton.stateLaw`), and
`Solver/NewtonFromBelow` the step from below (`Skeleton.newtonStepBelow`) and the policy of descents read at a state
(`Skeleton.statePolicy`).

### Recursive Markov chains on their returnable pairs

`Countable/RecursiveMarkovChainReturnPairSkeleton` owns the pairs of a vertex and an outlet by which the run can return
(`RecursiveMarkovChain.ReturnPair`), the skeleton on them (`RecursiveMarkovChain.returnPairSkeleton`) and the law of the
chain there (`RecursiveMarkovChain.pairLaw`). `Countable/RecursiveMarkovChainReturnPairChart` owns the charge of the
steps read on the pairs (`RecursiveMarkovChain.pairCharge`), `Countable/RecursiveMarkovChainReturnPairPrograms` the
chain read back from a law on the pairs and a table (`RecursiveMarkovChain.IsProgramTable.program`), and
`Countable/RecursiveMarkovChainReturnPairStart` two chains with the same steps (`RecursiveMarkovChain.SameSteps`).
Chains on finitely many vertices given by their rows, and the shares a charge of the steps gives their vertices, are in
`Countable/RecursiveMarkovChainOfRows` (`RecursiveMarkovChain.Rows.program`, `RecursiveMarkovChain.vertexShare`).

Sure return is read on return tables: `Countable/RecursiveMarkovChainReturnTable` owns the tables and the kernel of the
visits (`RecursiveMarkovChain.IsReturnTable`, `RecursiveMarkovChain.visitKernel`),
`Countable/RecursiveMarkovChainReturnVisits` the unit return tables (`RecursiveMarkovChain.IsUnitReturnTable`), and
`Countable/RecursiveMarkovChainUnitReturnTableFinite` the criterion at finitely many vertices.
`Countable/RecursiveMarkovChainReturnTail` owns the runs that return late and the exponent of their tail
(`RecursiveMarkovChain.lateReturnPaths`, `RecursiveMarkovChain.returnHeight`),
`Countable/RecursiveMarkovChainAvoidedVisits` the chain with traps and the chain with a count of its calls
(`RecursiveMarkovChain.withTraps`, `RecursiveMarkovChain.withCallCount`), and `Countable/RecursiveMarkovChainFittedRuns`
the visits and the steps of a finished run (`RecursiveMarkovChain.runVisits`, `RecursiveMarkovChain.runSteps`).

### The estimates of independent draws on a countable skeleton

Where the expected charge from the start may be infinite, independent draws are read through their counts.
`Countable/IntegerCounts` owns the integer count vectors (`CountableSkeleton.IntegerCounts`), the condition that the
visits are the roots plus the counted references (`CountableSkeleton.IntegerCounts.ConservesRoots`) and the count vector
of a derivation (`CountableSkeleton.Derivation.useVector`); `Countable/CountDeterminant` owns the determinant of the
count system (`CountableSkeleton.IntegerCounts.countDet`). `Countable/ForestCounts` owns the power series of the counts
of a forest of derivations (`CountableSkeleton.forestSeries`), `Countable/ForestNodeSums` that of its node sums
(`CountableSkeleton.nodeSumSeries`), and `Countable/IndependentDrawsCountSystem` the counts of the first draws
(`CountableSkeleton.drawCounts`). The general series are in `Classical/Combinatorics/StatisticSeries`
(`ENNReal.statisticSeries`).

`Countable/WholeSubtreeSkeleton` owns the skeleton with whole subtrees as productions and the folding of a derivation
(`CountableSkeleton.withSubtrees`, `CountableSkeleton.Derivation.fold`), and `Countable/TopmostVisits` the visits to a
rule below no other visit to it (`CountableSkeleton.Derivation.topmostVisitCount`). `Countable/PooledPart` owns the part
of the pooled charge that comes through a set of referenced rules, and its strong consistency
(`CountableSkeleton.Corpus.pooledPart`, `CountableSkeleton.PooledPartConsistent`); the modules `PooledPart…` beside it
prove the consistency for kinds of sets, and `Countable/PooledPartFiniteCover` joins finitely many of them. The maximal
inequalities under them are `Countable/PooledChargeMaximal` and, for ratios of sums of independent draws,
`Classical/Probability/SumRatioMaximal`.

### The sweep's stage objects

`Sweep/StageClock` owns the stage clock: checkpoints with slack (`StageClock.IsSlackCheckpoints`), the stage of a draw
(`StageClock.stageOf`), its law (`StageClock.stageLawAt`) and the law of the whole run of independent draws
(`StageClock.sweepMeasure`). `Sweep/RepeatMeasure` owns the repeat measures (`RepeatMeasure`, read on a run by
`RepeatMeasure.runReading`). The ramp's stage laws are `CappedRamp.stageLaws` in `Sweep/Ramp/SizeCapStages`, with the
contract `CappedRamp.IsBudgetedSweep` in `Sweep/Ramp/SizeCapContract`; Laps' decorated skeleton is
`Laps.DecoratedSkeleton` in `Sweep/Laps/DecoratedSkeleton`, with the forced law and the share vector that prices its
rows on the decorated skeleton (`Laps.DecoratedSkeleton.forcedLaw`, `Laps.DecoratedSkeleton.installedShares`, a
reading no draw uses) in `Sweep/Laps/DecoratedLaw`.

### The drawing layer

The library's laws fall in two layers. The *pricing layer* is every grammar, charge, share vector and law the
library builds, installs, carries through a structure change or estimates; there probabilities are only the
pricing output. The *drawing layer* produces derivations of the caller's grammar from a pricing output by drawing
from a *draw law*; it builds no grammar, installs no shares and edits no law. The library has no sampler: a draw
law is a law on the derivations of the grammar, defined once and proved sound once.

What the library hands back — RECAST's rows, the drawing layer's draws, the readings of MEASURE and ENUMERATE —
re-enters a grammar only by a test: a table by the chart after IMPORT's test, counts by the share map, shares as
themselves, a charge by positivity; it is read only as what that test takes (*What enters a grammar* in
`DESIGN_DECISIONS.md`). Nothing handed back installs itself.

`StructureChange/LabeledCopy` defines the objects. The *rooted labelled copy* `LabeledCopy.rootedCopy` copies every
rule once per label of a finite label set and every production once per label tuple on its children (the replicating
duplication), under a fresh root whose productions are the start's labels, weighted by a *start law* `π`. A *weight
table on the labelled copy* (`LabeledCopy.IsWeightTableOn`, or `LabeledCopy.rootTable` completing a table by `π`) has
`π` as its root row; its *live part* (`LabeledCopy.livePart`) is what the root reaches through the productions of
positive weight whose every child can finish within such productions; *forgetting* (`LabeledCopy.forget`,
`LabeledCopy.liveForget`) drops the root and the labels; the *draw law* (`LabeledCopy.drawLaw`) is the image under
forgetting of the table's named law on the live part (`LabeledCopy.liveRows`). The *labelled-copy door*
(`LabeledCopy.door_liveRows`, in `StructureChange/LabeledCopyDoor`) proves that, when the root can finish within the
productions of positive weight and the size-weighted total of the live part is finite, the live part is productive,
and the named law on it is proper, strictly positive and subcritical and is priced by exactly one share vector at
every positive charge — the *door share vector*, which no draw reads. `LabeledCopy.drawLaw_theory` proves that, when
the table's tree total at the root is nonzero and its size-weighted total there finite, the draw law is a probability
law on the derivations from the start with an explicit mass and finite expected size.

The modules around it: `StructureChange/LabeledCopyTotals` (the tree total and the size-weighted total read on the
live part, below the root and at the root), `StructureChange/LabeledCopyMixture` (for a table whose tree total is one
and whose size-weighted total is finite at every start label of positive weight, the draw law of the completed table
is a mixture over the start labels, `LabeledCopy.drawLaw_rootTable`; when, besides, no copy the root reaches has tree
total zero, the completed table meets the labelled-copy door's entry conditions,
`LabeledCopy.liveConditions_rootTable`), `StructureChange/LabeledCopyEntry` (those entry conditions for the automaton
tables and the node counter), `StructureChange/AutomatonDrawTables` (a tree automaton's transition-masked table,
conditional table and start law, `Skeleton.TreeAutomaton.conditionalTable`, `Skeleton.TreeAutomaton.startLaw`),
`StructureChange/AutomatonDrawLaws` (the draw law of the conditional table is the law conditioned on acceptance,
`Skeleton.TreeAutomaton.conditional_drawLaw_theory`), `StructureChange/ConditioningCost` (conditioning on acceptance
carries `−ln P(A)` of relative entropy and rejection costs its exponential in draws,
`Skeleton.TreeAutomaton.rejection_cost_eq_exp_discreteRelEntropy`), and below them
`Classical/InformationTheory/ConditioningDivergence` (the relative entropy of a conditional law on a countable set,
`InformationTheory.discreteRelEntropy_cond`). The further draw laws and their readings:
`StructureChange/DrawLawInstances` (the objects: the reach label and the reach-label law, `LabeledCopy.reachLaw`; the
production-counter and height windows, `Skeleton.productionWindow`, `Skeleton.heightWindow`; the quota law and its
class factor, `LabeledCopy.quotaLaw`, `LabeledCopy.quotaFactor`), `StructureChange/ReachLabelLaw` (the reach-label law
meets the labelled-copy door's entry conditions, is a probability law of finite expected size, is the pricing output's
law at budget `0`, and gives the target's occurrence at least the pricing output's probability,
`LabeledCopy.reach_drawLaw_theory`, `LabeledCopy.reachLaw_occurs_ge`), with `Witness/ReachLabelWitness` (at budget `2`
it is not the law given that the target occurs, `ReachLabelWitness.reachLaw_two_ne_cond_occurrence`),
`StructureChange/QuotaLaw` (the quota law is the law of the quotas' class factor, gives each class its quota as mass,
and has an explicit divergence from the pricing output, `LabeledCopy.quota_drawLaw_theory`),
`StructureChange/DrawLawReadings` (the coverage automata, the regular mixture at a factor, the density reading and the
importance estimate, `Skeleton.coverageAutomaton`, `Skeleton.TreeAutomaton.regularMixture`,
`Skeleton.drawDensity_drawLaw`), `StructureChange/CoverageConditioning` (conditioning on a rule's occurrence, never
refused on an admissible grammar, with its cost, `Skeleton.occurrence_conditioning_theory`),
`StructureChange/RegularMixtureTheory` (the regular mixture at a factor positive on the accepting states meets the
labelled-copy door's entry conditions and has an explicit mass, `Skeleton.TreeAutomaton.regularMixture_theory`),
`StructureChange/RegularMixture` (the stage law, the quota law and the law given acceptance are regular mixtures,
`Skeleton.stage_regularMixture`, `LabeledCopy.quota_regularMixture`, `Skeleton.TreeAutomaton.cond_regularMixture`),
and below them `Classical/Probability/ImportanceIdentity` (a mean under one law read from draws of another by the
point-mass ratio on a countable set, `MeasureTheory.lintegral_eq_lintegral_mul_singleton_div`). Two modules draw from
a caller's table at its own odds: `StructureChange/WindowAtOwnOdds` (the window at the caller's own odds: the regular
mixture of the pricing of a recast table by the node counter cut to a size window, at the factor that undoes the tilt
— the caller's odds on the window, the same law at every scale, `Skeleton.regularMixture_windowedNodeCounter_theory`,
and on any automaton event through the product, `Skeleton.regularMixture_prod_windowedNodeCounter_theory`) and
`StructureChange/WindowRun` (a run on a window: almost-sure sample means and the importance readings,
`Skeleton.regularMixture_windowedNodeCounter_run`), with `Witness/WindowOwnOddsWitness` (a critical table on the
binary self-loop `S → ⟨S⟩⟨S⟩ | ε` read on the window `[1, 5]`) and `Witness/SizeTargetWitness` (a critical and a
supercritical law recast). The window installs nothing; the interface selects the path (RECAST then IMPORT asks for a
grammar, a draw given the caller's table asks for the window); `StructureChange/WindowLiveSupport` carries the window
back to the caller's grammar from a table's live support (`Skeleton.regularMixture_windowedNodeCounter_liveTable`).
The sweep's instances are `Sweep/Ramp/StageDrawLaw` and `Sweep/Laps/ForcedDrawLaw`, with
`Sweep/Laps/ForcedLiveConditions`. The copies are one copy: `StructureChange/LabeledCopyIdentification` proves the
rooted labelled copy with an automaton's states as labels is the state synchroniser's skeleton under a fresh root
(`LabeledCopy.rootedCopy_eq_stateSynchronizer_addStart`) and identifies the live part of the conditional table with
the preconditioned constrained grammar, its door share vector with CONSTRAIN's conditional share vector
(`Skeleton.TreeAutomaton.conditional_liveRows_skeletonIso`); `Sweep/Ramp/CounterSkeletonIdentification` and
`Sweep/Laps/ForcedIdentification` do the same for the stage table and, copy by copy, the forced table.
`StructureChange/UniqueRunDrawLaw` draws the law given "admits a run" of any kept set with unique runs through the
labelled-copy door (`Skeleton.Synchronizer.uniqueRun_drawLaw_theory`). The derivation law's measurements are proved at
every proper law and every law on the derivations, so they read a draw law as they read a pricing output. Every draw
law above is one object: the image of a finite-machine weighting (finitely many states, start weights, and a weight at
every state, production and assignment of states to the children), whose product with the pricing output is a weight
table on the labelled copy; when its total is positive and its size-weighted total finite, the named law on the trim
part meets the labelled-copy door and the draw law gives `τ` the mass `P(τ)·W(τ)/Z`
(`Skeleton.FiniteMachineWeighting.image_theory`, in `StructureChange/FiniteMachineWeightingImage`), and the draw laws
above are its instances (`StructureChange/FiniteMachineWeightingInstances`,
`StructureChange/FiniteMachineWeightingCorollaries`).

The conditions on the words are tree automata of this kind. `StructureChange/YieldAutomaton` defines the token checker
(`TokenChecker`, a deterministic finite automaton on the tokens, bridged to mathlib's `DFA`: the languages of token
checkers are exactly the regular languages, `TokenChecker.isRegular_iff_exists_tokenChecker`), the effect of a token
word (`TokenChecker.effect`), the yield automaton (`TokenChecker.yieldAutomaton`) and its reachable effects
(`TokenChecker.reachableEffects`), and proves that the yield automaton evaluates every derivation to the effect of its
ordered yield and accepts exactly the derivations whose yield the checker accepts
(`TokenChecker.evalState_yieldAutomaton`, `TokenChecker.isAcceptedBy_yieldAutomaton_iff_accepts`). Around it:
`StructureChange/YieldAutomatonInstances` (one sentence, a prefix, a token-length window,
`TokenChecker.sentenceChecker`, `TokenChecker.prefixChecker`, `TokenChecker.tokenWindowChecker`; the sentence
instance's accepted set is the string observation, `TokenChecker.setOf_isAcceptedBy_sentenceChecker_eq_stringObs`),
`StructureChange/YieldAutomatonProduct` (the product of two checkers, `TokenChecker.prod`, accepted exactly when both
are), `StructureChange/YieldConditioning` (the conditioning theorems above read at the yield automaton: refusal, the
conditional share vector, the conditional draw law — for a sentence the posterior over its parses —, the conditioning
cost — for a sentence its surprisal —, the product, and the window on the size,
`TokenChecker.isConstrainRefused_yieldAutomaton_iff`, `TokenChecker.yieldAutomaton_conditional_drawLaw_theory`,
`TokenChecker.stringObs_conditioning_cost_theory`, `TokenChecker.yieldAutomaton_window_theory`), and
`StructureChange/YieldAutomatonBounds` (the reachable effects per instance: at most `n(n + 1)/2 + 2` for a sentence of
`n` tokens, `b + 2` for a token-length window `[a, b]`, `|K|^|K|` for any checker,
`TokenChecker.ncard_reachableEffects_le`), with `Witness/YieldAutomatonWitness` (a checker whose yield automaton needs
every map of its states, the one-token sentence of the "yield = a" grammar, and the empty-body cycle,
`YieldAutomatonWitness.fullChecker_reachableEffects_theory`). Each bound is for its own checker only.

### The change record

`StructureChange/CarriedTriple` owns what a change carries (`StructureChange`: a tree map, a charge and shares, never
rows); `StructureChange/SharePolicy` the policies that hand shares on (`Skeleton.SharePolicy`, `Skeleton.handOn`);
`StructureChange/ChangeRecord` the records that make a deletion of skeleton reversible (`ChangeRecord.RuleRecord` and
its siblings); and `StructureChange/RecordedChange` the one contract every change meets (`Skeleton.RecordedChange`,
with its `record`, `offer` and `undo`). For every recorded change at once, at the charge of a naming-invariant family,
`Skeleton.RecordedChange.roundTrip_pricing` transports the solved charges and the pricing output along the
isomorphism `undo` once the round trip has returned the shares (that return is its hypothesis); the inverse in the
contract is any function of the record whose value at the change's own record is isomorphic to `G`, and each change is
undone by its own skeleton operations, proved change by change (`Merge.merge_duplication_inverse`,
`ChangeRecord.unmask_maskSub_pricing`, `Skeleton.Factoring.inline_iso`).

### The standard function scale and the transfer layer (`Classical/SingularityAnalysis/`)

`Classical/SingularityAnalysis/StandardScale` is the library's only standard function scale. It owns
`Complex.standardFn` / `Real.standardFn`, the `Ring.choose` arithmetic bridge
(`Ring.factorial_mul_choose_eq_prod`, `Ring.choose_eq_prod_div`, `Ring.choose_ne_zero`,
`Ring.choose_mul_gammaSeq_eq_rpow`, `Ring.choose_isEquivalent`), the coefficient form of the scale over `ℝ` and
over `ℂ`, the square-root and simple-pole classes, and the one-sided upper bound with its sharpness controls.
The coefficient functional it is stated on, `seriesCoeff`, comes from
`Classical/SingularityAnalysis/CauchyProduct` at an arbitrary centre, so `[z^n] f` is `seriesCoeff f 0 n`; the
same module owns the convolution `cauchyConv` (`Σ_{k ≤ n} a k · b (n − k)`), its inequalities and the
Cauchy-product identity. `Classical/SingularityAnalysis/CauchyBound` owns Cauchy's inequality and its radius
form, the geometric-remainder negligibility and the absorption lemma. Above them,
`Classical/SingularityAnalysis/SingularTransfer` and `Classical/SingularityAnalysis/ConvolutionTransfer` own the
subtracted-singularity transfer and the convolution transfer, `Classical/SingularityAnalysis/DeltaTransfer` the
`O`-transfer on the slit disc, and `Classical/SingularityAnalysis/DeltaEstimate` and
`Classical/SingularityAnalysis/DeltaTransferGeneral` the Δ-domain estimates and transfer. Their witnesses are in
`Classical/Counterexamples/` (`SingularityAnalysisWitness`, `DeltaTransferWitness`, `DeltaEstimateWitness`,
`DeltaTransferGeneralWitness`). The grammar theory defines nothing of its own about the scale.

### The nonnegative-matrix and Neumann engine (`Classical/NonnegMatrix/`)

`Classical/NonnegMatrix/Basic` owns the action of a nonnegative matrix on vectors (`Matrix.mulVec_nonneg`,
`Matrix.mulVec_mono`, `Matrix.mulVec_const_mul`), the `L∞` operator norm (`Matrix.linfty_opNNNorm_map_ofReal`,
`Matrix.linfty_opNNNorm_lt_one_of_rowSum_lt_one`), the unrolling `Matrix.eq_sum_range_add_pow_mulVec`, and the
solver `Matrix.neumannSolve` with `Matrix.neumannSolve_nonneg`, `Matrix.neumannSolve_eq` and
`Matrix.eq_neumannSolve`. `Classical/NonnegMatrix/AffineNeumann` owns the affine certificate
(`Matrix.hasSum_pow_mulVec_of_affine`, `Matrix.spectralRadius_lt_one_of_affine_gap` and their subinvariant
companions), the entrywise summability of the powers and the explicit contraction ratio `1 − 1/Wmax`, for a bound
`Wmax ≥ 1` on the solution (`Matrix.mulVec_le_ratio_mul_of_affine_le`).
`Classical/NonnegMatrix/SpectralRadius` owns the Collatz–Wielandt bounds, the comparison and homogeneity
theorems, the diagonal-similarity invariance `Matrix.spectralRadius_diagConj` and the converse Neumann
theorems; `Classical/NonnegMatrix/BlockTriangular` splits the radius over a forward-closed set
(`Matrix.spectralRadius_eq_max_of_forwardClosed`). The statements in these modules are about abstract matrices on a
finite index type, almost all of them real; none mentions a skeleton.

The grammar theory uses the `Matrix.*` names directly and mints mostly what is about the graph. Most general lemmas in
mathlib's namespaces (`Real`, `ENNReal`, `Matrix`, `Finset`, `PMF`) live in `Classical/`; some stand in the grammar
module that uses them (`Matrix.componentRadius_le_of_sum_comp_le` in `Pricing/ComponentSystems`,
`Real.rowCoSpreadLo_le_coSpread_le_rowCoSpreadHi` in `Solver/BracketMomentEnclosure`). The graph-specific objects
include the affine system of a priced grammar
(`Skeleton.PricedGrammar.solvedCharge_eq_chargePerNode_add_meanMat_mulVec` and its subcriticality
`Skeleton.PricedGrammar.isSubcriticalLaw_output`, both in `DerivationLaw/Moments/PricedAccumulatedCharge`), and the
condensation route to the spectral radius (`Skeleton.spectralRadius_meanMatrix_lt_one_iff` in
`ChargedOperator/CondensationRadius`). Entrywise nonnegativity of the powers is mathlib's `Matrix.pow_apply_nonneg`.

## Conventions

**Header form.** A module is the copyright block, `module`, its imports (`public import` where a
statement needs the module, `import` where only a proof does; no line it does not use), the module docstring, then the
mathematics under `@[expose] public section`. A hub is `module -- shake: keep-all`,
its sorted imports and its docstring, with no section and no declaration.

**Module docstrings.** Every module docstring opens with a `# Title` and a short statement of what the module
establishes under which standing assumptions, followed by `## Main definitions` when the module defines
objects, then three sections with exactly these headings: `## Main results` (the headline theorems by name,
each with the hypotheses a reader would otherwise assume away), `## Modeling decisions` (what the objects are,
the conventions, and every place the formalisation departs from the obvious reading), and
`## Scope` (what the module does not claim: hypotheses that cannot be dropped, cases not
covered, results only at a special charge, a special law or on a witness). Optional `## Implementation notes`,
`## References` (literature only) and `## Tags` come last. The one exception is `Audit.lean`, which is not a
mathematical module.

**The `witness` tag.** A witness module carries the word `witness` in its `## Tags`. The modules of `Witness/` are
pure witnesses, and nearly all of their names end in `Witness` or `Witnesses`. A witness that a theorem module imports
lives beside that theorem, outside `Witness/`, and its name need not say that it is one. The tag, not the file name,
is the reliable filter.

**Hubs.** One hub per folder, one level only. A hub imports exactly its folder's modules (subfolders
included), sorted; no library module imports a hub; every module of the thirteen folders is in exactly one hub; the roll-up imports
the hubs and nothing else.

**`Classical/` is closed.** No module under `Classical/` imports a module outside it other than mathlib, and its
statements live mostly in mathlib's namespaces (`Matrix`, `Complex`, `Real`, `ProbabilityTheory`, `MeasureTheory`,
`Ring`, `PMF`, `ENNReal`, …). The grammar theory defines its names inside `PricedGrammars`, except for some general
lemmas in mathlib's namespaces (see the Neumann engine).

**`Witness/` is a leaf.** No library module imports a module of `Witness/`; a witness module may import another.

**No escape hatches.** No module contains `sorry`, `admit`, an `axiom` declaration or `native_decide`.
`PricedGrammars/Audit.lean` runs `#print axioms` on the declarations of the index, and `scripts/EnvCheck.lean` reads
every compiled declaration, private ones included; each depends only on `propext`, `Classical.choice` and `Quot.sound`
(`docs/VERIFICATION.md` gives the commands that check this). The only linter switched off is the line-length one, in the
two axiom records, `PricedGrammars/Audit.lean` and `Book/Audit.lean`.

**Identifiers and namespaces.** Identifiers are ASCII, Greek letters and subscript digits (`Skeleton.Φ`), in American
spelling. Every declaration about
a grammar is under `PricedGrammars`; the general layer uses mathlib's namespaces and a few of its own (`KuhnSimplex`,
`SetPartition`, `ConvexPressure`, `Faddeev`, …), with its witnesses in `Counterexample`.
