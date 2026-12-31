# Glossary

The words a reader meets in the docstrings of `PricedGrammars`, in reading order, grouped by the folder
that defines them. Each entry gives the word, its definition in the mathematics' own terms, the Lean name(s) in
backticks with the defining module, and, where identifiers or file names use another word for the same object,
that word ("also appears as …") so that a search finds it.

Conventions. Lean names and modules are written relative to the root namespace `PricedGrammars`: the name
`Skeleton.Production` is `PricedGrammars.Skeleton.Production`, and the module `Pricing.PricingOutput` is the file
`PricedGrammars/Pricing/PricingOutput.lean`. Names outside that namespace are written in full: those in mathlib's own
namespaces (`Matrix.…`, `InformationTheory.…`) and those of the general mathematics of `Classical`
(`ClassInvariantLaw.…`, `ProbabilityTheory.Occupancy.…`). Throughout, `G` is a skeleton, `R`, `S` are rules, `p` is a
production, `γ` is a charge, `m` is a share vector and `s` is the start rule.

Prose uses *shares*, not weights ("weight" keeps its weighted-grammar meaning); *derivation*, not walk; *production*,
not edge; *reference*, not destination; *component*, not class (except "size class"); *size*, not length, for a
derivation's node count. A few identifiers, file names and docstrings keep another word; the entries below say which
("vertex" for a rule, "dest" for a reference, "walk count" for the count `n_R / x(R)`). No operation of the library
installs a probability: the laws it produces are pricing outputs of a charge and a share vector; a law given directly
as rows (an external law, or a witness's rows) enters only as a hypothesis of a statement and is read by the chart.
The laws a derivation is drawn from without being installed (the ramp's, Laps', the law given acceptance) are draw
laws; see *The drawing layer* below.

## Skeleton — the basic object

- **skeleton.** A finite set of rules, each with finitely many productions, each production referencing rules
  with multiplicities; tokens are forgotten. `Skeleton` (`Skeleton.Basic`); the preconditioned form
  `Skeleton.precondition` (`Skeleton.GrammarSkeleton`). Also appears as "GrammarSkeleton", "graph". Read as a
  graph, the skeleton is a directed hypergraph with multiset heads: one node per rule, and one hyperedge per
  production, from its rule to the multiset of rules it references. Three communities name this object three
  ways — the directed hypergraph with one-tail, many-head arcs (Gallo, Longo, Pallottino and Nguyen, 1993), the
  parsing hypergraph (Klein and Manning, 2001; Huang and Chiang, 2005) and the AND–OR graph (Nilsson) — and the
  library calls it the skeleton. Its projection with one edge per reference, from a rule to each rule it
  references, is the dependency graph, where components, the condensation, reachability and cycles live.
- **rule.** A left-hand side together with its productions. *No Lean declaration*: the rules of `G : Skeleton V`
  are the elements of the finite type `V`. Also appears as "vertex" (the graph word, in many docstrings: "every
  vertex"); `dest(p)` is the set of the rules `p` references (`DerivationLaw.Census.BottleneckCharge`).
- **production.** One alternative of a rule; `n_R` is the number of productions of `R`, at least one (the
  structure field `nonempty`). `Skeleton.Production`, `Skeleton.n` (`Skeleton.Basic`). A production that
  references no rule ends a branch of a derivation, so it plays the part of a terminal alternative; a rule with no
  production at all, the textbook's empty rule, has no counterpart here.
- **reference.** An occurrence of a rule `S` inside the body of a production `p`; `c_p(S)` counts them (a
  nonterminal is a reference). `Skeleton.mult` (`Skeleton.Basic`). Also appears as "mult". The
  children a production gives a node are its *offspring*, the branching-process word (identifiers
  `offspring…`, e.g. `Skeleton.offspringMeasure`, `DerivationLaw.BranchingProcess.OffspringMeasureDecomposition`).
- **body, token.** The word a production expands to: tokens and references in order; the yield of a derivation is
  the token word read off its bodies. `Skeleton.Body`, `Skeleton.BodyAssignment.yield`
  (`Skeleton.DerivationNodes`).
- **cost.** The non-negative surcharge a skeleton carries on each production, read by the step charge `1 + cost`.
  `Skeleton.cost` (`Skeleton.Basic`). The word `cost` alone means this field, never a charge.
- **derivation.** A finite ordered tree whose nodes are labelled by rules: every node is expanded by one of its
  rule's productions, the children being that production's references (`Skeleton.Derivation.node`), and is a leaf
  when the production references nothing. `Skeleton.Derivation` (`Skeleton.Derivations`).
- **size (of a derivation).** Its number of nodes, that is of production applications. `DerivationLaw.nodeCount`
  (`DerivationLaw.BranchingProcess.Tail`); the multiset of applications `Skeleton.Derivation.uses`
  (`DerivationLaw.BranchingProcess.PricedLaw`). Also appears as "node count", and as "length" in
  `DerivationLaw.expect_derivLength_eq_ofReal_expectedCharge` (`DerivationLaw.Moments.ChargeCensus`).
- **productive.** A rule is productive when a complete derivation from it exists (`Skeleton.nonempty_derivation_iff`,
  `Skeleton.Derivations`). The productive set is the least set of rules containing every rule that has a production
  all of whose references lie in it, built in stages from the empty set; a productive rule's productive depth is the
  first stage at which it appears. A skeleton is productive when every rule is. `Skeleton.Productive`,
  `Skeleton.prodStage`, `Skeleton.depth` (`Skeleton.ProductiveDepth`).
- **reachable, active.** A rule is reachable from `s` when some chain of references leads to it (`s` included); the
  reach of `s` is the set of rules reachable from it (the reachable set); a production is active when its rule is
  reachable. `Skeleton.reachSet`, `Skeleton.IsActive` (`Skeleton.GrammarSkeleton`); `Skeleton.Reach`
  (`Skeleton.ReachProductivity`).
- **preconditioned.** Restricted to the rules reachable from the start and their productions.
  `Skeleton.precondition`, `Skeleton.IsPreconditioned` (`Skeleton.GrammarSkeleton`).
- **condensation, component.** The strongly connected components of the dependency graph, ordered by reference.
  `Condensation.component` (`Skeleton.ReferenceComponents`).
- **acyclic, cyclic component.** A component is acyclic when it is a single rule on no cycle, cyclic otherwise.
  `Condensation.IsAcyclicComponent`, `Condensation.cycComponents` (`Skeleton.ComponentStructure`);
  the type of cyclic components `Skeleton.CycComponent` (`Charge.CutSkeletonChoice`). A rule lies on a cycle when
  one of its productions is a stay (next entry but one), `Condensation.IsOnCycle`
  (`Pricing.ChargedDerivationClosedForm`). A rule referencing itself is a *self-loop* of the dependency graph;
  identifiers name a one-rule cyclic component by it (`FactoredRefCountWitness.binarySelfLoop`,
  `Witness.FactoredRefCountChargeWitness`; the module `DerivationLaw.Census.SelfLoopCensus`). The *pass loop* of
  `Laps.NoFreshOnPassLoop` (`Sweep.Laps.ForcedStayBound`) is a cycle of exit-free rules inside a component.
- **linear, branching component.** A cyclic component is linear when every production references the component at
  most once, branching otherwise. `Condensation.IsLinearComponent`, `Condensation.IsBranchingComponent`
  (`Skeleton.ComponentStructure`).
- **stay, exit.** In a cyclic component `C`, a production of a rule of `C` is a stay if it references a rule of `C`,
  an exit otherwise. `Condensation.IsStay`, `Condensation.IsExit` (`Skeleton.ReferenceComponents`).
- **cut skeleton.** The skeleton with every reference that crosses a component boundary deleted and every surcharge
  set to zero. `Condensation.cutGraph` (`Skeleton.ReferenceComponents`).
- **linear grammar (of a reach).** The reach of `s` is a linear grammar when every production of every rule below
  `s` carries at most one reference occurrence, so every derivation from `s` is a path. It asks more than every
  cyclic component being linear. `Condensation.IsPathClassFrom` (`Skeleton.ComponentStructure`). Also appears as
  "path class".
- **isomorphism (of skeletons).** Bijections of the rules and of the productions that carry the start to the start and
  preserve references and surcharges. `Skeleton.SkeletonIso` (`Skeleton.GrammarIso`). Also appears as "GrammarIso".
- **merge (of skeletons).** A map of the rules onto those of another skeleton, only the start going to the start,
  under which the productions of each rule correspond one to one to those of its image, with the same surcharge and
  the same references once relabelled; the structure change built on it is under StructureChange.
  `Skeleton.SkeletonMerge` (`Skeleton.GrammarIso`).
- **mask.** A kept set of productions, nonempty at every rule (`Skeleton.IsKeptSet`), and the skeleton restricted to
  it, `Skeleton.maskSub` (`Skeleton.Masks`): the same rules, each with its kept productions only. The restriction
  prunes no rule and tests nothing; rules the start no longer reaches are pruned by preconditioning, a separate step.
  A mask is a skeleton operation, never a zeroed probability. Solving again after a mask: the charge is restricted
  (`Skeleton.maskCharge`), shares on the survivors are positive and sum to the full production count
  (`Skeleton.IsMaskShare`), and the from-zero solve and pricing are those of the restricted grammar at the rescaled
  shares (`Skeleton.maskChargedLfp`, `Skeleton.maskLaw`, `Pricing.MaskShares`; the gate and what is proved there,
  `Pricing.MaskGatePricing`). Written as a closed share vector (zero off the kept set), the same shares are read by
  the chart itself (`Skeleton.maskLaw_faceShares_eq_chart`, `Pricing.MaskGatePricing`). What makes a mask safe is a
  test on the restriction: it must be productive at every rule, not only at those the start still reaches. Then, at
  every positive charge, the output is proper, positive on every kept production and subcritical
  (`Skeleton.repricedOutput_pricing`, `Pricing.ClosedFacePricing`; subcriticality at the chart,
  `Skeleton.isSubcriticalLaw_chart_of_isClosedShare`, `Pricing.ClosedFaceExpectedCharge`). On an admissible grammar
  the same holds on either arm of the cut flag, the test read on the skeleton the arm prices
  (`Skeleton.drawnChart_gated_safe`, `Pricing.ShareIdentifiability`). `Skeleton.PricesByMask` names these properties
  together (`Estimation.SafePricing`).
- **charge.** A real function `γ` on productions (`Skeleton.ProdFun`, any production function); the
  charges the pricing reads are positive on every active production (`Skeleton.IsActiveCharge`,
  `Skeleton.GrammarSkeleton`) or on every production (`Skeleton.IsPositiveCharge`); the least
  charge `γ_min` sets the scale. `Skeleton.leastCharge` (`Skeleton.PositiveCharge`). Also appears as "reward" (e.g.
  `DerivationLaw.chargeStat` in `DerivationLaw.Moments.ChargedDerivationReward`).
- **cost family.** An assignment of a charge to every skeleton on a given type of rules; a family invokes every
  general-charge result by its positivity condition. `CostFamily`, `CostFamily.charge` (`Skeleton.GrammarSkeleton`). A
  cost family supplies a *charge*; `cost` alone is the step charge's surcharge.

## ChargedOperator — the operator Φ and its fixed point Γ̄

- **share vector, unnormalised shares.** Unnormalised shares are positive numbers `m_p`; a share vector is
  unnormalised shares summing to `n_R` at every rule; a closed share vector allows zeros with nonempty support at
  each rule (a closed face). `Skeleton.IsShareVector`, `Skeleton.IsUnnormalizedShares`, `Skeleton.IsClosedShare`
  (`ChargedOperator.ChargedSolve`). "Multiplier" is kept for Lagrange multipliers (as in
  `Skeleton.exists_multipliers_of_isLeast`, `Estimation.CountConditionsExponential`), never for shares.
- **charged operator Φ.** At a state `x ≥ 0`, with `γ_x(p) = γ(p) + Σ_S c_p(S) x(S)`,
  `Φ_{γ,m}(x)(R) = n_R / Σ_{p∈R} m_p / γ_x(p)`: a share-weighted harmonic mean. `Skeleton.chargedPhiAtShares`
  (`ChargedOperator.ChargedAtShares`); at the step charge and equal shares, `Skeleton.Φ` (`Skeleton.Basic`).
  Also appears as "Phi" in identifiers.
- **production charge.** At a state `x ≥ 0`, `γ_x(p) = γ(p) + Σ_S c_p(S) x(S)`: the charge of `p` plus the values of
  the rules it references. `Skeleton.prodCharge` (`ChargedOperator.Moments`); at the step charge
  `Skeleton.stepProdCharge` (`Skeleton.Basic`). At the solved charge it is the solved charge
  through the production, `Γ̄(p)` (see Pricing).
- **pricing equation, solved charge Γ̄.** The pricing equation is `Φ_{γ,m}(x) = x`; a solved charge is a solution
  finite and positive at every rule. Any solution, whether or not it is finite and positive, is called a fixed point
  of the charged operator. On a productive skeleton, at a positive charge and a share vector, the solved charge
  `Γ̄ = Φ_{γ,m}(Γ̄)` is the unique nonnegative fixed point, the limit of the solve from zero, and at a rule it is the
  expected charge, the mean charge a derivation from it accumulates under the pricing output. `Skeleton.chargedLfp`
  (`ChargedOperator.ChargedSolve`); at the step charge and equal shares, `Skeleton.stepChargedLfp`
  (`ChargedOperator.Convergence`). On a finite skeleton the property of being a nonnegative fixed point is
  `Skeleton.IsNonnegFixedPoint` (`ChargedOperator.ChargedSolve`). On a countable skeleton it is the predicate
  `CountableSkeleton.IsSolvedCharge` (`Countable.PricingSystem`): any fixed point finite and positive at every rule,
  of which there may be none, one or many (see *Countable*). On a productive finite skeleton read as a countable one
  the from-zero solve is the same at a positive charge and positive shares (`Skeleton.chargedLfp_toCountableSkeleton`,
  `Countable.FiniteSkeleton`).
- **fair schedule, iteration.** Update sets in which every rule is updated infinitely often; the iteration applies
  Φ on the updated rules. On a productive skeleton, at a positive charge and positive shares, it converges to Γ̄ from
  every nonnegative start. `Skeleton.IsFair` (`ChargedOperator.Schedules`); `Skeleton.chargedIter`
  (`ChargedOperator.ChargedSolve`); `ChargedSolveDynamics.tendsto_chargedIter`
  (`ChargedOperator.ChargedSolveDynamics`).
- **supersolution, subsolution.** A nonnegative state with `Φ(y) ≤ y` (resp. `Φ(x) ≥ x`); a supersolution bounds Γ̄
  above. `Skeleton.IsSupersolution`, `Skeleton.IsSubsolution` (`ChargedOperator.ChargedSolve`).
- **step charge.** The charge `1 + cost` with `cost ≥ 0`. `Skeleton.stepCharge`
  (`ChargedOperator.ProductionCharge`).
- **epoch.** A window `[t, t')` of an update schedule in which every rule is updated at least once. `Epochs.IsEpoch`
  (`ChargedOperator.Epochs`).
- **charge per node.** At a row assignment `Q` and a charge `γ`, `d^γ_Q(R) = Σ_p Q(p|R) γ(p)`, the mean
  charge of one expansion of `R`. `Skeleton.chargePerNode` (`ChargedOperator.ProductionCharge`);
  at the pricing output, `Skeleton.chargePerNodeOfOutput` and `Skeleton.PricedGrammar.chargePerNode`
  (`Pricing.PricingOutput`). Written `d_γ` or `d` in module docstrings.
- **affine identity.** `Γ̄ = d + M·Γ̄`: the solved charges are the charge per node plus the mean matrix applied to
  them, both read at the pricing output. At a priced grammar,
  `Skeleton.PricedGrammar.solvedCharge_eq_chargePerNode_add_meanMat_mulVec`
  (`DerivationLaw.Moments.PricedAccumulatedCharge`); at equal shares, `Skeleton.eq_chargePerNode_add_mulVec`
  (`ChargedOperator.ProductionCharge`).

## Charge — the cost-family contract

- **positivity condition.** The statement that a family's charge is positive on every active production of every
  productive skeleton whose rules are all reachable from the start; the only thing a family must show to use the
  general-charge results. `CostFamily.HasSkeletonTicket` (`Charge.AdmissibleGrammar`). Also appears as "ticket",
  "entry ticket".
- **admissible grammar.** Three clauses: preconditioned at the start rule, productive, and the charge positive on
  every active production. `Skeleton.IsAdmissibleGrammar` (`Charge.AdmissibleGrammar`).
- **cost family on every type of rules** (in the book: over every finite set of rules)**.** One family read on skeletons over any finite type of rules, so that
  locality and invariance can compare skeletons. `UniformCostFamily`, `UniformCostFamily.family`
  (`Charge.ComponentSupplied.LocalFamilyTicket`).
- **locality.** On productive skeletons, a family's charge on a component reads only the sub-skeleton reachable from it.
  `UniformCostFamily.IsLocal` (`Charge.ComponentSupplied.LocalFamilyTicket`).
- **naming invariance, merge invariance.** Isomorphic productive skeletons are charged identically on corresponding
  productions; a merge of productive skeletons that fuses no components leaves the charge on corresponding productions
  unchanged. `UniformCostFamily.IsNamingInvariant`, `UniformCostFamily.IsMergeInvariant`
  (`Charge.FamilyContractInvariance`).
- **data family.** A family charging every production by one function of its own data (surcharge and number of
  children); its charge is carried across a structure change. `UniformCostFamily.IsDataFamily` (`Charge.DataFamily`).
- **component-supplied family.** A family whose charge on a component is a function of the priced grammar strictly
  below it. `CostFamily.ComponentSupply` (`Charge.ComponentSupplied.LocalFamilyTicket`).
- **local positivity condition.** Positivity of a component-supplied charge at a rule of a productive skeleton whose
  rules are all reachable from the start, given its positivity at every rule strictly below; carried up the
  condensation it yields the positivity condition. `CostFamily.ComponentSupply.HasLocalTicket`
  (`Charge.ComponentSupplied.LocalFamilyTicket`). Also appears as "local ticket".
- **re-base, freezing.** At a structure change a component-supplied family solves a new base on the new skeleton
  at equal shares (re-base); its charge, once solved, is then used as a fixed data charge (freezing). *No single
  Lean definition*: the re-based charge is the family's own charge on the new skeleton; the round trip of a
  mask with the base read off again is `ChangeRecord.unmask_maskSub_pricing_rebased` (`StructureChange.SkeletonIsoPricing`).
- **export charge.** The charge of a production as the reciprocal of the product of a positive export vector over
  its references leaving the component. `Condensation.charge` (`Charge.ExportCharge`).
- **implied charge.** `Γ̄(p) − Σ_S c_p(S) Γ̄(S)`, the charge a triple of solved charges and shares accounts for.
  `Skeleton.impliedCharge` (`Charge.ImpliedCharge`).

## Pricing — shares, the chart and the pricing output

- **solved charge through a production.** `Γ̄(p) = γ(p) + Σ_S c_p(S) Γ̄(S)`, the production charge at the solved
  charge. `Skeleton.prodChargeFun` (`Pricing.PricingOutput`).
- **equal shares.** `m_p = 1` on every production: the centre of the chart, priced to the equal-share pricing (every
  production of a rule accounts for an equal part of the rule's solved charge). `Skeleton.equalShares`
  (`Pricing.PricingOutput`).
- **pricing output.** `P(p|R) = m_p Γ̄(R) / (n_R Γ̄(p))`: the probability row read off a charge and a share vector.
  Output only, never an input. `Skeleton.pricingOutput` (`Pricing.PricingOutput`). Its safety in one
  statement (proper, strictly positive, the affine identity, a bound below one on the real spectral radius of the
  mean matrix, floors on the rows, and the solved charge `Γ̄` as the expected charge):
  `Skeleton.PricedGrammar.safe_pricing` (`Pricing.PricedRadiusMargin`); the subcriticality
  predicate itself, `Skeleton.PricedGrammar.isSubcriticalLaw_output`
  (`DerivationLaw.Moments.PricedAccumulatedCharge`).
- **priced grammar.** A skeleton with a positive charge, a share vector and their solved charge `Γ̄`; `Γ̄(·)` and the
  pricing output are read off them. `Skeleton.PricedGrammar` (`Pricing.PricingOutput`).
- **mean matrix.** `M(R,S) = Σ_p P(p|R) c_p(S)`, the expected references of each rule to each rule, for any row
  assignment `P`. `Skeleton.meanMatrix` (`ChargedOperator.Moments`); at the pricing output,
  `Skeleton.meanMat` (`Pricing.PricingOutput`).
- **subcritical.** The spectral radius of the mean matrix is below one; under a proper law with this property a draw
  finishes almost surely, at finite expected size. `Skeleton.IsSubcriticalLaw` (`Pricing.PricingOutput`); the same
  condition stated as the powers of the mean matrix tending to zero, `DerivationLaw.IsSubcritical`
  (`DerivationLaw.BranchingProcess.Extinction`).
- **safe, finishes.** A law is *safe* when it is proper, strictly positive and subcritical: the laws the chart puts in
  bijection with the share vectors. A draw *finishes* when the derivation it draws is finite, and "finishes" names
  that event only. A law under which a draw from every rule finishes with probability one is *tight* (Chi and Geman's
  word; *consistent* in Booth and Thompson's); the word admits critical laws. Read as a branching process, finishing
  is extinction. `Skeleton.IsProperLaw`, `Skeleton.IsPositiveLaw`, `Skeleton.IsSubcriticalLaw`
  (`Pricing.PricingOutput`); the law on derivations under tightness alone, `CriticalSize.derivPMFOfConsistent`
  (`DerivationLaw.Moments.ConsistentFirstMoment`).
- **critical.** A law whose mean matrix has spectral radius exactly one. From some rule its expected size is infinite
  (`DerivationLaw.spectralRadius_lt_one_iff_tsum_ne_top`, `DerivationLaw.BranchingProcess.SubcriticalExpectedSize`;
  not from every rule: a rule that reaches no cycle has finitely many derivations). When it is strictly positive, on a
  productive skeleton, a draw from any rule finishes with probability one (`Skeleton.finishing_positiveLaws_frontier`,
  `Pricing.FinishingFrontier`); with a zero it may never finish, as `S → ⟨S⟩ | ε` at `(1, 0)`
  (`Book.ChapterI.witness_linearStay_mass_eq_zero`). Not subcritical, so not safe, and no share vector prices to it;
  when a derivation from the start has positive probability, RECAST reads it at a scale below its radius of
  convergence (see *recast table*). The witnesses' even-odds law on "branch or halt" is one:
  `CriticalPair.branchOrHaltLaw` (`Witness.CriticalPairWitness`).
- **proper law, external law.** A proper law is a probability row at every rule; it is external when it is given from
  outside, not priced. `Skeleton.IsProperLaw` (`Pricing.PricingOutput`).
- **expected charge of an external law.** `Γ̄^γ_Q = Σ_k M_Q^k d^γ_Q`, with `M_Q` the mean matrix of
  `Q` and `d^γ_Q` its charge per node (both above), and through a production the production charge at it. A law in the
  subscript of `Γ̄` marks an expected charge; every other `Γ̄` is the pricing's.
  `Skeleton.expectedCharge`, `Skeleton.prodChargeAtExpected` (`Pricing.PricingOutput`).
- **the chart.** The chart at a positive charge `γ` *prices* a share vector to its pricing output. On a productive
  skeleton it is a bijection from the share vectors onto the safe laws, so it *reads off* from a safe law `Q` the share
  vector `m_p = n_R Q(p|R) Γ̄^γ_Q(p) / Γ̄^γ_Q(R)`. It is the entry for a safe law: a law enters only as the share
  vector the chart reads off it — a caller's table after IMPORT's test, or a law the library names, by theorem (the
  conditional given an event, the escort, the geometric mixture, the size tilt, the maximum-entropy law, the closest
  law under count conditions, the law a structure change carries, a uniform refinement); a law of the library's own
  making is admitted by a theorem, never by a test. `Skeleton.chart`, `Skeleton.chartInv`,
  `Skeleton.unitChart` (`Pricing.PricingOutput`); `ChargedChartBijection.chart_bijection`
  (`Pricing.ChargedChartBijection`); `NamedLaw.treeTotal` (`Pricing.NamedLawDoor`). The read-off is `chartInv` in
  identifiers, some of which call the entry a "door". In prose that word is kept for the *labelled-copy door* (see *The
  drawing layer*), the theorem on which every draw law's safety rests; it installs nothing.
- **install.** A coordinate entering a grammar by its test — a skeleton by the gate (productive, pruned to
  the rules the start reaches), a charge positive, a share vector as itself, by *the chart* or by *the share map*.
  Nothing else enters: no row, probability, score or draw. The sweeps fix a setting and draw; they, the drawing layer,
  RECAST, MEASURE and ENUMERATE install nothing, and what they hand back re-enters only by one of these tests, read
  only as what that test takes. *No Lean definition*; the word survives in some names
  (`Laps.DecoratedSkeleton.installedShares`, `Sweep.Laps.DecoratedLaw`, a reading no draw uses;
  `StageSearch.SearchInput.read_installed_le_of_met`, `Sweep.Laps.PacedGreedySearch`, the setting a stage search adopts;
  `Skeleton.sizeTiltRows_liveTable_install`, `Pricing.SizeTargetParameter`, the recast table read by the chart).
- **named law.** A law named by a property or formula (the law of a weight table's rows
  `ω(p)·Π_S Z_ω(S)^{c_p(S)}/Z_ω(R)`, in standard terms the normalised law of the weighted grammar; a powered or
  geometric-mixture law). It is installed only as the share vector the chart reads off it; on the live part of a weight
  table on the labelled copy it is drawn from without being installed (see *draw law*). `NamedLaw.treeTotal`
  (`Pricing.NamedLawDoor`); `Skeleton.escortRows` (`Pricing.EscortRows`); `Skeleton.geometricMixtureLaw`
  (`Pricing.GeometricMixture`).
- **IMPORT.** Reading a safe table — a proper, strictly positive, subcritical law, or a weighted grammar whose named law
  is one — exactly, by *the chart*, at any positive charge; it reads nothing else and never converts. A table that is
  not safe is handed to RECAST first. `Skeleton.chartInv` (`Pricing.PricingOutput`);
  `ChargedChartBijection.chart_bijection` (`Pricing.ChargedChartBijection`).
- **size-tilted reading (of a weight table).** For a weight table `ω ≥ 0` (a caller's grammar or weight file) and a
  scale `x > 0` below its radius of convergence, the law giving a derivation `τ` from the start the mass
  `x^{|τ|}·Π_τ ω / Z^x_s`, read on the table's live support (the productions of positive weight whose references all
  carry a derivation of positive weight, preconditioned at the start). Here `|τ|` is the number of nodes of `τ`, and
  `Z^x_s = Σ_τ x^{|τ|}·Π_τ ω`, over the derivations from `s`, is the *size transform*, `BranchingGap.sizeTransform`
  (`DerivationLaw.Census.BranchingPressureGap`). From a start with a derivation of positive weight, it is a proper,
  strictly positive, subcritical law, priced at every positive charge by exactly one share vector; within a size it
  keeps every odds of the table, and across sizes the odds move by `x^{n−n′}` alone. `Skeleton.sizeTiltRows`
  (`DerivationLaw.Census.SizeTilt`); `Skeleton.liveTableSkeleton`, `Skeleton.liveTableRead`,
  `Skeleton.sizeTiltRows_liveTable_door`, `Skeleton.sizeTiltRows_odds_and_sizeLaw` (`Pricing.SizeTargetReading`).
  Among the laws of its own expected size that charge only derivations of positive weight it is the closest to the
  table in relative entropy `D(R ‖ ω) = Σ_τ R(τ) ln (R(τ)/Π_τ ω)`, and the only one at that distance (the Gibbs
  variational principle for the size tilt; only `ω ≥ 0` assumed; the relative entropy a real series with summable
  negative part, compared where it is summable). `Skeleton.sizeTiltRows_closest`,
  `Skeleton.sizeTiltRows_closest_unique`, `Skeleton.hasSum_prob_sizeTiltRows_mul_log_div`
  (`Pricing.SizeTargetClosest`). Read back in the grammar, the derivations of the live support from a rule of it are
  exactly that rule's derivations of positive weight, each once, with size and weight kept; the size transform at
  every real scale and the size-tilt rows agree on the two. `Skeleton.liveTable_forget_theory`,
  `Skeleton.sizeTransform_liveTableRead_of_treeTotal_ne_zero`, `Skeleton.sizeTiltRows_liveTableSkeleton`
  (`Pricing.SizeTargetLiveSupport`). Also appears as "size tilt", "closest law", "Gibbs variational principle".
- **the wall, a wall point.** For a proper law `Q` and a share scale `𝔰 > 0`: `Q` is inside the wall at `𝔰` when the
  spectral radius `ρ(M_Q)` of its mean matrix is below `𝔰`, on the wall at `𝔰` when it equals `𝔰`; the wall at `𝔰` is
  the set of proper laws on it. Inside is where the expected-charge equation at `𝔰` has a nonnegative solution, at a
  positive charge (`Skeleton.exists_nonneg_smul_eq_add_mulVec_iff`); along proper laws and share scales, each law
  inside at its scale, the total of the discounted expected charge over the rules leaves every bound exactly when the
  limit law is on the wall at the limit scale (`Skeleton.tendsto_sum_discountedExpectedCharge_atTop_iff`,
  `Pricing.WallAnyApproach`). At share scale one the laws inside are the subcritical laws; among the proper, strictly
  positive laws of a productive skeleton the laws on the wall are the frontier of those under which derivations finish
  with probability one, and some law is on it exactly when some rule lies in a branching component
  (`Skeleton.finishing_positiveLaws_frontier`, `Pricing.FinishingFrontier`); where none does, all of them are safe
  (`NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent`, `Pricing.NaturalDomainInterior`).
  `Skeleton.SitsOnWallAt` (`Pricing.CriticalClassWallDecidable`) names a cyclic component whose block of the mean
  matrix has radius one, together with the shares on it, some of them zero, to which the chart's read-offs tend there;
  on a productive skeleton a proper, strictly positive law of radius at most one has such a component exactly when its
  radius is one (`Skeleton.exists_sitsOnWallAt_iff`, `Pricing.CriticalClassWallDecidable`). A *wall point* is a closed
  share vector, not a law: one that share vectors approach while, at a positive charge, the largest solved charge
  leaves every bound, as happens on a productive skeleton wherever the support fails the productivity test
  (`Skeleton.tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub`, `Pricing.ClosedFaceLimits`). Not the size wall
  (next entry).
- **radius of convergence (of a table's size series), size wall.** `x_ω = sup{x > 0 : Z^x_s < ∞}` in `(0, ∞]`, the
  edge of the scales at which the size transform from `s` is finite; positive at every table `ω ≥ 0`.
  `Skeleton.sizeWall` (`DerivationLaw.Census.SizeTilt`); `Skeleton.sizeWall_pos` (`Pricing.SizeTargetReading`).
  `Skeleton.tiltWall` is its least value over the rules: at a proper, strictly positive law on a productive skeleton
  every size tilt at a scale `x > 0` below it is safe (`Skeleton.sizeTiltRows_safe_of_lt_tiltWall`,
  `Pricing.SizeTiltLimitExistence`), and it equals the size wall from `s` when every rule is reachable from `s`
  (`Skeleton.tiltWall_eq_sizeWall`, `Pricing.SizeTiltWallRadius`). It bounds the scale `x` of the size tilts of one
  table (not a size, and not the share scale `𝔰`), where the wall above is a set of laws. Also appears as "the wall"
  in a few docstrings.
- **size target.** An expected size `L` strictly between the least size of positive weight and the supremum of the
  expected sizes at the scales below the radius of convergence; exactly one of these scales meets it. When the radius
  of convergence lies beyond one, the scale `1` meets the table's own expected size; otherwise the expected
  size of the unit base on the live support is a target. At a strictly positive table the sizes of positive weight are
  the sizes of the derivations from the start (`Skeleton.setOf_strataSum_ne_zero_eq_attainableSizes`,
  `Pricing.SizeTargetPositiveBase`). `Skeleton.sizeTiltExpectedSize` (`DerivationLaw.Census.SizeTilt`);
  `Skeleton.existsUnique_sizeTiltExpectedSize_eq`, `Skeleton.sizeTiltRows_one_exact`,
  `Skeleton.sizeTilt_defaultTarget` (`Pricing.SizeTargetParameter`).
- **recast table.** The rows of the size-tilted reading at the scale meeting a size target, on the live support: a
  proper, strictly positive, subcritical table, which the chart reads as a share vector at every positive charge — what
  IMPORT reads, exactly. At scale one it is a subcritical proper law's own rows, and a supercritical one's law
  conditioned on finishing when that law is subcritical. `Skeleton.sizeTiltRows_liveTable_install`
  (`Pricing.SizeTargetParameter`); `Skeleton.sizeTiltRows_one_of_isSubcriticalLaw_restrict`,
  `Skeleton.sizeTiltRows_one_eq_extinctionDualRows`, `Skeleton.conditioned_keepsOdds`
  (`Pricing.SizeTargetImport`).
- **RECAST.** The operation beside IMPORT that takes any caller's grammar or weight file — subcritical, critical,
  supercritical or unnormalisable — to its recast table at a size target, with a report (the scale, the radius of
  convergence, the expected sizes before and after, the finishing probability when below one, the rules and
  productions dropped because no derivation of positive weight uses them); the library states these quantities and
  models no output. It keeps every odds within a size and changes only the odds across sizes, by `x^{n−n′}`; the
  recast table is the law of its expected size closest to the caller's table in relative entropy, and the only one
  (see *size-tilted reading*); when a proper law's law conditioned on finishing is not subcritical, no proper law
  subcritical on its support keeps every odds of it. The one input with no reading is a table under which no
  derivation from the start has positive weight. RECAST installs nothing: the rows it returns re-enter only by
  IMPORT's test and *the chart*. `Skeleton.not_exists_isSubcriticalLaw_odds` (`Pricing.SizeTargetImport`);
  `SizeTargetWitness.criticalWitness_sizeTarget`, `SizeTargetWitness.conditionedWitness_sizeTarget`
  (`Witness.SizeTargetWitness`).
- **unit charge, unit base.** The charge identically one; the unit base is equal shares at the unit charge, the
  size-balanced pricing. `Skeleton.unitCharge`, `Skeleton.equalShares` (`Pricing.PricingOutput`).
- **base.** A priced grammar one builds on: the caller's own law, or a named base (unit, flat, a family's own).
  `Skeleton.PricedGrammar` (`Pricing.PricingOutput`); the named bases `Skeleton.PricingBase`
  (`StructureChange.SharePolicy`); a family's base rows `PricingReadout.familyBaseRows` (`Pricing.FamilyBaseReadout`).
- **mask at the pricing, closed face.** A closed share vector's support is a mask; pricing at a mask uses shares on
  the kept productions summing to the full production count. `Skeleton.supportMask` (`Pricing.ShareSlice`);
  `Skeleton.IsMaskShare`, `Skeleton.maskLaw` (`Pricing.MaskShares`).
- **share softmax.** Unconstrained logits onto the open share simplex, `n_R e^{η_p}` over the row sum; the only flat
  directions are per-rule shifts. `Skeleton.softmaxShare`, and the logits `log m` of a share vector,
  `Skeleton.shareLogits` (`Pricing.ShareSoftmax`); `Skeleton.IsGaugeShift` (`Pricing.ShareGauge`).
- **cut flag, drawn rows.** A flag `cut : Bool` chooses the skeleton a pricing is read on: `G.cutIf cut` is the
  cut skeleton when `cut` holds and `G` otherwise, with the same productions. `Skeleton.cutIf`
  (`Charge.CutSkeletonChoice`). The drawn rows `G.drawnChart cut γ m` are the chart of that skeleton read on the
  productions of `G`, `Skeleton.drawnChart` (`Pricing.ChartCoordinates`); their derivation law from `s`
  is `Skeleton.shareLaw` (`Estimation.ShareScore`) and their expected uses (visitation times row) are
  `Skeleton.drawnUses` (`Estimation.PriorPseudoCounts`). Their law is a *priced law*, and on the cut arm the
  *cut law* (below). In a theorem's name `arm` says that the statement holds for both values of the flag
  (`Skeleton.arm_emLikelihood_le_emStep`, `Estimation.ShareEMFit`). The flag has nothing to do with the sweep.
- **priced law, cut law.** The *priced law* is the law on the derivations of `G` whose rows a pricing produces, on
  either arm of the cut flag: a plain pricing's output, or a cut pricing's rows. The *cut law* is the cut arm: a cut
  pricing's law read back on the full grammar, the derivation law on `G` (all references of `G`) with the rows the cut
  pricing produces; it is a pricing-layer object, not the piece law on the cut skeleton. Lean names keep the word
  `drawn`: `Skeleton.drawnChart`, `Skeleton.drawnUses`, `Skeleton.drawnTreeLawVisitation` (`Pricing.ChartCoordinates`;
  `Skeleton.drawnUses` in `Estimation.PriorPseudoCounts`), `Skeleton.IsDrawnRows`
  (`Pricing.ComponentPassSolve`); the cut law at a closed share vector is `Skeleton.cutRepricedMeasure`
  (`Estimation.ShareEM`). Not a *draw law* (see *The drawing layer*).
- **cut pricing, effective charge.** The priced grammar of the cut skeleton; the effective charge adds to `γ` the
  solved charges of the references below the component. `Skeleton.CutPricing`, `Skeleton.effectiveCharge`,
  `Skeleton.ReadsBelow` (`Pricing.ComponentSystems`).
- **count system.** `N(R) x(R) = Σ_p N(p) γ_x(p)`: the expected charges at a count vector.
  `Skeleton.countSystemSolution` (`Pricing.CountSystem`).
- **mean shape, rung.** A mean shape `φ` averages a rule's production charges `γ_x(p)` under the weights
  `m_p·φ(γ_x(p))` (in standard terms a Bajraktarević mean); the power shapes `φ(u) = u^r` form the rung axis (the
  Lehmer means), and at a share vector the rung `r = −1` is the charged operator. They are comparison objects: no law
  is built from them. `Skeleton.meanShapeOp`, `Skeleton.rungOp` (`Pricing.MeanShape`); on equal weights `lehmerOf`,
  `IsMonotoneRung` (`Pricing.RungForcing`).
- **natural domain, log-weight table.** A log-weight table `θ` is a real number at every production; its weight table
  `e^θ` is strictly positive, and a derivation `τ` scores `Σ_{u ∈ τ} θ(p_u)`. The tree total of `e^θ` from `s` is
  `Z_s(θ) = Σ_τ e^{score}` over the derivations from `s`, and the natural domain `D_s` is the set of tables of finite
  tree total (in standard terms the natural parameter space of the exponential family in the production counts):
  convex, with the log tree total `log Z_s` convex on it. A table of `D_s` names the law `τ ↦ e^{score}/Z_s(θ)`. On a
  productive skeleton preconditioned at `s`, the laws named by the interior of `D_s` are the safe laws, and those
  named by the rest of `D_s` the proper, strictly positive critical laws. `NaturalDomain.expTable`,
  `NaturalDomain.treeTotal`, `NaturalDomain.natDomain`, `NaturalDomain.logLinearLaw`,
  `NaturalDomain.convex_natDomain`, `NaturalDomain.convexOn_logTreeTotal` (`Pricing.NaturalDomain`);
  `NaturalDomain.interior_natDomain_eq_safe`, `NaturalDomain.natDomain_diff_interior_eq_critical`
  (`Pricing.NaturalDomainInterior`); the lines through it, `NaturalDomain.natDomain_line`
  (`Pricing.NaturalDomainLines`); its faces at minus infinity, `NaturalDomain.faceTable`
  (`Pricing.NaturalDomainFace`). Not the share coordinates: the safe laws are not convex in probability coordinates
  (`NaturalDomainWitness.not_convex_rows_witness`, `Witness.NaturalDomainWitness`).
- **rule potential, gauge.** A rule potential `c` is a real number at every rule; it shifts a log-weight table to
  `θ(p) + c(R) − Σ_S c_p(S)·c(S)`, which along a derivation from `s` telescopes to `c(s)` and leaves the named law
  unchanged. On a productive skeleton preconditioned at `s`, two tables of `D_s` name one law exactly when they differ
  by a rule potential (the gauge; in standard terms, the rescaling of a weighted grammar's rules that keeps its
  normalised law), and the tables modulo the gauge have dimension `Σ_R (n_R − 1)`, that of the share simplices.
  `NaturalDomain.potentialShift`, `NaturalDomain.DifferByPotential` (`Pricing.NaturalDomain`);
  `NaturalDomain.potentialShiftZero`, `NaturalDomain.injective_potentialShiftZero`,
  `NaturalDomain.logLinearLaw_eq_iff_differByPotential`, `NaturalDomain.natDomain_gauge_dim`
  (`Pricing.NaturalDomainGauge`). Not the share gauge `Skeleton.IsGaugeShift` of the share softmax.
- **charge ceiling.** The supremum over positive charges of the spectral radius of the pricing output's mean matrix at
  given shares, `Skeleton.ceilingConst`. The *selection bound*, `Skeleton.selectionBound`, reads the skeleton and the
  shares alone: choose one referenced rule for every production that references any, let each production `p` of `R`
  add `m_p/n_R` to the entry from `R` to the rule chosen for it, and maximise the spectral radius of that matrix over
  the choices (`Pricing.ChargeCeiling`). On a productive skeleton, at a share vector, the ceiling is at most the
  selection bound, which is below one (`ChargeCeilingBound.chargeCeiling`, `Pricing.ChargeCeilingBound`). Also appears
  as "fence".

## DerivationLaw — the law and its measurements

- **derivation law.** The law on finite derivations from a rule giving each the product of the pricing outputs at its
  nodes: a multitype branching process. `Skeleton.Derivation.prob`, and `Skeleton.derivationMeasure`, defined at every
  proper law and zero unless it is subcritical (`DerivationLaw.BranchingProcess.PricedLaw`); `DerivationLaw.ProperLaw`
  (`DerivationLaw.BranchingProcess.Census`).
- **accumulated charge.** The charge summed over the nodes of a derivation. `Skeleton.accumulatedCharge`
  (`DerivationLaw.BranchingProcess.PricedLaw`).
- **priced average.** A production function averaged against the pricing row of a rule.
  `Skeleton.pricedAvg` (`DerivationLaw.Moments.ProductionAverages`).
- **visitation, expected uses.** The expected number of nodes labelled `R` in a derivation from `s`, summed over the
  finite derivations and valued in `[0, ∞]`: `LawVisitation.visits` (`DerivationLaw.Visitation.LawVisits`). Under
  subcriticality it solves `v_s = 𝟙_s + Mᵀ v_s` and equals the real readings `Skeleton.expectedVisits`
  (`DerivationLaw.BranchingProcess.PricedLaw`) and `Skeleton.treeLawVisitation`
  (`DerivationLaw.Divergence.TwoLawDivergence`), by `DerivationLaw.Visitation.LawVisitsBridges`, and the real reading
  at any row assignment `CriticalVisits.visits` (`DerivationLaw.Visitation.CriticalVisits`), equal to
  `Skeleton.expectedVisits` at a proper subcritical law by `DivergenceRigidity.visits_eq_expectedVisits`
  (`DerivationLaw.Visitation.VisitationNeumann`). Expected applications of each production: `Skeleton.expectedUses`
  (`DerivationLaw.BranchingProcess.PricedLaw`). The series of the mean matrix, at every row assignment and whether or
  not the law finishes, is the *tree-law visitation* `Gr_Q(s, ·) = Σ_n M_Q^n(s, ·)`,
  `CountableSkeleton.treeLawVisitation` (`Countable.Visitation`; on a finite skeleton the real Neumann solve
  `Skeleton.treeLawVisitation`), and `Gr_Q(s, R)·Q(p|R)` is the *tree-law expected uses*,
  `CountableSkeleton.treeLawExpectedUses` (`Countable.Visitation`). At a law that finishes from `s` they are the sums
  of the visit and use counts over the finished derivations, the visitation and the expected uses:
  `CountableSkeleton.additiveContract_finished` (`Countable.MeasuringPackages`).
- **entropy.** Row entropy in pricing coordinates `H_R = ln(n_R/Γ̄(R)) + Σ_p P ln Γ̄(p) − Σ_p P ln m_p`,
  `Skeleton.rowEntropy` (`DerivationLaw.Entropy.DerivationEntropy`); the Shannon entropy of a row,
  `DerivationLaw.ruleEntropy` (`DerivationLaw.Entropy.DiversityLedger`); the two agree at a priced grammar,
  `SolvedChargeEntropy.rowEntropy_eq_ruleEntropy` (`Pricing.RowEntropySolvedChargeForm`). Derivation entropy
  `H(s)`, the Shannon entropy of the derivation law from `s`, `Skeleton.derivationEntropy`
  (`DerivationLaw.BranchingProcess.PricedLaw`); at a proper subcritical law it is the visit-weighted sum
  `Σ_R v_s(R) H_R` (`EntropyLedger.derivationEntropy_eq_sum_visits_mul`,
  `DerivationLaw.Entropy.DerivationEntropyLedger`).
- **diversity.** `exp H(s)`, the effective number of derivations; Rényi diversities by order.
  `Skeleton.derivationDiversity` (`DerivationLaw.BranchingProcess.PricedLaw`); `Skeleton.renyiDiversity`
  (`DerivationLaw.Collision.PoweredSums`). Also appears as "effective number".
- **code length, surprisal, perplexity.** Minus the log of a derivation's mass. `Skeleton.Derivation.codeLength`
  (`DerivationLaw.Collision.PoweredSums`). The surprisal of a sentence `w` in the language is `−ln P_m(w)`, the
  relative entropy of the posterior over its parses from the pricing; over observation data on sentences of the
  language the weighted mean surprisal is `−ln` of the fit (its code length), and the perplexity, its exponential,
  is the reciprocal of the fit. `TokenChecker.sentenceChecker_recognition_theory` (`StructureChange.SentenceParsing`).
- **divergence (between two pricings).** The relative entropy of their derivation laws on one skeleton,
  `VisitKL.treeDivergence`, which is the visit-weighted sum of the row divergences `VisitKL.rowKL`
  (`VisitKL.treeDivergence_eq`, `DerivationLaw.Divergence.VisitWeightedKL`); Rényi divergences by a two-law powered
  sum, `Skeleton.renyiDivergence` (`DerivationLaw.Divergence.TwoLawDivergence`). Not the divergence of the iteration
  off the productive set.
- **cross-reading.** One law read at a second charge: its expected charges there, its *cross shares* `m`, which the
  chart reads off at that charge (`Skeleton.chartInv`, `Pricing.PricingOutput`), and at each rule the *agreement
  residual*, `ln n_R` minus the Shannon entropy of the row `m_p/n_R`, `Skeleton.agreementResidual`
  (`DerivationLaw.Moments.CrossReading`).
- **collision probability, powered sum.** `Y_k` sums the derivation masses to the power `k` (the Rényi sum of order
  `k`); `Y_2`, the collision probability, is the chance two independent draws coincide.
  `Skeleton.collisionProbability`, `Skeleton.poweredSum` (`DerivationLaw.Collision.PoweredSums`). Among `N`
  independent draws from a priced law the expected number of coinciding pairs is `C(N,2)/D₂`, `D₂` the order-two
  diversity: `BatchCollision.lintegral_collisionCount_eq_div` (`DerivationLaw.Collision.BatchCollision`).
- **generation census.** The number of nodes of each rule at generation `k` of a derivation (generation `0` is the
  root); its mean from `R` is the row of `Mᵏ` at `R`. `DerivationLaw.Census`
  (`DerivationLaw.BranchingProcess.Census`); `DerivationLaw.derivCensus`
  (`DerivationLaw.BranchingProcess.Derivation`). `docs/DERIVATION_LAW.md` calls it "the census".
- **counting sequence, size strata.** The counting sequence is the number of derivations of each size; the size strata
  are the stratum sums of powered masses by size (the coefficients `[zⁿ]` of the powered size series). Also appears as
  "census", "strata"; not the *generation census*. `DerivationSizeCount.exactCount` (`DerivationLaw.Census.DerivationSizeCount`);
  `Skeleton.census`, `Skeleton.strataSum` (`DerivationLaw.Census.CensusPressure`).
- **pressure.** The exponential growth rate in size of the stratum sums at an order `β`; at order zero the growth rate
  of the counting sequence. `Skeleton.pressure`, `Skeleton.censusGrowth` (`DerivationLaw.Census.CensusPressure`).
- **discovery exponent.** `β* = inf{β ≥ 0 : Y_β(s) < ∞}`, the abscissa of convergence of the powered sums, playing the
  role of Karlin's occupancy exponent. `Skeleton.discoveryExponent` (`DerivationLaw.Census.CensusPressure`). For
  independent draws from a priced law it is almost surely a ceiling on the growth exponent of the number of distinct
  derivations among the first `N`, and equal to it when the number of derivations of probability at least `1/x` has a
  matching polynomial floor, `Skeleton.CountingRegular` (`DerivationLaw.Census.CensusPressure`;
  `PricedDiscoveryLaw.ae_limsup_log_distinctCountUpto_le`, `PricedDiscoveryLaw.ae_tendsto_log_distinctCountUpto`,
  `DerivationLaw.Census.PricedDiscoveryLaw`).
- **order-one gap.** The pressure at order one minus the asymptotic slope `lim_{β→∞} 𝒫(β)/β` of the pressure `𝒫`. When
  it is positive, at a safe law on a productive skeleton with a cycle below `s`, no derivation dominates its size: for
  every `X ≥ 1` some size of positive mass has each of its derivations at most `1/X` of that mass.
  `Skeleton.orderOneGap`, `Skeleton.exists_spread_of_orderOneGap_pos` (`DerivationLaw.Census.OrderOneGap`).
- **size tilt.** A law weighted by `x^{|τ|}` and renormalised, read as a named law; its radius of convergence is the
  supremum of the `x > 0` with finite normaliser. `Skeleton.sizeTiltRows`, `Skeleton.sizeWall`
  (`DerivationLaw.Census.SizeTilt`). At a caller's table, see *size-tilted reading*.
- **flat law, flat base.** A flat law, a size tilt of the table that is one at every production, makes the derivations
  of each size equally likely; the flat base is the unit-charge pricing at the share vector the chart reads off the
  flat law whose expected size is the unit base's. `Skeleton.boltzmannShares`, `Skeleton.boltzmannParameter`,
  `Skeleton.sizeTiltExpectedSize` (`DerivationLaw.Census.SizeTilt`). Also appears as "Boltzmann".
- **tree system, tree total.** For a coefficient table `w ≥ 0` on productions, the tree total of a rule sums, over the
  derivations from it, the product of the coefficients applied at their nodes; it is the least solution of the
  grammar's tree system `Y = T_w(Y)`. The tree total is also known as the partition function of the weighted grammar,
  and the tree system as its monotone polynomial system. `TreeSystem.treeTotal`, `TreeSystem.treeStep`,
  `TreeSystem.isLeast_treeTotal` (`DerivationLaw.BranchingProcess.TreeTotalSystem`).
- **production coverage, covering time.** The covering time of a finite family of events is the number of draws
  until every event has been hit; under independent draws, when every event has positive mass, its mean is finite
  and equals the inclusion–exclusion sum (the coupon collector's formula for unequal, overlapping coupons).
  `ProbabilityTheory.RejectionSampling.coverTime` (`Classical.Probability.CoveringTime`);
  `ProbabilityTheory.RejectionSampling.toReal_lintegral_coverTime` (`Classical.Probability.CoveringTimeLaw`). Read
  at productions under proper, strictly positive, subcritical rows: a draw uses a production whose rule is reachable
  with positive probability, and the mean number of draws until every production of a finite set of reachable ones
  is used is finite and equals that sum. `Skeleton.derivationMeasure_mem_uses_pos`,
  `Skeleton.toReal_lintegral_coverTime_uses` (`DerivationLaw.Visitation.ProductionCoverage`).
- **charge-pointed derivation, charge-pointed law.** A marked derivation is a derivation from `s` with one marked
  node `u`; charge-pointed, it carries the mass `P(τ)·γ(p_u)`, its probability times the charge of the production at
  the mark. At a priced grammar the masses add up to `Γ̄(s)`, the root applies `p` with mass
  `m_p·Γ̄(s)/n_s`, and divided by `Γ̄(s)` they form the charge-pointed law, a probability law:
  in standard terms a size-biased law, biased by the charge. A measurement of the pricing output; nothing is drawn
  from it. `Skeleton.MarkedDerivation` (`DerivationLaw.Visitation.MarkedDerivation`);
  `Skeleton.chargePointedMeasure`, `Skeleton.PricedGrammar.chargePointedLaw`
  (`DerivationLaw.Visitation.ChargePointedMeasure`); `Skeleton.PricedGrammar.rootApplies_chargePointed`
  (`DerivationLaw.Visitation.ChargePointedSpine`).
- **spine.** The path from the root to the mark, read rule by rule: a killed chain on rules with kernel
  `𝔎(R, S) = M(R, S)·Γ̄(S)/Γ̄(R)` and killing `d(R)/Γ̄(R)`, whose occupation from `s` is `v_s(R)·Γ̄(R)/Γ̄(s)` and
  whose stopping law is `v_s(R)·d(R)/Γ̄(s)`; production by production it applies `p` at `R` with probability
  `m_p/n_R`, then stops with probability `γ(p)/Γ̄(p)` or moves to a reference of rule `S` with probability `Γ̄(S)/Γ̄(p)`
  per reference. `Skeleton.PricedGrammar.spineKernel`, `Skeleton.PricedGrammar.spineKilling`,
  `Skeleton.PricedGrammar.spine_occupation`, `Skeleton.PricedGrammar.spine_stopping`
  (`DerivationLaw.Visitation.ChargePointedSpine`); occupation and stopping differ on a witness
  (`PointedNodeWitness.spine_witness`, `Witness.ChargePointedSpineWitness`).
- **spinal decomposition, many-to-one.** The charge-pointed law read through the split of a marked derivation along
  its path: the path is a run of the spine, and given the path the derivations at the references off it and at the
  mark's references are independent, each with the derivation law of the pricing output from its rule (in standard
  terms the spinal decomposition of a size-biased branching process). Many-to-one:
  `𝔼[Σ_u γ(p_u)·F(τ, u)] = Γ̄(s)·𝔼[F]` under the charge-pointed law, for every statistic `F ≥ 0`. At every priced
  grammar; its skeleton is productive, since the solved charge it carries exists on no other. `Skeleton.SpineSplit`,
  `Skeleton.markedSplitMeasurableEquiv` (`DerivationLaw.Visitation.MarkedDerivation`);
  `Skeleton.PricedGrammar.map_chargePointedLaw_stop`, `Skeleton.PricedGrammar.map_chargePointedLaw_step`,
  `Skeleton.PricedGrammar.manyToOne_chargePointedLaw`, `Skeleton.PricedGrammar.chargePointedLaw_trajectory`
  (`DerivationLaw.Visitation.SpinalDecomposition`).
- **enumeration.** Derivations listed by size, then canonically; ranking and unranking through the size tables.
  `SizeEnumeration.unrank` (`DerivationLaw.Enumeration.SizeEnumeration`).

## Solver — solving and re-solving

- **Newton–policy step.** The solution of the affine tangent equation at a trial state; iterated from a supersolution,
  it converges to Γ̄. `Skeleton.newtonStep` (`Solver.SolverCalculus`); `Skeleton.tendsto_newtonIter`
  (`Solver.ChargedNewton`).

## Diversity — the reference component-supplied family

- **Diversity family, Diversity charge.** Prices a production by the reciprocal of the variety it commits to below
  its component, solved at equal shares and frozen. `diversityFamily` (`Diversity.DiversityTicket`);
  `Skeleton.diversityCharge`, `Skeleton.diversityExportVector` (`Diversity.DiversityPricing`).
- **Diversity base.** Equal shares at the Diversity charge on the cut skeleton. `Skeleton.DiversityBaseGrammar`,
  `Skeleton.diversityBase` (`Diversity.DiversityPricing`). Also appears as "effective-number base"
  (`Skeleton.PricingBase`, `StructureChange.SharePolicy`).
- **export map, export vector.** At shares `m` and a positive export vector `pool` on rules, the export map gives
  at `R` the diversity of the derivation law of the Diversity rows at `(pool, m)` from `R`; a Diversity export
  vector is a positive fixed point of it, which exists and is unique at every `m`. `Skeleton.exportMap`,
  `Skeleton.IsDiversityExportVector`, `Skeleton.diversityExportVectorAt` (`Diversity.DiversityPricing`);
  `Skeleton.existsUnique_isDiversityExportVector` (`Diversity.DiversityTicket`). Also appears as "pool".
- **walk count.** The count a rule reads at a state `x`, `n_R / x(R)`. `Condensation.walkCount`
  (`Pricing.Condensation`). On a productive skeleton, at a rule with no cycle at or below it, the Diversity export
  vector equals the walk count read at the Diversity base's expected charges
  (`Skeleton.diversityExportVector_eq_walkCount_of_isAcyclicBelow`, `Diversity.DiversityAcyclicCount`), and both are
  the number of complete derivations from the rule (`Skeleton.diversityExportVector_acyclicBelow_count`, same module).
  At other rules no count of derivations is claimed. Not the number of derivations of a given size, nor that of a word
  (the parse count).

## Sweep — drawing toward longer, more varied derivations

- **sweep.** A generator indexed by its draw count that draws each stage from a draw law (it fixes its setting and
  draws; it installs nothing), aiming to keep the run's expected repeat fraction under one repeat budget; two sweeps
  serve, Laps and the ramp, and only the ramp is proved to keep the budget (`CappedRamp.isBudgetedSweep_stageLaws`). *No
  single Lean definition*; the run's law is `StageClock.sweepMeasure` (`Sweep.StageClock`).
- **stage clock.** Checkpoints with slack `σ ≥ 1`, `N_0 ≥ 1` and `e N_j ≤ N_{j+1} ≤ e N_j + σ`, cutting the draws into
  stages; the geometric checkpoints are `N_{j+1} = ⌈e N_j⌉`. `StageClock.IsSlackCheckpoints`,
  `StageClock.geometricCheckpoints` (`Sweep.StageClock`).
- **repeat fraction, repeat budget.** The expected fraction of the run's draws that repeat an earlier draw; the
  budget `δ ∈ (0,1)` bounds it. `Occupancy.DrawFamily.repeatFraction` (`Sweep.StageDrawRepeats`);
  `Ramp.IsBudgetAttainable` (`Sweep.Ramp.RampBudgetStages`).
- **repeat measure.** A reading of a stage candidate between the exact expected repeat fraction and the collision
  bound above it. `RepeatMeasure` (`Sweep.RepeatMeasure`); `Ramp.exactMeasure` (`Sweep.ExactRepeatMeasure`);
  `Ramp.collisionMeasure` (`Sweep.CollisionRepeatMeasure`).
- **size-invariant family.** The laws agreeing with the base within every size: the base times one factor per size;
  the ramp grades by the size truncated at a frontier, `ClassInvariantLaw.truncatedSize`. The general law times one
  factor per label of a map `T → ι` is `ClassInvariantLaw.factorLaw`; the family, its closure and the truncated size
  class are all in `Classical.InformationTheory.ClassInvariantLaws` (general mathematics: a law on a countable set and
  a class map).
- **ramp, strength, staleness.** The member of the family closest to the base in relative entropy whose repeat measure
  over the run is at most `δ`; each size's factor is `exp(−strength × staleness)`, up to one normalising constant, the
  staleness being the measure's gradient averaged over the size. `Ramp.minimizer`, `Ramp.lagrangian`,
  `Ramp.staleness`, `Ramp.IsStationaryForm` (`Sweep.Ramp.RampRepeatPenalty`); `Ramp.leastStrength`
  (`Sweep.Ramp.RampBudgetStages`). The namespace `RepeatPenalty` holds only helpers and the largest density ratio
  `RepeatPenalty.maxDensityRatio` (`Sweep.Ramp.RepeatDensityRatio`).
- **size cap, frontier.** The ramp truncated beyond a level, its factor frozen there; the frontier is the least
  level at which the truncation is certified within tolerance. `CappedRamp.stageLaws`, `CappedRamp.truncationLevel`
  (`Sweep.Ramp.SizeCapStages`); `CappedRamp.stageFrontier` (`Sweep.Ramp.SizeCapContract`);
  `Ramp.truncatedProjection` (`Sweep.Ramp.RampBudgetStages`).
- **counter skeleton.** The product of the skeleton with a node counter saturating at the frontier, rules (rule, count
  class), carrying the ramp's size law as its start row; at the charge lifted by copying, the stage law on it is the
  pricing of one share vector, a reading the draws never use: the stage law is drawn from the base's rows conditioned
  on the count class (`Skeleton.stage_drawLaw_theory`, `Sweep.Ramp.StageDrawLaw`). `Skeleton.counterSkeleton`,
  `Skeleton.counterLaw`, `Skeleton.counterShares` (`Sweep.Ramp.CounterSkeleton`); the counter `Skeleton.nodeCounter`
  (`StructureChange.CounterAutomata`). Up to an isomorphism it is the live part of the stage table on the rooted
  labelled copy, and its share vector is the door share vector there (`Skeleton.stage_liveRows_skeletonIso`,
  `Sweep.Ramp.CounterSkeletonIdentification`).
- **Laps, decorated skeleton.** Laps draws at the caller's law, which is a pricing output, and,
  at every entry to a cyclic component, draws the
  number of laps the component is made to run. Its setting holds a minimum and a width per cyclic component, and a
  switch saying whether an acyclic start is made to reach one; the rules of the decorated skeleton are the pairs of a
  rule and a label (a remaining count and a reach bit), at the family's charge lifted by copying.
  `Laps.DecoratedSkeleton`, `Laps.DecoratedSkeleton.minimum`, `Laps.DecoratedSkeleton.width`,
  `Laps.DecoratedSkeleton.switch`, `Laps.DecoratedSkeleton.skeleton` (`Sweep.Laps.DecoratedSkeleton`). Also appears as
  "setting".
- **exit rule, forced stay, lap.** An exit rule is a rule of a cyclic component with an exit; a forced stay is a
  stay forced at an exit rule carrying a positive remaining count; a lap is one forced stay and the path the
  caller's law draws from its continuation to the next exit rule.
  `Laps.IsCyclicExitRule` (`Sweep.Laps.DecoratedSkeleton`);
  `Laps.IsForcedStayAt` (`Sweep.Laps.ForcedStayBound`); `Laps.Segment` (`Sweep.Laps.ForcedStaySegments`).
- **stay row.** At a Laps exit rule with laps owed, the caller's row restricted to the stays and renormalised: a
  node renormalises its own row and no parent pays, so Laps is not the caller's law conditioned on an event.
  `Laps.stayRow` (`Sweep.Laps.ForcedStaySegments`).
- **forced law.** Laps' law on the caller's derivations: the image under forgetting the labels of the derivation
  law of the setting's rows, averaged over the start label by the start law; it is a draw law
  (`Laps.DecoratedSkeleton.forced_drawLaw_theory`, `Sweep.Laps.ForcedDrawLaw`). `Laps.DecoratedSkeleton.forcedLaw`
  (`Sweep.Laps.DecoratedLaw`); the share vector pricing the setting's rows on the decorated skeleton is
  `Laps.DecoratedSkeleton.installedShares` (same module), a reading no draw uses; below the root it is the door
  share vector of the forced table copy by copy (`Laps.DecoratedSkeleton.forced_liveRows_reachAgreement`,
  `Sweep.Laps.ForcedIdentification`).

## Estimation — corpora, estimators and tuning

- **corpus, counts.** A finite family of complete derivations with provenance weights; `cnt(p)` is the weighted number
  of nodes applying `p`, `cnt(R)` its sum over the rule. `Skeleton.Corpus`, `Skeleton.Corpus.count`,
  `Skeleton.Corpus.ruleCount` (`Estimation.CorpusCounts`).
- **data support, the count test.** The data support of a weighted corpus keeps, at a rule the corpus visits, the
  productions it counts with positive weight, and every production at a rule it never visits. The count test: on an
  admissible grammar the data support passes the gate on the priced skeleton of either arm, and so does every mask
  containing it, so a closed share vector whose support contains the data support is gated and priced by its support
  mask. `Skeleton.Corpus.dataSupport` (`Estimation.ShareEstimators`); `Skeleton.Corpus.countTest`
  (`Estimation.CountTest`). Not "the gate" itself, which is the skeleton's productivity test.
- **the share map.** The entry for a count vector: shares proportional to `N(p) γ_x(p)` at a count vector `N` and its
  count-system solution `x`. At a count vector that conserves flow with root mass one at the start and is anchored it
  gives the count-system shares, a gated closed share vector whose law has those expected uses (a share vector when
  the counts are strictly positive). Multiplying every count by one positive number leaves the shares unchanged
  (`Skeleton.countSystemShares_const_mul`, `Estimation.ShareEstimatorNormality`), so counts of another root mass, the
  MAP round's augmented counts among them, are read by the same map.
  The counts come from anywhere: observations' counts (a corpus's counts, the
  expected counts given partial observations), the caller's targets, and counts the library measured and handed back
  (tempered counts, best-parse counts, forgotten counts); the count function is the caller's. The plug-in, the M-step,
  TARGET and the merge back are names of the claim made at this one map (see *the promise*): TARGET is the share map
  at the caller's counts, claimed attained, and the annealed and Viterbi rounds are TARGET at the tempered counts and
  at the best parses' uses. `Skeleton.shareAtCounts` (`Estimation.CorpusCounts`); `Skeleton.countSystemShares`
  (`Estimation.ShareEstimators`); `Skeleton.countSystemShares_of_anchored`, `Skeleton.countTarget_closedForm`
  (`Estimation.CountTargetAttainment`); `Skeleton.ConservesFlow`, `Skeleton.IsAnchored`, `Skeleton.IsCountTarget`
  (`Estimation.CorpusCounts`). Also appears as "share map at counts", "count target".
- **the promise.** The caller's word on where counts came from, stated once. The install is the same whatever the
  source; the claim follows the promise: counts vouched for as observed earn the estimators' and EM's guarantees, and
  counts from anywhere else earn that they are attained, plus any proved ascent clause (the annealed round's tempered
  fit, the Viterbi round's best-parse fit). Provenance is the caller's: the library does not check it, and no
  statement reads it. *No Lean declaration*. Not the *provenance weights* of a corpus.
- **estimator.** The plug-in estimator (the corpus counts through the share map: the maximum-likelihood shares) and
  the pooled estimator (from the pooled subtree charge). `Skeleton.Corpus.plugInEstimate`,
  `Skeleton.Corpus.pooledEstimate` (`Estimation.ShareEstimators`); `Skeleton.Corpus.pooledCharge`
  (`Estimation.CorpusCounts`).
- **EM in shares.** For partial observations (sets of complete derivations, strings among them) a round takes the
  expected counts under the conditioned pricing and applies the share map; the fit never falls.
  `Skeleton.PartialObservation`, `Skeleton.emStep`, `Skeleton.emIterate`, `Skeleton.emLikelihood`,
  `Skeleton.expectedCountsUnder` (`Estimation.ShareEM`). Its MAP form is the *MAP round*, its generalised form the
  *check* (below); its E-step on sentences is the *counting bridge*.
- **counting bridge.** Expected counts carried through an injective forgetting (in standard terms, expected
  production counts read through the parse forest as a grammar): when a law on the derivations of
  `G` is the derivation measure of a proper, strictly positive, subcritical law `Q` of a second skeleton carried
  by an injective forgetting, the expected count of a production of `G` is the sum, over its copies, of their
  expected uses at the share vector the chart reads off `Q`, one linear solve at any positive charge. Read at the
  constrained grammar of any constraint automaton, the expected uses given acceptance are the copies' expected uses
  at the conditional share vector; for a sentence, and for a corpus of sentences as the weighted sum, these are the
  expected counts of EM in shares. `Skeleton.expectedCountsUnder_eq_sum_drawnUses_of_injective`
  (`Estimation.CountingBridgeForget`); `Skeleton.TreeAutomaton.copyExpectedUses`,
  `Skeleton.TreeAutomaton.expectedCountsUnder_cond_isAcceptedBy` (`StructureChange.ConstrainedCountingBridge`);
  `TokenChecker.sentenceChecker_countingBridge_theory` (`StructureChange.SentenceParsing`). Also appears as
  "E-step".
- **gated closed share vector, re-priced output, fed.** A gated closed share vector is a closed share vector whose
  support passes the gate (the productivity test); its re-priced output is the pricing output of the re-solve on its
  support mask, zero off it. *Observation data* are finitely many observations
  with positive provenance weights that sum to one. A share vector is *fed* by observation data when it is a gated closed share vector under
  whose law every observation has positive mass, the domain of every EM round. On an admissible grammar, on either
  arm, a proper law is the re-priced output of a gated closed share vector exactly when it is subcritical, the share
  vector the chart reads off it being one. `Skeleton.IsGatedClosedShare` (`Pricing.GatedShare`);
  `Skeleton.repricedOutput` (`Estimation.ShareEstimators`); `Skeleton.IsFed`, `Skeleton.IsCutFed`,
  `Skeleton.ObservationData` (`Estimation.ShareEM`); `Skeleton.exists_isGatedClosedShare_cutIf_repricedOutput_eq_iff`
  (`Estimation.GeneralizedEMRounds`).
- **prior, pseudo-counts, augmented counts.** The pseudo-counts of a base pricing are `N^pr` derivations' worth of
  its expected uses, `N^pr·t⁰_s` at a base share vector `m⁰` and a strength `N^pr > 0`; they conserve flow. A prior
  is read as these counts, never as a smoothing of probabilities (a uniform pseudo-count read as frequencies is the
  edit the program does not make, `MapEMWitness.uniform_not_prior`, `Witness.MapEMWitness`). The augmented counts
  are the posterior expected counts plus the pseudo-counts: strictly positive, conserving flow with root mass
  `1 + N^pr` at the start, anchored. Read through the share map they give the MAP shares. `Skeleton.priorCounts`,
  `Skeleton.Corpus.augmentedCount`, `Skeleton.Corpus.mapEstimate` (`Estimation.PriorPseudoCounts`);
  `Skeleton.augmentedCounts_flow`, `Skeleton.augmentedCounts_round` (`Estimation.MapEMRounds`).
- **MAP round (in shares), augmented fit.** At a fed share vector, the MAP round installs the count-system shares of
  the priced skeleton at the augmented counts: a fed share vector whose drawn rows are the augmented count ratios
  (the base's rows at a rule the posterior counts never reach). The augmented fit `e^{LL^pr}` is the observed fit
  times `Π_R Π_p P_m(p|R)^{N^pr t⁰_s(p)}`; it never falls across a round, is at most one, and rises to a limit. With
  finite observations every limit point of the rounds is a share vector fixed by the round and stationary for the
  augmented fit, and an isolated one is the limit. `Skeleton.countSystemShares` (`Estimation.ShareEstimators`);
  `Skeleton.mapRound_spec`, `Skeleton.mapRound_iterate_safe`, `Skeleton.augFit_le_mapRound`,
  `Skeleton.augFit_le_one`, `Skeleton.monotone_augFit_mapIterate`, `Skeleton.mapQ_le_mapRound_and_eq`
  (`Estimation.MapEMRounds`); `Skeleton.le_drawnChart_mapRound`, `Skeleton.mapRound_eq_self_iff`,
  `Skeleton.mapIterate_limit_of_finite` (`Estimation.MapEMConvergence`). Also appears as "MAP-EM", "LL^pr".
- **expected complete-data fit `Q_m`.** At a fed `m` with posterior expected counts `N_m`, the fit of a candidate
  share vector `m′` read through its exponential: `Q_m(m′) = Π_R Π_p P_{m′}(p|R)^{N_m(p)}`, `P_{m′}` the re-priced
  output (`0` when `m′` misses a counted production). The plain round maximises it over the gated closed
  share vectors. `Skeleton.prod_rpow_le_prod_rpow_arm_emStep` (`Estimation.GeneralizedEMRounds`). Behind it, the
  expectation-maximisation inequality for any proper subcritical candidate positive on the counted productions,
  `Skeleton.sum_mul_log_sub_le_log_observationLikelihood_sub_of_pos` (`Estimation.ShareEMFit`), and its form at share
  vectors, `Skeleton.sum_mul_log_sub_le_log_arm_emLikelihood_sub` (`Estimation.ShareEMCandidateAscent`).
- **the check, generalised round.** A candidate share vector (damped, averaged, smoothed, partial) passes the check
  when `Q_m(m) ≤ Q_m(m′)`; a gated closed share vector passing it does not lower the fit, and a fit drop forces a
  `Q_m` drop. A damped round can fail it (`GeneralizedEMWitness.damped_round_fails_check`,
  `Witness.GeneralizedEMWitness`). `Skeleton.arm_emLikelihood_le_of_prod_rpow_le`,
  `Skeleton.prod_rpow_lt_of_arm_emLikelihood_lt`, `Skeleton.arm_emLikelihood_le_mix_of_prod_rpow_le`
  (`Estimation.GeneralizedEMRounds`). Also appears as "generalised EM".
- **partial round.** The rows equal to the count ratios on a chosen set `C` of rules with positive posterior mass
  and to the current re-priced output elsewhere: they lower no rule's factor of `Q_m`, they are a re-priced output
  exactly when subcritical, and then no gated closed share vector printing them lowers the fit.
  `Skeleton.partial_round` (`Estimation.GeneralizedEMRounds`).
- **splice (of laws).** The rows taking some rules' rows from one law and the rest from another. A splice of two
  subcritical laws need not be subcritical, so it can be the drawn rows of no share vector:
  `GeneralizedEMWitness.splice_not_subcritical`, `GeneralizedEMWitness.spliceRows` (`Witness.GeneralizedEMWitness`).
- **split–merge training (in shares).** Annotate (a refinement), run EM in shares on the fibre data from the refined
  shares, which lose no fit (every iterate's fit is at least the fit of the coarse shares), measure the spread of the
  copies, then forget the values by the merge back: exact when the visited copies agree, otherwise the closest pricing,
  its loss at most the spread. For the annotation by values, EM from the refined shares keeps the copies identical by
  symmetry; the caller breaks the symmetry (for instance with a share mixture of the refined shares and a share vector
  that treats the copies differently), and the fit clauses hold either way.
  `GrammarCoarsening.Refinement.le_arm_emLikelihood_emIterate` (`StructureChange.RefinementSplit`); see *refinement*,
  *fibre observation*, *uniform refinement, refined shares* under StructureChange and *merge back* below. Also appears
  as "split–merge", "latent annotation".
- **forgotten law, merge back.** The forgotten law of a gated closed share vector `m′` of a refinement is its law pushed
  forward along forgetting: measured, never installed; a probability law of finite mean size whose expected uses are the
  fibre totals of the fine expected uses (likewise the forgotten posterior given fibre data). The merge back is the
  M-step of `G`'s priced skeleton at the forgotten law `μ` (the share map at `μ`'s expected uses, base shares on the
  rules `μ` never visits), and that share vector is what is installed: gated closed, the closest pricing of `G` to `μ`
  in relative entropy, and exact when the copies the fine law visits agree (its law is then `μ`, its fit on the data the
  fine fit on the fibre data). `Skeleton.mStep`, `Skeleton.cutMStep` (`Estimation.ShareEM`);
  `Skeleton.arm_mStep_theory` (`Estimation.GeneralizedEMRounds`); `GrammarCoarsening.Refinement.forgotten_theory`,
  `GrammarCoarsening.Refinement.forgottenPosterior_theory`, `GrammarCoarsening.Refinement.mergeBack_closest`,
  `GrammarCoarsening.Refinement.mergeBack_exact` (`Estimation.MergeBack`). *No Lean definition* of its own. Also appears
  as "mergeBack", "forgotten".
- **spread of the copies, share mixture of the copies.** The spread of the copies is
  `Σ_{R′} v(R′)·KL(f_{R′} ‖ P_mb(·|φR′))`: the visits of the fine law at each copy times the divergence of the copy's
  forgotten row from the merge back's row at its rule. The merge back's divergence from the forgotten law is at most
  the spread, which is zero exactly when the visited copies agree; the spread exceeds that divergence by the mean
  divergence of the conditional laws given the forgotten derivation (`GrammarCoarsening.Refinement.mergeBack_spread_eq`). A share
  mixture of the copies' rows of shares (each copy's row summed over its productions lying over each production of
  `R`, rescaled to `n_R`, mixed at nonnegative weights summing to one over the copies of each rule) is a closed share
  vector of `G`, a share vector that prices safely when the fine shares are one, and when gated is never closer to the
  forgotten law than the merge back. `GrammarCoarsening.Refinement.mergeBack_spread`,
  `GrammarCoarsening.Refinement.copyMixture_theory` (`Estimation.MergeBack`); `Skeleton.treeLawVisitation`
  (`DerivationLaw.Divergence.TwoLawDivergence`); `SplitMergeWitness.split_merge_witness` (`Witness.SplitMergeWitness`:
  copies that disagree forget to no pricing; divergence in `(0.075, 0.076)`, spread in `(0.73, 0.74)`). Also appears
  as "spread", "copyMixture". Not the *uniform refinement* (`GrammarCoarsening.Coarsening.spreadRows`).
- **tempered counts, annealed round, tempered fit.** For observation data `(O_i, ω_i)` whose observations are the
  accepted sets of constraint automata, and an exponent `θ` above the abscissa of convergence of each forest (or
  `θ ≥ 0` where the constrained grammar has finitely many derivations), the *tempered counts* at a share vector `m`
  are the expected uses of each production under the escort of order `θ` of the posterior given `O_i` — a named law
  giving `τ ∈ O_i` the mass `P(τ)^θ / Σ_{σ ∈ O_i} P(σ)^θ`, priced at exactly one share vector of the preconditioned
  constrained grammar at each positive charge — read through the *counting bridge* at that share vector: per
  observation a flow-conserving count vector of root mass one at the start, and their `ω`-weighted sum a count
  vector that conserves flow and is anchored (in general not strictly positive: a production no parse uses counts
  `0`). They are measured and handed back as data, never installed. The *annealed round* is TARGET at the tempered
  counts (see *the share map*): the count-system shares `m⁺` there, a gated closed share vector priced by its
  support mask whose law has the tempered counts as its expected uses. The *tempered fit*, at `θ > 0`, is
  `L_θ(m) = (1/θ) Σ_i ω_i ln Σ_{τ ∈ O_i} P_m(τ)^θ` in `(−∞, +∞]` (`+∞` when a round lifts a forest's abscissa of
  convergence above `θ`, leaving a powered mass infinite); the annealed round from a share vector never lowers it,
  and at `θ = 1` the round is the plain round of *EM in shares* and `L_1` the logarithm of its fit. At
  `θ ≠ 1` a round can lower EM's own fit (`AnnealedRoundPlainFitWitness.annealedRound_lowers_emLikelihood`); from a gated
  closed start see `Skeleton.temperedRound_of_isGatedClosedShare` (`Estimation.AnnealedRound`). `Skeleton.TreeAutomaton.escortCopyUses`,
  `Skeleton.escortCountTable`, `Skeleton.TreeAutomaton.escort_counts_theory`,
  `Skeleton.TreeAutomaton.temperedCounts_theory` (`StructureChange.TemperedCounts`);
  `Skeleton.annealedRound_theory`, `Skeleton.mul_sum_log_sub_le_log_poweredMass_sub` (`Estimation.AnnealedRound`);
  `YieldAutomatonWitness.letter_tempered_theory` (`Witness.AnnealedRoundWitness`: the parses of `a` at `1/2` and
  `1/4`, powered mass `5/16` at `θ = 2`, tempered masses `4/5` and `1/5`). Also appears as "escort counts",
  "annealed EM", "deterministic annealing", "annealing free energy". Not the *temperature* family of the safe moves
  (`Skeleton.temperedShares`).
- **best parse, Viterbi round, best-parse fit.** The *best parse* of an observation that is the accepted set of a
  constraint automaton is the first derivation of the probability order on its constrained forest (see *posterior over
  the parses*): for every non-refused automaton, its accepted set finite or infinite, it exists and forgets to a
  member of the observation of positive mass that is most probable in it (another most probable member is not ruled
  out). It is handed back as data with its uses. The *Viterbi round* is TARGET at the `ω`-weighted uses of the best
  parses (see *the share map*): the share vector the plug-in estimator gives the corpus of the best parses (by
  definition the count-system shares at the corpus counts), read as a condition the caller submits, not as
  observations. From a share vector it is a gated closed share vector priced by its support mask, gives every chosen
  parse positive mass and admits a best parse of every observation; the *best-parse fit* `Σ_i ω_i ln max_{O_i} P_m` (a logarithm, as the tempered fit is)
  never falls across it. The Lean theorem is stated at any chosen `τ_i ∈ O_i` (the `τ_i` scored at `m` no higher than
  the new best parses at `m⁺`); the best parses are its reading. One round; nothing claimed about iterating.
  `Skeleton.TreeAutomaton.constrainedForest_bestParse` (`StructureChange.BestParse`);
  `Skeleton.ObservationData.viterbiRound_theory` (`Estimation.ViterbiRound`), stated at
  `Skeleton.Corpus.plugInEstimate` (`Estimation.ShareEstimators`). Also appears as "Viterbi", "hard EM", "max-parse
  fit".
- **share shrink, temperature.** Safe moves in shares: `(1 − λ) m + λ m⁰`, and the temperature family about a base.
  `Skeleton.shrinkToward`, `Skeleton.temperedShares` (`Estimation.ShareEstimators`). Not the *tempered
  counts*.
- **tuning.** Fitting the softmax logits so the solved charges meet a target (a solved-charge target), by least
  squares on the residual. `Skeleton.IsSolvedChargeTarget`, `Skeleton.solvedChargeObjective`
  (`Estimation.ShareTuning`).
- **count conditions, refusal certificate.** Linear bounds on expected uses; the share vector closest to the base
  meeting them, or multipliers and potentials proving them unmeetable. `Skeleton.MeetsCountConditions`,
  `Skeleton.IsRefusalCertificate` (`Estimation.CountConditions`).

## StructureChange — changes of skeleton

- **structure change.** A finite word in primitives (add, mask, graft, duplicate, merge, re-root), then
  preconditioning and the gate; the new grammar is charged by the family and re-solved. The Lean
  structure records what a change hands on, not the word: the origin of each new rule, the map of derivations, the
  charge, the shares, and the start values of the re-solve. `StructureChange` (`StructureChange.CarriedTriple`).
- **share policy.** How shares are handed on: KEEP (the change's keep rule), LAW (the share vector giving back the
  carried law), EQUAL, or GIVEN. `Skeleton.SharePolicy`, `Skeleton.handOn`, `Skeleton.lawShares`
  (`StructureChange.SharePolicy`).
- **carried charge.** A data charge is carried: each copy carries the charge of the production it comes from; a
  component-supplied family re-bases instead. `GrammarCoarsening.Coarsening.carriedCharge`
  (`StructureChange.CarriedTriple`).
- **record, round trip.** The least data the inverse needs beyond the new grammar; a round trip is the change then its
  inverse at a pair of share policies, with the shares handed back equal to the original ones along the isomorphism
  (that return is part of the definition; under a naming-invariant family, on an admissible grammar,
  `Skeleton.RecordedChange.roundTrip_pricing` then returns the solved charges and the pricing output).
  `Skeleton.RecordedChange`, `Skeleton.RecordedChange.RoundTrip` (`StructureChange.RecordedChange`);
  `ChangeRecord.RuleRecord` (`StructureChange.ChangeRecord`).
- **lift.** Adding one production per block (a connected fragment of a derivation) at its root rule, rewriting to the
  block's frontier. `BlockLift.liftGraph`, `BlockLift.Fragment`, `BlockLift.blockProduction`
  (`StructureChange.BlockLift`).
- **merge.** The bisimulation quotient identifying rules whose productions agree up to the relabelling; the coarsest
  merge is the greatest such: the greatest equivalence keeping the start alone in which related rules are *twins*
  (their productions pair one for one with equal surcharges and equal class profiles; in standard terms, a counting
  bisimulation). The Lean `Merge` is wider: it asks only that the productions of the merged rules together cover those
  of their image, and `Merge.IsBisimulation` that each rule's productions map one to one onto them
  (`StructureChange.Merge`). `Skeleton.coarsestMerge` (`StructureChange.CoarsestMerge`);
  `Skeleton.le_coarsestMerge_of_twins` (`StructureChange.CoarsestMergeUniversal`). Inverse: duplication.
- **duplication, split.** Replacing a rule by copies with an occurrence assignment; a split is a duplication whose
  copy at an occurrence is read off a feature of that occurrence (its production and its place there).
  `Skeleton.duplicate`, `Skeleton.split` (`StructureChange.Duplication`). A rule other than the start copied whole is
  a *refinement* (below): `Skeleton.duplicationRefinement` (`StructureChange.Refinement`).
- **refinement, forgetting map, copies, fibre.** A refinement of `G` (start `s`) is a grammar `G′` (start `s′`) with a
  coarsening onto `G`: rules onto rules, the productions of each rule `R′` onto those of its image, references matched
  bijectively along the rule map, and `s′` the only rule over `s`. The rules over `R` are its copies. Forgetting
  relabels a derivation of `G′` from `s′` node by node into one of `G` from `s` of the same shape; it is onto and keeps
  the node count. The fibre of a derivation `τ` is the set of fine derivations forgotten to `τ`: nonempty, disjoint for
  distinct `τ`. The annotation by values (every rule given values from a finite nonempty set, the start a single one)
  and a rule other than the start copied whole are refinements, and so is forgetting only some of the values
  (`ReplicatingAnnotation.mapValuesRefinement`). `GrammarCoarsening.Refinement`, `GrammarCoarsening.Refinement.forgetDerivation`,
  `GrammarCoarsening.Refinement.fiber`, `GrammarCoarsening.Refinement.forgetDerivation_surjective`,
  `GrammarCoarsening.Refinement.nodeCount_forgetDerivation`, `ReplicatingAnnotation.eraseRefinement`,
  `Skeleton.duplicationRefinement` (`StructureChange.Refinement`); the arrow underneath,
  `GrammarCoarsening.Coarsening`, `GrammarCoarsening.Coarsening.forget` (`Skeleton.GrammarCoarsening`). Also
  appears as "coarsening", "forget", "fiber". Not the drawing layer's *forgetting* (below), which drops a root and
  labels from a drawn derivation.
- **fibre observation, fibre data.** The fibre observation of a partial observation `O` of `G` is its preimage under
  forgetting, a partial observation of the refinement (a completely seen derivation's is its fibre); fibre data are the
  fibre observations of observation data, with the same provenance weights. EM in shares on a refinement runs on them (a
  treebank tree read with latent values is the fibre observation of one derivation).
  `GrammarCoarsening.Refinement.fiberObservation`, `GrammarCoarsening.Refinement.fiberData`
  (`StructureChange.Refinement`). Also appears as "fiberObservation", "fiberData".
- **forgotten row, copies that agree.** For rows `P′` of a refinement, the forgotten row at a copy `R′` of `R` (its
  fibre totals) sums `P′(·|R′)` over the productions of `R′` lying over each production of `R`; the copies agree at `R`
  when every copy of `R` has the same forgotten row, which is then the forgotten row of `R`. For a proper subcritical
  fine law whose copies agree, the forgotten rows are proper and subcritical and forgetting carries the fine law onto
  theirs, the fibre of `τ` having mass `Π_{u∈τ} f(p_u|R_u)`; the same for the re-priced output of a gated closed share
  vector of the refinement, on either arm. At the charge carried along forgetting, copies given the same row of shares
  agree: the annotation by values on either arm, a rule copied whole on the full arm.
  `GrammarCoarsening.Coarsening.fiberTotal`, `GrammarCoarsening.Coarsening.forgetRows`,
  `GrammarCoarsening.Coarsening.AgreesAt` (`StructureChange.ForgetShares`);
  `GrammarCoarsening.Refinement.forgetRows_law`, `GrammarCoarsening.Refinement.forgetRows_repricedOutput_law`
  (`StructureChange.RefinementForgetting`); `ReplicatingAnnotation.agreesAt_repricedOutput_of_row_eq`,
  `Skeleton.agreesAt_duplicate_repricedOutput` (`StructureChange.RefinementCarriedCharge`). Also appears as "fiber
  total", "forgotten rows", "copies agree".
- **uniform refinement, refined shares.** The uniform refinement of rows `Q` of `G` gives every production of a copy
  `R′` over `p` the mass `Q(p|R)/k`, `k` the number of productions of `R′` over `p`: positive exactly where `Q` is,
  proper with `Q`, subcritical exactly when `Q` is, its copies agreeing with forgotten rows `Q`. It names a target law;
  nothing installs it. The refined shares of a gated closed share vector `m` of an admissible `G` are the one gated
  closed share vector of an admissible refinement (at any charge of it, either arm of each) whose re-priced output is
  the uniform refinement of `m`'s, a share vector when `m` is. Their law gives every fibre observation the mass `m`'s
  law gives the observation, so they are fed by the fibre data exactly when `m` is fed by the data, with equal fits: a
  split loses no fit, and the best fit over the share vectors of the refinement is never below that over `G`. At the
  carried charge the refined shares are `m_p·n_{R′}/(n_R·k)`, *the refined shares at the carried charge* (on the full
  arm along any coarsening with onto production maps; on either arm for the annotation by values).
  `GrammarCoarsening.Coarsening.spreadRows` (`StructureChange.ChangeShares`);
  `GrammarCoarsening.Refinement.spreadRows_theory` (`StructureChange.Refinement`);
  `GrammarCoarsening.Refinement.refinedShares_theory`, `GrammarCoarsening.Refinement.sSup_arm_emLikelihood_le`,
  `GrammarCoarsening.Coarsening.repricedOutput_tiedShareLift` (`StructureChange.RefinementSplit`);
  `GrammarCoarsening.Coarsening.tiedShareLift` (`StructureChange.CarriedTriple`);
  `ReplicatingAnnotation.tiedShareLift_theory` (`StructureChange.RefinementCarriedCharge`). Also appears as "spread
  rows", "tied share lift", "tied refinement", "msharp". Not the *spread of the copies*.
- **unmask.** Restores the productions a mask recorded, `ChangeRecord.unmask`; when the mask also orphaned rules,
  `ChangeRecord.reinstate` puts the rules back first (`StructureChange.ChangeRecord`).
- **constraint automaton, constraint.** Deterministic by definition: a constraint automaton is a bottom-up finite tree
  automaton over productions, giving a state for every production and tuple of states on its references; a derivation
  is accepted when its root state is accepting. The constraint is the skeleton conditioned on acceptance (CONSTRAIN),
  installed at its conditional shares. `Skeleton.TreeAutomaton`, `Skeleton.TreeAutomaton.evalState`,
  `Skeleton.TreeAutomaton.IsAcceptedBy`, `Skeleton.TreeAutomaton.constrainedGrammar` (`StructureChange.GrammarOps`).
  Determinism loses no condition: a nondeterministic bottom-up automaton (a kept set of the state synchroniser with
  accepting states, accepting where an accepting state carries a run) is checked by its **subset automaton**, a
  constraint automaton on the sets of states that evaluates every derivation to the set of states carrying a run
  (`2^|Q|` states, not minimised). `Skeleton.subsetAutomaton`, `Skeleton.evalState_subsetAutomaton`,
  `Skeleton.isAcceptedBy_subsetAutomaton_iff`, `Skeleton.subsetAutomaton_theory`
  (`StructureChange.AutomatonDeterminisation`). Also appears as "tree automaton", "determinisation", "subset
  construction".
- **product.** Two skeletons synchronised along pairs of productions; the step charges add.
  `Skeleton.Synchronization`, `Skeleton.Synchronization.product` (`StructureChange.GrammarProduct`).
  Also appears as "Synchronised".
- **synchroniser, synchronised grammar.** A synchroniser of `G` over a finite state set `Q` gives, at every copy
  `⟨R, q⟩` and every production `p` of `R`, a finite set of labels, each naming a state at every reference of `p` and
  carrying a nonnegative surcharge; the synchronised skeleton has the copies as rules and one production `⟨p, l⟩` per
  label. The synchronised grammar at a kept set and a start copy is the masked skeleton restricted to its productive
  part from that copy. CONSTRAIN's state grammar and the depth limits are kept sets of one synchroniser, the state
  synchroniser. `Skeleton.Synchronizer`, `Skeleton.Synchronizer.Label`, `Skeleton.Synchronizer.graph`,
  `Skeleton.Synchronizer.atStart` (`StructureChange.Synchronized`); `Skeleton.stateSynchronizer`
  (`StructureChange.SynchronizedState`). Also appears as "synchronizer", "Synchronized". Not the synchronisation of
  two skeletons (see *product*).
- **kept set.** A set of productions kept by a mask; for a synchroniser, a set of its labelled productions.
  `Skeleton.IsKeptSet` (`Skeleton.Masks`); a synchroniser's kept set is the argument of
  `Skeleton.Synchronizer.atStart`.
- **run (of a synchroniser).** On a derivation `τ` of `G` from `R`, from a state `q`: a kept label at every node,
  at the root one of `⟨R, q⟩`, at each child one of the copy its parent's label names there. The derivations of
  the synchronised grammar are the derivations of `G` with a run; runs are unique when every production keeps at
  most one label at every copy. `Skeleton.Synchronizer.Run`, `Skeleton.Synchronizer.runEquiv_theory`,
  `Skeleton.Synchronizer.run_subsingleton` (`StructureChange.Synchronized`). Not a *run on a window*.
- **unique runs, kept-label table.** A kept set has unique runs from a start copy `⟨s, q₀⟩` when every derivation
  from `s` has at most one run from `q₀`. Then, on an admissible grammar at a share vector with the start copy
  unrefused, forgetting the labels maps the synchronised grammar's derivations onto the event "admits a run", and
  the named law of the pricing carried to the kept productions is the law given that event: proper, strictly
  positive, subcritical, priced at exactly one share vector at every positive charge, with the expected count of a
  production the sum of its copies' expected uses. The kept-label table (at `⟨R, q⟩` and `⟨p, c⟩`, the row value
  of `p` times the number of kept labels naming `c`), completed by the point start law at `q₀`, meets the
  labelled-copy door, and its draw law is the same conditional law. CONSTRAIN state by state and the two depth masks
  are instances; so is the span form. `Skeleton.Synchronizer.uniqueRun_conditional_theory`,
  `Skeleton.transitionMask_uniqueRun_theory`, `Skeleton.depthMask_uniqueRun_theory`
  (`StructureChange.UniqueRunConditional`); `Skeleton.Synchronizer.keptLabelTable`,
  `Skeleton.Synchronizer.keptLabelRootTable`, `LabeledCopy.pointStartLaw`,
  `Skeleton.Synchronizer.uniqueRun_drawLaw_theory` (`StructureChange.UniqueRunDrawLaw`).
- **finite automaton on the tokens.** A deterministic finite automaton on the tokens: a state type `K`, a start, a
  step per state and token, accepting states. Bridged to mathlib's `DFA`: the languages of these automata on a
  finite state type are exactly the regular languages. `TokenChecker`, `TokenChecker.Accepts`, `TokenChecker.toDFA`,
  `TokenChecker.exists_tokenChecker_of_isRegular` (`StructureChange.YieldAutomaton`). Also appears as "DFA",
  "token checker".
- **effect (of a token word).** The map `K → K` that runs a finite automaton on the tokens over the word from each
  state: "what the word does to the automaton". The empty word's effect is the identity, and a concatenation's is the
  composition of the effects, the first word acting first. `TokenChecker.effect`, `TokenChecker.effect_append`
  (`StructureChange.YieldAutomaton`).
- **yield automaton, reachable effects.** The constraint automaton of a finite automaton on the tokens whose states
  are the maps `K → K`: at a production its transition is the effect of the body with each reference replaced by the
  child's state there (`TokenChecker.bodyEffect`), and it accepts the maps sending the start into the accepting
  states. It evaluates every derivation to the effect of its ordered yield and accepts exactly the derivations whose
  yield the automaton on the tokens accepts. Its reachable effects are the effects of the yields of the grammar's
  derivations; at most `|K|^|K|`, and an automaton on the tokens exists that needs them all.
  `TokenChecker.yieldAutomaton`, `TokenChecker.reachableEffects`, `TokenChecker.evalState_yieldAutomaton`,
  `TokenChecker.isAcceptedBy_yieldAutomaton_iff_accepts` (`StructureChange.YieldAutomaton`);
  `TokenChecker.ncard_reachableEffects_le` (`StructureChange.YieldAutomatonBounds`);
  `YieldAutomatonWitness.fullChecker_reachableEffects_theory` (`Witness.YieldAutomatonWitness`).
- **sentence automaton, prefix automaton, token-length window automaton.** The finite automata on the tokens of the
  commonest conditions on the words. The sentence automaton of `𝐰 = t₁ … tₙ` has the positions `0, …, n` and a dead
  state, accepts exactly `𝐰`, and its yield automaton's accepted set is the string observation of `𝐰` (the derivations
  yielding it, `Skeleton.BodyAssignment.stringObs`, `Estimation.ProductionBodies`); at most `n(n + 1)/2 + 2` reachable
  effects, whatever repeats. The prefix automaton of `u` accepts the words beginning with `u`. The token-length window
  automaton `[a, b]` counts tokens, saturated at `b + 1`, and accepts the words of length in `[a, b]`; at most `b + 2`
  reachable effects. It counts tokens, not the size of a derivation. `TokenChecker.sentenceChecker`,
  `TokenChecker.prefixChecker`, `TokenChecker.tokenWindowChecker`, `TokenChecker.sentenceChecker_accepts_iff`,
  `TokenChecker.prefixChecker_accepts_iff`, `TokenChecker.tokenWindowChecker_accepts_iff`,
  `TokenChecker.setOf_isAcceptedBy_sentenceChecker_eq_stringObs` (`StructureChange.YieldAutomatonInstances`);
  `TokenChecker.ncard_reachableEffects_sentenceChecker_le`, `TokenChecker.ncard_reachableEffects_prefixChecker_le`,
  `TokenChecker.ncard_reachableEffects_tokenWindowChecker_le` (`StructureChange.YieldAutomatonBounds`). The product of
  two such automata runs both on pairs of states and accepts when both do: `TokenChecker.prod`
  (`StructureChange.YieldAutomatonProduct`). Also appears as "sentence checker", "prefix checker", "window checker".
- **condition on the words.** A condition on the ordered yield of a derivation. A regular one is the language of a
  finite automaton on the tokens, read by its yield automaton, so CONSTRAIN, the conditional share vector, the
  conditional draw law, the conditioning cost, the product and the window on the size (the number of derivation nodes)
  apply to it verbatim: for a sentence, CONSTRAIN is refused exactly when the sentence is not in the language, the
  conditional draw law is the posterior over its parses, and the conditioning cost is its surprisal `−ln P(𝐰)`.
  `TokenChecker.isConstrainRefused_yieldAutomaton_iff`, `TokenChecker.isConstrainRefused_sentenceChecker_iff`,
  `TokenChecker.sentenceChecker_stringObs_theory`, `TokenChecker.yieldAutomaton_conditional_law_theory`,
  `TokenChecker.yieldAutomaton_conditional_drawLaw_theory`, `TokenChecker.sentenceChecker_conditional_drawLaw_theory`,
  `TokenChecker.yieldAutomaton_conditioning_cost_theory`, `TokenChecker.stringObs_conditioning_cost_theory`,
  `TokenChecker.yieldAutomaton_prod_theory`, `TokenChecker.yieldAutomaton_prod_structure_theory`,
  `TokenChecker.yieldAutomaton_window_theory` (`StructureChange.YieldConditioning`). A condition on spans ("this
  subtree sits at words `i..j`") is not a condition on the yield; for a sentence it is read on the *span form*
  (below).
- **pair-label kept set.** The kept set of the state synchroniser over pairs of states of a finite automaton on the
  tokens whose copy `⟨R, (k, q)⟩` stands for "a subtree of `R` taking the automaton from `k` to `q`": a label (a pair
  at every reference) is kept when the pairs chain along the body, tokens stepping the automaton. A derivation has a
  run from `(k, q)` exactly when the automaton reading its yield from `k` ends at `q`, and at most one run at any kept
  set inside it. No new synchroniser: it is a kept set of `Skeleton.stateSynchronizer`. `TokenChecker.pairLabelMask`,
  `TokenChecker.ChainsAlong`, `TokenChecker.run_pairLabelMask_nonempty_iff`,
  `TokenChecker.run_pairLabelMask_subsingleton`, `TokenChecker.run_pairLabelMask_start_theory`
  (`StructureChange.PairLabelSynchronizer`). Also appears as "pair label".
- **span form.** The pair-label kept set of a sentence automaton: its copies at positions `(i, j)` are the items "`R`
  spells the words `i + 1, …, j`", its kept labels the splits of `i, …, j` along a body. A derivation has a run from
  `(0, |w|)` exactly when its yield is the sentence, the run is unique, and each rule has at most `(|w| + 1)²` copies
  among those the start copy keeps.
  `TokenChecker.spanForm`, `TokenChecker.SpanKept`, `TokenChecker.run_spanForm_nonempty_iff`,
  `TokenChecker.run_spanForm_start_nonempty_iff`, `TokenChecker.run_spanForm_subsingleton`,
  `TokenChecker.card_copies_le_sq_of_subset_spanForm` (`StructureChange.PairLabelSynchronizer`). What it prices is the
  *posterior over the parses*: on an admissible grammar at a share vector it is unrefused exactly when `w` is in the
  language, and then the named law of the carried pricing gives a derivation forgetting to the parse `τ` the mass
  `P(τ)/P(O_w)`, is the draw law of its kept-label table on the rooted labelled copy, and shares one derivation set
  with CONSTRAIN by the sentence automaton (see *unique runs*). `TokenChecker.SpanState`,
  `TokenChecker.pairLabelMask_runs_theory`, `TokenChecker.pairLabelMask_event_theory`,
  `TokenChecker.spanForm_sentence_theory` (`StructureChange.SpanFormConditional`). Also appears as "CKY items", "span
  chart", "span grammar".
- **marked constituents.** Marks `(a, b)` bracketing the words `a + 1, …, b`; the marked span form empties the kept
  set at every copy whose span crosses a mark. A derivation has a run from `(0, |w|)`
  exactly when it yields the sentence and every node's span respects the marks; runs stay unique.
  `TokenChecker.markedSpanForm`, `TokenChecker.SpanCrosses`, `TokenChecker.CrossesMark`, `TokenChecker.RespectsMarks`,
  `TokenChecker.run_markedSpanForm_nonempty_iff`, `TokenChecker.run_markedSpanForm_subsingleton`
  (`StructureChange.PairLabelSynchronizer`); `TokenChecker.markedSpanForm_theory`
  (`StructureChange.SpanFormConditional`). Where a constituent sits: under the posterior over the parses respecting
  the marks, the expected number of `R`-constituents on the words `i + 1, …, j` is the expected visits of the copy
  `(R, i, j)`, a pricing output of the span grammar (the drawn visitation at the share vector the chart reads off
  the named law); an expected count, not claimed as a probability, since a parse may put two `R`-nodes on one span.
  `TokenChecker.markedSpanForm_position_theory`, `TokenChecker.FollowsSpanRecursion`,
  `TokenChecker.nodeSpanCountFrom`, `Skeleton.Synchronizer.runCharge` (`StructureChange.SpanFormConstituents`);
  `SpanFormWitness.witness_theory` (`Witness.SpanFormWitness`). Also appears as "partial bracketing".
- **posterior over the parses, parsing by theorem.** For a sentence `w` in the language, the law of the pricing given
  the parses of `w`: forgetting is a bijection from the derivations of the constrained grammar of `w` onto the parses,
  and each parse `τ` gets `P(τ)/P_m(w)`; recognition is CONSTRAIN not refused; the surprisal is the posterior's
  relative entropy (see *code length, surprisal, perplexity*); the token-window law, a viable prefix's completions (a
  prefix is viable exactly when some yield begins with it) and the next-token odds (a ratio of acceptance masses) are
  read the same way. For any constraint automaton with a nonempty accepted set, the posterior's derivations are
  enumerated in the canonical order and in the probability order with a certificate for the `k` best; the escort of
  the posterior, above its **abscissa of convergence** (the posterior's discovery exponent, at most the base's) or at
  every `θ ≥ 0` on a finite forest, and the geometric mixture of two posteriors are each priced at one share vector of
  the constrained grammar and commute with conditioning (the escort above the base's abscissa of convergence); the
  arithmetic average of two posteriors is in general no pricing. The escort's expected uses, read through the counting
  bridge, are the *tempered counts*, and the first derivation of the probability order is the *best parse*.
  `TokenChecker.sentenceChecker_parses_theory`, `TokenChecker.tokenWindowChecker_drawLaw_theory`,
  `TokenChecker.prefixChecker_completion_theory`, `TokenChecker.prefixChecker_nextToken_theory`
  (`StructureChange.SentenceParsing`); `Skeleton.TreeAutomaton.prob_conditionalRows_eq_div`,
  `Skeleton.TreeAutomaton.constrainedForest_enumeration_theory` (`StructureChange.PosteriorForest`);
  `Skeleton.TreeAutomaton.posteriorAverage_not_singleton_eq_prob` (`StructureChange.PosteriorAverageMasses`);
  `Skeleton.TreeAutomaton.constrainedGrammar_escort_theory`,
  `Skeleton.TreeAutomaton.constrainedGrammar_geometricMixture_theory` (`StructureChange.ForestTempering`);
  `YieldAutomatonWitness.letter_posterior_theory` (`Witness.SentenceParsingWitness`). Also appears as "posterior", "k
  best", "tempering".
- **image law, image exponent, bounded fibres.** Reading draws through a map of the derivations (the yield, a coarser
  label) is drawing from the image law, whose mass at `y` is that of the fibre over `y`. The exponent of a law on a
  countable set is the infimum of the orders at which its powered sum is finite (Karlin's occupancy exponent). At
  drawn rows the image exponent, that of the image law, is at most the discovery exponent, and equals it when the
  fibres are bounded: at most `K` points of positive mass share an image (in standard terms, bounded ambiguity). The
  string exponent is the image exponent of the yield; it can be strictly below the discovery exponent. At drawn rows,
  under a map that keeps the size (`Skeleton.IsSizeKeeping`, `StructureChange.YieldImageStrata`), the image pressure
  is at most the pressure at orders in `(0, 1]` and at least it from order one.
  `ProbabilityTheory.Occupancy.lawExponent`, `ProbabilityTheory.Occupancy.BoundedFibers`
  (`Classical.Probability.LawExponent`);
  `ImageDiscovery.lawExponent_map_le_discoveryExponent`, `ImageDiscovery.lawExponent_map_eq_discoveryExponent`
  (`StructureChange.ImageDiscovery`); `Skeleton.lawPressure_map_le_pressure`, `Skeleton.pressure_le_lawPressure_map`
  (`StructureChange.ImagePressure`); `StringExponentGap.string_exponent_gap_witness`
  (`Witness.StringExponentGapWitness`).
- **unambiguous, unambiguous on the support.** Bodies are unambiguous from `s` when the yield is injective on the
  derivations from `s` (every word has at most one parse), unambiguous on a set when it is injective there, as on
  the support of a law. The string entropy of a priced law equals its derivation entropy exactly when the bodies are
  unambiguous on its support; under unambiguous bodies, strings identify the shares on the rules visited with
  positive probability. `Skeleton.BodyAssignment.Unambiguous`, `Skeleton.BodyAssignment.UnambiguousOn`,
  `Skeleton.BodyAssignment.unambiguous_iff_parseCount_le_one` (`StructureChange.YieldImages`);
  `Skeleton.BodyAssignment.tsum_negMulLog_stringObs_eq_iff`, `Skeleton.BodyAssignment.shareLaw_stringObs_eq_iff`
  (`StructureChange.YieldInformation`); injectivity on the support alone does not identify the shares
  (`ParsePosteriorWitness.support_injective_not_identified`, `Witness.ParsePosteriorWitness`).
- **parse count, parse forest, yield-neutral cycle.** The parse count of a word is the number of derivations from `s`
  yielding it, in `ℕ∞` (in standard terms its degree of ambiguity); its parse forest is the constrained grammar of the
  sentence's yield automaton, productive part, preconditioned; for a word in the language of a grammar its derivations
  are as many as the parses. A rule lies on a yield-neutral cycle when it returns to itself along productions that
  carry no token and whose other references all derive the empty word (in standard terms, a derivation `R ⇒⁺ R`, which a cycle-free grammar excludes).
  A word has finitely many parses exactly when no rule a parse of it visits lies on a yield-neutral cycle.
  `Skeleton.BodyAssignment.parseCount`, `Skeleton.BodyAssignment.parseForest`,
  `Skeleton.BodyAssignment.YieldNeutralStep`, `Skeleton.BodyAssignment.OnYieldNeutralCycle`
  (`StructureChange.YieldImages`); `Skeleton.BodyAssignment.parseCount_ne_top_iff`,
  `Skeleton.BodyAssignment.parseCount_ne_top_iff_isAcyclicBelow` (`StructureChange.YieldParseCount`);
  `YieldAutomatonWitness.cycle_parseCount_theory` (`Witness.ParseCountWitness`).
- **emphasis, re-charge.** Every positive charge is `γ·e^h` for exactly one real `h`; the emphasis of a change is
  the log ratio of new to old charge at corresponding productions. `ProdCorrespondence.emphasis`,
  `ProdCorrespondence.rechargeEmphasis` (`StructureChange.ChangeEmphasis`).

## The drawing layer — draw laws on the labelled copy (StructureChange, Sweep)

- **pricing layer.** Every grammar, charge, share vector and law the library builds, installs, carries through a
  structure change or estimates; probabilities there are only the pricing output. *No Lean declaration*.
- **drawing layer.** Producing derivations of the caller's grammar from a pricing output by drawing from a draw
  law; it builds no grammar, installs no shares and edits no law. *No Lean declaration*; its objects are below,
  and its instances are the ramp's stage law, Laps' forced law, the law given acceptance, the reach-label law,
  the quota law and the regular mixture.
- **rooted labelled copy.** The replicating duplication of `G` by finite nonempty label sets `Φ R` (every rule
  copied once per label, every production once per label tuple on its children), with a fresh root carrying, for every
  label `a` of the start, one production at cost `0` towards the copy `⟨s, a⟩`; the start law is not part of the copy.
  `LabeledCopy.rootedCopy` (`StructureChange.LabeledCopy`). Also appears as "rooted
  copy"; labels appear as "values" in identifiers and docstrings. One copy `⟨R, a⟩` is a rule of it, not the
  whole grammar. The copies are one copy: with an automaton's states as labels it is the state synchroniser's
  skeleton under a fresh root, so the drawing layer's copy and the pricing layer's synchronised copy are one object,
  differing only in what is done with the table (drawn from and forgotten, or installed). The live part of an
  automaton's conditional table at the factor `1` is isomorphic to the preconditioned constrained grammar, and the
  door share vector at the read charge is CONSTRAIN's conditional share vector read through it; the live part of
  the stage table is the counter skeleton (the door share vector is the counter skeleton's); the live part of
  Laps' forced table agrees with the decorated skeleton copy by copy below the root (the door share vector is the
  decorated skeleton's share vector there). `LabeledCopy.rootedCopy_eq_stateSynchronizer_addStart`,
  `Skeleton.TreeAutomaton.supportCopySkeletonIso`, `Skeleton.TreeAutomaton.liveRows_conditionalTable_eq`,
  `Skeleton.TreeAutomaton.conditional_liveRows_skeletonIso` (`StructureChange.LabeledCopyIdentification`);
  `Skeleton.stage_liveRows_skeletonIso` (`Sweep.Ramp.CounterSkeletonIdentification`);
  `Laps.DecoratedSkeleton.skeletonSupportAgreement`, `Laps.DecoratedSkeleton.forced_liveRows_reachAgreement`
  (`Sweep.Laps.ForcedIdentification`).
- **start law.** A law `π` on the labels of the start (`π ≥ 0`, summing to one): the root row of a weight table
  on the labelled copy. For a tree automaton `Skeleton.TreeAutomaton.startLaw`
  (`StructureChange.AutomatonDrawTables`); for Laps `Laps.DecoratedSkeleton.startLaw`
  (`Sweep.Laps.DecoratedLaw`).
- **weight table on the labelled copy.** A nonnegative weight table (in the weighted-grammar sense) on the rooted
  labelled copy whose root row is the start law. `LabeledCopy.IsWeightTableOn`; a table on the replicating
  duplication completed at the root by `π`, `LabeledCopy.rootTable` (`StructureChange.LabeledCopy`).
- **live part.** The part of a weight table's support (its productions of positive weight) that the root reaches through
  productions whose every child can finish within the support, formed when the root itself can finish there;
  preconditioned at the root, and the table is positive on every production it keeps. `LabeledCopy.livePart`,
  `LabeledCopy.liveStart`, `LabeledCopy.liveTable`, `LabeledCopy.liveRows` (`StructureChange.LabeledCopy`).
- **forgetting.** Dropping the root and the labels of a derivation of the labelled copy: every copy goes to its
  rule and every copied production to its production; many-to-one, and the image has one node fewer.
  `LabeledCopy.forget`, `LabeledCopy.liveForget`, `LabeledCopy.nodeCount_forget`
  (`StructureChange.LabeledCopy`). Not the structure change that forgets values, which installs shares, nor the
  forgetting map of a *refinement* (StructureChange), along which laws are measured.
- **draw law.** The image under forgetting of a weight table's named law on its live part
  (`LabeledCopy.liveRows`, the named rows), from the root: what the drawing layer draws from.
  `LabeledCopy.drawLaw` (`StructureChange.LabeledCopy`); its theory `LabeledCopy.drawLaw_theory`
  (`StructureChange.LabeledCopyDoor`); instances `Skeleton.stage_drawLaw_theory`
  (`Sweep.Ramp.StageDrawLaw`), `Laps.DecoratedSkeleton.forced_drawLaw_theory` (`Sweep.Laps.ForcedDrawLaw`),
  `Skeleton.TreeAutomaton.conditional_drawLaw_theory` (`StructureChange.AutomatonDrawLaws`),
  `LabeledCopy.reach_drawLaw_theory` (`StructureChange.ReachLabelLaw`), `LabeledCopy.quota_drawLaw_theory`
  (`StructureChange.QuotaLaw`), `Skeleton.TreeAutomaton.regularMixture_theory`
  (`StructureChange.RegularMixtureTheory`), `Skeleton.Synchronizer.uniqueRun_drawLaw_theory`
  (`StructureChange.UniqueRunDrawLaw`). Not the cut law (see *priced law, cut law*).
- **labelled-copy door.** *The chart* of Pricing read on the live part: when the live part is formed and the table's
  size-weighted total, read there, is finite at the root, the table's named law on the live part is proper, strictly
  positive and subcritical, and at every positive charge exactly one share vector prices to it. For a weight table of
  nonzero tree total and finite size-weighted total at the root, the draw law is a probability law on the derivations
  from the start with an explicit mass and finite expected size. `LabeledCopy.door_liveRows`,
  `LabeledCopy.drawLaw_theory` (`StructureChange.LabeledCopyDoor`); its entry conditions
  `LabeledCopy.liveConditions_rootTable` (`StructureChange.LabeledCopyMixture`). Always qualified: a bare "door" names
  nothing (the entry for a safe law is *the chart*, Pricing).
- **door share vector.** The one share vector the labelled-copy door names for a draw law at a charge of the live
  part. A theorem's object, never formed: no draw reads it. *No Lean definition*: it is the `∃!` of
  `LabeledCopy.door_liveRows`. Not a computed certificate.
- **reach label, budget.** For a target rule `R₀` and a budget `K`, the labels `pending k` (`1 ≤ k ≤ K`) and
  `done`, each counting the budget left. A copy labelled `pending k` of a rule other than `R₀` from which `R₀` is
  reachable through a child carries the *reach row*: the law's row restricted to the productions with such a
  child, renormalised, with one such child occurrence, chosen uniformly, labelled `pending (k − 1)` (`done` at
  `k = 1`) and every other child `done`; every other copy carries the law's row with every child `done`. The
  start is labelled `pending K` when `K ≥ 1` and `s ≠ R₀`. `LabeledCopy.ReachLabel`, `LabeledCopy.reachRow`,
  `LabeledCopy.reachTable`, `LabeledCopy.reachStartLaw` (`StructureChange.DrawLawInstances`).
- **reach-label law.** The draw law of the reach rows with the point mass at the start label as start law. At the
  pricing output of an admissible grammar it is a probability law of finite expected size, equal to the pricing
  output's law at budget `0`, under which `R₀` occurs at least as often as under the pricing output; it is not
  the law given that `R₀` occurs (a witness at budget two). `LabeledCopy.reachLaw`
  (`StructureChange.DrawLawInstances`); `LabeledCopy.reach_drawLaw_theory`, `LabeledCopy.reachLaw_zero`,
  `LabeledCopy.reachLaw_occurs_ge` (`StructureChange.ReachLabelLaw`);
  `ReachLabelWitness.reachLaw_two_ne_cond_occurrence` (`Witness.ReachLabelWitness`). Written `P^{R₀,K}`.
- **production-counter window.** The tree automaton whose state is the number of uses of a production `p₀` in
  the subtree, capped at `J` (the state `J` reads "at least `J`"), accepting the counts in `[a, b]`; the law
  given the window is the conditional draw law of a tree automaton read at it. `Skeleton.productionCounter`,
  `Skeleton.productionWindow` (`StructureChange.DrawLawInstances`).
- **height window.** The height automaton of bound `b` accepting the heights `a, …, b`; as for the
  production-counter window, the law given the window is the conditional draw law of the automaton. `Skeleton.heightWindow` (`StructureChange.DrawLawInstances`).
- **quota law, quota factor.** For a frontier `J ≥ 1` and quotas `q` on the size classes `1, …, J` (nonnegative,
  summing to one, positive only on classes of positive base mass), the quota law is the draw law of the node
  counter's conditional table with `q` as start law; the quota factor is the class factor `q_k / P_𝒜(s, k)`
  (`0` off the classes and on a class of zero base mass). At the pricing output of an admissible grammar the
  quota law is the law of the quota factor on the truncated sizes, gives each class its quota, keeps the odds
  within a class, and has divergence `Σ q·log(q / P_𝒜)` from the pricing output. `LabeledCopy.quotaLaw`,
  `LabeledCopy.quotaFactor`, `LabeledCopy.quotaRootTable` (`StructureChange.DrawLawInstances`);
  `LabeledCopy.quota_drawLaw_theory` (`StructureChange.QuotaLaw`). Also appears as "quota start law".
- **regular mixture (at a factor).** For a tree automaton `𝒜` and a factor `w` on its states, the draw law of
  `𝒜`'s conditional table with the start law at the factor `w`. For `𝒜` not refused at the start and `w > 0` on
  the accepting states, at a proper, strictly positive, subcritical law: a probability
  law of finite expected size giving a derivation evaluating to the accepting state `q` the mass `w(q)·P(τ)/N`,
  `N = Σ_{q' accepting} P_𝒜(s, q')·w(q')`, and a rejected one none. The stage law (at a class factor), the
  quota law (at the quota factor) and the law given acceptance (at the factor `1`) are regular mixtures.
  `Skeleton.TreeAutomaton.regularMixture`, `Skeleton.TreeAutomaton.startLaw`
  (`StructureChange.DrawLawReadings`); `Skeleton.TreeAutomaton.regularMixture_theory`,
  `Skeleton.TreeAutomaton.regularMixture_theory_chart` (`StructureChange.RegularMixtureTheory`);
  `Skeleton.stage_regularMixture`, `LabeledCopy.quota_regularMixture`,
  `Skeleton.TreeAutomaton.cond_regularMixture` (`StructureChange.RegularMixture`).
- **coverage automaton, coverage conditioning.** The coverage automaton of a rule `R₀` reads whether `R₀` occurs
  in a derivation (states `Bool`, accepting `true`); that of a finite set of rules reads whether every rule of
  the set occurs. Acceptance is occurrence. Coverage conditioning is the law given
  that the rule occurs: on an admissible grammar it is never refused, it is the regular mixture of the coverage
  automaton at the factor `1`, it costs `−ln P(R₀ occurs)` of relative entropy and `P(R₀ occurs)⁻¹` rejection
  draws, and it gives occurrence probability one where the reach-label law gives at least the pricing output's
  probability; for a set, under the hypothesis that some derivation from the start uses every rule of it.
  `Skeleton.coverageAutomaton`, `Skeleton.coverageAutomatonOf`,
  `Skeleton.coverageAutomaton_isAcceptedBy_iff` (`StructureChange.DrawLawReadings`);
  `Skeleton.coverageAutomaton_not_isConstrainRefused`, `Skeleton.occurrence_conditioning_theory`,
  `Skeleton.occurrenceOf_conditioning_theory`, `Skeleton.cond_occurrence_eq_one_and_le_reachLaw`
  (`StructureChange.CoverageConditioning`).
- **window at the caller's own odds.** For a pricing output `P_x` of an admissible grammar equal to the size-tilted
  reading of a caller's table `ω` at a scale `x` (the pricing of the recast table, imported exactly), the regular
  mixture of `P_x` by the node counter cut to a size window `[a, b]` below its cap, at the factor `x^{−(k+1)}` on the
  state `k` (the size `k + 1`) that undoes the tilt. When `ω` gives the window a positive mass it is a draw law of
  finite expected size giving a derivation of the window the mass `Π_τ ω / W_[a,b]` and every other derivation none; the
  same law at every scale and every pricing of the reading; at `a = b` the law of `P_x` given that size; through its
  product, on the derivations any tree automaton accepts. It installs nothing. `Skeleton.windowedNodeCounter`,
  `Skeleton.windowSizeFactor`, `Skeleton.windowTableSum`, `Skeleton.regularMixture_windowedNodeCounter_theory`,
  `Skeleton.regularMixture_windowedNodeCounter_eq`, `Skeleton.regularMixture_windowedNodeCounter_eq_cond`,
  `Skeleton.regularMixture_prod_windowedNodeCounter_theory` (`StructureChange.WindowAtOwnOdds`);
  `WindowOwnOddsWitness.window_own_odds_witness` (`Witness.WindowOwnOddsWitness`). Priced on the live support of a table
  with zero entries or dead rules and pushed forward by forgetting the support, it gives the same masses on the caller's
  own grammar. `Skeleton.regularMixture_windowedNodeCounter_liveTable` (`StructureChange.WindowLiveSupport`).
- **run on a window.** A sequence of independent draws from a window law: the sample means of every real statistic
  converge almost surely, the importance identity reads `P_x` from the window law for statistics vanishing off the
  window, and the importance-weighted sample means converge almost surely to their `P_x`-means.
  `Skeleton.regularMixture_windowedNodeCounter_run`,
  `Skeleton.regularMixture_prod_windowedNodeCounter_run` (`StructureChange.WindowRun`).
- **finite-machine weighting, run weight, product table.** A finite-machine weighting of `G` has a finite set of
  states, a start weight `α(q) ≥ 0` and a weight `w(q, p, c) ≥ 0` at every state, production and assignment `c` of
  states to the production's children (in standard terms a weighted bottom-up tree automaton). The run weight `W(τ)`
  sums, over the runs on `τ` (a state at every node), `α` at the root state times the product of the weights along
  the run. At a production function `P` the product table carries `P(p|R)·w(q, p, c)` on the replicating duplication
  by the states; its total is `Z = Σ_τ P(τ)·W(τ)` and its start law `α(q)·Z_q(s)/Z`. A constraint automaton is the
  `0/1` case. When `Z > 0` and `Σ_τ |τ|·P(τ)·W(τ)` is finite, its named-law table meets the labelled-copy door and
  its draw law gives `τ` the mass `P(τ)·W(τ)/Z`; `Z = 0` is the refusal. Every drawer of the drawing layer is one,
  at the pricing output of an admissible grammar. `Skeleton.FiniteMachineWeighting`,
  `Skeleton.FiniteMachineWeighting.runWeight`, `Skeleton.FiniteMachineWeighting.productTable`,
  `Skeleton.FiniteMachineWeighting.total`, `Skeleton.FiniteMachineWeighting.startLaw`
  (`StructureChange.FiniteMachineWeighting`); `Skeleton.FiniteMachineWeighting.image_theory`,
  `Skeleton.FiniteMachineWeighting.refusal_theory` (`StructureChange.FiniteMachineWeightingImage`); the instances
  (`StructureChange.FiniteMachineWeightingInstances`, `StructureChange.FiniteMachineWeightingCorollaries`);
  `FiniteMachineWeightingWitness.witness_C_theory` (`Witness.FiniteMachineWeightingWitness`: a finite total alone
  can leave the named law critical).
- **trim part.** The live part of the named-law table of a finite-machine weighting: the named law vanishes at every
  production with a child of total `0` or `∞`, so only copies of positive finite total are kept (in standard terms
  the trim part of an automaton). The raw table `P·w` has the trim part as its live part exactly when `Z < ∞` and
  every copy reached through the raw support has a nonzero total. `Skeleton.FiniteMachineWeighting.trim_theory`,
  `Skeleton.FiniteMachineWeighting.treeTotal_ne_zero_ne_top_of_mem_reachSet`
  (`StructureChange.FiniteMachineWeightingImage`).
- **density reading (of a draw law).** The ratio `Q{τ}/P{τ}` of a law `Q` on the derivations from the start to a proper
  subcritical law `P`, in `[0, ∞]`. For a draw law it is the named law's fibre sum over the labelled derivations
  forgetting to `τ`, divided by `P(τ)`; under the labelled-copy door's entry conditions, where `P{τ} ≠ 0`,
  `(Σ_{t ↦ τ} Π ω) / Z_ω(root) / P(τ)`. `Skeleton.drawDensity`, `Skeleton.drawDensity_drawLaw`,
  `LabeledCopy.drawDensity_drawLaw_eq_div_treeTotal` (`StructureChange.DrawLawReadings`). Also appears as "density
  ratio".
- **importance estimate, importance identity.** The importance weight is `P{τ}/Q{τ}`; the importance estimate of
  a statistic `f ≥ 0` from `N` draws of `Q` is the mean of `f(τ_i)·P{τ_i}/Q{τ_i}` (`0` at `N = 0`). The
  importance identity, on a countable set: `∫⁻ f dP = ∫⁻ f·(P{x}/Q{x}) dQ` wherever `Q` charges every point that
  `f·P` charges; at the conditional law the ratio is the constant `P(A)`. The domination holds at the pricing
  output of an admissible grammar for the stage law, the regular mixture, Laps' forced law on its support and
  the reach-label law where the target occurs. `Skeleton.importanceWeight`,
  `Skeleton.importanceEstimate` (`StructureChange.DrawLawReadings`);
  `MeasureTheory.lintegral_eq_lintegral_mul_singleton_div`, `ProbabilityTheory.cond_importance_reading`
  (`Classical.Probability.ImportanceIdentity`); `Skeleton.stage_factorLaw_singleton_ne_zero`
  (`Sweep.Ramp.CounterLawDoors`), `Skeleton.TreeAutomaton.regularMixture_singleton_ne_zero`
  (`StructureChange.RegularMixtureTheory`), `Laps.DecoratedSkeleton.forcedLaw_singleton_ne_zero`
  (`Sweep.Laps.ForcedSupport`), `LabeledCopy.reachLaw_singleton_ne_zero` (`StructureChange.ReachLabelLaw`).
  Also appears as "importance sampling", "change of measure".

## Countable — the pricing on a countable skeleton

- **countable skeleton.** Rules of any type, at each rule a countable nonempty type of productions, for each production
  a finitely supported multiset of references. `CountableSkeleton` (`Countable.Skeleton`). A finite skeleton is read as
  one by `Skeleton.toCountableSkeleton` (`Countable.FiniteSkeleton`). A charge is a function to `[0, ∞)`; shares and
  vectors of rules take values in `[0, ∞]`.
- **unnormalised shares, share scale, share profile.** Unnormalised shares are positive and finite at every production.
  Their share scale at a rule is their sum there; it is one for the shares of a **share profile**, which is therefore a
  strictly positive probability row at every rule. The shares of a finite skeleton sum to `n_R` instead: the two
  conventions differ by the factor `n_R`. `CountableSkeleton.IsUnnormalizedShares`, `CountableSkeleton.shareScale`,
  `CountableSkeleton.IsShareProfile` (`Countable.Shares`).
- **charge floor, positive rule floor (RF), path divergence (PD).** Three conditions on the charge. A charge floor is
  one positive number below the charge of every production. The positive rule floor (RF), at given shares, asks that
  `Σ_p m_p/γ(p)` be finite at every rule. Path divergence (PD) asks for (RF) and for charges that sum to `∞` along every
  infinite path of productions. `CountableSkeleton.HasChargeFloor`, `CountableSkeleton.HasPositiveRuleFloor`,
  `CountableSkeleton.IsPathDivergent` (`Countable.Charge`).
- **solved charge, on a countable skeleton.** A fixed point of the charged operator finite and positive at every rule:
  there may be none, one or many. `CountableSkeleton.IsSolvedCharge` (`Countable.PricingSystem`). On a productive
  skeleton, at unnormalised shares, it is unique under a charge floor when the share scale is at most one at every rule
  (`CountableSkeleton.isSolvedCharge_iff_eq_chargedLfp_of_hasChargeFloor`, `Countable.SolvedChargeUniqueness`), and
  under the positive rule floor exactly when the iterates from `0` and from `∞` have the same limit
  (`CountableSkeleton.existsUnique_isSolvedCharge_iff`, `Countable.GreatestFixedPoint`).
- **harmonic part, exact profile.** The harmonic part of a vector `x` is what the powers of the mean matrix of the
  pricing output at `x` never wear away. At a positive charge and a share profile, every `x` finite at every rule is
  the expected charge of the pricing output read at `x` (a law where `x` is a solved charge) plus its harmonic part
  (`CountableSkeleton.expectedCharge_add_harmonicPart`). A profile is exact when the harmonic part of its least fixed
  point is zero; where that fixed point is a solved charge, it is then the expected charge of the law it prices.
  `CountableSkeleton.harmonicPart`, `CountableSkeleton.IsExactProfile` (`Countable.HarmonicPart`).
- **law of finite expected charge.** A strictly positive proper law whose expected charge is finite at every rule.
  `CountableSkeleton.lawsOfFiniteExpectedCharge` (`Countable.Law`). On a productive skeleton under a charge floor the
  chart is a bijection from the exact profiles onto these laws (`CountableSkeleton.bijOn_chart`, `Countable.Chart`).

## Witness — witness grammars guarding hypotheses

- **witness.** A witness grammar (a small grammar) or object showing that a theorem fails without one of its
  hypotheses, or that a bound is attained; each states the fact it settles, most with a pointer to the theorem it
  guards. *No single Lean definition*: the module `Witness` imports them all, and nearly all of their files end in
  `Witness` and carry the tag `witness` under `## Tags`; the general mathematics uses mathlib's word,
  `Classical/Counterexamples/`.
